module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Limiter.ModelF64
public import ConjureDSPLib.Special.Basic

/-!
# The limiter in f64: what the translated Rust does

About the functions of `src/limiter.rs`, as Aeneas translated them. Write `L` for the smaller of the
two buffers' lengths, `N = L - 1` for the look-ahead (`L ≥ 1`), `n` for the number of audio samples
and `H = (audio_buf.take L).rotate position ++ audio` for the first `L` elements of the audio buffer
in time order, oldest first, followed by the input. This file proves:

1. `coeff_f64_eq`, `beta_f64_eq`: the two coefficient functions never fail and compute exactly the
   stated operations (`coeff_f64` with `libm::pow` unknown).
2. `clip_control_f64_eq`, `level_f64_eq`, `limit_f64_eq`, `window_max_f64_eq`: the same for the
   helpers.
3. `step_f64_spec`, `process_f64_spec`: for every setting, state, buffers and input, one sample and
   a block never fail and give exactly the outputs, state and buffers of `stepMem_f64` and
   `runMem_f64` (`ModelF64.lean`). `step_f64_ok`, `process_f64_ok`: they never fail.
4. `process_f64_history`: output sample `j` is `limitOut_f64` of `H[j + 1]`, which entered `N`
   samples before input sample `j`, and the level after input sample `j`; the new position is
   `(position + n) mod L`; and the audio buffer holds the last `L` elements of `H`.
5. `process_f64_append`: two blocks give exactly what one joined block gives.
6. `process_f64_inf_threshold`: with the threshold `+∞`, output sample `j` is exactly `H[j + 1]`.
7. `process_f64_empty_buffer`: with an empty buffer, a look-ahead of 0.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.limiter

open complex (one_f64 zero_f64)

/-! ## The coefficients -/

/-- **`coeff_f64`** never fails and returns `1 - pow((α - 1)/α, 1/(N + 1))` in binary64, with `N`
converted to `f64` and `pow` the model of `libm::pow`. -/
theorem coeff_f64_eq (lookahead : Std.Usize) (overshoot : Float) :
    coeff_f64 lookahead overshoot = ok (one_f64 - libm.powModel_f64
      ((overshoot - one_f64) / overshoot)
      (one_f64 / (UScalar.toFloat lookahead + one_f64))) := by
  simp only [coeff_f64, libm.math.pow.pow, lift, bind_ok]
  rfl

/-- `1 - a` multiplied by itself `n` times, from the left, in binary64. -/
def betaPow_f64 (a : Float) : ℕ → Float
  | 0 => one_f64 - a
  | n + 1 => betaPow_f64 a n * (one_f64 - a)

/-- **`beta_f64`** never fails and returns `(1 - a) * (1 - a) * …`, `N` multiplications in binary64,
from left to right. -/
theorem beta_f64_eq (a : Float) (lookahead : Std.Usize) :
    beta_f64 a lookahead = ok (betaPow_f64 a lookahead.val) := by
  apply special.eq_ok_of_spec
  unfold beta_f64 beta_f64_loop
  apply loop.spec_decr_nat (fun x => lookahead.val - x.2.val)
    (fun x => x.2.val ≤ lookahead.val ∧ x.1 = betaPow_f64 a x.2.val)
  · rintro ⟨b, i⟩ ⟨hi, hb⟩
    simp only at hi hb
    simp only [beta_f64_loop.body]
    split
    · rename_i h
      have h' : i.val < lookahead.val := by scalar_tac
      step*
      refine ⟨by omega, ?_, by omega⟩
      rw [i1_post, betaPow_f64, ← hb]
      rfl
    · rename_i h
      have h' : i.val = lookahead.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hb, h']
  · exact ⟨by simp, by simp [betaPow_f64]; rfl⟩

/-! ## The helpers -/

/-- `clip_control_f64` never fails and returns `clipControl_f64`. -/
theorem clip_control_f64_eq (ax e β : Float) :
    clip_control_f64 ax e β = ok (clipControl_f64 ax e β) := by
  unfold clip_control_f64
  simp only [compressor.finite_or_f64_eq, bind_ok, delay.ite_ok]
  rfl

/-- `level_f64` never fails and returns `levelStep_f64`. -/
theorem level_f64_eq (p : ParamsF64) (xmax e : Float) :
    level_f64 p xmax e = ok (levelStep_f64 p.a p.a_release xmax e) := by
  unfold level_f64 levelStep_f64
  by_cases h : xmax < e
  · simp only [h, ↓reduceIte, bind_ok, compressor.finite_or_f64_eq]
    rfl
  · simp only [h, ↓reduceIte, bind_ok, compressor.finite_or_f64_eq]
    rfl

/-- `limit_f64` never fails and returns `limitOut_f64`. -/
theorem limit_f64_eq (T e x : Float) : limit_f64 T e x = ok (limitOut_f64 T e x) := by
  unfold limit_f64
  simp only [delay.ite_ok, bind_ok, compressor.finite_or_f64_eq]
  rfl

/-- `window_max_f64` with `1 ≤ len ≤ buf.length` never fails and returns the maximum of the first
`len` elements. -/
theorem window_max_f64_eq (buf : Slice Float) (len : Std.Usize) (h1 : 1 ≤ len.val)
    (h2 : len.val ≤ buf.length) :
    window_max_f64 buf len = ok (windowMax_f64 (buf.val.take len.val)) := by
  apply special.eq_ok_of_spec
  have h2' : len.val ≤ buf.val.length := h2
  -- The maximum of the first `k + 1` elements, one element at a time.
  have hstep : ∀ k, (hk : k < buf.val.length) → 1 ≤ k →
      windowMax_f64 (buf.val.take (k + 1)) =
        if buf.val[k] > windowMax_f64 (buf.val.take k) then buf.val[k]
        else windowMax_f64 (buf.val.take k) := by
    intro k hk hk1
    rw [List.take_succ_eq_append_getElem hk]
    cases hb : buf.val.take k with
    | nil =>
      have := congrArg List.length hb
      rw [List.length_take, List.length_nil] at this
      omega
    | cons v l =>
      simp only [windowMax_f64, List.cons_append, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rfl
  unfold window_max_f64
  apply WP.spec_bind (Slice.index_usize_spec buf 0#usize (by scalar_tac))
  intro m hm
  unfold window_max_f64_loop
  apply loop.spec_decr_nat (fun x => len.val - x.2.val)
    (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ len.val ∧ x.1 = windowMax_f64 (buf.val.take x.2.val))
  · rintro ⟨m, i⟩ ⟨hi1, hi, hm⟩
    simp only at hi1 hi hm
    simp only [window_max_f64_loop.body, delay.ite_ok]
    split
    · rename_i h
      have h' : i.val < len.val := by scalar_tac
      step*
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [i1_post, hstep i.val (by omega) hi1, ← hm, fl_post]
    · rename_i h
      have h' : i.val = len.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hm, h']
  · refine ⟨by simp, by simpa using h1, ?_⟩
    have hfirst : ∀ l : List Float, (h : 0 < l.length) → l[0] = windowMax_f64 (l.take 1) := by
      intro l h
      cases l with
      | nil => exact absurd h (Nat.lt_irrefl 0)
      | cons v l => rfl
    rw [hm]
    exact hfirst buf.val (by omega)

/-! ## One sample and a block -/

/-- The memory made of a state and the two buffers. -/
def mem_f64 (s : StateF64) (audio_buf c_buf : Slice Float) : MemoryF64 :=
  { e := s.e, position := s.position.val, audio := audio_buf.val, c := c_buf.val }

/-- **One sample**: `step_f64` never fails, and returns exactly the output and memory of
`stepMem_f64`, with `L = min audio_buf.length c_buf.length`. -/
theorem step_f64_spec (p : ParamsF64) (s : StateF64) (audio_buf c_buf : Slice Float)
    (x : Float) :
    step_f64 p s audio_buf c_buf x ⦃ fun r =>
      (r.1, mem_f64 r.2.1 r.2.2.1 r.2.2.2) =
        stepMem_f64 p.threshold p.a p.a_release p.beta (min audio_buf.length c_buf.length)
          (mem_f64 s audio_buf c_buf) x ∧
      r.2.2.1.length = audio_buf.length ∧ r.2.2.2.length = c_buf.length ⦄ := by
  unfold step_f64
  simp only [delay.ite_ok, clip_control_f64_eq, bind_ok, level_f64_eq, limit_f64_eq,
    compressor.finite_or_f64_eq]
  have hsize : compressor.finiteOr_f64 (if x < Float.ofBits 0 then Float.neg x else x)
      (Float.ofBits 0) = input_f64 x := rfl
  rw [hsize]
  have hlen : (if Slice.len audio_buf < Slice.len c_buf then Slice.len audio_buf
      else Slice.len c_buf).val = min audio_buf.length c_buf.length := by
    split_ifs <;> scalar_tac
  generalize (if Slice.len audio_buf < Slice.len c_buf then Slice.len audio_buf
    else Slice.len c_buf) = len at hlen ⊢
  split
  · rename_i h
    have h0 : min audio_buf.length c_buf.length = 0 := by rw [← hlen, h]; simp
    simp only [WP.spec_ok, h0, stepMem_f64, ↓reduceIte, mem_f64]
    refine ⟨?_, ?_, ?_⟩ <;> trivial
  · rename_i h
    have h0 : 0 < len.val := by scalar_tac
    have hA : len.val ≤ audio_buf.length := by omega
    have hC : len.val ≤ c_buf.length := by omega
    apply WP.spec_bind (Usize.rem_spec s.position (y := len) (by omega))
    intro w hw
    have hwl : w.val < len.val := by rw [hw]; exact Nat.mod_lt _ h0
    apply WP.spec_bind (Slice.update_spec audio_buf w x (by omega))
    intro A' hA'
    apply WP.spec_bind (Slice.update_spec c_buf w _ (by omega))
    intro C' hC'
    apply WP.spec_bind (Usize.add_spec (x := w) (y := 1#usize) (by scalar_tac))
    intro i2 hi2
    have hnext : (if i2 = len then 0#usize else i2).val = (s.position.val + 1) % len.val := by
      rw [delay.succ_mod_eq _ _ h0, ← hw]
      by_cases hc : i2 = len
      · have : w.val + 1 = len.val := by rw [← hc, hi2]; simp
        simp [hc, this]
      · have : w.val + 1 ≠ len.val := fun e =>
          hc (UScalar.eq_of_val_eq (by rw [hi2, ← e]; simp))
        simp [hc, this, hi2]
    generalize (if i2 = len then 0#usize else i2) = next at hnext ⊢
    have hnl : next.val < len.val := by rw [hnext]; exact Nat.mod_lt _ h0
    subst hA' hC'
    rw [window_max_f64_eq _ len h0 (by simpa using hC)]
    simp only [bind_ok]
    apply WP.spec_bind (Slice.index_usize_spec _ next (by simp only [Slice.set_length]; omega))
    intro y hy
    simp only [WP.spec_ok, stepMem_f64, ← hlen, h0.ne', ↓reduceIte, mem_f64, Slice.set_val_eq,
      Slice.set_length, and_self, and_true]
    rw [← hw, ← hnext, hy]
    simp only [Slice.set_val_eq, Prod.mk.injEq, and_true]
    rw [List.getD_eq_getElem _ _ (by
      rw [List.length_set]; exact lt_of_lt_of_le hnl hA)]

/-- The loop of `process_f64`, started at sample `i` with the first `i` samples done. -/
private theorem process_f64_loop_spec (p : ParamsF64) (s : StateF64)
    (audio_buf c_buf audio : Slice Float) :
    process_f64_loop p s audio_buf c_buf audio 0#usize ⦃ fun r =>
      (r.2.2.2.val, mem_f64 r.1 r.2.1 r.2.2.1) =
        runMem_f64 p.threshold p.a p.a_release p.beta (min audio_buf.length c_buf.length)
          (mem_f64 s audio_buf c_buf) audio.val ∧
      r.2.1.length = audio_buf.length ∧ r.2.2.1.length = c_buf.length ⦄ := by
  unfold process_f64_loop
  set L := min audio_buf.length c_buf.length with hL
  set run := runMem_f64 p.threshold p.a p.a_release p.beta L (mem_f64 s audio_buf c_buf) with hrun
  have hal : audio.val.length = audio.length := rfl
  apply loop.spec_decr_nat (fun x => audio.length - x.2.2.2.2.val)
    (fun x => x.2.2.2.2.val ≤ audio.length ∧ x.2.1.length = audio_buf.length ∧
      x.2.2.1.length = c_buf.length ∧
      x.2.2.2.1.val = (run (audio.val.take x.2.2.2.2.val)).1 ++ audio.val.drop x.2.2.2.2.val ∧
      mem_f64 x.1 x.2.1 x.2.2.1 = (run (audio.val.take x.2.2.2.2.val)).2)
  · rintro ⟨s', A', C', a', i⟩ ⟨hi, hA, hC, ha, hm⟩
    simp only at hi hA hC ha hm
    have hrl : (run (audio.val.take i.val)).1.length = i.val := by
      rw [hrun, runMem_f64_length, List.length_take]; omega
    have ha'l : a'.val.length = audio.length := by
      rw [ha, List.length_append, hrl, List.length_drop]; omega
    simp only [process_f64_loop.body]
    split
    · rename_i h
      have hlt : i.val < audio.length := by
        have : i.val < a'.val.length := by scalar_tac
        omega
      apply WP.spec_bind (Slice.index_usize_spec a' i (by simp only [Slice.length]; omega))
      intro x hx
      have hxi : x = audio.val[i.val] := by
        rw [hx]
        simp only [ha]
        rw [List.getElem_append_right (by omega)]
        simp [hrl]
      apply WP.spec_bind (step_f64_spec p s' A' C' x)
      rintro ⟨y, s2, A2, C2⟩ ⟨hstep, hA2, hC2⟩
      simp only at hstep hA2 hC2 ⊢
      rw [hA, hC, ← hL, hm] at hstep
      apply WP.spec_bind (Slice.update_spec a' i y (by simp only [Slice.length]; omega))
      intro a2 ha2
      apply WP.spec_bind (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      intro i2 hi2
      have hi2' : i2.val = i.val + 1 := by rw [hi2]; simp
      -- One more sample of the run.
      have htake : audio.val.take (i.val + 1) = audio.val.take i.val ++ [x] := by
        rw [List.take_succ_eq_append_getElem (by omega), hxi]
      have hrun2 : run (audio.val.take (i.val + 1)) =
          ((run (audio.val.take i.val)).1 ++ [y], mem_f64 s2 A2 C2) := by
        rw [htake, hrun, runMem_f64_append, ← hrun]
        simp only [runMem_f64]
        rw [← hstep]
      simp only [WP.spec_ok]
      refine ⟨⟨by omega, hA2.trans hA, hC2.trans hC, ?_, ?_⟩, by omega⟩
      · rw [hi2', hrun2, ha2, Slice.set_val_eq, ha, List.set_append_right _ _ (by omega), hrl,
          Nat.sub_self, List.drop_eq_getElem_cons (by omega : i.val < audio.val.length)]
        simp only [List.set_cons_zero, List.append_assoc, List.singleton_append]
      · rw [hi2', hrun2]
    · rename_i h
      have hend : i.val = audio.length := by
        have : ¬ i.val < a'.val.length := by scalar_tac
        omega
      simp only [WP.spec_ok]
      have ht : audio.val.take i.val = audio.val := List.take_of_length_le (by omega)
      rw [ht] at ha hm
      refine ⟨?_, hA, hC⟩
      rw [ha, hm, List.drop_eq_nil_of_le (by omega), List.append_nil]
  · simp [hrun, runMem_f64]

/-- **A block of samples.** For every state, every two buffers and every block, `process_f64` never
fails; its output samples and the memory it leaves are exactly those of `runMem_f64`, with
`L = min audio_buf.length c_buf.length`; and the lengths of the buffers do not change. -/
theorem process_f64_spec (p : ParamsF64) (s : StateF64) (audio_buf c_buf audio : Slice Float) :
    process_f64 p s audio_buf c_buf audio ⦃ s' audio_buf' c_buf' audio' =>
      (audio'.val, mem_f64 s' audio_buf' c_buf') =
        runMem_f64 p.threshold p.a p.a_release p.beta (min audio_buf.length c_buf.length)
          (mem_f64 s audio_buf c_buf) audio.val ∧
      audio_buf'.length = audio_buf.length ∧ c_buf'.length = c_buf.length ⦄ := by
  apply WP.spec_mono (process_f64_loop_spec p s audio_buf c_buf audio)
  rintro ⟨s', A', C', a'⟩ h
  simpa only [WP.uncurry'_pair] using h

/-- `process_f64` never fails, for every setting, state, buffers and block. -/
theorem process_f64_ok (p : ParamsF64) (s : StateF64) (audio_buf c_buf audio : Slice Float) :
    ∃ r, process_f64 p s audio_buf c_buf audio = ok r := by
  obtain ⟨r, hr, -⟩ := delay.exists_ok_of_spec (process_f64_spec p s audio_buf c_buf audio)
  exact ⟨r, hr⟩

/-- `step_f64` never fails, for every setting, state, buffers and sample. -/
theorem step_f64_ok (p : ParamsF64) (s : StateF64) (audio_buf c_buf : Slice Float) (x : Float) :
    ∃ r, step_f64 p s audio_buf c_buf x = ok r := by
  obtain ⟨r, hr, -⟩ := delay.exists_ok_of_spec (step_f64_spec p s audio_buf c_buf x)
  exact ⟨r, hr⟩

/-- **The latency and the buffers.** Let `L = min audio_buf.length c_buf.length ≥ 1`, `N = L - 1`,
`n = audio.length` and `H = (audio_buf.take L).rotate position ++ audio` (the audio buffer in time
order, then the input). `process_f64` never fails, and:
- for every `j < n`, output sample `j` is `limitOut_f64` of `H[j + 1]`, the sample that entered `N`
  samples before input sample `j`, and the level after `j + 1` samples;
- the new position is `(position + n) mod L`, or `position` for an empty block;
- the first `L` elements of the new audio buffer, in time order from the new position, are the last
  `L` elements of `H`. -/
theorem process_f64_history (p : ParamsF64) (s : StateF64) (audio_buf c_buf audio : Slice Float)
    (hL : 0 < min audio_buf.length c_buf.length) :
    process_f64 p s audio_buf c_buf audio ⦃ s' audio_buf' _ audio' =>
      audio'.length = audio.length ∧
      (∀ j < audio.length, audio'.val[j]? = some
        (limitOut_f64 p.threshold (runMem_f64 p.threshold p.a p.a_release p.beta
            (min audio_buf.length c_buf.length) (mem_f64 s audio_buf c_buf)
            (audio.val.take (j + 1))).2.e
          (((audio_buf.val.take (min audio_buf.length c_buf.length)).rotate s.position.val ++
            audio.val).getD (j + 1) zero_f64))) ∧
      s'.position.val = (if audio.length = 0 then s.position.val
        else (s.position.val + audio.length) % min audio_buf.length c_buf.length) ∧
      (audio_buf'.val.take (min audio_buf.length c_buf.length)).rotate s'.position.val =
        ((audio_buf.val.take (min audio_buf.length c_buf.length)).rotate s.position.val ++
          audio.val).drop audio.length ⦄ := by
  apply WP.spec_mono (process_f64_spec p s audio_buf c_buf audio)
  rintro ⟨s', A', C', a'⟩ ⟨h, -, -⟩
  simp only [WP.uncurry'_pair]
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  have hl : min audio_buf.length c_buf.length ≤ (mem_f64 s audio_buf c_buf).audio.length :=
    Nat.min_le_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Slice.length]; rw [h1, runMem_f64_length]
  · intro j hj
    rw [h1]
    exact runMem_f64_getElem _ _ _ _ hL _ hl _ j hj
  · have h3 := (runMem_f64_position p.threshold p.a p.a_release p.beta hL
      (mem_f64 s audio_buf c_buf) audio.val).2
    rw [← h2] at h3
    split_ifs with h0
    · have h4 : audio.val = [] := List.eq_nil_of_length_eq_zero h0
      rw [h4, runMem_f64] at h2
      exact congrArg MemoryF64.position h2
    · exact h3 fun h4 => h0 (by simp only [Slice.length, h4, List.length_nil])
  · have h3 := runMem_f64_audio p.threshold p.a p.a_release p.beta hL
      (mem_f64 s audio_buf c_buf) hl audio.val
    rw [← h2] at h3
    exact h3

/-- **Two blocks compose.** Let `audio` be `audio₁` followed by `audio₂`. Running `process_f64` on
`audio₁`, then on `audio₂` with the state and buffers the first call returned, never fails; neither
does one call on `audio`; the two calls end with the same level, position and buffers as the one
call, and their output samples, joined, are its output samples. -/
theorem process_f64_append (p : ParamsF64) (s : StateF64)
    (audio_buf c_buf audio₁ audio₂ audio : Slice Float)
    (haudio : audio.val = audio₁.val ++ audio₂.val) :
    process_f64 p s audio_buf c_buf audio₁ ⦃ s₁ A₁ C₁ out₁ =>
      process_f64 p s₁ A₁ C₁ audio₂ ⦃ s₂ A₂ C₂ out₂ =>
        process_f64 p s audio_buf c_buf audio ⦃ s' A' C' out =>
          s₂ = s' ∧ A₂ = A' ∧ C₂ = C' ∧ out₁.val ++ out₂.val = out.val ⦄ ⦄ ⦄ := by
  obtain ⟨⟨s₁, A₁, C₁, o₁⟩, e₁, h₁, hA₁, hC₁⟩ :=
    delay.exists_ok_of_spec (process_f64_spec p s audio_buf c_buf audio₁)
  obtain ⟨⟨s₂, A₂, C₂, o₂⟩, e₂, h₂, -, -⟩ :=
    delay.exists_ok_of_spec (process_f64_spec p s₁ A₁ C₁ audio₂)
  obtain ⟨⟨s', A', C', o⟩, e, h, -, -⟩ :=
    delay.exists_ok_of_spec (process_f64_spec p s audio_buf c_buf audio)
  rw [hA₁, hC₁] at h₂
  rw [haudio, runMem_f64_append, ← h₁, ← h₂] at h
  simp only [Prod.mk.injEq, mem_f64, MemoryF64.mk.injEq] at h
  obtain ⟨ho, he, hp, hA, hC⟩ := h
  simp only [e₁, e₂, e, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨?_, ((Slice.eq_iff _ _).mpr hA).symm, ((Slice.eq_iff _ _).mpr hC).symm, ho.symm⟩
  cases s₂; cases s'
  simp only at he hp
  rw [he, UScalar.eq_of_val_eq hp]

/-- **With the threshold `+∞` the limiter is a pure delay.** Let
`L = min audio_buf.length c_buf.length ≥ 1` and `H = (audio_buf.take L).rotate position ++ audio`.
Output sample `j` is `H[j + 1]` exactly, the sample that entered `N = L - 1` samples before input
sample `j`, for every input and every other setting. -/
theorem process_f64_inf_threshold (p : ParamsF64)
    (hT : p.threshold.toModel.unpack = .infinity .positive) (s : StateF64)
    (audio_buf c_buf audio : Slice Float) (hL : 0 < min audio_buf.length c_buf.length) :
    process_f64 p s audio_buf c_buf audio ⦃ _ _ _ audio' =>
      ∀ j < audio.length, audio'.val[j]? = some
        (((audio_buf.val.take (min audio_buf.length c_buf.length)).rotate s.position.val ++
            audio.val).getD (j + 1) zero_f64) ⦄ := by
  apply WP.spec_mono (process_f64_spec p s audio_buf c_buf audio)
  rintro ⟨s', A', C', a'⟩ ⟨h, -, -⟩
  simp only [WP.uncurry'_pair]
  intro j hj
  rw [show a'.val = _ from congrArg Prod.fst h]
  exact runMem_f64_inf hT _ _ _ hL _ (Nat.min_le_left _ _) _ j hj

/-- **An empty buffer.** With `min audio_buf.length c_buf.length = 0`, output sample `j` is
`limitOut_f64` of input sample `j` and the level after `j + 1` samples: a look-ahead of 0. The
buffers and the position do not change. -/
theorem process_f64_empty_buffer (p : ParamsF64) (s : StateF64)
    (audio_buf c_buf audio : Slice Float) (hL : min audio_buf.length c_buf.length = 0) :
    process_f64 p s audio_buf c_buf audio ⦃ s' audio_buf' c_buf' audio' =>
      (∀ j < audio.length, audio'.val[j]? = some (limitOut_f64 p.threshold
        (runMem_f64 p.threshold p.a p.a_release p.beta 0 (mem_f64 s audio_buf c_buf)
          (audio.val.take (j + 1))).2.e (audio.val.getD j zero_f64))) ∧
      s'.position = s.position ∧ audio_buf' = audio_buf ∧ c_buf' = c_buf ⦄ := by
  apply WP.spec_mono (process_f64_spec p s audio_buf c_buf audio)
  rintro ⟨s', A', C', a'⟩ ⟨h, -, -⟩
  simp only [WP.uncurry'_pair]
  rw [hL] at h
  have hfix : ∀ (xs : List Float) (m : MemoryF64),
      (runMem_f64 p.threshold p.a p.a_release p.beta 0 m xs).2.position = m.position ∧
      (runMem_f64 p.threshold p.a p.a_release p.beta 0 m xs).2.audio = m.audio ∧
      (runMem_f64 p.threshold p.a p.a_release p.beta 0 m xs).2.c = m.c := by
    intro xs
    induction xs with
    | nil => intro m; exact ⟨rfl, rfl, rfl⟩
    | cons x xs ih =>
      intro m
      obtain ⟨h1, h2, h3⟩ := ih (stepMem_f64 p.threshold p.a p.a_release p.beta 0 m x).2
      simp only [runMem_f64]
      exact ⟨h1, h2, h3⟩
  obtain ⟨h1, h2, h3⟩ := hfix audio.val (mem_f64 s audio_buf c_buf)
  rw [← h] at h1 h2 h3
  refine ⟨fun j hj => ?_, UScalar.eq_of_val_eq h1, (Slice.eq_iff _ _).mpr h2,
    (Slice.eq_iff _ _).mpr h3⟩
  rw [show a'.val = _ from congrArg Prod.fst h]
  exact runMem_f64_getElem_zero _ _ _ _ _ _ j hj

end conjure_dsp_lib.limiter

end
