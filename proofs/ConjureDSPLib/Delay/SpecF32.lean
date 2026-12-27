module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Delay.Basic

/-!
# The delay line in f32: what the translated Rust does

About `process_f32`, `read_f32` and `write_f32` from `src/delay.rs`, as Aeneas translated
them.

Write `L` for the buffer's length, `p` for the write position, `n` for the number of audio
samples and `d = min delay_samples (L - 1)` for the delay used (the delay asked for, clamped to at
most `L - 1`). The buffer read in time order, oldest first, is `buf.rotate p` (Mathlib's
`List.rotate`): `buf[p], buf[p+1], …, buf[L-1], buf[0], …, buf[p-1]` when `p < L`; for `p ≥ L`,
`List.rotate` uses `p mod L`, as the Rust code does. Following it with the block's input gives
the history `H = buf.rotate p ++ audio`, of length `L + n`, in which the sample written `d`
samples before input sample `j` is element `L + j - d`.

This file proves:

1. `process_f32_spec`: for `L > 0` and any position and delay, `process_f32` never fails; output
   sample `j` is element `L + j - d` of `H`; and the new buffer read in time order from the new
   position is the last `L` elements of `H`.
2. `process_f32_spec_of_lt`: the same, for `delay_samples < L`, with `d = delay_samples`.
3. `process_f32_getElem`: for `L > 0`, output sample `j` equals `H[L + j - d]`, with both
   indices proved in range.
4. `process_f32_zero_prefix`: for `L > 0` and a buffer of zeros, the first
   `min d n` output samples are 0.
5. `process_f32_append`: one call on `audio₁` followed by one on `audio₂`, with the buffer and
   position the first returns, gives the same buffer, position and output samples as one call on
   `audio₁ ++ audio₂`.
6. `process_f32_empty_buffer`: for `L = 0`, it returns the buffer, position and audio unchanged.
   `process_f32_length`: for any `L`, the output has as many samples as the input.
7. `process_f32_ok`: `process_f32` never fails, for every buffer, position, delay and audio.
8. `process_f32_state_indep`: two calls that differ only in the delay both never fail and return
   the same buffer and position.
9. `read_f32_spec`, `read_f32_rotate`, `read_f32_empty_buffer`, `read_f32_ok`: `read_f32`
   never fails, and returns element `(p + L - d) mod L` of the buffer (for `L > 0`), which for
   `d ≥ 1` is element `L - d` of `buf.rotate p`; with an empty buffer it returns `0`.
10. `write_f32_spec`, `write_f32_rotate`, `write_f32_empty_buffer`, `write_f32_ok`:
   `write_f32` never fails, stores `x` at `p mod L` and moves the position on to `(p + 1) mod L`
   (for `L > 0`); with an empty buffer it changes nothing.
11. `write_f32_eq_process_state`, `read_write_f32_eq_process`: writing gives the buffer and
   position of `process_f32` on one sample; with `d ≥ 1`, reading and then writing gives its
   output too.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.delay

/-- The loop, started at sample `i` with write index `w` and read index `r`. `S` is the whole
history: the `L` samples in the buffer before the block, oldest first, then the block's input
samples. The hypotheses are the loop invariant: buffer index `k` holds history sample
`i + (k - w) mod L` (written without `mod`), the first `i` samples of `a` are done, and the
rest are still the input. `f ⦃ P ⦄` is Aeneas's notation for "running `f` never fails, and its
result satisfies `P`". -/
theorem process_f32_loop_spec (L d p n : ℕ) (S : List Float32) (len : Std.Usize)
    (hlen : len.val = L) (hd : d < L)
    (b a : Slice Float32) (w r i : Std.Usize)
    (hb : b.length = L) (ha : a.length = n) (hw : w.val < L) (hr : r.val < L)
    (hrw : r.val + d = w.val ∨ r.val + d = w.val + L) (hi : i.val ≤ n)
    (hwp : w.val = (p + i.val) % L)
    (hbS : ∀ k < L, b.val[k]? =
      S[if w.val ≤ k then i.val + k - w.val else i.val + k + L - w.val]?)
    (ha1 : ∀ j < i.val, a.val[j]? = S[L + j - d]?)
    (ha2 : ∀ j, i.val ≤ j → a.val[j]? = S[L + j]?) :
    process_f32_loop b a len w r i ⦃ fun res =>
      res.1.length = L ∧ res.2.1.val = (p + n) % L ∧
      (∀ k < L, res.1.val[k]? =
        S[if res.2.1.val ≤ k then n + k - res.2.1.val else n + k + L - res.2.1.val]?) ∧
      res.2.2.length = n ∧ ∀ j < n, res.2.2.val[j]? = S[L + j - d]? ⦄ := by
  unfold process_f32_loop
  apply loop.spec_decr_nat (fun x => n - x.2.2.2.2.val)
    (fun x => x.1.length = L ∧ x.2.1.length = n ∧ x.2.2.1.val < L ∧ x.2.2.2.1.val < L ∧
      (x.2.2.2.1.val + d = x.2.2.1.val ∨ x.2.2.2.1.val + d = x.2.2.1.val + L) ∧
      x.2.2.2.2.val ≤ n ∧ x.2.2.1.val = (p + x.2.2.2.2.val) % L ∧
      (∀ k < L, x.1.val[k]? = S[if x.2.2.1.val ≤ k then x.2.2.2.2.val + k - x.2.2.1.val
          else x.2.2.2.2.val + k + L - x.2.2.1.val]?) ∧
      (∀ j < x.2.2.2.2.val, x.2.1.val[j]? = S[L + j - d]?) ∧
      (∀ j, x.2.2.2.2.val ≤ j → x.2.1.val[j]? = S[L + j]?))
  · rintro ⟨b, a, w, r, i⟩ ⟨hb, ha, hw, hr, hrw, hi, hwp, hbS, ha1, ha2⟩
    simp only at hb ha hw hr hrw hi hwp hbS ha1 ha2
    simp only [process_f32_loop.body, ite_ok]
    step*
    · -- One more sample: the write and read indices move on by one, wrapping at `L`.
      have hiN : i.val < n := by scalar_tac
      have hL : 0 < L := by omega
      have hW : (if w1 = len then 0#usize else w1).val =
          if w.val + 1 = L then 0 else w.val + 1 := by
        by_cases h : w1 = len
        · have : w.val + 1 = L := by rw [← w1_post, h, hlen]
          simp [h, this]
        · have : w.val + 1 ≠ L := fun e => h (UScalar.eq_of_val_eq (by rw [w1_post, hlen, e]))
          simp [h, this, w1_post]
      have hR : (if r1 = len then 0#usize else r1).val =
          if r.val + 1 = L then 0 else r.val + 1 := by
        by_cases h : r1 = len
        · have : r.val + 1 = L := by rw [← r1_post, h, hlen]
          simp [h, this]
        · have : r.val + 1 ≠ L := fun e => h (UScalar.eq_of_val_eq (by rw [r1_post, hlen, e]))
          simp [h, this, r1_post]
      generalize (if w1 = len then 0#usize else w1) = W at hW ⊢
      generalize (if r1 = len then 0#usize else r1) = R at hR ⊢
      subst s_post fl1_post buffer1_post fl_post
      simp only [Slice.set_length, Slice.set_val_eq, i2_post]
      have hbl : b.val.length = L := hb
      have hal : a.val.length = n := ha
      refine ⟨hb, ha, ?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_, by omega⟩
      · split_ifs at hW <;> omega
      · split_ifs at hR <;> omega
      · split_ifs at hW hR <;> omega
      · rw [hW, ← Nat.add_assoc, succ_mod_eq _ _ hL, ← hwp]
      · -- The buffer: index `w` now holds input sample `i`, history sample `L + i`.
        intro k hk
        by_cases hkw : w.val = k
        · subst hkw
          rw [List.getElem?_set_self (by omega)]
          have : (if W.val ≤ w.val then i.val + 1 + w.val - W.val
              else i.val + 1 + w.val + L - W.val) = L + i.val := by
            split_ifs at hW ⊢ <;> omega
          rw [this, ← ha2 i.val le_rfl, List.getElem?_eq_getElem]
        · rw [List.getElem?_set_ne hkw, hbS k hk]
          congr 1
          split_ifs at hW ⊢ <;> omega
      · -- The output: sample `i` is read from index `r`, history sample `L + i - d`.
        intro j hj
        by_cases hji : i.val = j
        · subst hji
          rw [List.getElem?_set_self (by omega), ← List.getElem?_eq_getElem]
          by_cases hwr : w.val = r.val
          · have hd0 : d = 0 := by omega
            rw [hwr, List.getElem?_set_self (by omega), hd0, Nat.sub_zero, ← ha2 i.val le_rfl,
              List.getElem?_eq_getElem]
          · rw [List.getElem?_set_ne hwr, hbS r.val hr]
            congr 1
            split_ifs <;> omega
        · rw [List.getElem?_set_ne hji, ha1 j (by omega)]
      · intro j hj
        rw [List.getElem?_set_ne (by omega), ha2 j (by omega)]
    · -- Finished: every sample is done.
      have hiN : i.val = n := by scalar_tac
      rw [hiN] at hwp hbS ha1
      exact ⟨hb, hwp, hbS, ha, ha1⟩
  · exact ⟨hb, ha, hw, hr, hrw, hi, hwp, hbS, ha1, ha2⟩

/-- The loop from its start: write index `position mod L`, read index `d` samples behind it. -/
private theorem process_f32_from_start (buffer audio : Slice Float32)
    (position delay_samples d w r : Std.Usize) (hL : 0 < buffer.length)
    (hd : d.val = min delay_samples.val (buffer.length - 1))
    (hw : w.val = position.val % buffer.length)
    (hrw : r.val + d.val = w.val ∨ r.val + d.val = w.val + buffer.length)
    (hr : r.val < buffer.length) :
    process_f32_loop buffer audio buffer.len w r 0#usize ⦃ buffer' position' audio' =>
      audio'.length = audio.length ∧
      (∀ j < audio.length, audio'.val[j]? =
        (buffer.val.rotate position.val ++ audio.val)[buffer.length + j -
          min delay_samples.val (buffer.length - 1)]?) ∧
      buffer'.length = buffer.length ∧
      position'.val = (position.val + audio.length) % buffer.length ∧
      buffer'.val.rotate position'.val =
        (buffer.val.rotate position.val ++ audio.val).drop audio.length ⦄ := by
  have hlen : buffer.len.val = buffer.length := Slice.len_val buffer
  have hbl : buffer.val.length = buffer.length := rfl
  have hwL : w.val < buffer.length := by rw [hw]; exact Nat.mod_lt _ hL
  have hS : (buffer.val.rotate position.val ++ audio.val).length =
      buffer.length + audio.length := by simp [List.length_rotate]
  apply WP.spec_mono (process_f32_loop_spec buffer.length d.val position.val audio.length
    (buffer.val.rotate position.val ++ audio.val) buffer.len hlen (by omega) buffer audio w r
    0#usize rfl rfl hwL hr hrw (by simp) (by simp [hw]) ?_ (by simp) ?_)
  · rintro ⟨b', p', a'⟩ ⟨hb', hp', hbS', ha', ha1'⟩
    simp only [WP.uncurry'_pair]
    refine ⟨ha', fun j hj => by rw [ha1' j hj, hd], hb', hp', ?_⟩
    exact rotate_eq_drop _ _ _ _ _ hS hb' (by rw [hp']; exact Nat.mod_lt _ hL) hbS'
  · -- At the start, index `k` holds the history sample `(k - w) mod L` of the old buffer.
    intro k hk
    have h0 : (0#usize : Std.Usize).val = 0 := by simp
    simp only [h0, Nat.zero_add]
    rw [List.getElem?_append_left (by simp [List.length_rotate]; split_ifs <;> omega),
      List.getElem?_rotate (by split_ifs <;> omega), hbl]
    congr 1
    have hp : position.val = position.val % buffer.length +
        buffer.length * (position.val / buffer.length) := (Nat.mod_add_div _ _).symm
    split_ifs with h
    · rw [hp, ← Nat.add_assoc, Nat.add_mul_mod_self_left, ← hw, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [hp, ← Nat.add_assoc, Nat.add_mul_mod_self_left, ← hw]
      rw [show k + buffer.length - w.val + w.val = k + buffer.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · intro j _
    rw [List.getElem?_append_right (by simp [List.length_rotate])]
    simp [List.length_rotate]

/-- **The delay line, for any position and delay.** Let `L = buffer.length > 0`,
`n = audio.length`, `d = min delay_samples (L - 1)` (the delay, clamped to at most `L - 1`) and
`H = buffer.rotate position ++ audio` (the buffer read in time order from `position`, taken mod
`L`, then the input). Then `process_f32` never fails, and its result `(buffer', position', audio')`
satisfies:
- `audio'` has `n` samples, and for every `j < n`, `audio'[j]? = H[L + j - d]?`: output sample
  `j` is element `L + j - d` of `H` (`process_f32_getElem` states this with `getElem`);
- `buffer'` has length `L`, and `position' = (position + n) mod L`;
- `buffer'.rotate position' = H.drop n`: the new buffer read in time order from the new position
  is the last `L` elements of `H`. -/
theorem process_f32_spec (delay_samples : Std.Usize) (buffer : Slice Float32) (position : Std.Usize)
    (audio : Slice Float32) (hL : 0 < buffer.length) :
    process_f32 delay_samples buffer position audio ⦃ buffer' position' audio' =>
      audio'.length = audio.length ∧
      (∀ j < audio.length, audio'.val[j]? =
        (buffer.val.rotate position.val ++ audio.val)[buffer.length + j -
          min delay_samples.val (buffer.length - 1)]?) ∧
      buffer'.length = buffer.length ∧
      position'.val = (position.val + audio.length) % buffer.length ∧
      buffer'.val.rotate position'.val =
        (buffer.val.rotate position.val ++ audio.val).drop audio.length ⦄ := by
  unfold process_f32
  step*
  split <;> rename_i hdl <;> step* <;> split <;> rename_i hdw <;> step*
  all_goals first
    | (apply process_f32_from_start (d := delay_samples) <;> scalar_tac)
    | (apply process_f32_from_start (d := d) <;> scalar_tac)

/-- **The delay property.** The same as `process_f32_spec` when `delay_samples < L`, so that
`d = delay_samples`: for `L = buffer.length > 0`, `n = audio.length` and
`H = buffer.rotate position ++ audio`, `process_f32` never fails; `audio'` has `n` samples and
`audio'[j]? = H[L + j - delay_samples]?` for every `j < n` (the sample written `delay_samples`
samples earlier); `buffer'` has length `L`; `position' = (position + n) mod L`; and
`buffer'.rotate position' = H.drop n`, the last `L` elements of `H`. -/
theorem process_f32_spec_of_lt (delay_samples : Std.Usize) (buffer : Slice Float32)
    (position : Std.Usize)
    (audio : Slice Float32) (hL : 0 < buffer.length) (hd : delay_samples.val < buffer.length) :
    process_f32 delay_samples buffer position audio ⦃ buffer' position' audio' =>
      audio'.length = audio.length ∧
      (∀ j < audio.length, audio'.val[j]? =
        (buffer.val.rotate position.val ++ audio.val)[buffer.length + j - delay_samples.val]?) ∧
      buffer'.length = buffer.length ∧
      position'.val = (position.val + audio.length) % buffer.length ∧
      buffer'.val.rotate position'.val =
        (buffer.val.rotate position.val ++ audio.val).drop audio.length ⦄ := by
  have hmin : min delay_samples.val (buffer.length - 1) = delay_samples.val := by omega
  simpa only [hmin] using process_f32_spec delay_samples buffer position audio hL

/-- **Output samples, with `getElem`.** For `L = buffer.length > 0`, `n = audio.length`,
`d = min delay_samples (L - 1)` and `H = buffer.rotate position ++ audio`: `process_f32` never
fails, `audio'` has `n` samples (`hn`), and for every `j < n`, `audio'[j] = H[L + j - d]`. Both
indices are in range, as the statement's index proofs show: `j < n`, the length of `audio'`, and
`L + j - d < L + n`, the length of `H`. -/
theorem process_f32_getElem (delay_samples : Std.Usize) (buffer : Slice Float32)
    (position : Std.Usize) (audio : Slice Float32) (hL : 0 < buffer.length) :
    process_f32 delay_samples buffer position audio ⦃ _ _ audio' =>
      ∃ hn : audio'.length = audio.length, ∀ (j : ℕ) (hj : j < audio.length),
        audio'.val[j]'(by simp only [Slice.length] at hn hj ⊢; omega) =
          (buffer.val.rotate position.val ++ audio.val)[buffer.length + j -
            min delay_samples.val (buffer.length - 1)]'(by
              simp only [Slice.length] at hj ⊢; simp [List.length_rotate]; omega) ⦄ := by
  apply WP.spec_mono (process_f32_spec delay_samples buffer position audio hL)
  rintro ⟨buffer', position', audio'⟩ ⟨hn, hout, -⟩
  refine ⟨hn, fun j hj => ?_⟩
  have h := hout j hj
  simp only [Slice.length] at hn hj
  rw [List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by simp [List.length_rotate]; omega)] at h
  exact Option.some_inj.mp h

/-- **Silence first.** Let `L = buffer.length > 0`, `n = audio.length` and
`d = min delay_samples (L - 1)`. If every element of `buffer` is the float `0`, then
`process_f32` never fails and, for every `j < min d n`, output sample `j` is `0`
(`audio'[j]? = some 0`). -/
theorem process_f32_zero_prefix (delay_samples : Std.Usize) (buffer : Slice Float32)
    (position : Std.Usize)
    (audio : Slice Float32) (hL : 0 < buffer.length) (hz : ∀ x ∈ buffer.val, x = 0) :
    process_f32 delay_samples buffer position audio ⦃ _ _ audio' =>
      ∀ j < min (min delay_samples.val (buffer.length - 1)) audio.length,
        audio'.val[j]? = some 0 ⦄ := by
  apply WP.spec_mono (process_f32_spec delay_samples buffer position audio hL)
  rintro ⟨buffer', position', audio'⟩ ⟨-, hout, -⟩ j hj
  have hR : (buffer.val.rotate position.val).length = buffer.length := by
    simp [List.length_rotate]
  rw [hout j (by omega), List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega),
    hz _ (List.mem_rotate.mp (List.getElem_mem _))]

/-- With an empty buffer (`buffer.length = 0`), `process_f32` never fails and returns the buffer,
position and audio unchanged. -/
theorem process_f32_empty_buffer (delay_samples : Std.Usize) (buffer : Slice Float32)
    (position : Std.Usize) (audio : Slice Float32) (hL : buffer.length = 0) :
    process_f32 delay_samples buffer position audio = ok (buffer, position, audio) := by
  have h : Slice.len buffer = 0#usize := UScalar.eq_of_val_eq (by simp [hL])
  simp [process_f32, h]

/-- `process_f32` keeps the number of samples, for any buffer. -/
theorem process_f32_length {buffer buffer' x y : Slice Float32}
    {position latency position' : Std.Usize}
    (h : process_f32 latency buffer position x = ok (buffer', position', y)) :
    y.val.length = x.val.length := by
  rcases Nat.eq_zero_or_pos buffer.length with hL | hL
  · rw [process_f32_empty_buffer _ _ _ _ hL] at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    rw [h.2.2]
  · have := process_f32_spec latency buffer position x hL
    rw [h] at this
    simp only [WP.spec_ok, WP.uncurry'_pair] at this
    exact this.1

/-- **Two blocks compose.** Let `audio` be `audio₁` followed by `audio₂`. Running `process_f32`
on `audio₁`, then on `audio₂` with the buffer and position the first call returned, never fails;
neither does one call on `audio` from the same starting buffer and position (every call with the
same `delay_samples`); and the two calls end with the same buffer and position as the one call,
and their output samples, joined, are its output samples. For any buffer, including an empty
one. -/
theorem process_f32_append (delay_samples : Std.Usize) (buffer : Slice Float32)
    (position : Std.Usize)
    (audio₁ audio₂ audio : Slice Float32) (haudio : audio.val = audio₁.val ++ audio₂.val) :
    process_f32 delay_samples buffer position audio₁ ⦃ buffer₁ position₁ out₁ =>
      process_f32 delay_samples buffer₁ position₁ audio₂ ⦃ buffer₂ position₂ out₂ =>
        process_f32 delay_samples buffer position audio ⦃ buffer' position' out =>
          buffer₂ = buffer' ∧ position₂ = position' ∧ out₁.val ++ out₂.val = out.val ⦄ ⦄ ⦄ := by
  rcases Nat.eq_zero_or_pos buffer.length with hL | hL
  · simp [process_f32_empty_buffer _ _ _ _ hL, haudio]
  obtain ⟨⟨b₁, p₁, o₁⟩, e₁, hn₁, hout₁, hb₁, hp₁, hrot₁⟩ :=
    exists_ok_of_spec (process_f32_spec delay_samples buffer position audio₁ hL)
  obtain ⟨⟨b₂, p₂, o₂⟩, e₂, hn₂, hout₂, hb₂, hp₂, hrot₂⟩ :=
    exists_ok_of_spec (process_f32_spec delay_samples b₁ p₁ audio₂ (by omega))
  obtain ⟨⟨b, p, o⟩, e, hn, hout, hb, hp, hrot⟩ :=
    exists_ok_of_spec (process_f32_spec delay_samples buffer position audio hL)
  have hlen : audio.length = audio₁.length + audio₂.length := by
    simp only [Slice.length, haudio, List.length_append]
  rw [hb₁] at hout₂ hp₂
  rw [hlen] at hn hout hp hrot
  rw [hrot₁] at hout₂
  rw [hrot₁] at hrot₂
  rw [haudio, ← List.append_assoc] at hout hrot
  have hR : (buffer.val.rotate position.val).length = buffer.length := by
    simp [List.length_rotate]
  have hpos : p₂ = p := UScalar.eq_of_val_eq (by
    rw [hp₂, hp, hp₁, Nat.mod_add_mod, Nat.add_assoc])
  simp only [e₁, e₂, e, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨(Slice.eq_iff _ _).mpr ?_, hpos, ?_⟩
  · rw [← List.rotate_eq_rotate (n := p₂.val), hrot₂, hpos, hrot,
      drop_append_drop _ _ _ _ (by simp)]
  · exact outputs_append _ _ _ _ _ _ _ _ hR (by omega) hn₁ hout₁ hn₂ hout₂ hn hout

/-- `process_f32` never fails, for every buffer, position, delay and audio: it returns a result,
with no panic, out-of-bounds index or index overflow, and it terminates. -/
theorem process_f32_ok (delay_samples : Std.Usize) (buffer : Slice Float32) (position : Std.Usize)
    (audio : Slice Float32) : ∃ r, process_f32 delay_samples buffer position audio = ok r := by
  rcases Nat.eq_zero_or_pos buffer.length with h | h
  · exact ⟨_, process_f32_empty_buffer delay_samples buffer position audio h⟩
  · obtain ⟨r, hr, -⟩ := exists_ok_of_spec (process_f32_spec delay_samples buffer position audio h)
    exact ⟨r, hr⟩

/-- **The delay does not change the stored history.** For any buffer (empty or not), position and
audio, and any two delays `d₁` and `d₂`: `process_f32` with `d₁` and `process_f32` with `d₂`, from
the same buffer, position and audio, both never fail and return the same new buffer and the same
new position. Only their output samples may differ. -/
theorem process_f32_state_indep (d₁ d₂ : Std.Usize) (buffer : Slice Float32) (position : Std.Usize)
    (audio : Slice Float32) :
    process_f32 d₁ buffer position audio ⦃ buffer₁ position₁ _ =>
      process_f32 d₂ buffer position audio ⦃ buffer₂ position₂ _ =>
        buffer₁ = buffer₂ ∧ position₁ = position₂ ⦄ ⦄ := by
  rcases Nat.eq_zero_or_pos buffer.length with hL | hL
  · simp [process_f32_empty_buffer _ _ _ _ hL]
  obtain ⟨⟨b₁, p₁, o₁⟩, e₁, -, -, -, hp₁, hrot₁⟩ :=
    exists_ok_of_spec (process_f32_spec d₁ buffer position audio hL)
  obtain ⟨⟨b₂, p₂, o₂⟩, e₂, -, -, -, hp₂, hrot₂⟩ :=
    exists_ok_of_spec (process_f32_spec d₂ buffer position audio hL)
  have hpos : p₁ = p₂ := UScalar.eq_of_val_eq (by rw [hp₁, hp₂])
  simp only [e₁, e₂, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨(Slice.eq_iff _ _).mpr ?_, hpos⟩
  rw [← List.rotate_eq_rotate (n := p₁.val), hrot₁, hpos, hrot₂]

/-! ## Reading and writing one sample at a time

`read_f32` and `write_f32` split one sample of `process_f32` in two, so that a caller can read
the delayed sample before computing the sample to write (for feedback). With
`L = buffer.length > 0`, `p = position` and `d = min delay_samples (L - 1)` as above. -/

/-- With an empty buffer (`buffer.length = 0`), `read_f32` never fails and returns `0`. -/
theorem read_f32_empty_buffer (buffer : Slice Float32) (position delay_samples : Std.Usize)
    (hL : buffer.length = 0) : read_f32 buffer position delay_samples = ok 0 := by
  have h : Slice.len buffer = 0#usize := UScalar.eq_of_val_eq (by simp [hL])
  simp [read_f32, h]
  rfl

/-- **Reading one sample.** For `L = buffer.length > 0` and `d = min delay_samples (L - 1)`:
`read_f32` never fails, and returns element `(position + L - d) mod L` of the buffer. It
changes nothing (it returns only the sample). -/
theorem read_f32_spec (buffer : Slice Float32) (position delay_samples : Std.Usize)
    (hL : 0 < buffer.length) :
    read_f32 buffer position delay_samples ⦃ y =>
      buffer.val[(position.val + buffer.length - min delay_samples.val (buffer.length - 1)) %
        buffer.length]? = some y ⦄ := by
  have hlv : buffer.len.val = buffer.length := Slice.len_val buffer
  have hne : ¬ buffer.len = 0#usize := fun h => by
    have h' := congrArg UScalar.val h
    scalar_tac
  simp only [read_f32, hne, ↓reduceIte]
  -- The delay used, `d = min delay_samples (L - 1)`.
  apply WP.spec_bind
    (Pₘ := fun d : Std.Usize => d.val = min delay_samples.val (buffer.length - 1))
  · split
    · simp only [WP.spec_ok]
      scalar_tac
    · apply WP.spec_mono (Usize.sub_spec (x := buffer.len) (y := 1#usize) (by scalar_tac))
      intro d hd
      scalar_tac
  intro d hdv
  -- The write index `w = position mod L`.
  apply WP.spec_bind (Usize.rem_spec position (y := buffer.len) (by scalar_tac))
  intro w hw
  have hw' : w.val = position.val % buffer.length := by rw [hw, hlv]
  have hwL : w.val < buffer.length := by rw [hw']; exact Nat.mod_lt _ hL
  -- The read index `r`, `d` behind `w`, wrapping at `L`.
  apply WP.spec_bind (Pₘ := fun r : Std.Usize => r.val < buffer.length ∧
    (position.val + buffer.length - min delay_samples.val (buffer.length - 1)) % buffer.length =
      r.val)
  · split
    · apply WP.spec_mono (Usize.sub_spec (x := w) (y := d) (by scalar_tac))
      intro r hr
      obtain ⟨hr1, hr2⟩ := hr
      refine ⟨by omega, ?_⟩
      rw [read_index_eq _ _ _ _ _ hL hdv hw', hr1]
      simp only [hr2, ↓reduceIte]
    · have hdw : ¬ d.val ≤ w.val := by scalar_tac
      apply WP.spec_bind (Usize.sub_spec (x := buffer.len) (y := d) (by scalar_tac))
      intro i hi
      obtain ⟨hi1, -⟩ := hi
      apply WP.spec_mono (Usize.add_spec (x := w) (y := i) (by scalar_tac))
      intro r hr
      refine ⟨by omega, ?_⟩
      rw [read_index_eq _ _ _ _ _ hL hdv hw']
      simp only [hdw, ↓reduceIte]
      omega
  rintro r ⟨hrL, hridx⟩
  apply WP.spec_mono (Slice.index_usize_spec buffer r hrL)
  intro y hy
  rw [hridx, hy]
  exact List.getElem?_eq_getElem hrL

/-- **Reading in time order.** For `L = buffer.length > 0` and `d = min delay_samples (L - 1)`
with `d ≥ 1`: `read_f32` never fails, and returns element `L - d` of `buffer.rotate position`,
the buffer read in time order (oldest first) from `position`. When `position` is where the next
write goes, that is the sample written `d` writes ago (worked out outside Lean, not proved: it
also needs `write_f32_rotate` and at least `d` earlier writes). -/
theorem read_f32_rotate (buffer : Slice Float32) (position delay_samples : Std.Usize)
    (hL : 0 < buffer.length) (hd : 1 ≤ min delay_samples.val (buffer.length - 1)) :
    read_f32 buffer position delay_samples ⦃ y =>
      (buffer.val.rotate position.val)[buffer.length -
        min delay_samples.val (buffer.length - 1)]? = some y ⦄ := by
  apply WP.spec_mono (read_f32_spec buffer position delay_samples hL)
  intro y hy
  have hm : buffer.length - min delay_samples.val (buffer.length - 1) < buffer.val.length := by
    have : buffer.val.length = buffer.length := rfl
    omega
  rw [List.getElem?_rotate hm]
  rw [show buffer.length - min delay_samples.val (buffer.length - 1) + position.val =
    position.val + buffer.length - min delay_samples.val (buffer.length - 1) by omega]
  exact hy

/-- `read_f32` never fails, for every buffer, position and delay. -/
theorem read_f32_ok (buffer : Slice Float32) (position delay_samples : Std.Usize) :
    ∃ y, read_f32 buffer position delay_samples = ok y := by
  rcases Nat.eq_zero_or_pos buffer.length with h | h
  · exact ⟨_, read_f32_empty_buffer buffer position delay_samples h⟩
  · obtain ⟨y, hy, -⟩ := exists_ok_of_spec (read_f32_spec buffer position delay_samples h)
    exact ⟨y, hy⟩

/-- With an empty buffer (`buffer.length = 0`), `write_f32` never fails and returns the buffer
and position unchanged. -/
theorem write_f32_empty_buffer (buffer : Slice Float32) (position : Std.Usize) (x : Float32)
    (hL : buffer.length = 0) : write_f32 buffer position x = ok (buffer, position) := by
  have h : Slice.len buffer = 0#usize := UScalar.eq_of_val_eq (by simp [hL])
  simp [write_f32, h]

/-- **Writing one sample.** For `L = buffer.length > 0`: `write_f32` never fails; the new buffer
is the old one with element `position mod L` replaced by `x`, and the new position is
`(position + 1) mod L`. -/
theorem write_f32_spec (buffer : Slice Float32) (position : Std.Usize) (x : Float32)
    (hL : 0 < buffer.length) :
    write_f32 buffer position x ⦃ buffer' position' =>
      buffer'.val = buffer.val.set (position.val % buffer.length) x ∧
      position'.val = (position.val + 1) % buffer.length ⦄ := by
  have hlv : buffer.len.val = buffer.length := Slice.len_val buffer
  have hne : ¬ buffer.len = 0#usize := fun h => by
    have h' := congrArg UScalar.val h
    scalar_tac
  simp only [write_f32, hne, ↓reduceIte]
  apply WP.spec_bind (Usize.rem_spec position (y := buffer.len) (by scalar_tac))
  intro w hw
  have hw' : w.val = position.val % buffer.length := by rw [hw, hlv]
  have hwL : w.val < buffer.length := by rw [hw']; exact Nat.mod_lt _ hL
  apply WP.spec_bind (Slice.index_mut_usize_spec buffer w hwL)
  rintro ⟨fl, back⟩ ⟨-, hback⟩
  subst hback
  apply WP.spec_bind (Usize.add_spec (x := w) (y := 1#usize) (by scalar_tac))
  intro next hnext
  have hsucc := succ_mod_eq position.val buffer.length hL
  rw [← hw'] at hsucc
  split
  · rename_i h
    have h1 : w.val + 1 = buffer.length := by
      have h' := congrArg UScalar.val h
      have h1' : (1#usize).val = 1 := by simp
      omega
    simp only [WP.spec_ok, WP.uncurry'_pair]
    refine ⟨by rw [Slice.set_val_eq, hw'], ?_⟩
    simp [hsucc, h1]
  · rename_i h
    have h1 : ¬ w.val + 1 = buffer.length := fun e => h (UScalar.eq_of_val_eq (by scalar_tac))
    simp only [WP.spec_ok, WP.uncurry'_pair]
    refine ⟨by rw [Slice.set_val_eq, hw'], ?_⟩
    rw [hsucc]
    simp only [h1, ↓reduceIte]
    scalar_tac

/-- **The history after a write.** For `L = buffer.length > 0`: `write_f32` never fails, and the
new buffer read in time order from the new position is the old one read from the old position,
followed by `x`, without its first (oldest) element: `buffer'.rotate position' =
(buffer.rotate position ++ [x]).drop 1`, as for `process_f32` on the one sample `x`. -/
theorem write_f32_rotate (buffer : Slice Float32) (position : Std.Usize) (x : Float32)
    (hL : 0 < buffer.length) :
    write_f32 buffer position x ⦃ buffer' position' =>
      buffer'.length = buffer.length ∧
      buffer'.val.rotate position'.val = (buffer.val.rotate position.val ++ [x]).drop 1 ⦄ := by
  apply WP.spec_mono (write_f32_spec buffer position x hL)
  rintro ⟨b', p'⟩ ⟨hb', hp'⟩
  simp only [WP.uncurry'_pair]
  refine ⟨by simp only [Slice.length, hb', List.length_set], ?_⟩
  rw [hb', hp']
  exact rotate_set_eq_drop buffer.val position.val x hL

/-- `write_f32` never fails, for every buffer, position and sample. -/
theorem write_f32_ok (buffer : Slice Float32) (position : Std.Usize) (x : Float32) :
    ∃ r, write_f32 buffer position x = ok r := by
  rcases Nat.eq_zero_or_pos buffer.length with h | h
  · exact ⟨_, write_f32_empty_buffer buffer position x h⟩
  · obtain ⟨r, hr, -⟩ := exists_ok_of_spec (write_f32_spec buffer position x h)
    exact ⟨r, hr⟩

/-- **Writing is `process_f32`'s state change.** For any buffer (empty or not), position,
delay and sample `x`, with `audio` the one-sample block `[x]`: `write_f32` and `process_f32`
both never fail and return the same new buffer and the same new position. -/
theorem write_f32_eq_process_state (buffer : Slice Float32) (position delay_samples : Std.Usize)
    (x : Float32) (audio : Slice Float32) (haudio : audio.val = [x]) :
    write_f32 buffer position x ⦃ buffer' position' =>
      process_f32 delay_samples buffer position audio ⦃ buffer'' position'' _ =>
        buffer' = buffer'' ∧ position' = position'' ⦄ ⦄ := by
  rcases Nat.eq_zero_or_pos buffer.length with hL | hL
  · simp [write_f32_empty_buffer _ _ _ hL, process_f32_empty_buffer _ _ _ _ hL]
  have hn : audio.length = 1 := by simp [Slice.length, haudio]
  obtain ⟨⟨b', p'⟩, ew, hb', hp'⟩ := exists_ok_of_spec (write_f32_spec buffer position x hL)
  obtain ⟨⟨b'', p'', o⟩, ep, -, -, -, hp'', hrot⟩ :=
    exists_ok_of_spec (process_f32_spec delay_samples buffer position audio hL)
  have hpp : p''.val = (position.val + 1) % buffer.length := by rw [hp'', hn]
  simp only [ew, ep, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨?_, UScalar.eq_of_val_eq (by rw [hp', hpp])⟩
  rw [Slice.eq_iff, hb', ← List.rotate_eq_rotate (n := p''.val), hrot, hpp, hn, haudio]
  exact rotate_set_eq_drop buffer.val position.val x hL

/-- **Read, then write, is `process_f32` on one sample.** For any buffer, position and delay with
`d = min delay_samples (L - 1) ≥ 1` (so `L ≥ 2`), and `audio` the one-sample block `[x]`:
`read_f32`, then `write_f32` of `x` at the same position, and `process_f32` on `audio` all never
fail; the output of `process_f32` is `[y]`, where `y` is the sample `read_f32` returned; and the
new buffer and position of `write_f32` are those of `process_f32`. With `d = 0` they differ:
`process_f32` returns `x` itself, `read_f32` the sample `x` overwrites. -/
theorem read_write_f32_eq_process (buffer : Slice Float32) (position delay_samples : Std.Usize)
    (x : Float32) (audio : Slice Float32) (haudio : audio.val = [x])
    (hd : 1 ≤ min delay_samples.val (buffer.length - 1)) :
    read_f32 buffer position delay_samples ⦃ y =>
      write_f32 buffer position x ⦃ buffer' position' =>
        process_f32 delay_samples buffer position audio ⦃ buffer'' position'' audio' =>
          audio'.val = [y] ∧ buffer' = buffer'' ∧ position' = position'' ⦄ ⦄ ⦄ := by
  have hL : 0 < buffer.length := by omega
  have hn : audio.length = 1 := by simp [Slice.length, haudio]
  have hR : (buffer.val.rotate position.val).length = buffer.length := by
    simp [List.length_rotate]
  obtain ⟨y, ey, hy⟩ := exists_ok_of_spec (read_f32_rotate buffer position delay_samples hL hd)
  obtain ⟨⟨b', p'⟩, ew, hstate⟩ :=
    exists_ok_of_spec (write_f32_eq_process_state buffer position delay_samples x audio haudio)
  obtain ⟨⟨b'', p'', o⟩, ep, hno, hout, -⟩ :=
    exists_ok_of_spec (process_f32_spec delay_samples buffer position audio hL)
  simp only [ep, WP.spec_ok, WP.uncurry'_pair] at hstate
  simp only [ey, ew, ep, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨?_, hstate⟩
  have h0 := hout 0 (by omega)
  rw [Nat.add_zero, List.getElem?_append_left (by omega), hy] at h0
  have hl : o.val.length = 1 := by rw [← hn]; exact hno
  cases ho : o.val with
  | nil => rw [ho] at hl; simp at hl
  | cons z t =>
    cases t with
    | nil => rw [ho] at h0; simp at h0; simp [h0]
    | cons w t => rw [ho] at hl; simp at hl

end conjure_dsp_lib.delay

end
