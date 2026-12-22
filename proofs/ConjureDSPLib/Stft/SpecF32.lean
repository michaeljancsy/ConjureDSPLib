module

public import ConjureDSPLib.Stft.SpecF64
public import ConjureDSPLib.FftReal.SpecF32
public import ConjureDSPLib.Complex.RootsF32

/-!
# Short-time Fourier analysis in f32: what the translated Rust does

About the `_f32` functions of `src/stft.rs`, as Aeneas translated them. This file proves, for any
arguments:

1. `reset_f32_ok`, `push_f32_ok`, `analyze_f32_ok`: they never fail.
2. `reset_f32_eq`, `push_f32_eq`: what they leave in the buffer and `fill`, and return.
3. `analyze_f32_eq`: for a full buffer and valid sizes, the magnitudes are exactly `frameMag_f32`,
   the steps of `Basic.lean` with every operation in Lean's `Float32` (IEEE binary32) and libm's
   `sqrt` an unknown function, and the newer half of the buffer moves to its front;
   `analyze_f32_invalid`: otherwise it returns `false` and changes nothing.
4. `run_f32_frames`: from `reset_f32`, whatever the calls and however the input is split among them,
   successful call `m` of `analyze_f32` gives the magnitudes of the samples from `m·n/2` to
   `m·n/2 + n - 1`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result conjure_dsp_lib.fft_real

namespace conjure_dsp_lib.stft

/-- `abs_f32`: `-v` if `v < 0`, else `v`. -/
def absVal_f32 (v : Float32) : Float32 := if v < complex.zero_f32 then -v else v

/-- The scale of the bins `0` and `n/2`: `2.0 / n` in binary64, rounded to binary32. -/
def edge_f32 (n : ℕ) : Float32 := Float.castToFloat32 (edge_f64 n)

/-- The scale of the bins between: `4.0 / n` in binary64, rounded to binary32. -/
def inner_f32 (n : ℕ) : Float32 := Float.castToFloat32 (inner_f64 n)

/-- **The magnitudes of one frame**, in binary32: `frameMag` for `n = 2^bits` samples `x`, with the
FFT's `√2/2` rounded, libm's `sqrt` (`libm.sqrtModel_f32`), `absVal_f32`, `edge_f32 n` and
`inner_f32 n`. -/
def frameMag_f32 (trig : ℕ → Float32) (bits : ℕ) (window x : ℕ → Float32) : ℕ → Float32 :=
  frameMag sqrt2_2_f32 libm.sqrtModel_f32 absVal_f32 (edge_f32 (2 ^ bits)) (inner_f32 (2 ^ bits))
    trig bits window x

/-! ## Emptying and filling the buffer -/

/-- **`reset_f32`** never fails; it sets every element of the buffer to `+0` and `fill` to 0. -/
theorem reset_f32_eq (buffer : Slice Float32) (fill : Std.Usize) : reset_f32 buffer fill ⦃ r =>
    r.1.val = List.replicate buffer.length complex.zero_f32 ∧ r.2.val = 0 ⦄ := by
  have hloop : reset_f32_loop buffer (Slice.len buffer) 0#usize ⦃ r =>
      r.val = (List.range buffer.length).map fun _ => complex.zero_f32 ⦄ := by
    unfold reset_f32_loop
    apply loop.spec_decr_nat (fun x => buffer.len.val - x.2.val)
      (fun x => x.1.length = buffer.length ∧ x.2.val ≤ buffer.length ∧
        ∀ k < x.2.val, vals x.1.val k = complex.zero_f32)
    · rintro ⟨b, i⟩ ⟨hl, hi, hv⟩
      simp only at hl hi hv
      simp only [reset_f32_loop.body]
      split
      · have hlt : i.val < buffer.length := by scalar_tac
        step with update_spec as ⟨b1, hb1l, hb1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by omega, by omega, fun k hk => ?_, by scalar_tac⟩
        rw [hb1]
        by_cases h : k = i.val
        · subst h
          simp only [↓reduceIte]
          rfl
        · simp only [h, ↓reduceIte]
          exact hv k (by omega)
      · simp only [WP.spec_ok]
        have hge : i.val = buffer.length := by scalar_tac
        exact eq_map_range hl fun k hk => hv k (by omega)
    · exact ⟨rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  unfold reset_f32
  obtain ⟨b, hb, hbv⟩ := delay.exists_ok_of_spec hloop
  simp only [hb, bind_ok, WP.spec_ok]
  exact ⟨by rw [hbv, List.map_const', List.length_range], rfl⟩

/-- **`reset_f32` never fails**, for any arguments. -/
theorem reset_f32_ok (buffer : Slice Float32) (fill : Std.Usize) :
    ∃ r, reset_f32 buffer fill = ok r := by
  obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec (reset_f32_eq buffer fill)
  exact ⟨r, hr⟩

/-- The loop of `push_f32`: copies `count` samples to the elements from `start` on. -/
theorem push_f32_loop_spec (buffer input : Slice Float32) (start count : Std.Usize)
    (hc : count.val ≤ input.length) (hs : start.val + count.val ≤ buffer.length) :
    push_f32_loop buffer input start count 0#usize ⦃ r => r.length = buffer.length ∧
      vals r.val = fun k => if start.val ≤ k ∧ k < start.val + count.val
        then vals input.val (k - start.val) else vals buffer.val k ⦄ := by
  have hmax : buffer.length ≤ Usize.max := by scalar_tac
  unfold push_f32_loop
  apply loop.spec_decr_nat (fun x => count.val - x.2.val)
    (fun x => x.1.length = buffer.length ∧ x.2.val ≤ count.val ∧
      vals x.1.val = fun k => if start.val ≤ k ∧ k < start.val + x.2.val
        then vals input.val (k - start.val) else vals buffer.val k)
  · rintro ⟨b, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [push_f32_loop.body]
    split
    · have hlt : i.val < count.val := by scalar_tac
      step with index_spec as ⟨x, hx⟩
      step as ⟨i1, hi1⟩
      step with update_spec as ⟨b1, hb1l, hb1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hb1, hx, hv, hi1, hi2]
      funext k
      by_cases hk : k = start.val + i.val
      · subst hk
        rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]
      · rw [ite_eq_right hk]
        exact if_congr (by omega) rfl rfl
    · simp only [WP.spec_ok]
      have hge : i.val = count.val := by scalar_tac
      rw [← hge]
      exact ⟨hl, hv⟩
  · exact ⟨rfl, Nat.zero_le _, by funext k; rw [ite_eq_right (by simp)]⟩

/-- `push_f32`, one element at a time: with `s` the smaller of `fill` and the buffer's length `n`,
it copies `t` samples, the smaller of `n - s` and the input's length, to the elements from `s`
on. -/
theorem push_f32_spec (buffer : Slice Float32) (fill : Std.Usize) (input : Slice Float32) :
    push_f32 buffer fill input ⦃ r =>
      r.1.val = min (buffer.length - min fill.val buffer.length) input.length ∧
      r.2.1.length = buffer.length ∧
      (vals r.2.1.val = fun k => if min fill.val buffer.length ≤ k ∧
          k < min fill.val buffer.length + r.1.val
        then vals input.val (k - min fill.val buffer.length) else vals buffer.val k) ∧
      r.2.2.val = min fill.val buffer.length + r.1.val ⦄ := by
  have hmax : buffer.length ≤ Usize.max := by scalar_tac
  unfold push_f32
  dsimp only
  obtain ⟨start, hs, hsv⟩ : ∃ s : Std.Usize,
      (if fill < Slice.len buffer then ok fill else ok (Slice.len buffer)) = ok s ∧
        s.val = min fill.val buffer.length := by
    split
    · exact ⟨_, rfl, by scalar_tac⟩
    · exact ⟨_, rfl, by scalar_tac⟩
  rw [hs, bind_ok]
  step as ⟨room, hroom⟩
  obtain ⟨count, hc, hcv⟩ : ∃ c : Std.Usize,
      (if Slice.len input < room then ok (Slice.len input) else ok room) = ok c ∧
        c.val = min room.val input.length := by
    split
    · exact ⟨_, rfl, by scalar_tac⟩
    · exact ⟨_, rfl, by scalar_tac⟩
  rw [hc, bind_ok]
  have hr : room.val = buffer.length - min fill.val buffer.length := by scalar_tac
  step with push_f32_loop_spec as ⟨b, hbl, hb⟩
  step as ⟨f, hf⟩
  rw [← hsv]
  exact ⟨by omega, hbl, hb, by omega⟩

/-- **`push_f32`** never fails. With `n` the buffer's length and `s` the smaller of `fill` and `n`,
it takes `t` samples, the smaller of `n - s` and the input's length, and returns `t`; the buffer
becomes its first `s` elements, then the first `t` samples of the input, then its own elements from
`s + t` on; and `fill` becomes `s + t`. -/
theorem push_f32_eq (buffer : Slice Float32) (fill : Std.Usize) (input : Slice Float32) :
    push_f32 buffer fill input ⦃ r =>
      r.1.val = min (buffer.length - min fill.val buffer.length) input.length ∧
      r.2.1.val = buffer.val.take (min fill.val buffer.length) ++ input.val.take r.1.val ++
        buffer.val.drop (min fill.val buffer.length + r.1.val) ∧
      r.2.2.val = min fill.val buffer.length + r.1.val ⦄ := by
  obtain ⟨⟨c, b, f⟩, hr, h1, h2, h3, h4⟩ := delay.exists_ok_of_spec
    (push_f32_spec buffer fill input)
  rw [hr, WP.spec_ok]
  simp only at h1 h2 h3 h4 ⊢
  refine ⟨h1, eq_take_append_drop ?_ ?_ ?_ h3, h4⟩
  all_goals simp only [Slice.length] at h1 h2 ⊢; omega

/-- **`push_f32` never fails**, for any arguments. -/
theorem push_f32_ok (buffer : Slice Float32) (fill : Std.Usize) (input : Slice Float32) :
    ∃ r, push_f32 buffer fill input = ok r := by
  obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec (push_f32_eq buffer fill input)
  exact ⟨r, hr⟩

/-! ## The steps of the analysis -/

/-- Step 1: never fails, and element `i` of the frame becomes `buffer[i] * window[i]`. -/
theorem apply_window_f32_spec (buffer window frame : Slice Float32)
    (hw : window.length = buffer.length) (hf : frame.length = buffer.length) :
    apply_window_f32 buffer window frame ⦃ r => r.val =
      (List.range buffer.length).map fun i => vals buffer.val i * vals window.val i ⦄ := by
  unfold apply_window_f32 apply_window_f32_loop
  apply loop.spec_decr_nat (fun x => buffer.len.val - x.2.val)
    (fun x => x.1.length = buffer.length ∧ x.2.val ≤ buffer.length ∧
      ∀ k < x.2.val, vals x.1.val k = vals buffer.val k * vals window.val k)
  · rintro ⟨f, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [apply_window_f32_loop.body]
    split
    · have hlt : i.val < buffer.length := by scalar_tac
      step with index_spec as ⟨x, hx⟩
      step with index_spec as ⟨w, hwv⟩
      step with update_spec as ⟨f1, hf1l, hf1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by scalar_tac⟩
      rw [hf1]
      by_cases h : k = i.val
      · subst h
        simp only [↓reduceIte]
        rw [hx, hwv]
        rfl
      · simp only [h, ↓reduceIte]
        exact hv k (by omega)
    · simp only [WP.spec_ok]
      have hge : i.val = buffer.length := by scalar_tac
      exact eq_map_range hl fun k hk => hv k (by omega)
  · exact ⟨hf, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- `abs_f32` never fails and returns `absVal_f32 v`. -/
theorem abs_f32_eq (v : Float32) : abs_f32 v = ok (absVal_f32 v) := by
  unfold abs_f32 absVal_f32
  exact delay.ite_ok _ _ _

/-- Steps 3 and 4: never fails for `n ≥ 2` and `n/2 + 1` magnitudes, and computes `magnitudes`. -/
theorem magnitudes_f32_spec (f mag : Slice Float32) (hn : 2 ≤ f.length)
    (hm : mag.length = f.length / 2 + 1) :
    magnitudes_f32 f mag ⦃ r => r.val = (List.range (f.length / 2 + 1)).map
      (magnitudes libm.sqrtModel_f32 absVal_f32 (edge_f32 f.length) (inner_f32 f.length) f.length
        (vals f.val)) ⦄ := by
  have hmax : f.length ≤ Usize.max := by scalar_tac
  unfold magnitudes_f32
  step as ⟨half, hhalf⟩
  have hh : half.val = f.length / 2 := by simpa using hhalf
  simp only [lift, bind_ok, gain.usize_toFloat_eq_castNat_f64, abs_f32_eq]
  have he : Float.castToFloat32 (Float.div (Float.ofBits 4611686018427387904)
      (gain.castNat_f64 f.len.val)) = edge_f32 f.length := by simp; rfl
  have hi : Float.castToFloat32 (Float.div (Float.ofBits 4616189618054758400)
      (gain.castNat_f64 f.len.val)) = inner_f32 f.length := by simp; rfl
  rw [he, hi]
  generalize edge_f32 f.length = edge
  generalize inner_f32 f.length = inner
  step with index_spec as ⟨v0, hv0⟩
  step with update_spec as ⟨m1, hm1l, hm1⟩
  step with index_spec as ⟨v1, hv1⟩
  step with update_spec as ⟨m2, hm2l, hm2⟩
  unfold magnitudes_f32_loop
  apply loop.spec_decr_nat (fun x => half.val - x.2.val)
    (fun x => x.1.length = mag.length ∧ 1 ≤ x.2.val ∧ x.2.val ≤ half.val ∧
      ∀ k, k < x.2.val ∨ k = half.val → vals x.1.val k =
        magnitudes libm.sqrtModel_f32 absVal_f32 edge inner f.length (vals f.val) k)
  · rintro ⟨m, i⟩ ⟨hl, hi1, hi, hv⟩
    simp only at hl hi1 hi hv
    simp only [magnitudes_f32_loop.body, libm.math.sqrt.sqrtf]
    split
    · have hlt : i.val < half.val := by scalar_tac
      step with index_spec as ⟨re, hre⟩
      step as ⟨i1, hi1v⟩
      step with index_spec as ⟨im, him⟩
      step with update_spec as ⟨m3, hm3l, hm3⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega, by omega, fun k hk => ?_, by omega⟩
      rw [hm3]
      by_cases h : k = i.val
      · subst h
        simp only [↓reduceIte]
        rw [magnitudes, ite_eq_right (by omega), hre, him, hi1v, hh]
        rfl
      · simp only [h, ↓reduceIte]
        exact hv k (by omega)
    · simp only [WP.spec_ok]
      have hge : i.val = half.val := by scalar_tac
      exact eq_map_range (hl.trans hm) fun k hk => hv k (by omega)
  · refine ⟨hm2l.trans hm1l, le_rfl, by scalar_tac, fun k hk => ?_⟩
    rw [hm2, hm1]
    by_cases h : k = half.val
    · subst h
      simp only [↓reduceIte]
      rw [magnitudes, ite_eq_left (Or.inr hh), hv1]
      rfl
    · have h0 : k = 0 := by scalar_tac
      subst h0
      simp only [h, ↓reduceIte]
      rw [magnitudes, ite_eq_left (Or.inl rfl)]
      simp [hv0]
      rfl

/-- Step 5: never fails, and moves the second half of `2h` elements to the front, leaving the second
half as it is. -/
theorem keep_newer_half_f32_spec (buffer : Slice Float32) (h : ℕ) (hb : buffer.length = 2 * h) :
    keep_newer_half_f32 buffer ⦃ r => r.length = buffer.length ∧
      vals r.val = fun k => if k < h then vals buffer.val (h + k) else vals buffer.val k ⦄ := by
  have hmax : buffer.length ≤ Usize.max := by scalar_tac
  unfold keep_newer_half_f32
  step as ⟨half, hhalf⟩
  have hh : half.val = h := by scalar_tac
  unfold keep_newer_half_f32_loop
  apply loop.spec_decr_nat (fun x => half.val - x.2.val)
    (fun x => x.1.length = buffer.length ∧ x.2.val ≤ h ∧
      vals x.1.val = fun k => if k < x.2.val then vals buffer.val (h + k) else vals buffer.val k)
  · rintro ⟨b, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [keep_newer_half_f32_loop.body]
    split
    · have hlt : i.val < h := by scalar_tac
      step as ⟨i1, hi1⟩
      step with index_spec as ⟨x, hx⟩
      step with update_spec as ⟨b1, hb1l, hb1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [hb1, hx, hv, hi1, hi2, hh]
      funext k
      by_cases hk : k = i.val
      · subst hk
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
        exact ite_eq_right (by omega)
      · rw [ite_eq_right hk]
        exact if_congr (by omega) rfl rfl
    · simp only [WP.spec_ok]
      have hge : i.val = h := by scalar_tac
      rw [← hge]
      rw [← hge] at hv
      exact ⟨hl, hv⟩
  · exact ⟨rfl, Nat.zero_le _, by funext k; rw [ite_eq_right (by simp)]⟩

/-! ## The analysis -/

/-- **The analysis of a frame**, in binary32: for a buffer of `n = 2^bits` samples with
`2 ≤ bits ≤ 30`, `fill ≥ n`, a `window`, a `frame` and a `spectrum` of `n`, a `scratch` of at least
`n`, a `trig` of at least `trigLen n` and a `mag` of `n/2 + 1`, `analyze_f32` never fails and
returns `true`. `mag` becomes `frameMag_f32` of the buffer's samples, each operation in binary32 in
the order `Basic.lean` writes; `frame` the windowed samples and `spectrum` their forward FFT; both
halves of the buffer its newer half; and `fill` `n/2`. -/
theorem analyze_f32_eq (buffer : Slice Float32) (fill : Std.Usize)
    (window mag frame spectrum scratch trig : Slice Float32) (bits : ℕ) (h2 : 2 ≤ bits)
    (hbits : bits ≤ 30) (hb : buffer.length = 2 ^ bits) (hfill : 2 ^ bits ≤ fill.val)
    (hw : window.length = 2 ^ bits) (hm : mag.length = 2 ^ bits / 2 + 1)
    (hf : frame.length = 2 ^ bits) (hsp : spectrum.length = 2 ^ bits)
    (hs : 2 ^ bits ≤ scratch.length) (ht : trigLen (2 ^ bits) ≤ trig.length) :
    analyze_f32 buffer fill window mag frame spectrum scratch trig ⦃ r => r.1 = true ∧
      r.2.1.val = buffer.val.drop (2 ^ bits / 2) ++ buffer.val.drop (2 ^ bits / 2) ∧
      r.2.2.1.val = 2 ^ bits / 2 ∧
      r.2.2.2.1.val = (List.range (2 ^ bits / 2 + 1)).map
        (frameMag_f32 (vals trig.val) bits (vals window.val) (vals buffer.val)) ∧
      r.2.2.2.2.1.val = (List.range (2 ^ bits)).map
        (fun i => vals buffer.val i * vals window.val i) ∧
      r.2.2.2.2.2.1.val = (List.range (2 ^ bits)).map (forward sqrt2_2_f32 (vals trig.val) bits
        fun i => vals buffer.val i * vals window.val i) ∧
      r.2.2.2.2.2.2.length = scratch.length ⦄ := by
  have hh : 2 ^ bits = 2 * (2 ^ bits / 2) := by
    obtain ⟨b, rfl⟩ : ∃ b, bits = b + 1 := ⟨bits - 1, by omega⟩
    rw [pow_succ]; omega
  have h4 : 2 ^ 2 ≤ 2 ^ bits := Nat.pow_le_pow_right (by norm_num) h2
  have hbl : buffer.len.val = 2 ^ bits := by simpa using hb
  unfold analyze_f32
  dsimp only
  obtain ⟨b, hv, hbv⟩ := delay.exists_ok_of_spec (valid_sizes_spec buffer.len window.len mag.len
    frame.len spectrum.len scratch.len trig.len)
  have hvalid : b = true := by
    rw [hbv]
    simp only [Slice.len_val, Slice.length] at hb hw hf hsp hs ht hm ⊢
    exact ⟨by omega, ⟨bits, hbits, hb⟩, by omega, by rw [hb]; exact hm, by omega, by omega,
      by omega, by rw [hb]; exact ht⟩
  rw [hv, bind_ok, hvalid]
  simp only [↓reduceIte]
  rw [ite_eq_right (show ¬ fill < buffer.len by rw [UScalar.lt_equiv]; omega)]
  obtain ⟨f1, hf1, hf1v⟩ := delay.exists_ok_of_spec
    (apply_window_f32_spec buffer window frame (by omega) (by omega))
  rw [hf1, bind_ok]
  rw [hb] at hf1v
  have hf1l : f1.length = 2 ^ bits := by simp only [Slice.length, hf1v]; simp
  obtain ⟨⟨ok1, sp1, sc1⟩, hr, hok, hsp1, hsc1, -⟩ := delay.exists_ok_of_spec
    (forward_f32_eq f1 spectrum scratch trig bits hbits hf1l (by omega) (by omega)
      (by rw [hf1l]; exact ht))
  simp only at hok hsp1 hsc1
  subst hok
  have hfv : ∀ i < 2 ^ bits, vals f1.val i = vals buffer.val i * vals window.val i := fun i hi => by
    rw [hf1v, vals_eq _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  have hsp1v : sp1.val = (List.range (2 ^ bits)).map (forward sqrt2_2_f32 (vals trig.val) bits
      fun i => vals buffer.val i * vals window.val i) := by
    rw [hsp1, hf1l]
    exact List.map_congr_left fun k hk => forward_congr _ _ _ hfv k (List.mem_range.mp hk)
  have hsp1l : sp1.length = 2 ^ bits := by simp only [Slice.length, hsp1v]; simp
  rw [hr, bind_ok]
  simp only [uncurry_apply_pair, ↓reduceIte]
  obtain ⟨m1, hm1, hm1v⟩ := delay.exists_ok_of_spec
    (magnitudes_f32_spec sp1 mag (by omega) (by rw [hsp1l]; exact hm))
  obtain ⟨b1, hb1, hb1l, hb1v⟩ := delay.exists_ok_of_spec
    (keep_newer_half_f32_spec buffer (2 ^ bits / 2) (by omega))
  rw [hm1, bind_ok, hb1, bind_ok]
  step as ⟨i, hi⟩
  refine ⟨?_, by omega, ?_, hf1v, hsp1v, hsc1⟩
  · apply List.ext_getElem
    · simp only [Slice.length] at hb1l hb
      simp only [List.length_append, List.length_drop]
      omega
    · intro k hk hk'
      rw [← vals_eq _ _ hk, hb1v]
      simp only [Slice.length] at hb1l hb
      by_cases hc : k < 2 ^ bits / 2
      · rw [List.getElem_append_left (by simp only [List.length_drop]; omega), List.getElem_drop,
          ← vals_eq _ _ (by omega)]
        exact ite_eq_left hc
      · rw [List.getElem_append_right (by simp only [List.length_drop]; omega), List.getElem_drop,
          ← vals_eq _ _ (by simp only [List.length_drop]; omega)]
        simp only [List.length_drop]
        rw [ite_eq_right hc]
        congr 1
        omega
  · rw [hm1v, hsp1l]
    refine List.map_congr_left fun k hk => ?_
    refine magnitudes_congr _ _ _ _ (by positivity) (fun i hi => ?_) (List.mem_range.mp hk)
    rw [hsp1v, vals_eq _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- `analyze_f32` returns `false` and changes nothing when the buffer is not full or the sizes are
not valid. -/
theorem analyze_f32_invalid (buffer : Slice Float32) (fill : Std.Usize)
    (window mag frame spectrum scratch trig : Slice Float32)
    (h : fill.val < buffer.length ∨ ¬ Valid buffer.length window.length mag.length
      frame.length spectrum.length scratch.length trig.length) :
    analyze_f32 buffer fill window mag frame spectrum scratch trig =
      ok (false, buffer, fill, mag, frame, spectrum, scratch) := by
  unfold analyze_f32
  dsimp only
  obtain ⟨b, hv, hbv⟩ := delay.exists_ok_of_spec (valid_sizes_spec buffer.len window.len mag.len
    frame.len spectrum.len scratch.len trig.len)
  rw [hv, bind_ok]
  cases b with
  | false => simp
  | true =>
    have hV := hbv.mp rfl
    rw [ite_eq_left (rfl), ite_eq_left]
    rcases h with h | h
    · scalar_tac
    · exact absurd (by simpa using hV) h

/-- **`analyze_f32` never fails**, for any arguments. -/
theorem analyze_f32_ok (buffer : Slice Float32) (fill : Std.Usize)
    (window mag frame spectrum scratch trig : Slice Float32) :
    ∃ r, analyze_f32 buffer fill window mag frame spectrum scratch trig = ok r := by
  by_cases h : fill.val < buffer.length ∨ ¬ Valid buffer.length window.length mag.length
      frame.length spectrum.length scratch.length trig.length
  · exact ⟨_, analyze_f32_invalid _ _ _ _ _ _ _ _ h⟩
  · rw [not_or, not_not, not_lt] at h
    obtain ⟨hfill, h4, ⟨bits, hb, hn⟩, hw, hm, hf, hsp, hs, ht⟩ := h
    have h2 : 2 ≤ bits := by
      by_contra hc
      have : 2 ^ bits ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hn] at hfill hw hf hsp hs ht hm
    obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec
      (analyze_f32_eq buffer fill window mag frame spectrum scratch trig bits h2 hb hn hfill hw hm
        hf hsp hs ht)
    exact ⟨r, hr⟩

/-! ## The framing -/

/-- One call, in binary32: `push_f32` with the given input, whose samples taken are added to
`taken`; or `analyze_f32`, whose magnitudes are added to `frames` when it returns `true`. -/
def call_f32 (window trig : Slice Float32) (s : Run Float32) : Call Float32 → Result (Run Float32)
  | .push input => do
    let (count, buffer, fill) ← push_f32 s.buffer s.fill input
    ok { s with buffer, fill, taken := s.taken ++ input.val.take count.val }
  | .analyze => do
    let (done, buffer, fill, mag, frame, spectrum, scratch) ←
      analyze_f32 s.buffer s.fill window s.mag s.frame s.spectrum s.scratch trig
    ok { s with
      buffer, fill, mag, frame, spectrum, scratch
      frames := if done then s.frames ++ [mag.val] else s.frames }

/-- Any calls in order, in binary32, after `reset_f32`: the buffers have any contents before it. -/
def run_f32 (window trig buffer : Slice Float32) (fill : Std.Usize)
    (mag frame spectrum scratch : Slice Float32) (calls : List (Call Float32)) :
    Result (Run Float32) := do
  let (buffer, fill) ← reset_f32 buffer fill
  calls.foldlM (call_f32 window trig)
    { buffer, fill, mag, frame, spectrum, scratch, taken := [], frames := [] }

/-- What holds between two calls, for `n = 2^bits`. -/
structure Inv_f32 (window trig : Slice Float32) (bits : ℕ) (s : Run Float32) : Prop where
  buffer : s.buffer.length = 2 ^ bits
  frame : s.frame.length = 2 ^ bits
  spectrum : s.spectrum.length = 2 ^ bits
  scratch : 2 ^ bits ≤ s.scratch.length
  mag : s.mag.length = 2 ^ bits / 2 + 1
  fill : s.fill.val ≤ 2 ^ bits
  half : s.frames.length = 0 ∨ 2 ^ bits / 2 ≤ s.fill.val
  holds : Holds (2 ^ bits / 2) s.taken s.frames.length s.buffer.val s.fill.val
  framed : Framed (fun x => (List.range (2 ^ bits / 2 + 1)).map
    (frameMag_f32 (vals trig.val) bits (vals window.val) x)) (2 ^ bits / 2) s.taken s.frames

/-- Each call keeps `Inv_f32`, and never fails. -/
theorem call_f32_inv (window trig : Slice Float32) (bits : ℕ) (h2 : 2 ≤ bits) (hbits : bits ≤ 30)
    (hw : window.length = 2 ^ bits) (ht : trigLen (2 ^ bits) ≤ trig.length) (s : Run Float32)
    (H : Inv_f32 window trig bits s) (c : Call Float32) :
    call_f32 window trig s c ⦃ r => Inv_f32 window trig bits r ⦄ := by
  obtain ⟨hb, hf, hsp, hs, hm, hfill, hhalf, hh, hF⟩ := H
  have hn : 2 * (2 ^ bits / 2) = 2 ^ bits := by
    obtain ⟨b, rfl⟩ : ∃ b, bits = b + 1 := ⟨bits - 1, by omega⟩
    rw [pow_succ]; omega
  have hcongr : ∀ x x' : ℕ → Float32, (∀ i < 2 * (2 ^ bits / 2), x i = x' i) →
      (List.range (2 ^ bits / 2 + 1)).map (frameMag_f32 (vals trig.val) bits (vals window.val) x) =
      (List.range (2 ^ bits / 2 + 1)).map
        (frameMag_f32 (vals trig.val) bits (vals window.val) x') := fun x x' h => by
    rw [hn] at h
    exact List.map_congr_left fun k hk =>
      frameMag_congr _ _ _ _ _ _ _ _ h (List.mem_range.mp hk)
  cases c with
  | push input =>
    obtain ⟨⟨t, b, f⟩, hr, h1, h3, h4, h5⟩ := delay.exists_ok_of_spec
      (push_f32_spec s.buffer s.fill input)
    simp only at h1 h3 h4 h5
    rw [hb, min_eq_left hfill] at h1 h4 h5
    rw [call_f32, hr, bind_ok]
    change WP.spec (ok _) _
    rw [WP.spec_ok]
    refine ⟨h3.trans hb, hf, hsp, hs, hm, by simp only; omega, hhalf.imp id fun h => ?_, ?_,
      hF.push hcongr _⟩
    · simp only; omega
    · simp only
      rw [h5]
      refine hh.push (by simp only [Slice.length] at h1; omega) fun k hk => ?_
      rw [h4]
      by_cases hc : k < s.fill.val
      · rw [ite_eq_left hc]; exact ite_eq_right (by omega)
      · rw [ite_eq_right hc]; exact ite_eq_left (by omega)
  | analyze =>
    rcases Nat.lt_or_ge s.fill.val (2 ^ bits) with hlt | hge
    · rw [call_f32, analyze_f32_invalid _ _ _ _ _ _ _ _ (Or.inl (by omega)), bind_ok]
      change WP.spec (ok _) _
      rw [WP.spec_ok]
      exact ⟨hb, hf, hsp, hs, hm, hfill, hhalf, hh, hF⟩
    · obtain ⟨⟨d, b, f, mg, fr, sp, sc⟩, hr, h1, h3, h4, h8, h5, h6, h7⟩ := delay.exists_ok_of_spec
        (analyze_f32_eq s.buffer s.fill window s.mag s.frame s.spectrum s.scratch trig bits h2 hbits
          hb hge hw hm hf hsp hs ht)
      simp only at h1 h3 h4 h5 h6 h7 h8
      subst h1
      have hfe : s.fill.val = 2 * (2 ^ bits / 2) := by omega
      rw [hfe] at hh
      have hbl : s.buffer.val.length = 2 ^ bits := by simpa using hb
      rw [call_f32, hr, bind_ok]
      change WP.spec (ok _) _
      rw [WP.spec_ok]
      simp only [↓reduceIte]
      refine ⟨by simp only [Slice.length, h3, List.length_append, List.length_drop]; omega,
        by simp only [Slice.length, h5]; simp, by simp only [Slice.length, h6]; simp,
        by simp only; omega, by simp only [Slice.length, h8]; simp, by simp only; omega,
        Or.inr (by simp only; omega), ?_, ?_⟩
      · simp only
        rw [h4, List.length_append, List.length_singleton]
        refine hh.next fun k hk => ?_
        rw [h3, vals_append_left _ _ (by simp only [List.length_drop]; omega),
          vals_eq _ _ (by simp only [List.length_drop]; omega), List.getElem_drop,
          ← vals_eq _ _ (by omega)]
      · simp only
        rw [h8]
        exact hF.next hcongr hh

/-- **The framing**, in binary32. For `n = 2^bits` with `2 ≤ bits ≤ 30`, buffers of valid lengths
with any contents, and any `fill`: after `reset_f32` and then any calls of `push_f32` and
`analyze_f32`, in any order and with any inputs, none of which fails, with `taken` all the samples
that `push_f32` took, in order, and `frames` the magnitudes of each `analyze_f32` that returned
`true`:

- entry `m` of `frames` is `frameMag_f32` of the `n` samples of `taken` from `m·n/2` on, all taken;
- when the buffer is not full at the end, there are `taken.length / (n/2) - 1` frames (0 when
  fewer than `n` samples were taken), so `frames` depends only on `taken`, not on how the input
  was split. -/
theorem run_f32_frames (window trig buffer : Slice Float32) (fill : Std.Usize)
    (mag frame spectrum scratch : Slice Float32) (bits : ℕ) (h2 : 2 ≤ bits) (hbits : bits ≤ 30)
    (hb : buffer.length = 2 ^ bits) (hw : window.length = 2 ^ bits)
    (hf : frame.length = 2 ^ bits) (hsp : spectrum.length = 2 ^ bits)
    (hs : 2 ^ bits ≤ scratch.length) (ht : trigLen (2 ^ bits) ≤ trig.length)
    (hm : mag.length = 2 ^ bits / 2 + 1) (calls : List (Call Float32)) :
    run_f32 window trig buffer fill mag frame spectrum scratch calls ⦃ r =>
      r.frames = (List.range r.frames.length).map (fun m =>
        (List.range (2 ^ bits / 2 + 1)).map (frameMag_f32 (vals trig.val) bits (vals window.val)
          fun i => vals r.taken (m * (2 ^ bits / 2) + i))) ∧
      (∀ m < r.frames.length, m * (2 ^ bits / 2) + 2 ^ bits ≤ r.taken.length) ∧
      (r.fill.val < 2 ^ bits → r.frames.length = r.taken.length / (2 ^ bits / 2) - 1) ⦄ := by
  have hn : 2 * (2 ^ bits / 2) = 2 ^ bits := by
    obtain ⟨b, rfl⟩ : ∃ b, bits = b + 1 := ⟨bits - 1, by omega⟩
    rw [pow_succ]; omega
  have hinv : ∀ (calls : List (Call Float32)) (s : Run Float32), Inv_f32 window trig bits s →
      calls.foldlM (call_f32 window trig) s ⦃ r => Inv_f32 window trig bits r ⦄ := by
    intro calls
    induction calls with
    | nil =>
      intro s H
      change WP.spec (ok s) _
      rw [WP.spec_ok]
      exact H
    | cons c calls ih =>
      intro s H
      obtain ⟨s1, h1, H1⟩ := delay.exists_ok_of_spec
        (call_f32_inv window trig bits h2 hbits hw ht s H c)
      have e : (c :: calls).foldlM (call_f32 window trig) s =
          calls.foldlM (call_f32 window trig) s1 := by
        rw [List.foldlM_cons, h1]
        exact LawfulMonad.pure_bind s1 _
      rw [e]
      exact ih s1 H1
  obtain ⟨⟨b0, f0⟩, hr, hb0, hf0⟩ := delay.exists_ok_of_spec (reset_f32_eq buffer fill)
  simp only at hb0 hf0
  obtain ⟨r, hrun, H⟩ := delay.exists_ok_of_spec (hinv calls
    { buffer := b0, fill := f0, mag, frame, spectrum, scratch, taken := [], frames := [] }
    ⟨by simp only [Slice.length, hb0, List.length_replicate]; exact hb, hf, hsp, hs, hm,
      by simp only [hf0]; omega, Or.inl rfl,
      ⟨by simp [hf0], fun i hi => absurd hi (by simp [hf0])⟩,
      ⟨rfl, fun m hm => absurd hm (by simp)⟩⟩)
  have hrun' : run_f32 window trig buffer fill mag frame spectrum scratch calls = ok r := by
    rw [run_f32, hr, bind_ok]
    exact hrun
  rw [hrun', WP.spec_ok]
  refine ⟨H.framed.1, fun m hm => ?_, fun hlt => ?_⟩
  · have := H.framed.2 m hm
    omega
  · exact frames_length H.holds.1 H.half (by omega)

end conjure_dsp_lib.stft

end
