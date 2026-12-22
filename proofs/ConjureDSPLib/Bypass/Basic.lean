module

public import ConjureDSPLib.Delay.Basic
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel

/-!
# Bypass: facts shared by both precisions

1. `delayed`: the delayed dry signal, one sample at a time, read from the dry buffer's contents and
   the block's input. `delayed_nil`, `delayed_of_le`, `delayed_of_lt`: with an empty buffer it is
   the input itself; from sample `d` on it is the input `d` samples earlier in the block; before
   that it is a sample from the buffer. `delayed_take`: the first `n` samples depend only on the
   first `n` input samples.
2. `ramp_abs_mul_le_one`, `ramp_unit_real`: a rounded ramp from a position between 0 and 1 to
   exactly 0 or 1 stays between 0 and 1.
-/

@[expose] public section

open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.bypass

/-! ## The delayed dry signal -/

/-- Sample `j` of `dry` delayed by `d = min latency (L - 1)` samples, where `L` is the length of
`buffer`: element `L + j - d` of the history `buffer.rotate position ++ dry` (the buffer oldest
first from `position`, then the block's input), as in `delay.process_f64_spec`. -/
def delayed {α : Type} (buffer : List α) (position latency : ℕ) (dry : List α) (j : ℕ) :
    Option α :=
  (buffer.rotate position ++ dry)[buffer.length + j - min latency (buffer.length - 1)]?

/-- With an empty buffer there is no delay. -/
theorem delayed_nil {α : Type} (position latency : ℕ) (dry : List α) (j : ℕ) :
    delayed [] position latency dry j = dry[j]? := by
  simp [delayed]

/-- From sample `d = min latency (L - 1)` on, the delayed signal is the block's input `d` samples
earlier. -/
theorem delayed_of_le {α : Type} (buffer : List α) (position latency : ℕ) (dry : List α) (j : ℕ)
    (h : min latency (buffer.length - 1) ≤ j) :
    delayed buffer position latency dry j = dry[j - min latency (buffer.length - 1)]? := by
  unfold delayed
  rw [List.getElem?_append_right (by simp; omega)]
  congr 1
  simp only [List.length_rotate]
  omega

/-- Before sample `d = min latency (L - 1)`, the delayed signal is element `L + j - d` of the
buffer read oldest first. -/
theorem delayed_of_lt {α : Type} (buffer : List α) (position latency : ℕ) (dry : List α) (j : ℕ)
    (h : j < min latency (buffer.length - 1)) :
    delayed buffer position latency dry j =
      (buffer.rotate position)[buffer.length + j - min latency (buffer.length - 1)]? := by
  unfold delayed
  rw [List.getElem?_append_left (by simp only [List.length_rotate]; omega)]

/-- The first `n` samples of the delayed signal depend only on the first `n` input samples. -/
theorem delayed_take {α : Type} (buffer : List α) (position latency : ℕ) (dry : List α)
    (n j : ℕ) (h : j < n) :
    delayed buffer position latency (dry.take n) j = delayed buffer position latency dry j := by
  rcases Nat.lt_or_ge j (min latency (buffer.length - 1)) with hj | hj
  · rw [delayed_of_lt _ _ _ _ _ hj, delayed_of_lt _ _ _ _ _ hj]
  · rw [delayed_of_le _ _ _ _ _ hj, delayed_of_le _ _ _ _ _ hj, List.getElem?_take_of_lt (by omega)]

/-! ## The fade position stays between 0 and 1 -/

/-- The computed step `s` of a ramp of `N` steps over a computed distance `d` of at most 1, times
at most `N - 1` steps, is at most 1 in size, when `u·N ≤ 1` and `η·N² ≤ u`. -/
theorem ramp_abs_mul_le_one (d s M N u η : ℝ) (hd : |d| ≤ 1) (hM : 0 ≤ M) (hMN : M + 1 ≤ N)
    (hu : 0 ≤ u) (hη : 0 ≤ η) (huN : u * N ≤ 1) (hηN : η * N * N ≤ u)
    (hs : |s - d / N| ≤ u * |d / N| + η) : |s * M| ≤ 1 := by
  have hN : 0 < N := by linarith
  have hq : |d / N| ≤ 1 / N := by
    rw [abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right hd hN.le
  have h1 : |s| ≤ (1 + u) * (1 / N) + η := by
    have t := abs_sub_abs_le_abs_sub s (d / N)
    have := mul_le_mul_of_nonneg_left hq hu
    linarith
  rw [abs_mul, abs_of_nonneg hM]
  have h0 : 0 ≤ (1 + u) * (1 / N) + η := (abs_nonneg s).trans h1
  calc |s| * M ≤ ((1 + u) * (1 / N) + η) * (N - 1) :=
        mul_le_mul h1 (by linarith) hM h0
    _ = 1 - (1 + u - u * N - η * N * N + η * N) / N := by field_simp; ring
    _ ≤ 1 := by
        have : 0 ≤ (1 + u - u * N - η * N * N + η * N) / N :=
          div_nonneg (by nlinarith) hN.le
        linarith

/-- **A rounded ramp to 0 or 1 stays between 0 and 1.** With `rd` rounding to nearest in any
format, `S` from 0 to 1, `T` equal to 0 or 1, `N > 0` and `M ≥ 0`: if the step
`s = rd (rd (T - S) / N)` has `|s·M| ≤ 1`, then `rd (T - rd (s·M))` is from 0 to 1. -/
theorem ramp_unit_real (fmt : FloatFormat) (S T s M N : ℝ) (hS0 : 0 ≤ S) (hS1 : S ≤ 1)
    (hT : T = 0 ∨ T = 1) (hN : 0 < N) (hM : 0 ≤ M)
    (hs : s = Model.roundAt fmt (Model.roundAt fmt (T - S) / N)) (h : |s * M| ≤ 1) :
    0 ≤ Model.roundAt fmt (T - Model.roundAt fmt (s * M)) ∧
      Model.roundAt fmt (T - Model.roundAt fmt (s * M)) ≤ 1 := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  have h1 := Model.roundAt_one fmt
  have hl' := Model.roundAt_mono fmt hl
  have hr' := Model.roundAt_mono fmt hr
  rw [show Model.roundAt fmt (-1) = -1 by simp] at hl'
  rw [h1] at hr'
  have up : ∀ x ≤ (1 : ℝ), Model.roundAt fmt x ≤ 1 := fun x hx => by
    simpa only [h1] using Model.roundAt_mono fmt hx
  rcases hT with rfl | rfl
  · have hs0 : s ≤ 0 := by
      rw [hs]
      exact Model.roundAt_nonpos fmt (div_nonpos_of_nonpos_of_nonneg
        (Model.roundAt_nonpos fmt (by linarith)) hN.le)
    have hp := Model.roundAt_nonpos fmt (mul_nonpos_of_nonpos_of_nonneg hs0 hM)
    exact ⟨Model.roundAt_nonneg fmt (by linarith), up _ (by linarith)⟩
  · have hs0 : 0 ≤ s := by
      rw [hs]
      exact Model.roundAt_nonneg fmt (div_nonneg (Model.roundAt_nonneg fmt (by linarith)) hN.le)
    have hp := Model.roundAt_nonneg fmt (mul_nonneg hs0 hM)
    exact ⟨Model.roundAt_nonneg fmt (by linarith), up _ (by linarith)⟩

end conjure_dsp_lib.bypass

end
