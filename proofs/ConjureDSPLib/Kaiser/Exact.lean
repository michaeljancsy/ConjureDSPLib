module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# The Kaiser window design in exact arithmetic

`shape_real` is the formula of the module documentation in `src/kaiser.rs` in exact arithmetic,
with `x^0.4` Mathlib's real power. This file proves:

1. `shape_real_nonneg`: `β ≥ 0` for every attenuation `A`.
2. `shape_real_continuousAt_21`: `β` is continuous at `A = 21`, where the two formulas that meet
   both give 0 (`shapeMid_real_21`).
3. `shape_real_step_50`: at `A = 50` the formula for `A > 50` is above the one for `A ≤ 50` by
   more than 0.017 and less than 0.019, so `β` is not continuous there
   (`shape_real_not_continuousAt_50`).

It also proves that a filter with symmetric taps of order `M` delays every frequency by `M/2`
samples (`symm_response_real`).
-/

@[expose] public section

namespace conjure_dsp_lib.kaiser

/-- Kaiser's formula for `A > 50`: `0.1102·(A − 8.7)`. -/
noncomputable def shapeHigh_real (A : ℝ) : ℝ := 0.1102 * (A - 8.7)

/-- Kaiser's formula for `21 ≤ A ≤ 50`: `0.5842·(A − 21)^0.4 + 0.07886·(A − 21)`. -/
noncomputable def shapeMid_real (A : ℝ) : ℝ :=
  0.5842 * (A - 21) ^ (0.4 : ℝ) + 0.07886 * (A - 21)

/-- Kaiser's shape parameter `β` for an attenuation of `A` dB, in exact arithmetic. -/
noncomputable def shape_real (A : ℝ) : ℝ :=
  if 50 < A then shapeHigh_real A else if 21 ≤ A then shapeMid_real A else 0

/-- **`β` is never negative.** -/
theorem shape_real_nonneg (A : ℝ) : 0 ≤ shape_real A := by
  unfold shape_real shapeHigh_real shapeMid_real
  split_ifs with h1 h2
  · nlinarith
  · have := Real.rpow_nonneg (sub_nonneg.mpr h2) (0.4 : ℝ)
    nlinarith
  · exact le_rfl

/-- The middle formula is 0 at `A = 21`. -/
theorem shapeMid_real_21 : shapeMid_real 21 = 0 := by
  unfold shapeMid_real
  rw [sub_self, Real.zero_rpow (by norm_num)]
  norm_num

/-- The middle formula is continuous everywhere. -/
theorem continuous_shapeMid_real : Continuous shapeMid_real := by
  unfold shapeMid_real
  have h : Continuous fun A : ℝ => (A - 21) ^ (0.4 : ℝ) :=
    (continuous_id.sub continuous_const).rpow_const fun _ => Or.inr (by norm_num)
  exact (continuous_const.mul h).add (continuous_const.mul (continuous_id.sub continuous_const))

/-- **`β` is continuous at `A = 21`.** -/
theorem shape_real_continuousAt_21 : ContinuousAt shape_real 21 := by
  have h0 : shape_real 21 = 0 := by
    rw [shape_real, ite_eq_right (by norm_num), ite_eq_left le_rfl, shapeMid_real_21]
  rw [ContinuousAt, h0, Metric.tendsto_nhds_nhds]
  intro ε hε
  have hm := continuous_shapeMid_real.continuousAt (x := 21)
  rw [ContinuousAt, shapeMid_real_21, Metric.tendsto_nhds_nhds] at hm
  obtain ⟨δ, hδ, h⟩ := hm ε hε
  refine ⟨min δ 1, by positivity, fun A hA => ?_⟩
  have h50 : ¬ 50 < A := by
    have := (abs_lt.mp (Real.dist_eq A 21 ▸ hA.trans_le (min_le_right _ _))).2
    linarith
  rw [shape_real, ite_eq_right h50]
  split_ifs
  · exact h (hA.trans_le (min_le_left _ _))
  · simpa using hε

/-- `29^0.4` is between 3.845 and 3.846. -/
theorem rpow_29_bounds : (3.845 : ℝ) < 29 ^ (0.4 : ℝ) ∧ (29 : ℝ) ^ (0.4 : ℝ) < 3.846 := by
  have h5 : ((29 : ℝ) ^ (0.4 : ℝ)) ^ 5 = 841 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (0.4 : ℝ) * ((5 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h0 : (0 : ℝ) ≤ 29 ^ (0.4 : ℝ) := by positivity
  constructor
  · exact lt_of_pow_lt_pow_left₀ 5 h0 (by rw [h5]; norm_num)
  · exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) (by rw [h5]; norm_num)

/-- **The step at `A = 50`**: the formula for `A > 50` gives between 0.017 and 0.019 more than the
one for `A ≤ 50`. -/
theorem shape_real_step_50 :
    0.017 < shapeHigh_real 50 - shapeMid_real 50 ∧
      shapeHigh_real 50 - shapeMid_real 50 < 0.019 := by
  obtain ⟨h1, h2⟩ := rpow_29_bounds
  unfold shapeHigh_real shapeMid_real
  rw [show (50 : ℝ) - 21 = 29 by norm_num]
  constructor <;> nlinarith

/-- **`β` is not continuous at `A = 50`.** -/
theorem shape_real_not_continuousAt_50 : ¬ ContinuousAt shape_real 50 := by
  intro h
  have h1 : Filter.Tendsto shape_real (nhdsWithin 50 (Set.Ioi 50)) (nhds (shapeMid_real 50)) := by
    have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (50 : ℝ)))
    rwa [show shape_real 50 = shapeMid_real 50 by
      rw [shape_real, ite_eq_right (lt_irrefl _), ite_eq_left (by norm_num)]] at this
  have h2 : Filter.Tendsto shape_real (nhdsWithin 50 (Set.Ioi 50))
      (nhds (shapeHigh_real 50)) := by
    have hc : Continuous shapeHigh_real := by unfold shapeHigh_real; fun_prop
    refine (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with A (hA : 50 < A)
    rw [shape_real, ite_eq_left hA]
  have := tendsto_nhds_unique h1 h2
  have := shape_real_step_50.1
  linarith

/-! ## Symmetric taps -/

open Finset in
/-- **Symmetric taps delay every frequency by `M/2` samples**, in exact arithmetic: for real taps
`h` with `h (M - i) = h i` for `i ≤ M`, the filter's response at `ω`, `Σ_{i ≤ M} h i·e^(-jωi)`, is
`e^(-jωM/2)` times a real number. -/
theorem symm_response_real (M : ℕ) (h : ℕ → ℝ) (hs : ∀ i ≤ M, h (M - i) = h i) (ω : ℝ) :
    ∑ i ∈ range (M + 1), (h i : ℂ) * Complex.exp (-(ω * i * Complex.I)) =
      Complex.exp (-(ω * (M / 2) * Complex.I)) *
        ((∑ i ∈ range (M + 1), h i * Real.cos (ω * (i - M / 2)) : ℝ) : ℂ) := by
  have hz : ∑ i ∈ range (M + 1), h i * Real.sin (ω * (i - M / 2)) = 0 := by
    have h1 := sum_range_reflect (fun i => h i * Real.sin (ω * (i - M / 2))) (M + 1)
    have h2 : ∑ i ∈ range (M + 1), h (M + 1 - 1 - i) *
        Real.sin (ω * ((M + 1 - 1 - i : ℕ) - M / 2)) =
        -∑ i ∈ range (M + 1), h i * Real.sin (ω * (i - M / 2)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i hi => ?_
      have hi : i ≤ M := by have := mem_range.mp hi; omega
      rw [Nat.add_sub_cancel, hs i hi, Nat.cast_sub hi, ← mul_neg, ← Real.sin_neg]
      congr 2
      ring
    linarith
  have hterm : ∀ i : ℕ, (h i : ℂ) * Complex.exp (-(ω * i * Complex.I)) =
      Complex.exp (-(ω * (M / 2) * Complex.I)) *
        (((h i * Real.cos (ω * (i - M / 2)) : ℝ) : ℂ) -
          ((h i * Real.sin (ω * (i - M / 2)) : ℝ) : ℂ) * Complex.I) := by
    intro i
    have e : Complex.exp (-(ω * i * Complex.I)) = Complex.exp (-(ω * (M / 2) * Complex.I)) *
        Complex.exp (((-(ω * (i - M / 2)) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  simp only [hterm]
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, hz]
  simp

end conjure_dsp_lib.kaiser

end
