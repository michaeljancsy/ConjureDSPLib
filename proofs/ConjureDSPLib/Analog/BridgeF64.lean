module

public import ConjureDSPLib.Analog.SpecF64
public import ConjureDSPLib.Analog.Basic

/-!
# Analog sections in f64: rounding errors of the squared magnitude

What the binary64 formulas of `SpecF64.lean` give, as real numbers. With `X2`, `X1`, `X0`, `W` the
values of `x2`, `x1`, `x0`, `w`; `N2`, `N1`, `N0` and `D2`, `D1`, `D0` the values of a section's
`n2`, `n1`, `n0` and `d2`, `d1`, `d0`; `NUM`, `DEN` the `magSq_real` of the `N`s and of the `D`s
and `E_N`, `E_D` their `magSqErr`; `u = 2^-53` and `η = 2^-1075`, this file proves:

1. `magPart_f64_error`: when the computed `x0 - x2 * (w * w)` is finite, its value is within
   `4u·(|X0| + |X2|·W²) + (2|X2| + 3)·η` of `X0 - X2·W²`.
2. `magSq_f64_error`: when the computed `magSq_f64 x2 x1 x0 w` (the numerator or the denominator
   of `power_f64`) is finite, its value is within `magSqErr u η X2 X1 X0 W` of
   `magSq_real X2 X1 X0 W = (X0 - X2·W²)² + (X1·W)²`.
3. `power_f64_error`: when, in addition, the computed denominator and `sectionPower_f64` are
   finite and the denominator's bound `E_D` is below its exact value `DEN`, the value of
   `sectionPower_f64 s w` is within `u·P + (1 + u)·(E_N + P·E_D)/(DEN - E_D) + η` of
   `P = NUM/DEN`.
4. `real_mul_pos_f64`: a finite product `x * y` whose exact value `X·Y` is at least `2η = 2^-1074`
   (the smallest subnormal number) has a positive value.
-/

@[expose] public section

open Aeneas Aeneas.Std
open conjure_dsp_lib.complex

namespace conjure_dsp_lib.analog

/-- Both factors of a finite product are finite. -/
theorem isFinite_of_mul_f64 (x y : Float) (h : (x * y).isFinite = true) :
    x.isFinite = true ∧ y.isFinite = true := by
  constructor <;> by_contra hc <;>
  · have := isFinite_mul_eq_false_f64 x y (by simp_all)
    simp_all

/-- **Error of one computed part**, binary64: when `x0 - x2 * (w * w)` is finite, its value is
within `4u·(|X0| + |X2|·W²) + (2|X2| + 3)·η` of `X0 - X2·W²`, with `X0`, `X2`, `W` the values of
`x0`, `x2`, `w`. -/
theorem magPart_f64_error (x2 x0 w : Float) (h : (x0 - x2 * (w * w)).isFinite = true) :
    |real_f64 (x0 - x2 * (w * w)) - (real_f64 x0 - real_f64 x2 * (real_f64 w * real_f64 w))| ≤
      4 * unitRoundoff_f64 * (|real_f64 x0| + |real_f64 x2| * (real_f64 w * real_f64 w)) +
        (2 * |real_f64 x2| + 3) * underflowErr_f64 := by
  obtain ⟨h0, hp⟩ := isFinite_of_sub_f64 _ _ h
  obtain ⟨h2, hv⟩ := isFinite_of_mul_f64 _ _ hp
  obtain ⟨hw, -⟩ := isFinite_of_mul_f64 _ _ hv
  exact part_error _ _ _ _ _ _ _ _ (by rw [unitRoundoff_f64_eq]; positivity)
    unitRoundoff_f64_le_32 underflowErr_f64_nonneg (abs_real_mul_sub_le_f64 w w hw hw hv)
    (abs_real_mul_sub_le_f64 x2 (w * w) h2 hv hp) (abs_real_sub_sub_le_f64 x0 _ h0 hp h)

/-- **Error of the computed numerator or denominator of `power`**, binary64: when
`magSq_f64 x2 x1 x0 w` is finite, its value is within `magSqErr u η X2 X1 X0 W` of
`magSq_real X2 X1 X0 W`, with `X2`, `X1`, `X0`, `W` the values of `x2`, `x1`, `x0`, `w`. -/
theorem magSq_f64_error (x2 x1 x0 w : Float) (h : (magSq_f64 x2 x1 x0 w).isFinite = true) :
    |real_f64 (magSq_f64 x2 x1 x0 w) -
        magSq_real (real_f64 x2) (real_f64 x1) (real_f64 x0) (real_f64 w)| ≤
      magSqErr unitRoundoff_f64 underflowErr_f64 (real_f64 x2) (real_f64 x1) (real_f64 x0)
        (real_f64 w) := by
  unfold magSq_f64 at h ⊢
  obtain ⟨hpa, hpb⟩ := isFinite_of_add_f64 _ _ h
  obtain ⟨ha, -⟩ := isFinite_of_mul_f64 _ _ hpa
  obtain ⟨hb, -⟩ := isFinite_of_mul_f64 _ _ hpb
  obtain ⟨h0, hp⟩ := isFinite_of_sub_f64 _ _ ha
  obtain ⟨h2, hv⟩ := isFinite_of_mul_f64 _ _ hp
  obtain ⟨hw, -⟩ := isFinite_of_mul_f64 _ _ hv
  obtain ⟨h1, -⟩ := isFinite_of_mul_f64 _ _ hb
  exact magSq_error _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [unitRoundoff_f64_eq]; positivity)
    unitRoundoff_f64_le_32 underflowErr_f64_nonneg (abs_real_mul_sub_le_f64 w w hw hw hv)
    (abs_real_mul_sub_le_f64 x2 (w * w) h2 hv hp) (abs_real_sub_sub_le_f64 x0 _ h0 hp ha)
    (abs_real_mul_sub_le_f64 x1 w h1 hw hb) (abs_real_mul_sub_le_f64 _ _ ha ha hpa)
    (abs_real_mul_sub_le_f64 _ _ hb hb hpb) (abs_real_add_sub_le_f64 _ _ hpa hpb h)

/-- **Error of `power`**, binary64. With `NUM = magSq_real N2 N1 N0 W`,
`DEN = magSq_real D2 D1 D0 W`, `E_N` and `E_D` their `magSqErr` bounds and `P = NUM/DEN`: when
the computed denominator `magSq_f64 d2 d1 d0 w` and `sectionPower_f64 s w` are finite and
`E_D < DEN`, the value of `sectionPower_f64 s w` is within
`u·P + (1 + u)·(E_N + P·E_D)/(DEN - E_D) + η` of `P`. -/
theorem power_f64_error (s : SectionF64) (w : Float)
    (hden : (magSq_f64 s.d2 s.d1 s.d0 w).isFinite = true)
    (hr : (sectionPower_f64 s w).isFinite = true)
    (hsmall : magSqErr unitRoundoff_f64 underflowErr_f64 (real_f64 s.d2) (real_f64 s.d1)
      (real_f64 s.d0) (real_f64 w) <
      magSq_real (real_f64 s.d2) (real_f64 s.d1) (real_f64 s.d0) (real_f64 w)) :
    |real_f64 (sectionPower_f64 s w) -
        magSq_real (real_f64 s.n2) (real_f64 s.n1) (real_f64 s.n0) (real_f64 w) /
          magSq_real (real_f64 s.d2) (real_f64 s.d1) (real_f64 s.d0) (real_f64 w)| ≤
      unitRoundoff_f64 *
          (magSq_real (real_f64 s.n2) (real_f64 s.n1) (real_f64 s.n0) (real_f64 w) /
            magSq_real (real_f64 s.d2) (real_f64 s.d1) (real_f64 s.d0) (real_f64 w)) +
        (1 + unitRoundoff_f64) *
          ((magSqErr unitRoundoff_f64 underflowErr_f64 (real_f64 s.n2) (real_f64 s.n1)
              (real_f64 s.n0) (real_f64 w) +
            magSq_real (real_f64 s.n2) (real_f64 s.n1) (real_f64 s.n0) (real_f64 w) /
              magSq_real (real_f64 s.d2) (real_f64 s.d1) (real_f64 s.d0) (real_f64 w) *
              magSqErr unitRoundoff_f64 underflowErr_f64 (real_f64 s.d2) (real_f64 s.d1)
                (real_f64 s.d0) (real_f64 w)) /
            (magSq_real (real_f64 s.d2) (real_f64 s.d1) (real_f64 s.d0) (real_f64 w) -
              magSqErr unitRoundoff_f64 underflowErr_f64 (real_f64 s.d2) (real_f64 s.d1)
                (real_f64 s.d0) (real_f64 w))) +
        underflowErr_f64 := by
  have hnum := isFinite_of_div_f64 _ _ hr
  exact power_quotient_error _ _ _ _ _ _ _ _ _ (by rw [unitRoundoff_f64_eq]; positivity)
    (magSq_real_nonneg _ _ _ _) hsmall (magSq_f64_error _ _ _ _ hnum)
    (magSq_f64_error _ _ _ _ hden) (abs_real_div_sub_le_f64 _ _ hnum hden hr)

/-- A finite product whose exact value is at least `2η` (the smallest subnormal number,
`2^-1074`) is positive, in binary64. -/
theorem real_mul_pos_f64 (x y : Float) (h : (x * y).isFinite = true)
    (hs : 2 * underflowErr_f64 ≤ real_f64 x * real_f64 y) : 0 < real_f64 (x * y) := by
  obtain ⟨hx, hy⟩ := isFinite_of_mul_f64 x y h
  exact pos_of_rounded _ _ _ _ unitRoundoff_f64_le (by rw [underflowErr_f64_eq]; positivity) hs
    (abs_real_mul_sub_le_f64 x y hx hy h)

end conjure_dsp_lib.analog

end
