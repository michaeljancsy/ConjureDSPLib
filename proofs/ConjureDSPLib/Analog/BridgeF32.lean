module

public import ConjureDSPLib.Analog.SpecF32
public import ConjureDSPLib.Analog.Basic

/-!
# Analog sections in f32: rounding errors of the squared magnitude

What the binary32 formulas of `SpecF32.lean` give, as real numbers. With `X2`, `X1`, `X0`, `W` the
values of `x2`, `x1`, `x0`, `w`; `N2`, `N1`, `N0` and `D2`, `D1`, `D0` the values of a section's
`n2`, `n1`, `n0` and `d2`, `d1`, `d0`; `NUM`, `DEN` the `magSq_real` of the `N`s and of the `D`s
and `E_N`, `E_D` their `magSqErr`; `u = 2^-24` and `η = 2^-150`, this file proves:

1. `magPart_f32_error`: when the computed `x0 - x2 * (w * w)` is finite, its value is within
   `4u·(|X0| + |X2|·W²) + (2|X2| + 3)·η` of `X0 - X2·W²`.
2. `magSq_f32_error`: when the computed `magSq_f32 x2 x1 x0 w` (the numerator or the denominator
   of `power_f32`) is finite, its value is within `magSqErr u η X2 X1 X0 W` of
   `magSq_real X2 X1 X0 W = (X0 - X2·W²)² + (X1·W)²`.
3. `power_f32_error`: when, in addition, the computed denominator and `sectionPower_f32` are
   finite and the denominator's bound `E_D` is below its exact value `DEN`, the value of
   `sectionPower_f32 s w` is within `u·P + (1 + u)·(E_N + P·E_D)/(DEN - E_D) + η` of
   `P = NUM/DEN`.
4. `real_mul_pos_f32`: a finite product `x * y` whose exact value `X·Y` is at least `2η = 2^-149`
   (the smallest subnormal number) has a positive value.
-/

@[expose] public section

open Aeneas Aeneas.Std
open conjure_dsp_lib.complex

namespace conjure_dsp_lib.analog

/-- Both factors of a finite product are finite. -/
theorem isFinite_of_mul_f32 (x y : Float32) (h : (x * y).isFinite = true) :
    x.isFinite = true ∧ y.isFinite = true := by
  constructor <;> by_contra hc <;>
  · have := isFinite_mul_eq_false_f32 x y (by simp_all)
    simp_all

/-- **Error of one computed part**, binary32: when `x0 - x2 * (w * w)` is finite, its value is
within `4u·(|X0| + |X2|·W²) + (2|X2| + 3)·η` of `X0 - X2·W²`, with `X0`, `X2`, `W` the values of
`x0`, `x2`, `w`. -/
theorem magPart_f32_error (x2 x0 w : Float32) (h : (x0 - x2 * (w * w)).isFinite = true) :
    |real_f32 (x0 - x2 * (w * w)) - (real_f32 x0 - real_f32 x2 * (real_f32 w * real_f32 w))| ≤
      4 * unitRoundoff_f32 * (|real_f32 x0| + |real_f32 x2| * (real_f32 w * real_f32 w)) +
        (2 * |real_f32 x2| + 3) * underflowErr_f32 := by
  obtain ⟨h0, hp⟩ := isFinite_of_sub_f32 _ _ h
  obtain ⟨h2, hv⟩ := isFinite_of_mul_f32 _ _ hp
  obtain ⟨hw, -⟩ := isFinite_of_mul_f32 _ _ hv
  exact part_error _ _ _ _ _ _ _ _ (by rw [unitRoundoff_f32_eq]; positivity)
    unitRoundoff_f32_le_32 underflowErr_f32_nonneg (abs_real_mul_sub_le_f32 w w hw hw hv)
    (abs_real_mul_sub_le_f32 x2 (w * w) h2 hv hp) (abs_real_sub_sub_le_f32 x0 _ h0 hp h)

/-- **Error of the computed numerator or denominator of `power`**, binary32: when
`magSq_f32 x2 x1 x0 w` is finite, its value is within `magSqErr u η X2 X1 X0 W` of
`magSq_real X2 X1 X0 W`, with `X2`, `X1`, `X0`, `W` the values of `x2`, `x1`, `x0`, `w`. -/
theorem magSq_f32_error (x2 x1 x0 w : Float32) (h : (magSq_f32 x2 x1 x0 w).isFinite = true) :
    |real_f32 (magSq_f32 x2 x1 x0 w) -
        magSq_real (real_f32 x2) (real_f32 x1) (real_f32 x0) (real_f32 w)| ≤
      magSqErr unitRoundoff_f32 underflowErr_f32 (real_f32 x2) (real_f32 x1) (real_f32 x0)
        (real_f32 w) := by
  unfold magSq_f32 at h ⊢
  obtain ⟨hpa, hpb⟩ := isFinite_of_add_f32 _ _ h
  obtain ⟨ha, -⟩ := isFinite_of_mul_f32 _ _ hpa
  obtain ⟨hb, -⟩ := isFinite_of_mul_f32 _ _ hpb
  obtain ⟨h0, hp⟩ := isFinite_of_sub_f32 _ _ ha
  obtain ⟨h2, hv⟩ := isFinite_of_mul_f32 _ _ hp
  obtain ⟨hw, -⟩ := isFinite_of_mul_f32 _ _ hv
  obtain ⟨h1, -⟩ := isFinite_of_mul_f32 _ _ hb
  exact magSq_error _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [unitRoundoff_f32_eq]; positivity)
    unitRoundoff_f32_le_32 underflowErr_f32_nonneg (abs_real_mul_sub_le_f32 w w hw hw hv)
    (abs_real_mul_sub_le_f32 x2 (w * w) h2 hv hp) (abs_real_sub_sub_le_f32 x0 _ h0 hp ha)
    (abs_real_mul_sub_le_f32 x1 w h1 hw hb) (abs_real_mul_sub_le_f32 _ _ ha ha hpa)
    (abs_real_mul_sub_le_f32 _ _ hb hb hpb) (abs_real_add_sub_le_f32 _ _ hpa hpb h)

/-- **Error of `power`**, binary32. With `NUM = magSq_real N2 N1 N0 W`,
`DEN = magSq_real D2 D1 D0 W`, `E_N` and `E_D` their `magSqErr` bounds and `P = NUM/DEN`: when
the computed denominator `magSq_f32 d2 d1 d0 w` and `sectionPower_f32 s w` are finite and
`E_D < DEN`, the value of `sectionPower_f32 s w` is within
`u·P + (1 + u)·(E_N + P·E_D)/(DEN - E_D) + η` of `P`. -/
theorem power_f32_error (s : SectionF32) (w : Float32)
    (hden : (magSq_f32 s.d2 s.d1 s.d0 w).isFinite = true)
    (hr : (sectionPower_f32 s w).isFinite = true)
    (hsmall : magSqErr unitRoundoff_f32 underflowErr_f32 (real_f32 s.d2) (real_f32 s.d1)
      (real_f32 s.d0) (real_f32 w) <
      magSq_real (real_f32 s.d2) (real_f32 s.d1) (real_f32 s.d0) (real_f32 w)) :
    |real_f32 (sectionPower_f32 s w) -
        magSq_real (real_f32 s.n2) (real_f32 s.n1) (real_f32 s.n0) (real_f32 w) /
          magSq_real (real_f32 s.d2) (real_f32 s.d1) (real_f32 s.d0) (real_f32 w)| ≤
      unitRoundoff_f32 *
          (magSq_real (real_f32 s.n2) (real_f32 s.n1) (real_f32 s.n0) (real_f32 w) /
            magSq_real (real_f32 s.d2) (real_f32 s.d1) (real_f32 s.d0) (real_f32 w)) +
        (1 + unitRoundoff_f32) *
          ((magSqErr unitRoundoff_f32 underflowErr_f32 (real_f32 s.n2) (real_f32 s.n1)
              (real_f32 s.n0) (real_f32 w) +
            magSq_real (real_f32 s.n2) (real_f32 s.n1) (real_f32 s.n0) (real_f32 w) /
              magSq_real (real_f32 s.d2) (real_f32 s.d1) (real_f32 s.d0) (real_f32 w) *
              magSqErr unitRoundoff_f32 underflowErr_f32 (real_f32 s.d2) (real_f32 s.d1)
                (real_f32 s.d0) (real_f32 w)) /
            (magSq_real (real_f32 s.d2) (real_f32 s.d1) (real_f32 s.d0) (real_f32 w) -
              magSqErr unitRoundoff_f32 underflowErr_f32 (real_f32 s.d2) (real_f32 s.d1)
                (real_f32 s.d0) (real_f32 w))) +
        underflowErr_f32 := by
  have hnum := isFinite_of_div_f32 _ _ hr
  exact power_quotient_error _ _ _ _ _ _ _ _ _ (by rw [unitRoundoff_f32_eq]; positivity)
    (magSq_real_nonneg _ _ _ _) hsmall (magSq_f32_error _ _ _ _ hnum)
    (magSq_f32_error _ _ _ _ hden) (abs_real_div_sub_le_f32 _ _ hnum hden hr)

/-- A finite product whose exact value is at least `2η` (the smallest subnormal number,
`2^-149`) is positive, in binary32. -/
theorem real_mul_pos_f32 (x y : Float32) (h : (x * y).isFinite = true)
    (hs : 2 * underflowErr_f32 ≤ real_f32 x * real_f32 y) : 0 < real_f32 (x * y) := by
  obtain ⟨hx, hy⟩ := isFinite_of_mul_f32 x y h
  exact pos_of_rounded _ _ _ _ unitRoundoff_f32_le (by rw [underflowErr_f32_eq]; positivity) hs
    (abs_real_mul_sub_le_f32 x y hx hy h)

end conjure_dsp_lib.analog

end
