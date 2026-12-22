module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Crossfade curves in exact arithmetic

For two zero-mean signals of the same power with correlation `r`, mixed with weights `w` and `v`,
the mix has `mixPower_real w v r = w² + 2·w·v·r + v²` times that power (M. Fink, M. Holters and
U. Zölzer, DAFx-16, eqs. (2)–(11); that this is the power of a mix is not proved here). On
real numbers:

1. `linear_real_mixPower`: the linear weights `1 - f` and `f` give 1 at every `f` for `r = 1`.
2. `equalPower_real_mixPower`: the equal-power weights `cos(f·π/2)` and `sin(f·π/2)` give 1 at
   every `f` for `r = 0`.
3. `linear_real_mixPower_mid`, `equalPower_real_mixPower_mid`: at `f = 1/2`, the linear weights
   give 1/2 for `r = 0`, and the equal-power weights give 2 for `r = 1`.
-/

@[expose] public section

namespace conjure_dsp_lib.crossfade

/-- The factor `w² + 2·w·v·r + v²` of eq. (11), for weights `w`, `v` and correlation `r`. -/
def mixPower_real (w v r : ℝ) : ℝ := w ^ 2 + 2 * w * v * r + v ^ 2

/-- The equal-power weight of the signal faded from, `cos(f·π/2)`. -/
noncomputable def eqpFrom_real (f : ℝ) : ℝ := Real.cos (f * (Real.pi / 2))

/-- The equal-power weight of the signal faded to, `sin(f·π/2)`. -/
noncomputable def eqpTo_real (f : ℝ) : ℝ := Real.sin (f * (Real.pi / 2))

/-- The linear weights satisfy eq. (11), `w² + 2·w·v·r + v² = 1`, for `r = 1`. -/
theorem linear_real_mixPower (f : ℝ) : mixPower_real (1 - f) f 1 = 1 := by
  unfold mixPower_real; ring

/-- The equal-power weights satisfy eq. (11), `w² + 2·w·v·r + v² = 1`, for `r = 0`. -/
theorem equalPower_real_mixPower (f : ℝ) :
    mixPower_real (eqpFrom_real f) (eqpTo_real f) 0 = 1 := by
  unfold mixPower_real eqpFrom_real eqpTo_real
  rw [mul_zero, add_zero]
  exact Real.cos_sq_add_sin_sq _

/-- At the middle of the fade, the linear weights halve the power for `r = 0`. -/
theorem linear_real_mixPower_mid : mixPower_real (1 - 1 / 2) (1 / 2) 0 = 1 / 2 := by
  norm_num [mixPower_real]

/-- At the middle of the fade, the equal-power weights double the power for `r = 1`. -/
theorem equalPower_real_mixPower_mid :
    mixPower_real (eqpFrom_real (1 / 2)) (eqpTo_real (1 / 2)) 1 = 2 := by
  unfold mixPower_real eqpFrom_real eqpTo_real
  rw [show (1 / 2 : ℝ) * (Real.pi / 2) = Real.pi / 4 by ring, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  have h : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination h

end conjure_dsp_lib.crossfade

end
