module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Constant-power panning in exact arithmetic

On real numbers, with the real `cos` and `sin` and the position clamped to `[-1, 1]`
(`clampPan_real`), the constant-power gains are `cos θ` and `sin θ` with `θ = (p + 1)·π/4`
(`constantPower_real`). This file proves:

1. `constantPower_real_sq_add_sq`: their squares add to 1, for every position.
2. `constantPower_real_left`, `constantPower_real_right`: they are `(1, 0)` for `p ≤ -1` and
   `(0, 1)` for `p ≥ 1`, the values the code sets at the ends.
-/

@[expose] public section

namespace conjure_dsp_lib.output_stage

/-- The position clamped to `[-1, 1]`, on real numbers. -/
noncomputable def clampPan_real (p : ℝ) : ℝ := max (-1) (min 1 p)

/-- The angle of the constant-power law, `(p + 1)·π/4` at the clamped position. -/
noncomputable def panAngle_real (p : ℝ) : ℝ := (clampPan_real p + 1) * (Real.pi / 4)

/-- The constant-power gains `(cos θ, sin θ)`, on real numbers. -/
noncomputable def constantPower_real (p : ℝ) : ℝ × ℝ :=
  (Real.cos (panAngle_real p), Real.sin (panAngle_real p))

/-- **Constant power.** The squares of the two gains add to 1, for every position. -/
theorem constantPower_real_sq_add_sq (p : ℝ) :
    (constantPower_real p).1 ^ 2 + (constantPower_real p).2 ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

/-- At full left and beyond, the formula gives `(1, 0)`. -/
theorem constantPower_real_left (p : ℝ) (hp : p ≤ -1) : constantPower_real p = (1, 0) := by
  have h : panAngle_real p = 0 := by
    rw [panAngle_real, clampPan_real, min_eq_right (by linarith), max_eq_left hp]; ring
  simp [constantPower_real, h]

/-- At full right and beyond, the formula gives `(0, 1)`. -/
theorem constantPower_real_right (p : ℝ) (hp : 1 ≤ p) : constantPower_real p = (0, 1) := by
  have h : panAngle_real p = Real.pi / 2 := by
    rw [panAngle_real, clampPan_real, min_eq_left hp, max_eq_right (by norm_num)]; ring
  simp [constantPower_real, h]

end conjure_dsp_lib.output_stage

end
