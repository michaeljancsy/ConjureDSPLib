module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Constant-power panning in exact arithmetic

On real numbers, with the real `sin` and the position `p` clamped to `[-1, 1]` (`clampPan_real`),
the constant-power gains are `sin((1 - p)·π/4)` and `sin((1 + p)·π/4)` (`constantPower_real`). The
first is also `cos((1 + p)·π/4)` (`constantPower_real_fst`). This file proves:

1. `constantPower_real_sq_add_sq`: their squares add to 1, for every position.
2. `constantPower_real_left`, `constantPower_real_right`: they are `(1, 0)` for `p ≤ -1` and
   `(0, 1)` for `p ≥ 1`, the values the code sets at the ends.
-/

@[expose] public section

namespace conjure_dsp_lib.output_stage

/-- The position clamped to `[-1, 1]`, on real numbers. -/
noncomputable def clampPan_real (p : ℝ) : ℝ := max (-1) (min 1 p)

/-- The constant-power gains `(sin((1 - p)·π/4), sin((1 + p)·π/4))` at the clamped position. -/
noncomputable def constantPower_real (p : ℝ) : ℝ × ℝ :=
  (Real.sin ((1 - clampPan_real p) * (Real.pi / 4)),
    Real.sin ((1 + clampPan_real p) * (Real.pi / 4)))

/-- The left gain is also `cos((1 + p)·π/4)`. -/
theorem constantPower_real_fst (p : ℝ) :
    (constantPower_real p).1 = Real.cos ((1 + clampPan_real p) * (Real.pi / 4)) := by
  rw [constantPower_real, ← Real.sin_pi_div_two_sub]
  ring_nf

/-- **Constant power.** The squares of the two gains add to 1, for every position. -/
theorem constantPower_real_sq_add_sq (p : ℝ) :
    (constantPower_real p).1 ^ 2 + (constantPower_real p).2 ^ 2 = 1 := by
  rw [constantPower_real_fst]
  exact Real.cos_sq_add_sin_sq _

/-- At full left and beyond, the formula gives `(1, 0)`. -/
theorem constantPower_real_left (p : ℝ) (hp : p ≤ -1) : constantPower_real p = (1, 0) := by
  have h : clampPan_real p = -1 := by
    rw [clampPan_real, min_eq_right (by linarith), max_eq_left hp]
  rw [constantPower_real, h, show (1 - -1) * (Real.pi / 4) = Real.pi / 2 by ring]
  simp

/-- At full right and beyond, the formula gives `(0, 1)`. -/
theorem constantPower_real_right (p : ℝ) (hp : 1 ≤ p) : constantPower_real p = (0, 1) := by
  have h : clampPan_real p = 1 := by
    rw [clampPan_real, min_eq_left hp, max_eq_right (by norm_num)]
  rw [constantPower_real, h, show (1 + 1) * (Real.pi / 4) = Real.pi / 2 by ring]
  simp

end conjure_dsp_lib.output_stage

end
