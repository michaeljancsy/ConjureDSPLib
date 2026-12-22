module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The soft clippers in exact arithmetic

The four curves on real numbers, with no rounding. This file proves:

1. The cubic `cubic_real` (`v - v³/3` between -1 and 1, `±2/3` outside) is odd
   (`cubic_real_neg`), never decreases (`cubic_real_monotone`), is continuous
   (`continuous_cubic_real`) and at most `2/3` in size (`abs_cubic_real_le`). It has the slope
   `max 0 (1 - v²)` everywhere (`hasDerivAt_cubic_real`), so slope 1 at 0
   (`hasDerivAt_cubic_real_zero`), and that slope is continuous (`continuous_deriv_cubic_real`).
2. `tanh_real`, `algebraic_real` (`v/√(1 + v²)`) and `arctan_real` (`(2/π)·arctan((π/2)·v)`) are
   odd, strictly increasing, continuous, below 1 in size and have slope 1 at 0.
3. `cubic_real_sin`: for `|A| ≤ 1`, the cubic turns `A·sin θ` into
   `(A - A³/4)·sin θ + (A³/12)·sin 3θ`.
-/

@[expose] public section

namespace conjure_dsp_lib.clip

/-- The cubic soft clipper on real numbers (J. O. Smith III, *Physical Audio Signal Processing*,
eq. 9.5): `-2/3` for `v ≤ -1`, `2/3` for `v ≥ 1`, and `v - v³/3` between. -/
noncomputable def cubic_real (v : ℝ) : ℝ :=
  if v ≤ -1 then -(2 / 3) else if 1 ≤ v then 2 / 3 else v - v ^ 3 / 3

/-- The hyperbolic tangent curve on real numbers. -/
noncomputable def tanh_real (v : ℝ) : ℝ := Real.tanh v

/-- The algebraic curve on real numbers: `v/√(1 + v²)`. -/
noncomputable def algebraic_real (v : ℝ) : ℝ := v / √(1 + v ^ 2)

/-- The scaled arctangent curve on real numbers: `(2/π)·arctan((π/2)·v)`. -/
noncomputable def arctan_real (v : ℝ) : ℝ := 2 / Real.pi * Real.arctan (Real.pi / 2 * v)

/-! ## The cubic -/

/-- For `|v| ≤ 1`, the ends included, the cubic is `v - v³/3`. -/
theorem cubic_real_of_abs_le (v : ℝ) (hv : |v| ≤ 1) : cubic_real v = v - v ^ 3 / 3 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hv
  unfold cubic_real
  split_ifs with h h'
  · rw [le_antisymm h h1]; norm_num
  · rw [le_antisymm h2 h']; norm_num
  · rfl

/-- The cubic is `c - c³/3` for `c` the value `v` limited to between -1 and 1. -/
theorem cubic_real_eq_clamp (v : ℝ) :
    cubic_real v = max (-1) (min 1 v) - max (-1) (min 1 v) ^ 3 / 3 := by
  unfold cubic_real
  split_ifs with h h'
  · rw [max_eq_left ((min_le_right 1 v).trans h)]; norm_num
  · rw [min_eq_left h']; norm_num
  · rw [min_eq_right (not_le.mp h').le, max_eq_right (not_le.mp h).le]

/-- The cubic is odd. -/
theorem cubic_real_neg (v : ℝ) : cubic_real (-v) = -cubic_real v := by
  unfold cubic_real
  split_ifs <;> first | (exfalso; linarith) | ring

/-- The cubic never decreases. -/
theorem cubic_real_monotone : Monotone cubic_real := by
  intro v w hvw
  rw [cubic_real_eq_clamp, cubic_real_eq_clamp]
  have h : max (-1) (min 1 v) ≤ max (-1) (min 1 w) :=
    max_le_max le_rfl (min_le_min le_rfl hvw)
  have ha : -1 ≤ max (-1) (min 1 v) := le_max_left _ _
  have hb : max (-1) (min 1 w) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  generalize max (-1) (min 1 v) = a at *
  generalize max (-1) (min 1 w) = b at *
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3 - (a ^ 2 + a * b + b ^ 2) by nlinarith)]

/-- The cubic is continuous. -/
theorem continuous_cubic_real : Continuous cubic_real := by
  rw [funext cubic_real_eq_clamp]
  fun_prop

/-- The cubic is at most `2/3` in size. -/
theorem abs_cubic_real_le (v : ℝ) : |cubic_real v| ≤ 2 / 3 := by
  have h1 : cubic_real (-1) ≤ cubic_real (max (-1) (min 1 v)) :=
    cubic_real_monotone (le_max_left _ _)
  have h2 : cubic_real (max (-1) (min 1 v)) ≤ cubic_real 1 :=
    cubic_real_monotone (max_le (by norm_num) (min_le_left _ _))
  have e : cubic_real (max (-1) (min 1 v)) = cubic_real v := by
    rw [cubic_real_eq_clamp v, cubic_real_of_abs_le]
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rw [e] at h1 h2
  rw [cubic_real_of_abs_le (-1) (by norm_num)] at h1
  rw [cubic_real_of_abs_le 1 (by norm_num)] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The slope of `v - v³/3` is `1 - v²`. -/
theorem hasDerivAt_sub_cube (v : ℝ) : HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - v ^ 2) v := by
  convert (hasDerivAt_id' v).sub (((hasDerivAt_id' v).pow 3).div_const 3) using 1
  simp

/-- The cubic's slope at 1 is 0. -/
theorem hasDerivAt_cubic_real_one : HasDerivAt cubic_real 0 1 := by
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
  refine HasDerivWithinAt.union ?_ ?_
  · have h := (hasDerivAt_sub_cube 1).hasDerivWithinAt (s := Set.Iic 1)
    norm_num at h
    refine h.congr_of_eventuallyEq ?_ (cubic_real_of_abs_le 1 (by norm_num))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (-1 : ℝ) < 1 by norm_num))] with x h1 h2
    exact cubic_real_of_abs_le x (abs_le.mpr ⟨(Set.mem_Ioi.mp h2).le, h1⟩)
  · refine (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (2 / 3 : ℝ)).congr (fun x hx => ?_) ?_
    · have hx' : (1 : ℝ) ≤ x := hx
      rw [cubic_real, ite_eq_right (by linarith), ite_eq_left hx']
    · rw [cubic_real, ite_eq_right (by norm_num), ite_eq_left le_rfl]

/-- **The cubic's slope** is `max 0 (1 - v²)` at every `v`, the joins at `±1` included. -/
theorem hasDerivAt_cubic_real (v : ℝ) : HasDerivAt cubic_real (max 0 (1 - v ^ 2)) v := by
  -- For `v ≥ 0` first; the rest follows since the cubic is odd.
  have pos : ∀ w : ℝ, 0 ≤ w → HasDerivAt cubic_real (max 0 (1 - w ^ 2)) w := by
    intro w hw
    rcases lt_trichotomy w 1 with h | h | h
    · rw [max_eq_right (by nlinarith)]
      refine (hasDerivAt_sub_cube w).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < w by linarith) h] with x hx
      exact cubic_real_of_abs_le x (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
    · subst h
      simpa using hasDerivAt_cubic_real_one
    · rw [max_eq_left (by nlinarith)]
      refine (hasDerivAt_const w (2 / 3 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with x hx
      have hx' : (1 : ℝ) < x := hx
      rw [cubic_real, ite_eq_right (by linarith), ite_eq_left hx'.le]
  rcases le_total 0 v with h | h
  · exact pos v h
  · have h1 := ((pos (-v) (by linarith)).comp v (hasDerivAt_neg v)).neg
    have e : -(cubic_real ∘ Neg.neg) = cubic_real := by
      funext x; simp [cubic_real_neg]
    rw [e] at h1
    simpa using h1

/-- The cubic has slope 1 at 0. -/
theorem hasDerivAt_cubic_real_zero : HasDerivAt cubic_real 1 0 := by
  simpa using hasDerivAt_cubic_real 0

/-- The cubic's slope is continuous, at `±1` too. -/
theorem continuous_deriv_cubic_real : Continuous (deriv cubic_real) := by
  rw [funext fun v => (hasDerivAt_cubic_real v).deriv]
  fun_prop

/-- **The cubic's harmonics.** For `|A| ≤ 1`, a sine of amplitude `A` comes out as
`(A - A³/4)·sin θ + (A³/12)·sin 3θ`: the fundamental and the third harmonic, and nothing else. -/
theorem cubic_real_sin (A θ : ℝ) (hA : |A| ≤ 1) :
    cubic_real (A * Real.sin θ) =
      (A - A ^ 3 / 4) * Real.sin θ + A ^ 3 / 12 * Real.sin (3 * θ) := by
  rw [cubic_real_of_abs_le, Real.sin_three_mul]
  · ring
  · rw [abs_mul]
    exact (mul_le_mul hA (Real.abs_sin_le_one θ) (abs_nonneg _) zero_le_one).trans (one_mul 1).le

/-! ## The hyperbolic tangent -/

/-- `tanh` is odd. -/
theorem tanh_real_neg (v : ℝ) : tanh_real (-v) = -tanh_real v := Real.tanh_neg v

/-- The slope of `tanh` is `1/cosh²`. -/
theorem hasDerivAt_tanh_real (v : ℝ) : HasDerivAt tanh_real (1 / Real.cosh v ^ 2) v := by
  have hc : Real.cosh v ≠ 0 := (Real.cosh_pos v).ne'
  have h := (Real.hasDerivAt_sinh v).div (Real.hasDerivAt_cosh v) hc
  have e : Real.sinh / Real.cosh = tanh_real := by
    funext x; exact (Real.tanh_eq_sinh_div_cosh x).symm
  rw [e] at h
  convert h using 2
  linarith [Real.cosh_sq v]

/-- `tanh` has slope 1 at 0. -/
theorem hasDerivAt_tanh_real_zero : HasDerivAt tanh_real 1 0 := by
  simpa using hasDerivAt_tanh_real 0

/-- `tanh` is continuous. -/
theorem continuous_tanh_real : Continuous tanh_real :=
  continuous_iff_continuousAt.mpr fun v => (hasDerivAt_tanh_real v).continuousAt

/-- `tanh` always increases. -/
theorem tanh_real_strictMono : StrictMono tanh_real := by
  refine strictMono_of_deriv_pos fun v => ?_
  rw [(hasDerivAt_tanh_real v).deriv]
  have := Real.cosh_pos v
  positivity

/-- `tanh` is below 1 in size. -/
theorem abs_tanh_real_lt_one (v : ℝ) : |tanh_real v| < 1 := Real.abs_tanh_lt_one v

/-! ## The algebraic curve -/

/-- The algebraic curve is odd. -/
theorem algebraic_real_neg (v : ℝ) : algebraic_real (-v) = -algebraic_real v := by
  simp [algebraic_real, neg_div]

/-- The algebraic curve is `tanh` of the inverse hyperbolic sine. -/
theorem algebraic_real_eq_tanh (v : ℝ) : algebraic_real v = tanh_real (Real.arsinh v) :=
  (Real.tanh_arsinh v).symm

/-- The algebraic curve always increases. -/
theorem algebraic_real_strictMono : StrictMono algebraic_real := by
  rw [funext algebraic_real_eq_tanh]
  exact tanh_real_strictMono.comp Real.arsinh_strictMono

/-- The algebraic curve is continuous. -/
theorem continuous_algebraic_real : Continuous algebraic_real := by
  rw [funext algebraic_real_eq_tanh]
  exact continuous_tanh_real.comp Real.continuous_arsinh

/-- The algebraic curve is below 1 in size. -/
theorem abs_algebraic_real_lt_one (v : ℝ) : |algebraic_real v| < 1 := by
  rw [algebraic_real_eq_tanh]; exact abs_tanh_real_lt_one _

/-- The algebraic curve has slope 1 at 0. -/
theorem hasDerivAt_algebraic_real_zero : HasDerivAt algebraic_real 1 0 := by
  rw [funext algebraic_real_eq_tanh]
  have h1 : HasDerivAt tanh_real 1 (Real.arsinh 0) := by
    simpa using hasDerivAt_tanh_real_zero
  have h := h1.comp 0 (Real.hasDerivAt_arsinh 0)
  simpa [Function.comp_def] using h

/-! ## The scaled arctangent -/

/-- The scaled arctangent is odd. -/
theorem arctan_real_neg (v : ℝ) : arctan_real (-v) = -arctan_real v := by
  simp [arctan_real, Real.arctan_neg]

/-- The scaled arctangent always increases. -/
theorem arctan_real_strictMono : StrictMono arctan_real := by
  intro v w h
  have hπ := Real.pi_pos
  exact mul_lt_mul_of_pos_left
    (Real.arctan_strictMono (mul_lt_mul_of_pos_left h (by positivity))) (by positivity)

/-- The scaled arctangent is continuous. -/
theorem continuous_arctan_real : Continuous arctan_real :=
  continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))

/-- The scaled arctangent is below 1 in size. -/
theorem abs_arctan_real_lt_one (v : ℝ) : |arctan_real v| < 1 := by
  have hπ := Real.pi_pos
  have h : |Real.arctan (Real.pi / 2 * v)| < Real.pi / 2 :=
    abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  rw [arctan_real, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
  calc 2 / Real.pi * |Real.arctan (Real.pi / 2 * v)| < 2 / Real.pi * (Real.pi / 2) :=
        mul_lt_mul_of_pos_left h (by positivity)
    _ = 1 := by field_simp

/-- The scaled arctangent has slope 1 at 0. -/
theorem hasDerivAt_arctan_real_zero : HasDerivAt arctan_real 1 0 := by
  have hπ := Real.pi_pos.ne'
  have h := (((hasDerivAt_id' (0 : ℝ)).const_mul (Real.pi / 2)).arctan).const_mul (2 / Real.pi)
  convert h using 1
  · rfl
  · rw [mul_zero, mul_one]
    field_simp
    norm_num

end conjure_dsp_lib.clip

end
