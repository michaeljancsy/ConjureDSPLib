module

public import ConjureDSPLib.MidSide.Basic

/-!
# Crossfade: facts shared by both precisions

1. `eq_of_beq_finite_pos`: in Lean's unpacked float model, a value that compares equal to a
   positive finite one is that one.
2. `abs_roundAt_sub_le_of_generic`: rounding to nearest is no farther from its argument than any
   value on the format's grid; `roundAt_one_sub_error`: so for `0 ≤ F ≤ 1`, rounding `1 - F` is
   within `2^-(p + 1)` of it (`p` the precision).
3. `linMix_error_real`: the rounding-error argument of the linear crossfade, on real numbers.
-/

@[expose] public section

open FloatLib FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq

namespace conjure_dsp_lib.crossfade

/-- A value of Lean's unpacked model that compares equal to a positive finite value is that
value. -/
theorem eq_of_beq_finite_pos (x : Float.Model.UnpackedFloat) (m : ℕ) (e : ℤ) (hm : 0 < m)
    (h : x.beq (.finite .positive m e hm) = true) : x = .finite .positive m e hm := by
  cases x with
  | finite s m' e' hm' =>
    cases s with
    | positive =>
      simp only [Float.Model.UnpackedFloat.beq, Float.Model.UnpackedFloat.compare, beq_iff_eq,
        Option.some.injEq, Ordering.then_eq_eq, Std.compare_eq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | negative => simp [Float.Model.UnpackedFloat.beq, Float.Model.UnpackedFloat.compare] at h
  | infinity s =>
    cases s <;> simp [Float.Model.UnpackedFloat.beq, Float.Model.UnpackedFloat.compare] at h
  | _ => simp [Float.Model.UnpackedFloat.beq, Float.Model.UnpackedFloat.compare] at h

/-- Rounding to nearest is no farther from its argument than any value `g` on the grid. -/
theorem abs_roundAt_sub_le_of_generic (fmt : FloatFormat) (x g : ℝ)
    (hg : genericFormat Numerics.binaryRadix (Model.fexpOf fmt) g) :
    |Model.roundAt fmt x - x| ≤ |g - x| :=
  (round_nearestEven_point (β := Numerics.binaryRadix) (fexp := Model.fexpOf fmt) x).2 g hg

/-- For `0 ≤ F ≤ 1`, rounding `1 - F` to nearest moves it by at most `2^-(p + 1)`, where
`p = fracWidth + 1` is the precision: a whole multiple of `2^-p` is that close, and those from 0
to 1 are on the grid. -/
theorem roundAt_one_sub_error (fmt : FloatFormat) (F : ℝ) (h0 : 0 ≤ F) (h1 : F ≤ 1)
    (he : fmt.minSubnormalExponent ≤ -((fmt.fracWidth + 1 : ℕ) : ℤ)) :
    |Model.roundAt fmt (1 - F) - (1 - F)| ≤ 2 ^ (-((fmt.fracWidth + 1 : ℕ) : ℤ)) / 2 := by
  set p : ℕ := fmt.fracWidth + 1 with hp
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  set k : ℤ := round ((1 - F) * 2 ^ p) with hk
  have hr := abs_sub_round ((1 - F) * 2 ^ p)
  rw [← hk] at hr
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  have hk0 : 0 ≤ k := by
    have h : (0 : ℝ) ≤ (1 - F) * 2 ^ p := mul_nonneg (by linarith) hP.le
    have : (-1 : ℝ) < k := by linarith
    have : (-1 : ℤ) < k := by exact_mod_cast this
    omega
  have hk1 : k ≤ 2 ^ p := by
    have h : (1 - F) * 2 ^ p ≤ 2 ^ p := mul_le_of_le_one_left hP.le (by linarith)
    have : (k : ℝ) < 2 ^ p + 1 := by linarith
    have : k < 2 ^ p + 1 := by exact_mod_cast this
    omega
  have hg := mid_side.genericFormat_int_mul_zpow fmt k (-(p : ℤ))
    (by rw [abs_of_nonneg hk0]; exact hk1) he
  refine (abs_roundAt_sub_le_of_generic fmt (1 - F) _ hg).trans ?_
  have hz : (2 : ℝ) ^ (-(p : ℤ)) = (2 ^ p)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have e : (k : ℝ) * 2 ^ (-(p : ℤ)) - (1 - F) =
      -(((1 - F) * 2 ^ p - k) * 2 ^ (-(p : ℤ))) := by
    rw [hz]; field_simp; ring
  rw [e, abs_neg, abs_mul, abs_of_pos (by rw [hz]; positivity : (0 : ℝ) < 2 ^ (-(p : ℤ)))]
  have := mul_le_mul_of_nonneg_right hr (by rw [hz]; positivity : (0 : ℝ) ≤ 2 ^ (-(p : ℤ)))
  linarith

/-- **The linear crossfade's rounding error, on real numbers.** `F`, `A`, `B` are the position
and the two samples; `w` the rounded weight `1 - F`, within `u·(1 - F)` of it; `p` the rounded
`w·A` and `q` the rounded `F·B`, each within `u·|exact| + η`; and `y` within `u·|p + q| + η` of
`p + q`. Then `y` is within `4u·((1 - F)·|A| + F·|B|) + 4η` of `(1 - F)·A + F·B`. -/
theorem linMix_error_real (u η F A B w p q y : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 16) (hη : 0 ≤ η)
    (h0 : 0 ≤ F) (h1 : F ≤ 1) (hw : |w - (1 - F)| ≤ u * (1 - F))
    (hp : |p - w * A| ≤ u * |w * A| + η) (hq : |q - F * B| ≤ u * |F * B| + η)
    (hy : |y - (p + q)| ≤ u * |p + q| + η) :
    |y - ((1 - F) * A + F * B)| ≤ 4 * u * ((1 - F) * |A| + F * |B|) + 4 * η := by
  have hG : 0 ≤ 1 - F := by linarith
  have ha : 0 ≤ (1 - F) * |A| := by positivity
  have hb : 0 ≤ F * |B| := by positivity
  have eA : |(1 - F) * A| = (1 - F) * |A| := by rw [abs_mul, abs_of_nonneg hG]
  have eB : |F * B| = F * |B| := by rw [abs_mul, abs_of_nonneg h0]
  rw [eB] at hq
  have hwA : |w * A - (1 - F) * A| ≤ u * ((1 - F) * |A|) := by
    rw [← sub_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg A)
  have hexact : |(1 - F) * A + F * B| ≤ (1 - F) * |A| + F * |B| := by
    rw [← eA, ← eB]; exact abs_add_le _ _
  generalize (1 - F) * |A| = a at *
  generalize F * |B| = b at *
  have hwA' : |w * A| ≤ a + u * a := by
    have := abs_sub_abs_le_abs_sub (w * A) ((1 - F) * A)
    linarith
  have h2 := mul_le_mul_of_nonneg_left hwA' hu
  have hsum : |p + q - ((1 - F) * A + F * B)| ≤ u * (a + u * a) + u * a + u * b + 2 * η := by
    have e : p + q - ((1 - F) * A + F * B) =
        ((p - w * A) + (w * A - (1 - F) * A)) + (q - F * B) := by ring
    rw [e]
    have t1 := abs_add_le ((p - w * A) + (w * A - (1 - F) * A)) (q - F * B)
    have t2 := abs_add_le (p - w * A) (w * A - (1 - F) * A)
    linarith
  have hpq : |p + q| ≤ a + b + (u * (a + u * a) + u * a + u * b + 2 * η) := by
    have := abs_sub_abs_le_abs_sub (p + q) ((1 - F) * A + F * B)
    linarith
  have h3 := mul_le_mul_of_nonneg_left hpq hu
  have h4 : |y - ((1 - F) * A + F * B)| ≤
      |y - (p + q)| + |p + q - ((1 - F) * A + F * B)| := abs_sub_le _ _ _
  have ua : 0 ≤ u * a := mul_nonneg hu ha
  have ub : 0 ≤ u * b := mul_nonneg hu hb
  have p1 := mul_le_mul_of_nonneg_right hu1 ua
  have p2 := mul_le_mul_of_nonneg_right hu1 ub
  have p3 := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu ua)
  have p4 := mul_le_mul_of_nonneg_right hu1 hη
  linarith

end conjure_dsp_lib.crossfade

end
