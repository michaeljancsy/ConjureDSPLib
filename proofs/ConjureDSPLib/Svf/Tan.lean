module

public import ConjureDSPLib.Svf.Near
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# How far `tan` spreads a rounding error in its argument

`near_tan`: below a top angle `W < π/2` with `2W ≤ κ·sin(2W)`, a factor `rⁿ` in the argument becomes
at most `r^(κ·n)` in the tangent.
-/

@[expose] public section

namespace conjure_dsp_lib.svf

/-- For `0 < t ≤ W ≤ π/2` and `2W ≤ κ·sin(2W)`: `2t ≤ κ·sin(2t)`, since `sin` is concave on
`[0, π]`. -/
theorem two_mul_le_sin {t W κ : ℝ} (ht : 0 < t) (htW : t ≤ W) (hW : W ≤ Real.pi / 2)
    (hκ : 0 ≤ κ) (h : 2 * W ≤ κ * Real.sin (2 * W)) : 2 * t ≤ κ * Real.sin (2 * t) := by
  have hW0 : 0 < W := ht.trans_le htW
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show 2 * W ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_refl _, Real.pi_pos.le⟩)
    (show 0 ≤ t / W by positivity)
    (show 0 ≤ 1 - t / W by rw [sub_nonneg, div_le_one hW0]; exact htW) (by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero] at hc
  have e : t / W * (2 * W) = 2 * t := by field_simp
  rw [e] at hc
  calc 2 * t = t / W * (2 * W) := e.symm
    _ ≤ t / W * (κ * Real.sin (2 * W)) := by gcongr
    _ = κ * (t / W * Real.sin (2 * W)) := by ring
    _ ≤ κ * Real.sin (2 * t) := by gcongr

/-- `tan x ≤ tan w·(x/w)^κ` for `0 < w ≤ x ≤ W`, with `W < π/2` and `2W ≤ κ·sin(2W)`. -/
theorem tan_le_mul_pow {w x W : ℝ} {κ : ℕ} (hw : 0 < w) (hwx : w ≤ x) (hx : x ≤ W)
    (hW : W < Real.pi / 2) (h : 2 * W ≤ κ * Real.sin (2 * W)) :
    Real.tan x ≤ Real.tan w * (x / w) ^ κ := by
  have hx0 : 0 < x := hw.trans_le hwx
  have hs : ∀ t ∈ Set.Icc w x, 0 < Real.sin t ∧ 0 < Real.cos t ∧ 0 < t := by
    intro t ht
    have : 0 < t := hw.trans_le ht.1
    have : t < Real.pi / 2 := (ht.2.trans hx).trans_lt hW
    exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]),
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, by linarith⟩
  let F : ℝ → ℝ := fun t => κ * Real.log t - (Real.log (Real.sin t) - Real.log (Real.cos t))
  have hd : ∀ t ∈ Set.Icc w x, HasDerivAt F
      (κ * t⁻¹ - (Real.cos t / Real.sin t - -Real.sin t / Real.cos t)) t := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hs t ht
    exact ((Real.hasDerivAt_log h3.ne').const_mul _).sub
      (((Real.hasDerivAt_sin t).log h1.ne').sub ((Real.hasDerivAt_cos t).log h2.ne'))
  have hm : MonotoneOn F (Set.Icc w x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc w x)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => ((hd t (interior_subset ht)).differentiableAt).differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    obtain ⟨h1, h2, h3⟩ := hs t ht'
    rw [(hd t ht').deriv]
    have k := two_mul_le_sin h3 (ht'.2.trans hx) hW.le (Nat.cast_nonneg κ) h
    rw [Real.sin_two_mul] at k
    have e : κ * t⁻¹ - (Real.cos t / Real.sin t - -Real.sin t / Real.cos t) =
        (κ * (Real.sin t * Real.cos t) - (Real.sin t ^ 2 + Real.cos t ^ 2) * t) /
          (t * (Real.sin t * Real.cos t)) := by field_simp; ring
    rw [e, Real.sin_sq_add_cos_sq]
    apply div_nonneg _ (by positivity)
    linarith
  have hF := hm ⟨le_refl w, hwx⟩ ⟨hwx, le_refl x⟩ hwx
  obtain ⟨a1, a2, -⟩ := hs w ⟨le_refl w, hwx⟩
  obtain ⟨b1, b2, -⟩ := hs x ⟨hwx, le_refl x⟩
  have tw : 0 < Real.tan w := by rw [Real.tan_eq_sin_div_cos]; positivity
  have tx : 0 < Real.tan x := by rw [Real.tan_eq_sin_div_cos]; positivity
  rw [← Real.log_le_log_iff tx (by positivity), Real.log_mul tw.ne' (by positivity),
    Real.log_pow, Real.log_div hx0.ne' hw.ne', Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    Real.log_div b1.ne' b2.ne', Real.log_div a1.ne' a2.ne']
  simp only [F] at hF
  linarith

/-- **Tangents of near angles are near.** For angles up to `W < π/2` with `2W ≤ κ·sin(2W)`, a factor
`rⁿ` between the angles is at most `r^(κ·n)` between their tangents. -/
theorem near_tan {r x w W : ℝ} {n κ : ℕ} (hr : 1 ≤ r) (h : Near r n x w) (hx : x ≤ W)
    (hw : w ≤ W) (hW : W < Real.pi / 2) (hκ : 2 * W ≤ κ * Real.sin (2 * W)) :
    Near r (κ * n) (Real.tan x) (Real.tan w) := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ W → b ≤ W → b ≤ a * r ^ n →
      Real.tan b ≤ Real.tan a * r ^ (κ * n) := by
    intro a b ha hb haW hbW hab
    have ta : 0 < Real.tan a := Real.tan_pos_of_pos_of_lt_pi_div_two ha (haW.trans_lt hW)
    have h1 : 1 ≤ r ^ (κ * n) := one_le_pow₀ hr
    rcases le_total b a with hba | hba
    · have := Real.strictMonoOn_tan.monotoneOn
        (show b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [Real.pi_pos], hbW.trans_lt hW⟩)
        (show a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
          ⟨by linarith [Real.pi_pos], haW.trans_lt hW⟩) hba
      nlinarith
    · refine (tan_le_mul_pow ha hba hbW hW hκ).trans ?_
      have : b / a ≤ r ^ n := by rw [div_le_iff₀ ha]; linarith
      rw [mul_comm κ n, pow_mul]
      gcongr
  exact ⟨Real.tan_pos_of_pos_of_lt_pi_div_two h.pos_left (hx.trans_lt hW),
    Real.tan_pos_of_pos_of_lt_pi_div_two h.pos_right (hw.trans_lt hW),
    key w x h.pos_right h.pos_left hw hx h.le, key x w h.pos_left h.pos_right hx hw h.ge⟩

end conjure_dsp_lib.svf

end
