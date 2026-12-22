module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# Inequalities for the magnitude-matched biquads

Real and complex numbers only. For a frequency `x` in `(0, π)`, a damping ratio `ζ > 0` and
`c = matchedC_real x ζ` (`cos(√(1 - ζ²)·x)` for `ζ ≤ 1`, `cosh(√(ζ² - 1)·x)` for `ζ > 1`), this
file proves:

1. `matchedGap_real_nonneg`: `cosh(ζx) - 1 + cos x - c ≥ 0`; `matched_cosh_mul_cos_le`:
   `cosh(ζx)·cos x ≤ c`. Both sides' differences solve `F'' + (1 - ζ²)·F = g` with `g ≥ 0` and
   start from 0 with slope 0 (`matched_nonneg_of_ode`). Helpers: `matchedC_real_ode`,
   `matched_kernel`.
2. `matched_lowPass_real_le`: the inequality behind the low-pass's `B1 ≥ 0`. In sines it is
   `matched_sin_mul_le`, proved factor by factor (`matched_factor_le`) in Euler's product.
-/

@[expose] public section

namespace conjure_dsp_lib.biquad

open Filter Topology

/-- **A comparison principle**: if `F'' + κ·F ≥ 0` on `[0, X]` and `F(0) = F'(0) = 0`, then
`F(X) ≥ 0`, given a `k ≥ 0` on `[0, X]` with `k'' = -κ·k`, `k(0) = 0` and `k'(0) > 0`. -/
theorem matched_nonneg_of_ode {κ p X : ℝ} {F F' F'' k k' : ℝ → ℝ} (hX : 0 ≤ X) (hp : 0 < p)
    (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hF0 : F 0 = 0) (hF0' : F' 0 = 0)
    (hk : ∀ x, HasDerivAt k (k' x) x) (hk' : ∀ x, HasDerivAt k' (-κ * k x) x)
    (hk0 : k 0 = 0) (hkp : k' 0 = p) (hkn : ∀ x ∈ Set.Icc 0 X, 0 ≤ k x)
    (hg : ∀ x ∈ Set.Icc 0 X, 0 ≤ F'' x + κ * F x) : 0 ≤ F X := by
  have hd : ∀ x, HasDerivAt (fun s => F' s * k (X - s) + F s * k' (X - s))
      ((F'' x + κ * F x) * k (X - x)) x := by
    intro x
    have hs : HasDerivAt (fun s : ℝ => X - s) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub X
    have h1 := (hk (X - x)).comp x hs
    have h2 := (hk' (X - x)).comp x hs
    refine (((hF' x).mul h1).add ((hF x).mul h2)).congr_deriv ?_
    simp only [Function.comp_apply]; ring
  have hm : MonotoneOn (fun s => F' s * k (X - s) + F s * k' (X - s)) (Set.Icc 0 X) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 X)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).deriv]
    exact mul_nonneg (hg x ⟨hx.1.le, hx.2.le⟩) (hkn _ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have h := hm ⟨le_rfl, hX⟩ ⟨hX, le_rfl⟩ hX
  simp only [hF0, hF0', sub_self, hk0, hkp, zero_mul, mul_zero, add_zero, zero_add] at h
  exact nonneg_of_mul_nonneg_left h hp

/-- `cos(√(1 - ζ²)·x)` for `ζ ≤ 1` and `cosh(√(ζ² - 1)·x)` for `ζ > 1`: `a1 = -2·e^(-ζx)` times
this. -/
noncomputable def matchedC_real (x ζ : ℝ) : ℝ :=
  if ζ ≤ 1 then Real.cos (Real.sqrt (1 - ζ * ζ) * x) else Real.cosh (Real.sqrt (ζ * ζ - 1) * x)

/-- `matchedC_real` and its derivative solve `c'' = -(1 - ζ²)·c`, with `c(0) = 1`, `c'(0) = 0`. -/
theorem matchedC_real_ode (ζ : ℝ) (hζ : 0 < ζ) : ∃ c' : ℝ → ℝ, c' 0 = 0 ∧
    (∀ x, HasDerivAt (fun x => matchedC_real x ζ) (c' x) x) ∧
    ∀ x, HasDerivAt c' (-(1 - ζ * ζ) * matchedC_real x ζ) x := by
  have hl : ∀ r x : ℝ, HasDerivAt (fun x => r * x) r x := fun r x => by
    simpa using (hasDerivAt_id x).const_mul r
  by_cases h : ζ ≤ 1
  · have hr : Real.sqrt (1 - ζ * ζ) ^ 2 = 1 - ζ * ζ := Real.sq_sqrt (by nlinarith)
    simp only [matchedC_real, ite_eq_left h]
    generalize Real.sqrt (1 - ζ * ζ) = r at hr
    refine ⟨fun x => -(Real.sin (r * x) * r), by simp, fun x => ?_, fun x => ?_⟩
    · exact ((hl r x).cos).congr_deriv (by ring)
    · refine ((hl r x).sin.mul_const r).neg.congr_deriv ?_
      rw [← hr]; ring
  · have hr : Real.sqrt (ζ * ζ - 1) ^ 2 = ζ * ζ - 1 := Real.sq_sqrt (by nlinarith)
    simp only [matchedC_real, ite_eq_right h]
    generalize Real.sqrt (ζ * ζ - 1) = r at hr
    refine ⟨fun x => Real.sinh (r * x) * r, by simp, fun x => ?_, fun x => ?_⟩
    · exact ((hl r x).cosh).congr_deriv (by ring)
    · refine ((hl r x).sinh.mul_const r).congr_deriv ?_
      rw [show -(1 - ζ * ζ) = ζ * ζ - 1 by ring, ← hr]; ring

/-- The comparison function: for `ζ > 0` and `X < π`, a `k ≥ 0` on `[0, X]` with
`k'' = -(1 - ζ²)·k`, `k(0) = 0` and `k'(0) > 0`. -/
theorem matched_kernel (ζ X : ℝ) (hζ : 0 < ζ) (hX : X < Real.pi) : ∃ (k k' : ℝ → ℝ) (p : ℝ),
    0 < p ∧ (∀ x, HasDerivAt k (k' x) x) ∧ (∀ x, HasDerivAt k' (-(1 - ζ * ζ) * k x) x) ∧
      k 0 = 0 ∧ k' 0 = p ∧ ∀ x ∈ Set.Icc 0 X, 0 ≤ k x := by
  have hl : ∀ r x : ℝ, HasDerivAt (fun x => r * x) r x := fun r x => by
    simpa using (hasDerivAt_id x).const_mul r
  rcases lt_trichotomy ζ 1 with h | h | h
  · have hpos : 0 < 1 - ζ * ζ := by nlinarith
    have hr : Real.sqrt (1 - ζ * ζ) ^ 2 = 1 - ζ * ζ := Real.sq_sqrt hpos.le
    have hr0 := Real.sqrt_pos.mpr hpos
    have hr1 : Real.sqrt (1 - ζ * ζ) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    generalize Real.sqrt (1 - ζ * ζ) = r at hr hr0 hr1
    refine ⟨fun x => Real.sin (r * x), fun x => Real.cos (r * x) * r, r, hr0,
      fun x => (hl r x).sin, fun x => ?_, by simp, by simp, fun x hx => ?_⟩
    · refine ((hl r x).cos.mul_const r).congr_deriv ?_
      rw [← hr]; ring
    · exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hr0.le hx.1)
        (by nlinarith [hx.1, hx.2])
  · subst h
    exact ⟨fun x => x, fun _ => 1, 1, one_pos, fun x => hasDerivAt_id x,
      fun x => (hasDerivAt_const x (1 : ℝ)).congr_deriv (by ring), rfl, rfl, fun x hx => hx.1⟩
  · have hpos : 0 < ζ * ζ - 1 := by nlinarith
    have hr : Real.sqrt (ζ * ζ - 1) ^ 2 = ζ * ζ - 1 := Real.sq_sqrt hpos.le
    have hr0 := Real.sqrt_pos.mpr hpos
    generalize Real.sqrt (ζ * ζ - 1) = r at hr hr0
    refine ⟨fun x => Real.sinh (r * x), fun x => Real.cosh (r * x) * r, r, hr0,
      fun x => (hl r x).sinh, fun x => ?_, by simp, by simp, fun x hx => ?_⟩
    · refine ((hl r x).cosh.mul_const r).congr_deriv ?_
      rw [show -(1 - ζ * ζ) = ζ * ζ - 1 by ring, ← hr]; ring
    · exact Real.sinh_nonneg_iff.mpr (mul_nonneg hr0.le hx.1)

/-- `cosh(ζx) - 1 + cos x - c ≥ 0`, for `ζ > 0` and `0 ≤ x < π`. -/
theorem matchedGap_real_nonneg (x ζ : ℝ) (h0 : 0 ≤ x) (hπ : x < Real.pi) (hζ : 0 < ζ) :
    0 ≤ Real.cosh (ζ * x) - 1 + Real.cos x - matchedC_real x ζ := by
  obtain ⟨c', c0, hc, hc'⟩ := matchedC_real_ode ζ hζ
  obtain ⟨k, k', p, hp, hk, hk', hk0, hkp, hkn⟩ := matched_kernel ζ x hζ hπ
  have hl : ∀ x : ℝ, HasDerivAt (fun x => ζ * x) ζ x := fun x => by
    simpa using (hasDerivAt_id x).const_mul ζ
  refine matched_nonneg_of_ode (κ := 1 - ζ * ζ) (p := p) (k := k) (k' := k')
    (F := fun x => Real.cosh (ζ * x) - 1 + Real.cos x - matchedC_real x ζ)
    (F' := fun x => Real.sinh (ζ * x) * ζ + -Real.sin x - c' x)
    (F'' := fun x => Real.cosh (ζ * x) * ζ * ζ + -Real.cos x -
      -(1 - ζ * ζ) * matchedC_real x ζ) h0 hp
    (fun x => (((hl x).cosh.sub_const 1).add (Real.hasDerivAt_cos x)).sub (hc x))
    (fun x => (((hl x).sinh.mul_const ζ).add (Real.hasDerivAt_sin x).neg).sub (hc' x))
    (by simp [matchedC_real]) (by simp [c0]) hk hk' hk0 hkp hkn fun x _ => ?_
  have h1 := Real.one_le_cosh (ζ * x)
  have h2 := Real.cos_le_one x
  nlinarith [mul_nonneg (mul_self_nonneg ζ) (sub_nonneg.mpr h2)]

/-- `cosh(ζx)·cos x ≤ c`, for `ζ > 0` and `0 ≤ x < π`. -/
theorem matched_cosh_mul_cos_le (x ζ : ℝ) (h0 : 0 ≤ x) (hπ : x < Real.pi) (hζ : 0 < ζ) :
    Real.cosh (ζ * x) * Real.cos x ≤ matchedC_real x ζ := by
  obtain ⟨c', c0, hc, hc'⟩ := matchedC_real_ode ζ hζ
  obtain ⟨k, k', p, hp, hk, hk', hk0, hkp, hkn⟩ := matched_kernel ζ x hζ hπ
  have hl : ∀ x : ℝ, HasDerivAt (fun x => ζ * x) ζ x := fun x => by
    simpa using (hasDerivAt_id x).const_mul ζ
  rw [← sub_nonneg]
  refine matched_nonneg_of_ode (κ := 1 - ζ * ζ) (p := p) (k := k) (k' := k')
    (F := fun x => matchedC_real x ζ - Real.cosh (ζ * x) * Real.cos x)
    (F' := fun x => c' x - (Real.sinh (ζ * x) * ζ * Real.cos x +
      Real.cosh (ζ * x) * -Real.sin x))
    (F'' := fun x => -(1 - ζ * ζ) * matchedC_real x ζ -
      ((Real.cosh (ζ * x) * ζ * ζ * Real.cos x + Real.sinh (ζ * x) * ζ * -Real.sin x) +
        (Real.sinh (ζ * x) * ζ * -Real.sin x + Real.cosh (ζ * x) * -Real.cos x))) h0 hp
    (fun x => (hc x).sub ((hl x).cosh.mul (Real.hasDerivAt_cos x)))
    (fun x => (hc' x).sub ((((hl x).sinh.mul_const ζ).mul (Real.hasDerivAt_cos x)).add
      ((hl x).cosh.mul (Real.hasDerivAt_sin x).neg)))
    (by simp [matchedC_real]) (by simp [c0]) hk hk' hk0 hkp hkn fun y hy => ?_
  have h1 : 0 ≤ Real.sinh (ζ * y) := Real.sinh_nonneg_iff.mpr (mul_nonneg hζ.le hy.1)
  have h2 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2])
  have h3 := mul_nonneg (mul_nonneg hζ.le h1) h2
  linarith

/-! ## The low-pass's `B1`, by Euler's product for the sine -/

/-- One factor of the products in `matched_sin_mul_le`, squared, with `u = ν²/n²` and
`Z = 4ζ²`. -/
theorem matched_factor_le (u Z : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1 / 4) (hZ : 0 ≤ Z) :
    ((1 - 4 * u) * ((1 - u) ^ 2 + u * Z)) ^ 2 ≤
      ((1 - 4 * u + u * (1 - u) * Z) ^ 2 + 4 * u ^ 2 * Z) * (1 - u) ^ 2 := by
  have hL : 0 ≤ u * Z := mul_nonneg h0 hZ
  have hc : 0 ≤ 1 - 4 * u := by linarith
  have hy : 0 ≤ 1 - u := by linarith
  have e : ((1 - 4 * u + u * (1 - u) * Z) ^ 2 + 4 * u ^ 2 * Z) * (1 - u) ^ 2 -
      ((1 - 4 * u) * ((1 - u) ^ 2 + u * Z)) ^ 2 =
      ((1 - 4 * u) * (1 - u)) ^ 2 * (u * (2 - u)) +
      2 * (1 - u) ^ 2 * (u * Z) * ((1 - 4 * u) * (3 * u) + 2 * u) +
      (u * Z) ^ 2 * (((1 - u) ^ 2 + (1 - 4 * u)) * (2 * u + u ^ 2)) := by ring
  have h2 : 0 ≤ u * (2 - u) := mul_nonneg h0 (by linarith)
  rw [← sub_nonneg, e]
  positivity

/-- **The low-pass inequality**, in sines: for `0 < ν ≤ 1/2`, `ζ ≥ 0`, and `z1`, `z2` with
`z1·z2 = -ν²` and `z1 + z2 = -2jζν`. -/
theorem matched_sin_mul_le (z1 z2 : ℂ) (ν ζ : ℝ) (h0 : 0 < ν) (h1 : ν ≤ 1 / 2) (hζ : 0 ≤ ζ)
    (hm : z1 * z2 = -(ν : ℂ) ^ 2) (ha : z1 + z2 = -(2 * ζ * ν * Complex.I)) :
    ‖Complex.sin (Real.pi * z1) * Complex.sin (Real.pi * z2)‖ * Real.cos (Real.pi * ν) *
        (2 * ζ) ≤
      ‖Complex.sin (Real.pi * (z1 + ν)) * Complex.sin (Real.pi * (z2 + ν))‖ := by
  have hπ := Real.pi_pos
  have T := Complex.tendsto_euler_sin_prod
  have T1 := ((((T z1).mul (T z2)).norm.mul (Real.tendsto_euler_sin_prod (2 * ν))).mul_const
    (2 * ζ))
  have T2 := ((((T (z1 + ν)).mul (T (z2 + ν))).norm.mul (Real.tendsto_euler_sin_prod ν)).const_mul
    2)
  have key := le_of_tendsto_of_tendsto' T1 T2 fun n => ?_
  · have hs : 0 < Real.sin (Real.pi * ν) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    rw [show Real.pi * (2 * ν) = 2 * (Real.pi * ν) by ring, Real.sin_two_mul] at key
    refine le_of_mul_le_mul_right ?_ (mul_pos two_pos hs)
    linarith
  · -- the partial products, factor by factor
    have hu : ∀ j : ℕ, 0 ≤ ν ^ 2 / ((j : ℝ) + 1) ^ 2 ∧ ν ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ 1 / 4 := by
      intro j
      have hj : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
        have : (0 : ℝ) ≤ j := j.cast_nonneg
        nlinarith
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have f1 : ∀ j : ℕ, (1 - z1 ^ 2 / ((j : ℂ) + 1) ^ 2) * (1 - z2 ^ 2 / ((j : ℂ) + 1) ^ 2) =
        (((1 - ν ^ 2 / ((j : ℝ) + 1) ^ 2) ^ 2 + ν ^ 2 / ((j : ℝ) + 1) ^ 2 * (4 * ζ ^ 2) : ℝ) :
          ℂ) := by
      intro j
      have hj : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
      push_cast
      field_simp
      linear_combination (-((j : ℂ) + 1) ^ 2 * (z1 + z2 - 2 * ζ * ν * Complex.I)) * ha +
        (z1 * z2 - ν ^ 2 + 2 * ((j : ℂ) + 1) ^ 2) * hm -
        (4 * ζ ^ 2 * ν ^ 2 * ((j : ℂ) + 1) ^ 2) * Complex.I_sq
    have f2 : ∀ j : ℕ, (1 - (z1 + ν) ^ 2 / ((j : ℂ) + 1) ^ 2) *
        (1 - (z2 + ν) ^ 2 / ((j : ℂ) + 1) ^ 2) =
        ((1 - 4 * (ν ^ 2 / ((j : ℝ) + 1) ^ 2) + ν ^ 2 / ((j : ℝ) + 1) ^ 2 *
          (1 - ν ^ 2 / ((j : ℝ) + 1) ^ 2) * (4 * ζ ^ 2) : ℝ) : ℂ) +
          ((4 * ζ * (ν ^ 2 / ((j : ℝ) + 1) ^ 2) : ℝ) : ℂ) * Complex.I := by
      intro j
      have hj : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast j.succ_ne_zero
      have hp : (z1 + ν) * (z2 + ν) = -(2 * ζ * ν ^ 2 * Complex.I) := by
        linear_combination hm + ν * ha
      have hq : (z1 + ν) ^ 2 + (z2 + ν) ^ 2 = -(4 * ζ ^ 2 * ν ^ 2) + 4 * ν ^ 2 -
          4 * ζ * ν ^ 2 * Complex.I := by
        linear_combination (z1 + z2 - 2 * ζ * ν * Complex.I + 2 * ν) * ha - 2 * hm +
          (4 * ζ ^ 2 * ν ^ 2) * Complex.I_sq
      push_cast
      field_simp
      linear_combination (-((j : ℂ) + 1) ^ 2) * hq +
        ((z1 + ν) * (z2 + ν) - 2 * ζ * ν ^ 2 * Complex.I) * hp +
        (4 * ζ ^ 2 * ν ^ 4) * Complex.I_sq
    have e1 : (Real.pi * z1 * ∏ j ∈ Finset.range n, (1 - z1 ^ 2 / ((j : ℂ) + 1) ^ 2)) *
        (Real.pi * z2 * ∏ j ∈ Finset.range n, (1 - z2 ^ 2 / ((j : ℂ) + 1) ^ 2)) =
        ((-(Real.pi ^ 2 * ν ^ 2) * ∏ j ∈ Finset.range n, ((1 - ν ^ 2 / ((j : ℝ) + 1) ^ 2) ^ 2 +
          ν ^ 2 / ((j : ℝ) + 1) ^ 2 * (4 * ζ ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_prod, ← Finset.prod_congr rfl fun j _ => f1 j,
        Finset.prod_mul_distrib]
      push_cast
      linear_combination (Real.pi ^ 2 * (∏ j ∈ Finset.range n, (1 - z1 ^ 2 / ((j : ℂ) + 1) ^ 2)) *
        ∏ j ∈ Finset.range n, (1 - z2 ^ 2 / ((j : ℂ) + 1) ^ 2)) * hm
    have e2 : ‖(Real.pi * (z1 + ν) * ∏ j ∈ Finset.range n,
          (1 - (z1 + ν) ^ 2 / ((j : ℂ) + 1) ^ 2)) *
        (Real.pi * (z2 + ν) * ∏ j ∈ Finset.range n, (1 - (z2 + ν) ^ 2 / ((j : ℂ) + 1) ^ 2))‖ =
        Real.pi ^ 2 * (2 * ζ * ν ^ 2) * ∏ j ∈ Finset.range n,
          ‖(1 - (z1 + ν) ^ 2 / ((j : ℂ) + 1) ^ 2) * (1 - (z2 + ν) ^ 2 / ((j : ℂ) + 1) ^ 2)‖ := by
      rw [← norm_prod, Finset.prod_mul_distrib, ← abs_of_nonneg
        (show 0 ≤ Real.pi ^ 2 * (2 * ζ * ν ^ 2) by positivity), ← Real.norm_eq_abs,
        ← norm_neg (Real.pi ^ 2 * (2 * ζ * ν ^ 2) : ℝ), ← Complex.norm_real,
        ← mul_one ‖((-(Real.pi ^ 2 * (2 * ζ * ν ^ 2)) : ℝ) : ℂ)‖, ← Complex.norm_I, ← norm_mul,
        ← norm_mul]
      congr 1
      push_cast
      linear_combination (Real.pi ^ 2 *
        (∏ j ∈ Finset.range n, (1 - (z1 + ν) ^ 2 / ((j : ℂ) + 1) ^ 2)) *
        ∏ j ∈ Finset.range n, (1 - (z2 + ν) ^ 2 / ((j : ℂ) + 1) ^ 2)) * (hm + ν * ha)
    have hN : 0 ≤ ∏ j ∈ Finset.range n, ((1 - ν ^ 2 / ((j : ℝ) + 1) ^ 2) ^ 2 +
        ν ^ 2 / ((j : ℝ) + 1) ^ 2 * (4 * ζ ^ 2)) :=
      Finset.prod_nonneg fun j _ => add_nonneg (sq_nonneg _)
        (mul_nonneg (hu j).1 (by positivity))
    have hle : (∏ j ∈ Finset.range n, (1 - (2 * ν) ^ 2 / ((j : ℝ) + 1) ^ 2)) *
        ∏ j ∈ Finset.range n, ((1 - ν ^ 2 / ((j : ℝ) + 1) ^ 2) ^ 2 +
          ν ^ 2 / ((j : ℝ) + 1) ^ 2 * (4 * ζ ^ 2)) ≤
        (∏ j ∈ Finset.range n,
          ‖(1 - (z1 + ν) ^ 2 / ((j : ℂ) + 1) ^ 2) * (1 - (z2 + ν) ^ 2 / ((j : ℂ) + 1) ^ 2)‖) *
          ∏ j ∈ Finset.range n, (1 - ν ^ 2 / ((j : ℝ) + 1) ^ 2) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun j _ => ?_) fun j _ => ?_
      · obtain ⟨a, b⟩ := hu j
        rw [show (2 * ν) ^ 2 / ((j : ℝ) + 1) ^ 2 = 4 * (ν ^ 2 / ((j : ℝ) + 1) ^ 2) by ring]
        exact mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (mul_nonneg a (by positivity)))
      · obtain ⟨a, b⟩ := hu j
        rw [f2 j, show (2 * ν) ^ 2 / ((j : ℝ) + 1) ^ 2 = 4 * (ν ^ 2 / ((j : ℝ) + 1) ^ 2) by ring]
        generalize ν ^ 2 / ((j : ℝ) + 1) ^ 2 = u at a b
        have hf := matched_factor_le u (4 * ζ ^ 2) a b (by positivity)
        refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (by linarith))
        rw [mul_pow _ (1 - u), Complex.sq_norm, Complex.normSq_add_mul_I]
        linarith
    rw [e1, e2, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hN,
      abs_of_nonneg (by positivity)]
    have hc : 0 ≤ 4 * Real.pi ^ 3 * ν ^ 3 * ζ := by positivity
    linarith [mul_le_mul_of_nonneg_left hle hc]

/-- **The low-pass inequality**: for `0 < x ≤ π` and `ζ ≥ 0`, with `c = matchedC_real x ζ`. -/
theorem matched_lowPass_real_le (x ζ : ℝ) (h0 : 0 < x) (hπ : x ≤ Real.pi) (hζ : 0 ≤ ζ) :
    (Real.cosh (ζ * x) - matchedC_real x ζ) ^ 2 * Real.cos (x / 2) ^ 2 * (2 * ζ) ^ 2 ≤
      (matchedC_real x ζ - Real.cos x * Real.cosh (ζ * x)) ^ 2 +
        (Real.sin x * Real.sinh (ζ * x)) ^ 2 := by
  have hp := Real.pi_pos
  obtain ⟨σ, hσ, hC⟩ : ∃ σ : ℂ, σ ^ 2 = 1 - ζ ^ 2 ∧
      Complex.cos (σ * x) = (matchedC_real x ζ : ℂ) := by
    by_cases h : ζ ≤ 1
    · refine ⟨(Real.sqrt (1 - ζ * ζ) : ℂ), ?_, ?_⟩
      · rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]; push_cast; ring
      · rw [matchedC_real, ite_eq_left h]; push_cast; rfl
    · refine ⟨(Real.sqrt (ζ * ζ - 1) : ℂ) * Complex.I, ?_, ?_⟩
      · rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith)]
        push_cast; ring
      · rw [matchedC_real, ite_eq_right h, mul_right_comm, Complex.cos_mul_I]; push_cast; rfl
  have hπ' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have key := matched_sin_mul_le ((x / (2 * Real.pi) : ℝ) * (σ - ζ * Complex.I))
    ((x / (2 * Real.pi) : ℝ) * (-σ - ζ * Complex.I)) (x / (2 * Real.pi)) ζ (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith) hζ
    (by linear_combination (-((x / (2 * Real.pi) : ℝ) : ℂ) ^ 2) * hσ +
          (((x / (2 * Real.pi) : ℝ) : ℂ) ^ 2 * ζ ^ 2) * Complex.I_sq) (by ring)
  have hs : ∀ a b : ℂ, Complex.sin a * Complex.sin b =
      (Complex.cos (a - b) - Complex.cos (a + b)) / 2 := fun a b => by
    rw [Complex.cos_sub, Complex.cos_add]; ring
  rw [hs, hs] at key
  have e1 : (Real.pi : ℂ) * ((x / (2 * Real.pi) : ℝ) * (σ - ζ * Complex.I)) -
      Real.pi * ((x / (2 * Real.pi) : ℝ) * (-σ - ζ * Complex.I)) = σ * x := by
    push_cast; field_simp; ring
  have e2 : (Real.pi : ℂ) * ((x / (2 * Real.pi) : ℝ) * (σ - ζ * Complex.I)) +
      Real.pi * ((x / (2 * Real.pi) : ℝ) * (-σ - ζ * Complex.I)) =
      -(((ζ * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; field_simp; ring
  have e3 : (Real.pi : ℂ) * ((x / (2 * Real.pi) : ℝ) * (σ - ζ * Complex.I) +
        (x / (2 * Real.pi) : ℝ)) -
      Real.pi * ((x / (2 * Real.pi) : ℝ) * (-σ - ζ * Complex.I) + (x / (2 * Real.pi) : ℝ)) =
      σ * x := by
    push_cast; field_simp; ring
  have e4 : (Real.pi : ℂ) * ((x / (2 * Real.pi) : ℝ) * (σ - ζ * Complex.I) +
        (x / (2 * Real.pi) : ℝ)) +
      Real.pi * ((x / (2 * Real.pi) : ℝ) * (-σ - ζ * Complex.I) + (x / (2 * Real.pi) : ℝ)) =
      (x : ℂ) - ((ζ * x : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp; ring
  rw [e1, e2, e3, e4, hC, Complex.cos_neg, Complex.cos_mul_I, Complex.cos_sub, Complex.cos_mul_I,
    Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, norm_div, norm_div, Complex.norm_ofNat,
    show Real.pi * (x / (2 * Real.pi)) = x / 2 by field_simp, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at key
  have key' : |matchedC_real x ζ - Real.cosh (ζ * x)| * Real.cos (x / 2) * (2 * ζ) ≤
      ‖(matchedC_real x ζ : ℂ) - ((Real.cos x : ℝ) * (Real.cosh (ζ * x) : ℝ) +
        (Real.sin x : ℝ) * ((Real.sinh (ζ * x) : ℝ) * Complex.I))‖ := by linarith
  have hc : 0 ≤ Real.cos (x / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (abs_nonneg _) hc) (by positivity)) key' 2
  rw [show (matchedC_real x ζ : ℂ) - ((Real.cos x : ℝ) * (Real.cosh (ζ * x) : ℝ) +
      (Real.sin x : ℝ) * ((Real.sinh (ζ * x) : ℝ) * Complex.I)) =
      ((matchedC_real x ζ - Real.cos x * Real.cosh (ζ * x) : ℝ) : ℂ) +
        ((-(Real.sin x * Real.sinh (ζ * x)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sq_norm, Complex.normSq_add_mul_I, mul_pow, mul_pow, sq_abs] at hq
  linarith

end conjure_dsp_lib.biquad

end
