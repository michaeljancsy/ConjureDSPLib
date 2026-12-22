module

public import ConjureDSPLib.Biquad.Exact
public import ConjureDSPLib.Biquad.MatchedRoots
public import ConjureDSPLib.Analog.CookbookExact
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The magnitude-matched biquads in exact arithmetic

The formulas of the `CoeffsF64::matched_*` functions (`src/biquad/matched.rs`) on real numbers, as
Vicanek writes them and, in the last section, as the code computes them,
for a real `w0` (the cutoff or center frequency in radians per sample) and a real `q` (the quality
factor `Q`), after M. Vicanek, "Matched Second Order Digital Filters" (2016), whose equation
numbers are cited. The digital transfer function `H` is `zTransfer_real` (`Biquad/Exact.lean`),
the analog one `transfer_real`; `j` is the imaginary unit (`Complex.I`). Lean's division by zero
gives zero, and its square root of a negative number is zero. With `φ1 = sin²(w/2)`,
`φ0 = 1 - φ1` and `φ2 = 4·φ0·φ1`, `phiForm_real X0 X1 X2 w` is `X0·φ0 + X1·φ1 + X2·φ2`. This file
proves:

1. `norm_zTransfer_real_sq`: the magnitude form, eqs. (24) to (27), for any real coefficients;
   `phiForm_real_den_pos`: its denominator is positive when `|a2| < 1` and `|a1| < 1 + a2`.
   Helpers: `normSq_poly_eq_phiForm` (one polynomial), `phi1_real_pos` (`φ1 > 0` for
   `0 < w < π`), `norm_zTransfer_real_sq_of` (from given `B0`, `B1`, `B2`), `zTransfer_real_one`
   and `zTransfer_real_neg_one` (`H(1)` and `H(-1)`).
2. `matched_real_stable`: the poles of eq. (12) satisfy `|a2| < 1` and `|a1| < 1 + a2`, for
   `w0 > 0` and a damping ratio `ζ > 0` (`matched_real_stable_q`: with `ζ = 1/(2q)`).
   `matched_real_poles_complex`, `matched_real_poles_real`: they are the exponentials of the
   analog poles of eq. (11).
3. `matchedNum_real_inverts`: the numerator of eq. (29) solves eq. (27) for given `B0`, `B1`,
   `B2`; `matchedNum_real_minPhase_iff`: when it is minimum phase, eq. (28). Helper:
   `matchedB2_real_eq`.
4. `hasDerivAt_norm_zTransfer_real_sq`: a condition for `|H(e^{jw})|²` to have zero slope at
   `w0`. Helpers: `hasDerivAt_phi1_real`, `hasDerivAt_phiForm_real`.
5. The arguments of the square roots are not negative: `matchedLowPassB1_real_nonneg`,
   `matchedBandPass_real_nonneg`, `matchedPeak_real_nonneg`, from the inequalities of
   `Biquad/MatchedRoots.lean`. Helpers: `matched_real_poles_scaled`, `cos_eq_phi1_real`,
   `matchedExcess_real_eq`, `matchedDelta_real_mem`, `matchedBeta_real_eq`,
   `matchedBeta_real_eq_poles`, `matchedBeta_real_nonneg`, `matchedPeakZeta_real_pos`,
   `matchedPeakB_real_eq`. So the designs of section 4 meet their own conditions:
   `matchedLowPass_real_dc`, `matchedLowPass_real_cutoff`, `matchedHighPass_real_dc`,
   `matchedHighPass_real_cutoff`, `matchedBandPass_real_dc`, `matchedBandPass_real_center`,
   `matchedPeak_real_match`; `matchedPeak_real_flat`: at 0 dB the peaking EQ's numerator is its
   denominator.
6. The simpler fits of section 5 have their analog prototype's magnitude at Nyquist and meet
   their conditions at DC: `matchedLowPassSimple_real_match`,
   `matchedHighPassSimple_real_match`, `matchedBandPassSimple_real_match`. Helper:
   `matchedNyquistRoot_real_pos`.
7. The code's rearranged expressions equal the formulas above: `matchedS0_real_eq` and
   `matchedA1Code_real_eq` (the poles; `matchedA1Code_real_close` without its margin),
   `matchedLowPassCode_real_eq`, `matchedHighPassCode_real_eq`, `matchedBandPassCode_real_eq`,
   `matchedPeakCode_real_eq`. Helpers: `matchedD_real_eq`, `matchedA2Code_real_eq`,
   `phi0_real_eq_code`, `matchedExcessCode_real_eq`, `matchedM_real_eq_code`,
   `matchedRCode_real_eq`, `matchedP_real_eq`, `matchedDeltaCode_real_eq`,
   `matchedLowPassB1Code_real_eq`.
-/

@[expose] public section

namespace conjure_dsp_lib.biquad

open conjure_dsp_lib.analog Complex

/-! ## The magnitude in `φ` form -/

/-- `φ1 = sin²(w/2)`. -/
noncomputable def phi1_real (w : ℝ) : ℝ := Real.sin (w / 2) ^ 2

/-- `φ0 = 1 - φ1`. -/
noncomputable def phi0_real (w : ℝ) : ℝ := 1 - phi1_real w

/-- `φ2 = 4·φ0·φ1`. -/
noncomputable def phi2_real (w : ℝ) : ℝ := 4 * phi0_real w * phi1_real w

/-- `X0·φ0 + X1·φ1 + X2·φ2` at `w`. -/
noncomputable def phiForm_real (X0 X1 X2 w : ℝ) : ℝ :=
  X0 * phi0_real w + X1 * phi1_real w + X2 * phi2_real w

/-- `-X0 + X1 + 4·(φ0 - φ1)·X2` at `w`, the derivative of `phiForm_real` in `φ1`. -/
noncomputable def phiSlope_real (X0 X1 X2 w : ℝ) : ℝ :=
  -X0 + X1 + 4 * (phi0_real w - phi1_real w) * X2

/-- The squared magnitude of `c0 + c1·z⁻¹ + c2·z⁻²` at `z = e^{jw}`, in `φ` form, for real
`c0`, `c1`, `c2`. -/
theorem normSq_poly_eq_phiForm (c0 c1 c2 w : ℝ) :
    ‖(c0 : ℂ) + c1 * (exp (w * I))⁻¹ + c2 * (exp (w * I))⁻¹ ^ 2‖ ^ 2 =
      phiForm_real ((c0 + c1 + c2) ^ 2) ((c0 - c1 + c2) ^ 2) (-4 * c0 * c2) w := by
  have hw : (exp (w * I))⁻¹ = (Real.cos w : ℂ) - (Real.sin w : ℂ) * I := by
    rw [← exp_neg, show -((w : ℂ) * I) = ((-w : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hc : Real.cos w = 1 - 2 * phi1_real w := by
    rw [phi1_real, Real.sin_sq, ← mul_div_cancel₀ w (two_ne_zero' ℝ), Real.cos_two_mul]
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]; ring
  have hs := Real.sin_sq_add_cos_sq w
  have hs' : (Real.sin w : ℂ) ^ 2 + (Real.cos w : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have e : (c0 : ℂ) + c1 * (exp (w * I))⁻¹ + c2 * (exp (w * I))⁻¹ ^ 2 =
      ((c0 + c1 * Real.cos w + c2 * (2 * Real.cos w ^ 2 - 1) : ℝ) : ℂ) +
        ((-((c1 + 2 * c2 * Real.cos w) * Real.sin w) : ℝ) : ℂ) * I := by
    rw [hw]
    simp only [ofReal_add, ofReal_mul, ofReal_sub, ofReal_neg, ofReal_pow, ofReal_one,
      ofReal_ofNat]
    linear_combination (c2 * (Real.sin w : ℂ) ^ 2) * I_sq - (c2 : ℂ) * hs'
  rw [e, Complex.sq_norm, normSq_add_mul_I, phiForm_real, phi2_real, phi0_real]
  rw [hc] at hs ⊢
  linear_combination ((c1 + 2 * c2 * (1 - 2 * phi1_real w)) ^ 2) * hs

/-- **The magnitude form**, eqs. (24) to (27): for every real `w`,
`|H(e^{jw})|² = (B0·φ0 + B1·φ1 + B2·φ2)/(A0·φ0 + A1·φ1 + A2·φ2)`. Where the denominator is 0,
both sides are 0 in Lean and the theorem says nothing useful. -/
theorem norm_zTransfer_real_sq (c : CoeffsReal) (w : ℝ) :
    ‖zTransfer_real c (exp (w * I))‖ ^ 2 =
      phiForm_real ((c.b0 + c.b1 + c.b2) ^ 2) ((c.b0 - c.b1 + c.b2) ^ 2) (-4 * c.b0 * c.b2) w /
        phiForm_real ((1 + c.a1 + c.a2) ^ 2) ((1 - c.a1 + c.a2) ^ 2) (-4 * c.a2) w := by
  have h := normSq_poly_eq_phiForm 1 c.a1 c.a2 w
  rw [ofReal_one, mul_one] at h
  rw [zTransfer_real, norm_div, div_pow, normSq_poly_eq_phiForm, h]

/-- With `|a2| < 1` and `|a1| < 1 + a2`, the denominator's squared magnitude on the unit circle is
positive. -/
theorem phiForm_real_den_pos (a1 a2 w : ℝ) (h2 : |a2| < 1) (h1 : |a1| < 1 + a2) :
    0 < phiForm_real ((1 + a1 + a2) ^ 2) ((1 - a1 + a2) ^ 2) (-4 * a2) w := by
  obtain ⟨h2l, h2r⟩ := abs_lt.mp h2
  obtain ⟨h1l, h1r⟩ := abs_lt.mp h1
  have hp0 : 0 ≤ phi1_real w := sq_nonneg _
  have hp1 : phi1_real w ≤ 1 := Real.sin_sq_le_one _
  simp only [phiForm_real, phi2_real, phi0_real]
  generalize phi1_real w = p at hp0 hp1
  have e : (1 + a1 + a2) ^ 2 * (1 - p) + (1 - a1 + a2) ^ 2 * p + -4 * a2 * (4 * (1 - p) * p) =
      ((1 + a2) * (1 - 2 * p) + a1) ^ 2 + 4 * (1 - a2) ^ 2 * ((1 - p) * p) := by ring
  rw [e]
  have ha : 0 < (1 - a2) ^ 2 := by have : 0 < 1 - a2 := by linarith
                                   positivity
  rcases eq_or_lt_of_le hp0 with h | h
  · subst h
    have : 0 < (1 + a2) * (1 - 2 * 0) + a1 := by linarith
    positivity
  rcases eq_or_lt_of_le hp1 with h' | h'
  · subst h'
    have : 0 < -((1 + a2) * (1 - 2 * 1) + a1) := by linarith
    nlinarith [mul_pos this this]
  · have : 0 < (1 - p) * p := mul_pos (by linarith) h
    positivity

/-- `φ1 > 0` for `0 < w0 < π`. -/
theorem phi1_real_pos (w0 : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) : 0 < phi1_real w0 :=
  pow_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) 2

/-! ## The poles -/

/-- `a1` of eq. (12), for the damping ratio `ζ = 1/(2Q)` (Vicanek's `q`). -/
noncomputable def matchedA1_real (w0 ζ : ℝ) : ℝ :=
  if ζ ≤ 1 then -2 * Real.exp (-ζ * w0) * Real.cos (Real.sqrt (1 - ζ * ζ) * w0)
  else -2 * Real.exp (-ζ * w0) * Real.cosh (Real.sqrt (ζ * ζ - 1) * w0)

/-- `a2` of eq. (12). -/
noncomputable def matchedA2_real (w0 ζ : ℝ) : ℝ := Real.exp (-2 * ζ * w0)

/-- **The complex poles.** For `ζ ≤ 1`, the denominator is `(1 - p·z⁻¹)(1 - p̄·z⁻¹)` with
`p = e^{(-ζ + j√(1 - ζ²))·w0}` and `p̄ = e^{(-ζ - j√(1 - ζ²))·w0}`; `v` stands for `z⁻¹`. -/
theorem matched_real_poles_complex (w0 ζ : ℝ) (hζ : ζ ≤ 1) (v : ℂ) :
    1 + (matchedA1_real w0 ζ : ℂ) * v + (matchedA2_real w0 ζ : ℂ) * v ^ 2 =
      (1 - exp ((-ζ + Real.sqrt (1 - ζ * ζ) * I) * w0) * v) *
        (1 - exp ((-ζ - Real.sqrt (1 - ζ * ζ) * I) * w0) * v) := by
  rw [matchedA1_real, ite_eq_left hζ, matchedA2_real]
  generalize Real.sqrt (1 - ζ * ζ) = r
  have e2 : exp ((-ζ + r * I) * w0) * exp ((-ζ - r * I) * w0) =
      ((Real.exp (-2 * ζ * w0) : ℝ) : ℂ) := by
    rw [← exp_add, ofReal_exp]; congr 1; push_cast; ring
  have e1 : exp ((-ζ + r * I) * w0) + exp ((-ζ - r * I) * w0) =
      ((2 * Real.exp (-ζ * w0) * Real.cos (r * w0) : ℝ) : ℂ) := by
    rw [show (-ζ + r * I) * w0 = ((-ζ * w0 : ℝ) : ℂ) + ((r * w0 : ℝ) : ℂ) * I by push_cast; ring,
      show (-ζ - r * I) * w0 = ((-ζ * w0 : ℝ) : ℂ) + ((-(r * w0) : ℝ) : ℂ) * I by push_cast; ring,
      exp_add, exp_add, exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
      ← ofReal_sin, Real.cos_neg, Real.sin_neg, ← ofReal_exp]
    simp only [ofReal_mul, ofReal_neg, ofReal_ofNat]
    ring
  rw [← e2]
  have e1' : ((-2 * Real.exp (-ζ * w0) * Real.cos (r * w0) : ℝ) : ℂ) =
      -(exp ((-ζ + r * I) * w0) + exp ((-ζ - r * I) * w0)) := by rw [e1]; push_cast; ring
  rw [e1']; ring

/-- **The real poles.** For `ζ > 1`, `a1 = -(p + p')` and `a2 = p·p'` with
`p = e^{(-ζ + √(ζ² - 1))·w0}` and `p' = e^{(-ζ - √(ζ² - 1))·w0}`; for `w0 > 0`, both are in
`(0, 1)`. -/
theorem matched_real_poles_real (w0 ζ : ℝ) (hζ : 1 < ζ) :
    matchedA1_real w0 ζ = -(Real.exp ((-ζ + Real.sqrt (ζ * ζ - 1)) * w0) +
        Real.exp ((-ζ - Real.sqrt (ζ * ζ - 1)) * w0)) ∧
      matchedA2_real w0 ζ = Real.exp ((-ζ + Real.sqrt (ζ * ζ - 1)) * w0) *
        Real.exp ((-ζ - Real.sqrt (ζ * ζ - 1)) * w0) ∧
      (0 < w0 → Real.exp ((-ζ + Real.sqrt (ζ * ζ - 1)) * w0) < 1 ∧
        Real.exp ((-ζ - Real.sqrt (ζ * ζ - 1)) * w0) < 1) := by
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · rw [matchedA1_real, ite_eq_right (not_le.mpr hζ), Real.cosh_eq]
    generalize Real.sqrt (ζ * ζ - 1) = r
    rw [show (-ζ + r) * w0 = -ζ * w0 + r * w0 by ring,
      show (-ζ - r) * w0 = -ζ * w0 + -(r * w0) by ring, Real.exp_add, Real.exp_add]
    ring
  · rw [matchedA2_real, ← Real.exp_add]; congr 1; ring
  · have h1 : Real.sqrt (ζ * ζ - 1) < ζ := by
      rw [Real.sqrt_lt' (by linarith)]; nlinarith
    have h2 := Real.sqrt_nonneg (ζ * ζ - 1)
    exact ⟨Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) h0),
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) h0)⟩

/-- **The poles are inside the unit circle.** For `w0 > 0` and `ζ > 0`, the `a1` and `a2` of
eq. (12) satisfy `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem matched_real_stable (w0 ζ : ℝ) (h0 : 0 < w0) (hζ : 0 < ζ) :
    |matchedA2_real w0 ζ| < 1 ∧ |matchedA1_real w0 ζ| < 1 + matchedA2_real w0 ζ := by
  have h2 : matchedA2_real w0 ζ = Real.exp (-ζ * w0) ^ 2 := by
    rw [matchedA2_real, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hr0 := Real.exp_pos (-ζ * w0)
  have hr1 : Real.exp (-ζ * w0) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine ⟨by rw [h2, abs_of_pos (by positivity)]; nlinarith, ?_⟩
  by_cases h : ζ ≤ 1
  · rw [matchedA1_real, ite_eq_left h, h2, abs_mul, abs_mul, abs_of_pos hr0]
    have hc := Real.abs_cos_le_one (Real.sqrt (1 - ζ * ζ) * w0)
    rw [show |(-2 : ℝ)| = 2 by norm_num]
    nlinarith [mul_le_mul_of_nonneg_left hc hr0.le, sq_pos_of_pos (sub_pos.mpr hr1)]
  · obtain ⟨e1, e2, h3⟩ := matched_real_poles_real w0 ζ (not_le.mp h)
    obtain ⟨p1, p2⟩ := h3 h0
    have q1 := Real.exp_pos ((-ζ + Real.sqrt (ζ * ζ - 1)) * w0)
    have q2 := Real.exp_pos ((-ζ - Real.sqrt (ζ * ζ - 1)) * w0)
    rw [e1, e2, abs_neg, abs_of_pos (by linarith)]
    nlinarith [mul_pos (sub_pos.mpr p1) (sub_pos.mpr p2)]

/-! ## The numerator from `B0`, `B1`, `B2` -/

/-- `W = (√B0 + √B1)/2` of eq. (29). -/
noncomputable def matchedW_real (B0 B1 : ℝ) : ℝ := (Real.sqrt B0 + Real.sqrt B1) / 2

/-- `b0 = (W + √(W² + B2))/2` of eq. (29). -/
noncomputable def matchedB0_real (B0 B1 B2 : ℝ) : ℝ :=
  (matchedW_real B0 B1 + Real.sqrt (matchedW_real B0 B1 ^ 2 + B2)) / 2

/-- `b1 = (√B0 - √B1)/2` of eq. (29). -/
noncomputable def matchedB1_real (B0 B1 : ℝ) : ℝ := (Real.sqrt B0 - Real.sqrt B1) / 2

/-- `b2 = -B2/(4·b0)` of eq. (29). -/
noncomputable def matchedB2_real (B0 B1 B2 : ℝ) : ℝ := -B2 / (4 * matchedB0_real B0 B1 B2)

/-- For `W² + B2 ≥ 0`, `b2 = (W - √(W² + B2))/2`. (When `b0 = 0`, both sides are 0 in Lean.) -/
theorem matchedB2_real_eq (B0 B1 B2 : ℝ) (h : 0 ≤ matchedW_real B0 B1 ^ 2 + B2) :
    matchedB2_real B0 B1 B2 =
      (matchedW_real B0 B1 - Real.sqrt (matchedW_real B0 B1 ^ 2 + B2)) / 2 := by
  have hW : 0 ≤ matchedW_real B0 B1 := by
    rw [matchedW_real]; linarith [Real.sqrt_nonneg B0, Real.sqrt_nonneg B1]
  have hr := Real.sqrt_nonneg (matchedW_real B0 B1 ^ 2 + B2)
  have hr2 := Real.sq_sqrt h
  rw [matchedB2_real, matchedB0_real]
  generalize Real.sqrt (matchedW_real B0 B1 ^ 2 + B2) = r at hr hr2
  generalize matchedW_real B0 B1 = W at hW hr2
  rcases eq_or_lt_of_le (add_nonneg hW hr) with h0 | h0
  · have : W = 0 := by linarith
    have : r = 0 := by linarith
    subst_vars; simp
  · field_simp
    linear_combination (4 : ℝ) * hr2

/-- **Eq. (29) solves eq. (27).** For `B0, B1 ≥ 0` and `W² + B2 ≥ 0`, the numerator of eq. (29)
has `b0 + b1 + b2 = √B0` and `b0 - b1 + b2 = √B1`, so `(b0 + b1 + b2)² = B0`,
`(b0 - b1 + b2)² = B1`, and `-4·b0·b2 = B2`. -/
theorem matchedNum_real_inverts (B0 B1 B2 : ℝ) (h0 : 0 ≤ B0) (h1 : 0 ≤ B1)
    (h : 0 ≤ matchedW_real B0 B1 ^ 2 + B2) :
    matchedB0_real B0 B1 B2 + matchedB1_real B0 B1 + matchedB2_real B0 B1 B2 = Real.sqrt B0 ∧
      (matchedB0_real B0 B1 B2 + matchedB1_real B0 B1 + matchedB2_real B0 B1 B2) ^ 2 = B0 ∧
      (matchedB0_real B0 B1 B2 - matchedB1_real B0 B1 + matchedB2_real B0 B1 B2) ^ 2 = B1 ∧
      -4 * matchedB0_real B0 B1 B2 * matchedB2_real B0 B1 B2 = B2 := by
  have e0 : matchedB0_real B0 B1 B2 + matchedB1_real B0 B1 + matchedB2_real B0 B1 B2 =
      Real.sqrt B0 := by
    rw [matchedB2_real_eq B0 B1 B2 h, matchedB0_real, matchedB1_real, matchedW_real]; ring
  have e1 : matchedB0_real B0 B1 B2 - matchedB1_real B0 B1 + matchedB2_real B0 B1 B2 =
      Real.sqrt B1 := by
    rw [matchedB2_real_eq B0 B1 B2 h, matchedB0_real, matchedB1_real, matchedW_real]; ring
  refine ⟨e0, by rw [e0, Real.sq_sqrt h0], by rw [e1, Real.sq_sqrt h1], ?_⟩
  rw [matchedB2_real_eq B0 B1 B2 h, matchedB0_real]
  linear_combination Real.sq_sqrt h

/-- **Minimum phase**, eq. (28): for `W² + B2 ≥ 0`, the numerator of eq. (29)
has `b0 > |b2|` and `b0 + b2 > |b1|` exactly when `B0`, `B1` and `W² + B2` are all positive. -/
theorem matchedNum_real_minPhase_iff (B0 B1 B2 : ℝ)
    (h : 0 ≤ matchedW_real B0 B1 ^ 2 + B2) :
    (|matchedB2_real B0 B1 B2| < matchedB0_real B0 B1 B2 ∧
        |matchedB1_real B0 B1| < matchedB0_real B0 B1 B2 + matchedB2_real B0 B1 B2) ↔
      0 < B0 ∧ 0 < B1 ∧ 0 < matchedW_real B0 B1 ^ 2 + B2 := by
  rw [matchedB2_real_eq B0 B1 B2 h, matchedB0_real, matchedB1_real,
    ← Real.sqrt_pos (x := B0), ← Real.sqrt_pos (x := B1),
    ← Real.sqrt_pos (x := matchedW_real B0 B1 ^ 2 + B2)]
  have hW : matchedW_real B0 B1 = (Real.sqrt B0 + Real.sqrt B1) / 2 := rfl
  generalize Real.sqrt (matchedW_real B0 B1 ^ 2 + B2) = r
  rw [hW]
  generalize Real.sqrt B0 = s
  generalize Real.sqrt B1 = t
  rw [abs_lt, abs_lt]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨a, b, c⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ## The designs' common parts -/

/-- `P = A0·φ0 + A1·φ1 + A2·φ2` at `w`, with `A0`, `A1`, `A2` of eq. (27): the denominator's
squared magnitude. -/
noncomputable def denPower_real (a1 a2 w : ℝ) : ℝ :=
  phiForm_real ((1 + a1 + a2) ^ 2) ((1 - a1 + a2) ^ 2) (-4 * a2) w

/-- `-A0 + A1 + 4·(φ0 - φ1)·A2` at `w`, with `A0`, `A1`, `A2` of eq. (27). -/
noncomputable def denSlope_real (a1 a2 w : ℝ) : ℝ :=
  phiSlope_real ((1 + a1 + a2) ^ 2) ((1 - a1 + a2) ^ 2) (-4 * a2) w

/-- The squared magnitude at `w` from the numerator's `φ` form: `N/P` there. -/
theorem norm_zTransfer_real_sq_of (c : CoeffsReal) (w B0 B1 B2 : ℝ)
    (h0 : (c.b0 + c.b1 + c.b2) ^ 2 = B0) (h1 : (c.b0 - c.b1 + c.b2) ^ 2 = B1)
    (h2 : -4 * c.b0 * c.b2 = B2) :
    ‖zTransfer_real c (exp (w * I))‖ ^ 2 =
      phiForm_real B0 B1 B2 w / denPower_real c.a1 c.a2 w := by
  rw [norm_zTransfer_real_sq, h0, h1, h2, denPower_real]

/-- `φ1` has derivative `sin(w/2)·cos(w/2)`. -/
theorem hasDerivAt_phi1_real (w : ℝ) :
    HasDerivAt phi1_real (Real.sin (w / 2) * Real.cos (w / 2)) w := by
  have h := ((Real.hasDerivAt_sin (w / 2)).comp w ((hasDerivAt_id w).div_const 2)).pow 2
  refine h.congr_deriv ?_
  simp only [Function.comp_apply, id_eq]
  push_cast; ring

/-- `X0·φ0 + X1·φ1 + X2·φ2` has derivative `phiSlope_real` times that of `φ1`. -/
theorem hasDerivAt_phiForm_real (X0 X1 X2 w : ℝ) :
    HasDerivAt (phiForm_real X0 X1 X2)
      (phiSlope_real X0 X1 X2 w * (Real.sin (w / 2) * Real.cos (w / 2))) w := by
  have h := hasDerivAt_phi1_real w
  have h0 := h.const_sub 1
  have h' := ((h0.const_mul X0).add (h.const_mul X1)).add
    (((h0.const_mul 4).mul h).const_mul X2)
  refine h'.congr_deriv ?_
  simp only [phiSlope_real, phi0_real]
  ring

/-- **Zero slope.** If the numerator's `φ` form and its slope at `w0` are `g` times the
denominator's, and `|a2| < 1` and `|a1| < 1 + a2`, then `|H(e^{jw})|²` has derivative 0 at
`w0`. -/
theorem hasDerivAt_norm_zTransfer_real_sq (c : CoeffsReal) (w0 g B0 B1 B2 : ℝ)
    (h2 : |c.a2| < 1) (h1 : |c.a1| < 1 + c.a2)
    (e0 : (c.b0 + c.b1 + c.b2) ^ 2 = B0) (e1 : (c.b0 - c.b1 + c.b2) ^ 2 = B1)
    (e2 : -4 * c.b0 * c.b2 = B2)
    (hN : phiForm_real B0 B1 B2 w0 = denPower_real c.a1 c.a2 w0 * g)
    (hS : phiSlope_real B0 B1 B2 w0 = denSlope_real c.a1 c.a2 w0 * g) :
    HasDerivAt (fun w : ℝ => ‖zTransfer_real c (exp (w * I))‖ ^ 2) 0 w0 := by
  have hD := phiForm_real_den_pos c.a1 c.a2 w0 h2 h1
  have h := (hasDerivAt_phiForm_real B0 B1 B2 w0).div
    (hasDerivAt_phiForm_real ((1 + c.a1 + c.a2) ^ 2) ((1 - c.a1 + c.a2) ^ 2) (-4 * c.a2) w0) hD.ne'
  have hf : (fun w : ℝ => ‖zTransfer_real c (exp (w * I))‖ ^ 2) =
      phiForm_real B0 B1 B2 /
        phiForm_real ((1 + c.a1 + c.a2) ^ 2) ((1 - c.a1 + c.a2) ^ 2) (-4 * c.a2) := by
    funext w
    rw [norm_zTransfer_real_sq_of c w B0 B1 B2 e0 e1 e2]; rfl
  rw [hf]
  refine h.congr_deriv ?_
  rw [hN, hS]
  simp only [denPower_real, denSlope_real]
  rw [div_eq_zero_iff]; left; ring

/-- `H(1) = (b0 + b1 + b2)/(1 + a1 + a2)`. -/
theorem zTransfer_real_one (c : CoeffsReal) :
    zTransfer_real c 1 = (((c.b0 + c.b1 + c.b2) / (1 + c.a1 + c.a2) : ℝ) : ℂ) := by
  simp [zTransfer_real]

/-- `H(-1) = (b0 - b1 + b2)/(1 - a1 + a2)`. -/
theorem zTransfer_real_neg_one (c : CoeffsReal) :
    zTransfer_real c (-1) = (((c.b0 - c.b1 + c.b2) / (1 - c.a1 + c.a2) : ℝ) : ℂ) := by
  simp [zTransfer_real, inv_neg, sub_eq_add_neg]

/-! ## The arguments of the square roots

With `e = e^(-ζ·w0)`, `m = (1 - e)²`, `D = 1 + a1 + a2 - 4·e·φ1` and `δ = D/(2·φ1)`, the band-pass's
`B1` and `B2` are products of terms that are not negative, and the peaking EQ's follow from them. -/

/-- `1 + a2`, `1 - a2` and `a1` as `2·e` times `cosh(ζ·w0)`, `sinh(ζ·w0)` and `-c`, with
`c = matchedC_real w0 ζ`. -/
theorem matched_real_poles_scaled (w0 ζ : ℝ) :
    1 + matchedA2_real w0 ζ = 2 * Real.exp (-ζ * w0) * Real.cosh (ζ * w0) ∧
      1 - matchedA2_real w0 ζ = 2 * Real.exp (-ζ * w0) * Real.sinh (ζ * w0) ∧
      matchedA1_real w0 ζ = -2 * Real.exp (-ζ * w0) * matchedC_real w0 ζ := by
  have h1 : Real.exp (-ζ * w0) * Real.exp (ζ * w0) = 1 := by
    rw [← Real.exp_add, show -ζ * w0 + ζ * w0 = 0 by ring, Real.exp_zero]
  have h2 : matchedA2_real w0 ζ = Real.exp (-ζ * w0) * Real.exp (-(ζ * w0)) := by
    rw [matchedA2_real, ← Real.exp_add]; congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, Real.cosh_eq]; linear_combination -h1
  · rw [h2, Real.sinh_eq]; linear_combination -h1
  · by_cases h : ζ ≤ 1
    · rw [matchedA1_real, matchedC_real, ite_eq_left h, ite_eq_left h]
    · rw [matchedA1_real, matchedC_real, ite_eq_right h, ite_eq_right h]

/-- `cos w = 1 - 2·φ1`. -/
theorem cos_eq_phi1_real (w : ℝ) : Real.cos w = 1 - 2 * phi1_real w := by
  rw [phi1_real, Real.sin_sq, ← mul_div_cancel₀ w (two_ne_zero' ℝ), Real.cos_two_mul,
    mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  ring

/-- `D = 1 + a1 + a2 - 4·e·φ1`. -/
noncomputable def matchedExcess_real (w0 ζ : ℝ) : ℝ :=
  1 + matchedA1_real w0 ζ + matchedA2_real w0 ζ - 4 * Real.exp (-ζ * w0) * phi1_real w0

/-- `D = 2·e·(cosh(ζ·w0) - 1 + cos w0 - c)`. -/
theorem matchedExcess_real_eq (w0 ζ : ℝ) :
    matchedExcess_real w0 ζ = 2 * Real.exp (-ζ * w0) *
      (Real.cosh (ζ * w0) - 1 + Real.cos w0 - matchedC_real w0 ζ) := by
  obtain ⟨h1, -, h3⟩ := matched_real_poles_scaled w0 ζ
  rw [matchedExcess_real, h3, cos_eq_phi1_real]
  linear_combination h1

/-- `m = (1 - e)²`. -/
noncomputable def matchedM_real (w0 ζ : ℝ) : ℝ := (1 - Real.exp (-ζ * w0)) ^ 2

/-- `δ = D/(2·φ1)`. -/
noncomputable def matchedDelta_real (w0 ζ : ℝ) : ℝ :=
  matchedExcess_real w0 ζ / (2 * phi1_real w0)

/-- **`0 ≤ δ ≤ m`**, for `0 < w0 < π` and `ζ > 0`. -/
theorem matchedDelta_real_mem (w0 ζ : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hζ : 0 < ζ) :
    0 ≤ matchedDelta_real w0 ζ ∧ matchedDelta_real w0 ζ ≤ matchedM_real w0 ζ := by
  have hφ := phi1_real_pos w0 h0 hπ
  have he := Real.exp_pos (-ζ * w0)
  obtain ⟨h1, -, h3⟩ := matched_real_poles_scaled w0 ζ
  constructor
  · rw [matchedDelta_real, matchedExcess_real_eq]
    exact div_nonneg (mul_nonneg (by linarith) (matchedGap_real_nonneg w0 ζ h0.le hπ hζ))
      (by linarith)
  · have h := mul_nonneg he.le (sub_nonneg.mpr (matched_cosh_mul_cos_le w0 ζ h0.le hπ hζ))
    rw [cos_eq_phi1_real] at h
    have h2 : matchedM_real w0 ζ = 1 + matchedA2_real w0 ζ - 2 * Real.exp (-ζ * w0) := by
      rw [matchedM_real, matchedA2_real, show -2 * ζ * w0 = -ζ * w0 + -ζ * w0 by ring,
        Real.exp_add]
      ring
    rw [matchedDelta_real, div_le_iff₀ (by linarith), h2, matchedExcess_real, h3]
    linear_combination 2 * h + (1 - 2 * phi1_real w0) * h1

/-- The band-pass's `B2 = δ·(δ + 4·e)`. -/
noncomputable def matchedBeta2_real (δ e : ℝ) : ℝ := δ * (δ + 4 * e)

/-- The band-pass's `B1 = 4·(m - δ)·(φ0·(m + δ + 4·e) + φ1·(m - δ))`. -/
noncomputable def matchedBeta1_real (δ e m w : ℝ) : ℝ :=
  4 * (m - δ) * (phi0_real w * (m + δ + 4 * e) + phi1_real w * (m - δ))

/-- With `δ = (1 + a1 + a2 - 4·e·φ1)/(2·φ1)`, `m = (1 - e)²` and `e² = a2`, for `φ1 ≠ 0`, these
`B2` and `B1` are those of eq. (40). -/
theorem matchedBeta_real_eq (a1 a2 e w : ℝ) (he : e ^ 2 = a2) (hφ : phi1_real w ≠ 0) :
    matchedBeta2_real ((1 + a1 + a2 - 4 * e * phi1_real w) / (2 * phi1_real w)) e =
        (denPower_real a1 a2 w - denSlope_real a1 a2 w * phi1_real w) / (4 * phi1_real w ^ 2) ∧
      matchedBeta1_real ((1 + a1 + a2 - 4 * e * phi1_real w) / (2 * phi1_real w)) e
          ((1 - e) ^ 2) w =
        denSlope_real a1 a2 w + 4 * (phi1_real w - phi0_real w) *
          ((denPower_real a1 a2 w - denSlope_real a1 a2 w * phi1_real w) /
            (4 * phi1_real w ^ 2)) := by
  subst he
  simp only [matchedBeta1_real, matchedBeta2_real, denPower_real, denSlope_real, phiForm_real,
    phiSlope_real, phi2_real, phi0_real]
  constructor <;> field_simp <;> ring

/-- `matchedBeta_real_eq` for the `a1` and `a2` of eq. (12). -/
theorem matchedBeta_real_eq_poles (w0 ζ : ℝ) (hφ : phi1_real w0 ≠ 0) :
    matchedBeta2_real (matchedDelta_real w0 ζ) (Real.exp (-ζ * w0)) =
        (denPower_real (matchedA1_real w0 ζ) (matchedA2_real w0 ζ) w0 -
          denSlope_real (matchedA1_real w0 ζ) (matchedA2_real w0 ζ) w0 * phi1_real w0) /
          (4 * phi1_real w0 ^ 2) ∧
      matchedBeta1_real (matchedDelta_real w0 ζ) (Real.exp (-ζ * w0)) (matchedM_real w0 ζ) w0 =
        denSlope_real (matchedA1_real w0 ζ) (matchedA2_real w0 ζ) w0 +
          4 * (phi1_real w0 - phi0_real w0) *
            ((denPower_real (matchedA1_real w0 ζ) (matchedA2_real w0 ζ) w0 -
              denSlope_real (matchedA1_real w0 ζ) (matchedA2_real w0 ζ) w0 * phi1_real w0) /
              (4 * phi1_real w0 ^ 2)) :=
  matchedBeta_real_eq _ _ _ w0 (by
    rw [matchedA2_real, ← Real.exp_nat_mul]; congr 1; push_cast; ring) hφ

/-- **`B1 ≥ 0` and `B2 ≥ 0`** for the band-pass's, for `0 < w0 < π` and `ζ > 0`. -/
theorem matchedBeta_real_nonneg (w0 ζ : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hζ : 0 < ζ) :
    0 ≤ matchedBeta1_real (matchedDelta_real w0 ζ) (Real.exp (-ζ * w0)) (matchedM_real w0 ζ) w0 ∧
      0 ≤ matchedBeta2_real (matchedDelta_real w0 ζ) (Real.exp (-ζ * w0)) := by
  obtain ⟨h1, h2⟩ := matchedDelta_real_mem w0 ζ h0 hπ hζ
  have he := Real.exp_pos (-ζ * w0)
  have hφ := phi1_real_pos w0 h0 hπ
  have hφ0 : 0 ≤ phi0_real w0 := sub_nonneg.mpr (Real.sin_sq_le_one _)
  have h3 := sub_nonneg.mpr h2
  exact ⟨mul_nonneg (by linarith) (add_nonneg (mul_nonneg hφ0 (by linarith))
    (mul_nonneg hφ.le h3)), mul_nonneg h1 (by linarith)⟩

/-! ## Matched low-pass (section 4.1) -/

/-- `B1 = (P·q² - A0·φ0)/φ1`, eq. (32). -/
noncomputable def matchedLowPassB1_real (w0 q : ℝ) : ℝ :=
  let a1 := matchedA1_real w0 (1 / (2 * q))
  let a2 := matchedA2_real w0 (1 / (2 * q))
  (denPower_real a1 a2 w0 * q ^ 2 - (1 + a1 + a2) ^ 2 * phi0_real w0) / phi1_real w0

/-- The matched low-pass, eqs. (31) to (34). -/
noncomputable def matchedLowPass_real (w0 q : ℝ) : CoeffsReal :=
  let a1 := matchedA1_real w0 (1 / (2 * q))
  let a2 := matchedA2_real w0 (1 / (2 * q))
  let b0 := ((1 + a1 + a2) + Real.sqrt (matchedLowPassB1_real w0 q)) / 2
  { b0 := b0, b1 := (1 + a1 + a2) - b0, b2 := 0, a1 := a1, a2 := a2 }

/-- `|a2| < 1` and `|a1| < 1 + a2`, with `ζ = 1/(2q)`, for `w0 > 0` and `q > 0`. -/
theorem matched_real_stable_q (w0 q : ℝ) (h0 : 0 < w0) (hq : 0 < q) :
    |matchedA2_real w0 (1 / (2 * q))| < 1 ∧
      |matchedA1_real w0 (1 / (2 * q))| < 1 + matchedA2_real w0 (1 / (2 * q)) :=
  matched_real_stable w0 _ h0 (by positivity)

/-- **Gain 1 at DC**: `H(1) = 1`, for `w0 > 0` and `q > 0`. -/
theorem matchedLowPass_real_dc (w0 q : ℝ) (h0 : 0 < w0) (hq : 0 < q) :
    zTransfer_real (matchedLowPass_real w0 q) 1 = 1 := by
  obtain ⟨-, h⟩ := matched_real_stable_q w0 q h0 hq
  have hd := (abs_lt.mp h).1
  rw [zTransfer_real_one]
  simp only [matchedLowPass_real]
  rw [show ∀ x y : ℝ, y + (x - y) + 0 = x by intros; ring, div_self (by linarith), ofReal_one]

/-- **`B1 ≥ 0`**, for `0 < w0 < π` and `q > 0`. -/
theorem matchedLowPassB1_real_nonneg (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    0 ≤ matchedLowPassB1_real w0 q := by
  have hφ := phi1_real_pos w0 h0 hπ
  have hζ : 0 < 1 / (2 * q) := by positivity
  have h := matched_lowPass_real_le w0 _ h0 hπ.le hζ.le
  obtain ⟨h1, h2, h3⟩ := matched_real_poles_scaled w0 (1 / (2 * q))
  have hs := Real.sin_sq_add_cos_sq w0
  have hc : Real.cos (w0 / 2) ^ 2 = phi0_real w0 := by
    rw [phi0_real, phi1_real, Real.sin_sq]; ring
  have hq2 : (2 * (1 / (2 * q))) ^ 2 * q ^ 2 = 1 := by field_simp
  rw [hc] at h
  refine div_nonneg ?_ hφ.le
  have hP : denPower_real (matchedA1_real w0 (1 / (2 * q))) (matchedA2_real w0 (1 / (2 * q))) w0 =
      (matchedA1_real w0 (1 / (2 * q)) + (1 + matchedA2_real w0 (1 / (2 * q))) * Real.cos w0) ^ 2 +
        ((1 - matchedA2_real w0 (1 / (2 * q))) * Real.sin w0) ^ 2 := by
    rw [mul_pow, Real.sin_sq, cos_eq_phi1_real]
    simp only [denPower_real, phiForm_real, phi2_real, phi0_real]
    ring
  have hA : 1 + matchedA1_real w0 (1 / (2 * q)) + matchedA2_real w0 (1 / (2 * q)) =
      2 * Real.exp (-(1 / (2 * q)) * w0) *
        (Real.cosh (1 / (2 * q) * w0) - matchedC_real w0 (1 / (2 * q))) := by
    rw [h3]; linear_combination h1
  rw [hP, hA, h1, h2, h3]
  generalize Real.exp (-(1 / (2 * q)) * w0) = e
  generalize Real.cosh (1 / (2 * q) * w0) = C at *
  generalize Real.sinh (1 / (2 * q) * w0) = S at *
  generalize matchedC_real w0 (1 / (2 * q)) = c at *
  generalize (2 * (1 / (2 * q))) ^ 2 = Z at *
  have k := mul_le_mul_of_nonneg_left h (show 0 ≤ (2 * e) ^ 2 * q ^ 2 by positivity)
  have k2 : (2 * e) ^ 2 * q ^ 2 * ((C - c) ^ 2 * phi0_real w0 * Z) =
      (2 * e * (C - c)) ^ 2 * phi0_real w0 := by
    linear_combination ((2 * e * (C - c)) ^ 2 * phi0_real w0) * hq2
  rw [k2] at k
  linarith

/-- **Gain `q` at the cutoff**: `|H(e^{jw0})| = q`, for `0 < w0 < π` and `q > 0`. -/
theorem matchedLowPass_real_cutoff (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    ‖zTransfer_real (matchedLowPass_real w0 q) (exp (w0 * I))‖ = q := by
  have hB := matchedLowPassB1_real_nonneg w0 q h0 hπ hq
  obtain ⟨h2, h1⟩ := matched_real_stable_q w0 q h0 hq
  have hP := phiForm_real_den_pos _ _ w0 h2 h1
  have hφ := phi1_real_pos w0 h0 hπ
  apply cookbook.norm_eq_of_normSq_eq _ _ hq.le
  rw [← Complex.sq_norm, norm_zTransfer_real_sq_of _ w0
    ((1 + matchedA1_real w0 (1 / (2 * q)) + matchedA2_real w0 (1 / (2 * q))) ^ 2)
    (matchedLowPassB1_real w0 q) 0 (by simp only [matchedLowPass_real]; ring)
    (by simp only [matchedLowPass_real]; linear_combination Real.sq_sqrt hB)
    (by simp only [matchedLowPass_real]; ring)]
  rw [div_eq_iff (by exact hP.ne')]
  simp only [phiForm_real, matchedLowPassB1_real, matchedLowPass_real]
  field_simp
  ring

/-! ## Matched high-pass (section 4.2) -/

/-- The matched high-pass, eq. (36). -/
noncomputable def matchedHighPass_real (w0 q : ℝ) : CoeffsReal :=
  let a1 := matchedA1_real w0 (1 / (2 * q))
  let a2 := matchedA2_real w0 (1 / (2 * q))
  let b0 := q * Real.sqrt (denPower_real a1 a2 w0) / (4 * phi1_real w0)
  { b0 := b0, b1 := -2 * b0, b2 := b0, a1 := a1, a2 := a2 }

/-- **Double zero at DC**: the numerator is `b0·(1 - z⁻¹)²` (`v` stands for `z⁻¹`), and the
denominator at `z = 1` is not 0, for `w0 > 0` and `q > 0`. -/
theorem matchedHighPass_real_dc (w0 q : ℝ) (h0 : 0 < w0) (hq : 0 < q) :
    (∀ v : ℂ, ((matchedHighPass_real w0 q).b0 : ℂ) + (matchedHighPass_real w0 q).b1 * v +
        (matchedHighPass_real w0 q).b2 * v ^ 2 = (matchedHighPass_real w0 q).b0 * (1 - v) ^ 2) ∧
      1 + (matchedHighPass_real w0 q).a1 + (matchedHighPass_real w0 q).a2 ≠ 0 := by
  obtain ⟨-, h⟩ := matched_real_stable_q w0 q h0 hq
  have hd := (abs_lt.mp h).1
  refine ⟨fun v => ?_, by simp only [matchedHighPass_real]; linarith⟩
  simp only [matchedHighPass_real, ofReal_mul, ofReal_neg, ofReal_ofNat]
  ring

/-- **Gain `q` at the cutoff**: `|H(e^{jw0})| = q`, for `0 < w0 < π` and `q > 0`. The square
root's argument is positive. -/
theorem matchedHighPass_real_cutoff (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    0 < denPower_real (matchedA1_real w0 (1 / (2 * q))) (matchedA2_real w0 (1 / (2 * q))) w0 ∧
      ‖zTransfer_real (matchedHighPass_real w0 q) (exp (w0 * I))‖ = q := by
  obtain ⟨h2, h1⟩ := matched_real_stable_q w0 q h0 hq
  have hP : 0 < denPower_real _ _ w0 := phiForm_real_den_pos _ _ w0 h2 h1
  have hφ := phi1_real_pos w0 h0 hπ
  refine ⟨hP, cookbook.norm_eq_of_normSq_eq _ _ hq.le ?_⟩
  rw [← Complex.sq_norm, norm_zTransfer_real_sq_of _ w0 0 (16 * (matchedHighPass_real w0 q).b0 ^ 2)
    (-4 * (matchedHighPass_real w0 q).b0 ^ 2) (by simp only [matchedHighPass_real]; ring)
    (by simp only [matchedHighPass_real]; ring) (by simp only [matchedHighPass_real]; ring)]
  rw [div_eq_iff (by exact hP.ne')]
  simp only [matchedHighPass_real]
  have hs := Real.sq_sqrt hP.le
  generalize denPower_real _ _ w0 = P at hs
  simp only [phiForm_real, phi2_real, phi0_real]
  field_simp
  linear_combination (16 * phi1_real w0 * q ^ 2) * hs

/-! ## Matched band-pass (section 4.3) -/

/-- `B2 = (R1 - R2·φ1)/(4·φ1²)`, eq. (40). -/
noncomputable def matchedBandPassB2_real (w0 q : ℝ) : ℝ :=
  let a1 := matchedA1_real w0 (1 / (2 * q))
  let a2 := matchedA2_real w0 (1 / (2 * q))
  (denPower_real a1 a2 w0 - denSlope_real a1 a2 w0 * phi1_real w0) / (4 * phi1_real w0 ^ 2)

/-- `B1 = R2 + 4·(φ1 - φ0)·B2`, eq. (40). -/
noncomputable def matchedBandPassB1_real (w0 q : ℝ) : ℝ :=
  denSlope_real (matchedA1_real w0 (1 / (2 * q))) (matchedA2_real w0 (1 / (2 * q))) w0 +
    4 * (phi1_real w0 - phi0_real w0) * matchedBandPassB2_real w0 q

/-- The matched band-pass, eq. (41). -/
noncomputable def matchedBandPass_real (w0 q : ℝ) : CoeffsReal :=
  let b1 := -(Real.sqrt (matchedBandPassB1_real w0 q) / 2)
  let b0 := (Real.sqrt (matchedBandPassB2_real w0 q + b1 ^ 2) - b1) / 2
  { b0 := b0, b1 := b1, b2 := -b0 - b1, a1 := matchedA1_real w0 (1 / (2 * q)),
    a2 := matchedA2_real w0 (1 / (2 * q)) }

/-- **Zero at DC**: `H(1) = 0`, and the denominator there is not 0, for `w0 > 0` and `q > 0`. -/
theorem matchedBandPass_real_dc (w0 q : ℝ) (h0 : 0 < w0) (hq : 0 < q) :
    1 + (matchedBandPass_real w0 q).a1 + (matchedBandPass_real w0 q).a2 ≠ 0 ∧
      zTransfer_real (matchedBandPass_real w0 q) 1 = 0 := by
  obtain ⟨-, h⟩ := matched_real_stable_q w0 q h0 hq
  have hd := (abs_lt.mp h).1
  refine ⟨by simp only [matchedBandPass_real]; linarith, ?_⟩
  rw [zTransfer_real_one]
  simp only [matchedBandPass_real]
  rw [show ∀ x y : ℝ, x + y + (-x - y) = 0 by intros; ring, zero_div, ofReal_zero]

/-- **`B1 ≥ 0` and `B2 ≥ 0`**, for `0 < w0 < π` and `q > 0`. -/
theorem matchedBandPass_real_nonneg (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    0 ≤ matchedBandPassB1_real w0 q ∧ 0 ≤ matchedBandPassB2_real w0 q := by
  obtain ⟨e2, e1⟩ := matchedBeta_real_eq_poles w0 (1 / (2 * q)) (phi1_real_pos w0 h0 hπ).ne'
  obtain ⟨h1, h2⟩ := matchedBeta_real_nonneg w0 (1 / (2 * q)) h0 hπ (by positivity)
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

/-- **Gain 1 with zero slope at the center**: for `0 < w0 < π` and `q > 0`,
`|H(e^{jw0})| = 1` and `|H(e^{jw})|²` has derivative 0 at `w0`. -/
theorem matchedBandPass_real_center (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    ‖zTransfer_real (matchedBandPass_real w0 q) (exp (w0 * I))‖ = 1 ∧
      HasDerivAt (fun w : ℝ => ‖zTransfer_real (matchedBandPass_real w0 q) (exp (w * I))‖ ^ 2) 0
        w0 := by
  obtain ⟨hB1, hB2⟩ := matchedBandPass_real_nonneg w0 q h0 hπ hq
  obtain ⟨h2, h1⟩ := matched_real_stable_q w0 q h0 hq
  have hP : 0 < denPower_real _ _ w0 := phiForm_real_den_pos _ _ w0 h2 h1
  have hφ := phi1_real_pos w0 h0 hπ
  have s1 := Real.sq_sqrt hB1
  have hB2' : 0 ≤ matchedBandPassB2_real w0 q +
      (-(Real.sqrt (matchedBandPassB1_real w0 q) / 2)) ^ 2 := by
    rw [neg_sq, div_pow, s1]; norm_num; linarith
  have s2 := Real.sq_sqrt hB2'
  have e0 : ((matchedBandPass_real w0 q).b0 + (matchedBandPass_real w0 q).b1 +
      (matchedBandPass_real w0 q).b2) ^ 2 = 0 := by simp only [matchedBandPass_real]; ring
  have e1 : ((matchedBandPass_real w0 q).b0 - (matchedBandPass_real w0 q).b1 +
      (matchedBandPass_real w0 q).b2) ^ 2 = matchedBandPassB1_real w0 q := by
    simp only [matchedBandPass_real]; linear_combination s1
  have e2 : -4 * (matchedBandPass_real w0 q).b0 * (matchedBandPass_real w0 q).b2 =
      matchedBandPassB2_real w0 q := by
    simp only [matchedBandPass_real]; linear_combination s2
  have hN : phiForm_real 0 (matchedBandPassB1_real w0 q) (matchedBandPassB2_real w0 q) w0 =
      denPower_real (matchedA1_real w0 (1 / (2 * q))) (matchedA2_real w0 (1 / (2 * q))) w0 * 1 := by
    simp only [phiForm_real, phi2_real, phi0_real, matchedBandPassB1_real, matchedBandPassB2_real]
    field_simp
    ring
  have hS : phiSlope_real 0 (matchedBandPassB1_real w0 q) (matchedBandPassB2_real w0 q) w0 =
      denSlope_real (matchedA1_real w0 (1 / (2 * q))) (matchedA2_real w0 (1 / (2 * q))) w0 * 1 := by
    simp only [phiSlope_real, matchedBandPassB1_real]; ring
  refine ⟨cookbook.norm_eq_of_normSq_eq _ _ zero_le_one ?_,
    hasDerivAt_norm_zTransfer_real_sq _ w0 1 _ _ _ h2 h1 e0 e1 e2 hN hS⟩
  rw [← Complex.sq_norm, norm_zTransfer_real_sq_of _ w0 _ _ _ e0 e1 e2, hN, mul_one, one_pow]
  exact div_self hP.ne'

/-! ## Matched peaking EQ (section 4.4) -/

/-- The poles' damping ratio, `ζ = 1/(2·√G·q)`. -/
noncomputable def matchedPeakZeta_real (q G : ℝ) : ℝ := 1 / (2 * Real.sqrt G * q)

/-- `B2 = (R1 - R2·φ1 - B0)/(4·φ1²)`, eq. (45), with `B0 = A0`. -/
noncomputable def matchedPeakB2_real (w0 q G : ℝ) : ℝ :=
  let a1 := matchedA1_real w0 (matchedPeakZeta_real q G)
  let a2 := matchedA2_real w0 (matchedPeakZeta_real q G)
  (denPower_real a1 a2 w0 * G ^ 2 - denSlope_real a1 a2 w0 * G ^ 2 * phi1_real w0 -
    (1 + a1 + a2) ^ 2) / (4 * phi1_real w0 ^ 2)

/-- `B1 = R2 + B0 + 4·(φ1 - φ0)·B2`, eq. (45), with `B0 = A0`. -/
noncomputable def matchedPeakB1_real (w0 q G : ℝ) : ℝ :=
  let a1 := matchedA1_real w0 (matchedPeakZeta_real q G)
  let a2 := matchedA2_real w0 (matchedPeakZeta_real q G)
  denSlope_real a1 a2 w0 * G ^ 2 + (1 + a1 + a2) ^ 2 +
    4 * (phi1_real w0 - phi0_real w0) * matchedPeakB2_real w0 q G

/-- The matched peaking EQ: the numerator of eq. (29) from `B0 = A0`, `B1` and `B2`. -/
noncomputable def matchedPeak_real (w0 q G : ℝ) : CoeffsReal :=
  let a1 := matchedA1_real w0 (matchedPeakZeta_real q G)
  let a2 := matchedA2_real w0 (matchedPeakZeta_real q G)
  let B0 := (1 + a1 + a2) ^ 2
  { b0 := matchedB0_real B0 (matchedPeakB1_real w0 q G) (matchedPeakB2_real w0 q G),
    b1 := matchedB1_real B0 (matchedPeakB1_real w0 q G),
    b2 := matchedB2_real B0 (matchedPeakB1_real w0 q G) (matchedPeakB2_real w0 q G),
    a1 := a1, a2 := a2 }

/-- The damping ratio is positive, for `q > 0` and `G > 0`. -/
theorem matchedPeakZeta_real_pos (q G : ℝ) (hq : 0 < q) (hG : 0 < G) :
    0 < matchedPeakZeta_real q G := by
  have := Real.sqrt_pos.mpr hG
  rw [matchedPeakZeta_real]; positivity

/-- The peaking EQ's `B1` and `B2` from the band-pass's at the same poles, with
`h = (1 + a1 + a2)/(2·φ1)`: `B1 = G²·β1 + (2·φ0·h)²` and `B2 = G²·β2 - h²`, for `φ1 ≠ 0`. -/
theorem matchedPeakB_real_eq (w0 q G : ℝ) (hφ : phi1_real w0 ≠ 0) :
    let ζ := matchedPeakZeta_real q G
    let h := (1 + matchedA1_real w0 ζ + matchedA2_real w0 ζ) / (2 * phi1_real w0)
    matchedPeakB1_real w0 q G =
        G * G * matchedBeta1_real (matchedDelta_real w0 ζ) (Real.exp (-ζ * w0))
          (matchedM_real w0 ζ) w0 + 2 * phi0_real w0 * h * (2 * phi0_real w0 * h) ∧
      matchedPeakB2_real w0 q G =
        G * G * matchedBeta2_real (matchedDelta_real w0 ζ) (Real.exp (-ζ * w0)) - h * h := by
  intro ζ h
  obtain ⟨e2, e1⟩ := matchedBeta_real_eq_poles w0 ζ hφ
  simp only [matchedPeakB1_real, matchedPeakB2_real, e1, e2, h]
  change _ ∧ (denPower_real (matchedA1_real w0 ζ) (matchedA2_real w0 ζ) w0 * _ - _ - _) / _ = _
  constructor
  · change denSlope_real (matchedA1_real w0 ζ) (matchedA2_real w0 ζ) w0 * _ + _ + 4 * _ *
      ((denPower_real (matchedA1_real w0 ζ) (matchedA2_real w0 ζ) w0 * _ - _ - _) / _) = _
    change _ + (1 + matchedA1_real w0 ζ + matchedA2_real w0 ζ) ^ 2 + _ * ((_ -
      denSlope_real (matchedA1_real w0 ζ) (matchedA2_real w0 ζ) w0 * _ * _ -
      (1 + matchedA1_real w0 ζ + matchedA2_real w0 ζ) ^ 2) / _) = _
    generalize denPower_real _ _ w0 = P
    generalize denSlope_real _ _ w0 = T
    generalize 1 + matchedA1_real w0 ζ + matchedA2_real w0 ζ = s
    rw [phi0_real]
    field_simp
    ring
  · change (_ - denSlope_real (matchedA1_real w0 ζ) (matchedA2_real w0 ζ) w0 * _ * _ -
      (1 + matchedA1_real w0 ζ + matchedA2_real w0 ζ) ^ 2) / _ = _
    generalize denPower_real _ _ w0 = P
    generalize denSlope_real _ _ w0 = T
    generalize 1 + matchedA1_real w0 ζ + matchedA2_real w0 ζ = s
    field_simp
    ring

/-- **`B1 ≥ 0` and `W² + B2 ≥ 0`** (the arguments of the square roots of eq. (29); `B0 = A0` is a
square), for `0 < w0 < π`, `q > 0` and `G > 0`. -/
theorem matchedPeak_real_nonneg (w0 q G : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q)
    (hG : 0 < G) :
    0 ≤ matchedPeakB1_real w0 q G ∧
      0 ≤ matchedW_real ((1 + (matchedPeak_real w0 q G).a1 + (matchedPeak_real w0 q G).a2) ^ 2)
        (matchedPeakB1_real w0 q G) ^ 2 + matchedPeakB2_real w0 q G := by
  have hζ := matchedPeakZeta_real_pos q G hq hG
  have hφ := phi1_real_pos w0 h0 hπ
  have hφ0 : 0 ≤ phi0_real w0 := sub_nonneg.mpr (Real.sin_sq_le_one _)
  have hs := (abs_lt.mp (matched_real_stable w0 _ h0 hζ).2).1
  obtain ⟨b1, b2⟩ := matchedBeta_real_nonneg w0 _ h0 hπ hζ
  obtain ⟨e1, e2⟩ := matchedPeakB_real_eq w0 q G hφ.ne'
  have hs' : 0 < 1 + matchedA1_real w0 (matchedPeakZeta_real q G) +
      matchedA2_real w0 (matchedPeakZeta_real q G) := by linarith
  have c1 := mul_nonneg (mul_self_nonneg G) b1
  have c2 := mul_nonneg (mul_self_nonneg G) b2
  have hB1 : 0 ≤ matchedPeakB1_real w0 q G := by
    rw [e1]; exact add_nonneg c1 (mul_self_nonneg _)
  refine ⟨hB1, ?_⟩
  change 0 ≤ matchedW_real ((1 + matchedA1_real w0 (matchedPeakZeta_real q G) +
    matchedA2_real w0 (matchedPeakZeta_real q G)) ^ 2) _ ^ 2 + _
  rw [matchedW_real, Real.sqrt_sq hs'.le, e2]
  have hh : 1 + matchedA1_real w0 (matchedPeakZeta_real q G) +
      matchedA2_real w0 (matchedPeakZeta_real q G) = 2 * phi1_real w0 *
      ((1 + matchedA1_real w0 (matchedPeakZeta_real q G) +
        matchedA2_real w0 (matchedPeakZeta_real q G)) / (2 * phi1_real w0)) := by field_simp
  have hh0 : 0 < (1 + matchedA1_real w0 (matchedPeakZeta_real q G) +
        matchedA2_real w0 (matchedPeakZeta_real q G)) / (2 * phi1_real w0) := by positivity
  have hr : 2 * phi0_real w0 * ((1 + matchedA1_real w0 (matchedPeakZeta_real q G) +
        matchedA2_real w0 (matchedPeakZeta_real q G)) / (2 * phi1_real w0)) ≤
      Real.sqrt (matchedPeakB1_real w0 q G) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [e1, pow_two]; linarith
  generalize (1 + matchedA1_real w0 (matchedPeakZeta_real q G) +
        matchedA2_real w0 (matchedPeakZeta_real q G)) / (2 * phi1_real w0) = h at hh hh0 hr c2
  have hw : h ≤ (1 + matchedA1_real w0 (matchedPeakZeta_real q G) +
      matchedA2_real w0 (matchedPeakZeta_real q G) +
        Real.sqrt (matchedPeakB1_real w0 q G)) / 2 := by
    rw [hh]; rw [phi0_real] at hr; linarith
  nlinarith

/-- **Gain 1 at DC, gain `G` with zero slope at the center**: for `0 < w0 < π`, `q > 0` and
`G > 0`: `H(1) = 1`, `|H(e^{jw0})| = G`, and `|H(e^{jw})|²` has derivative 0 at `w0`. -/
theorem matchedPeak_real_match (w0 q G : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q)
    (hG : 0 < G) :
    zTransfer_real (matchedPeak_real w0 q G) 1 = 1 ∧
      ‖zTransfer_real (matchedPeak_real w0 q G) (exp (w0 * I))‖ = G ∧
      HasDerivAt (fun w : ℝ => ‖zTransfer_real (matchedPeak_real w0 q G) (exp (w * I))‖ ^ 2) 0
        w0 := by
  obtain ⟨hB1, hB2⟩ := matchedPeak_real_nonneg w0 q G h0 hπ hq hG
  have hζ := matchedPeakZeta_real_pos q G hq hG
  obtain ⟨h2, h1⟩ := matched_real_stable w0 _ h0 hζ
  have hP : 0 < denPower_real _ _ w0 := phiForm_real_den_pos _ _ w0 h2 h1
  have hφ := phi1_real_pos w0 h0 hπ
  have hd := (abs_lt.mp h1).1
  obtain ⟨e, e0, e1, e2⟩ := matchedNum_real_inverts _ _ _ (sq_nonneg _) hB1 hB2
  have hN : phiForm_real ((1 + (matchedPeak_real w0 q G).a1 + (matchedPeak_real w0 q G).a2) ^ 2)
      (matchedPeakB1_real w0 q G) (matchedPeakB2_real w0 q G) w0 =
      denPower_real (matchedPeak_real w0 q G).a1 (matchedPeak_real w0 q G).a2 w0 * G ^ 2 := by
    simp only [phiForm_real, phi2_real, phi0_real, matchedPeakB1_real, matchedPeakB2_real,
      matchedPeak_real]
    field_simp
    ring
  have hS : phiSlope_real ((1 + (matchedPeak_real w0 q G).a1 + (matchedPeak_real w0 q G).a2) ^ 2)
      (matchedPeakB1_real w0 q G) (matchedPeakB2_real w0 q G) w0 =
      denSlope_real (matchedPeak_real w0 q G).a1 (matchedPeak_real w0 q G).a2 w0 * G ^ 2 := by
    simp only [phiSlope_real, matchedPeakB1_real, matchedPeak_real]; ring
  refine ⟨?_, cookbook.norm_eq_of_normSq_eq _ _ hG.le ?_,
    hasDerivAt_norm_zTransfer_real_sq _ w0 (G ^ 2) _ _ _ h2 h1 e0 e1 e2 hN hS⟩
  · rw [zTransfer_real_one, show (matchedPeak_real w0 q G).b0 + (matchedPeak_real w0 q G).b1 +
      (matchedPeak_real w0 q G).b2 = _ from e, Real.sqrt_sq (by exact (by linarith : (0:ℝ) ≤
      1 + matchedA1_real w0 (matchedPeakZeta_real q G) +
        matchedA2_real w0 (matchedPeakZeta_real q G)))]
    rw [div_self (by exact (by linarith : (1 : ℝ) + matchedA1_real w0 (matchedPeakZeta_real q G) +
        matchedA2_real w0 (matchedPeakZeta_real q G) ≠ 0)), ofReal_one]
  · rw [← Complex.sq_norm, norm_zTransfer_real_sq_of _ w0 _ _ _ e0 e1 e2, hN]
    exact mul_div_cancel_left₀ _ hP.ne'

/-- **At 0 dB the filter does nothing**: for `0 < w0 < π`, `q > 0` and `G = 1`, `b0 = 1`,
`b1 = a1` and `b2 = a2`. -/
theorem matchedPeak_real_flat (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    (matchedPeak_real w0 q 1).b0 = 1 ∧
      (matchedPeak_real w0 q 1).b1 = (matchedPeak_real w0 q 1).a1 ∧
      (matchedPeak_real w0 q 1).b2 = (matchedPeak_real w0 q 1).a2 := by
  have hζ : 0 < matchedPeakZeta_real q 1 := by rw [matchedPeakZeta_real, Real.sqrt_one]; positivity
  obtain ⟨h2, h1⟩ := matched_real_stable w0 _ h0 hζ
  have hφ := phi1_real_pos w0 h0 hπ
  obtain ⟨hl, hr⟩ := abs_lt.mp h1
  obtain ⟨-, h2r⟩ := abs_lt.mp h2
  have hB2 : matchedPeakB2_real w0 q 1 = -4 * matchedA2_real w0 (matchedPeakZeta_real q 1) := by
    simp only [matchedPeakB2_real, denPower_real, denSlope_real, phiForm_real, phiSlope_real,
      phi2_real, phi0_real]
    field_simp
    ring
  have hB1 : matchedPeakB1_real w0 q 1 = (1 - matchedA1_real w0 (matchedPeakZeta_real q 1) +
      matchedA2_real w0 (matchedPeakZeta_real q 1)) ^ 2 := by
    simp only [matchedPeakB1_real, hB2, denSlope_real, phiSlope_real]
    ring
  simp only [matchedPeak_real, hB1, hB2, matchedB2_real, matchedB0_real, matchedB1_real,
    matchedW_real]
  generalize matchedA1_real w0 (matchedPeakZeta_real q 1) = a1 at hl hr
  generalize matchedA2_real w0 (matchedPeakZeta_real q 1) = a2 at hl hr h2r
  rw [Real.sqrt_sq (by linarith), Real.sqrt_sq (by linarith),
    show ((1 + a1 + a2 + (1 - a1 + a2)) / 2) ^ 2 + -4 * a2 = (1 - a2) ^ 2 by ring,
    Real.sqrt_sq (by linarith)]
  refine ⟨by ring, by ring, ?_⟩
  rw [show (1 + a1 + a2 + (1 - a1 + a2)) / 2 + (1 - a2) = 2 by ring]
  ring

/-! ## The simpler fits (section 5) -/

/-- `D = √((1 - f0²)² + f0²/q²)`, with `f0 = w0/π`. -/
noncomputable def matchedNyquistRoot_real (w0 q : ℝ) : ℝ :=
  Real.sqrt ((1 - (w0 / Real.pi) ^ 2) ^ 2 + (w0 / Real.pi) ^ 2 / q ^ 2)

/-- `D > 0` for `w0 > 0` and `q > 0`. -/
theorem matchedNyquistRoot_real_pos (w0 q : ℝ) (h0 : 0 < w0) (hq : 0 < q) :
    0 < matchedNyquistRoot_real w0 q := by
  have := Real.pi_pos
  exact Real.sqrt_pos.mpr (by positivity)

/-- The simpler low-pass, eqs. (46) and (47). -/
noncomputable def matchedLowPassSimple_real (w0 q : ℝ) : CoeffsReal :=
  let a1 := matchedA1_real w0 (1 / (2 * q))
  let a2 := matchedA2_real w0 (1 / (2 * q))
  let r1 := (1 - a1 + a2) * (w0 / Real.pi) ^ 2 / matchedNyquistRoot_real w0 q
  let b0 := ((1 + a1 + a2) + r1) / 2
  { b0 := b0, b1 := (1 + a1 + a2) - b0, b2 := 0, a1 := a1, a2 := a2 }

/-- The simpler high-pass, eqs. (48) and (49). -/
noncomputable def matchedHighPassSimple_real (w0 q : ℝ) : CoeffsReal :=
  let a1 := matchedA1_real w0 (1 / (2 * q))
  let a2 := matchedA2_real w0 (1 / (2 * q))
  let b0 := (1 - a1 + a2) / matchedNyquistRoot_real w0 q / 4
  { b0 := b0, b1 := -2 * b0, b2 := b0, a1 := a1, a2 := a2 }

/-- The simpler band-pass, eqs. (50) and (51), with `π·f0 = w0`. -/
noncomputable def matchedBandPassSimple_real (w0 q : ℝ) : CoeffsReal :=
  let a1 := matchedA1_real w0 (1 / (2 * q))
  let a2 := matchedA2_real w0 (1 / (2 * q))
  let r0 := (1 + a1 + a2) / (Real.pi * (w0 / Real.pi) * q)
  let r1 := (1 - a1 + a2) * (w0 / Real.pi / q) / matchedNyquistRoot_real w0 q
  let b1 := -(r1 / 2)
  let b0 := (r0 - b1) / 2
  { b0 := b0, b1 := b1, b2 := -b0 - b1, a1 := a1, a2 := a2 }

/-- **The simpler low-pass**, for `w0 > 0` and `q > 0`: `H(1) = 1`, and `|H(-1)|` is the
magnitude at Nyquist of the analog low-pass `1/(s² + s/q + 1)`, whose `s = j` is `w0` and
whose `s = j·π/w0` is Nyquist. -/
theorem matchedLowPassSimple_real_match (w0 q : ℝ) (h0 : 0 < w0) (hq : 0 < q) :
    zTransfer_real (matchedLowPassSimple_real w0 q) 1 = 1 ∧
      ‖zTransfer_real (matchedLowPassSimple_real w0 q) (-1)‖ =
        ‖transfer_real (cookbook.lowPass_real q) ((Real.pi / w0 : ℝ) * I)‖ := by
  obtain ⟨-, h⟩ := matched_real_stable_q w0 q h0 hq
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  have hπ := Real.pi_pos
  have hD := matchedNyquistRoot_real_pos w0 q h0 hq
  constructor
  · rw [zTransfer_real_one]
    simp only [matchedLowPassSimple_real]
    rw [show ∀ x y : ℝ, y + (x - y) + 0 = x by intros; ring, div_self (by linarith), ofReal_one]
  · have hs : matchedNyquistRoot_real w0 q ^ 2 = _ := Real.sq_sqrt (by positivity)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm (transfer_real _ _),
      cookbook.normSq_transfer_real_axis, zTransfer_real_neg_one, norm_real, Real.norm_eq_abs,
      sq_abs]
    simp only [matchedLowPassSimple_real, cookbook.lowPass_real]
    generalize matchedA1_real w0 (1 / (2 * q)) = a1 at hl hr
    generalize matchedA2_real w0 (1 / (2 * q)) = a2 at hl hr
    have hn : 1 - a1 + a2 ≠ 0 := by linarith
    rw [show (1 + a1 + a2 + (1 - a1 + a2) * (w0 / Real.pi) ^ 2 / matchedNyquistRoot_real w0 q) / 2 -
      (1 + a1 + a2 - (1 + a1 + a2 + (1 - a1 + a2) * (w0 / Real.pi) ^ 2 /
        matchedNyquistRoot_real w0 q) / 2) + 0 =
      (1 - a1 + a2) * ((w0 / Real.pi) ^ 2 / matchedNyquistRoot_real w0 q) by ring,
      mul_div_cancel_left₀ _ hn, div_pow, hs]
    field_simp
    ring

/-- **The simpler high-pass**, for `w0 > 0` and `q > 0`: the numerator is `b0·(1 - z⁻¹)²`
(`v` stands for `z⁻¹`), the denominator at `z = 1` is not 0, and `|H(-1)|` is the magnitude at
Nyquist of the analog high-pass `s²/(s² + s/q + 1)`. -/
theorem matchedHighPassSimple_real_match (w0 q : ℝ) (h0 : 0 < w0) (hq : 0 < q) :
    (∀ v : ℂ, ((matchedHighPassSimple_real w0 q).b0 : ℂ) +
        (matchedHighPassSimple_real w0 q).b1 * v + (matchedHighPassSimple_real w0 q).b2 * v ^ 2 =
          (matchedHighPassSimple_real w0 q).b0 * (1 - v) ^ 2) ∧
      1 + (matchedHighPassSimple_real w0 q).a1 + (matchedHighPassSimple_real w0 q).a2 ≠ 0 ∧
      ‖zTransfer_real (matchedHighPassSimple_real w0 q) (-1)‖ =
        ‖transfer_real (cookbook.highPass_real q) ((Real.pi / w0 : ℝ) * I)‖ := by
  obtain ⟨-, h⟩ := matched_real_stable_q w0 q h0 hq
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  have hπ := Real.pi_pos
  have hD := matchedNyquistRoot_real_pos w0 q h0 hq
  refine ⟨fun v => ?_, by simp only [matchedHighPassSimple_real]; linarith, ?_⟩
  · simp only [matchedHighPassSimple_real, ofReal_mul, ofReal_neg, ofReal_ofNat]
    ring
  · have hs : matchedNyquistRoot_real w0 q ^ 2 = _ := Real.sq_sqrt (by positivity)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm (transfer_real _ _),
      cookbook.normSq_transfer_real_axis, zTransfer_real_neg_one, norm_real, Real.norm_eq_abs,
      sq_abs]
    simp only [matchedHighPassSimple_real, cookbook.highPass_real]
    generalize matchedA1_real w0 (1 / (2 * q)) = a1 at hl hr
    generalize matchedA2_real w0 (1 / (2 * q)) = a2 at hl hr
    have hn : 1 - a1 + a2 ≠ 0 := by linarith
    rw [show ∀ x y : ℝ, x / y / 4 - -2 * (x / y / 4) + x / y / 4 = x * (1 / y) by intros; ring,
      mul_div_cancel_left₀ _ hn, div_pow, hs]
    field_simp
    ring

/-- **The simpler band-pass**, for `w0 > 0` and `q > 0`: `H(1) = 0` with a nonzero denominator;
as functions of the frequency `w` (radians per sample), `H(e^{jw})` and the analog band-pass
`(s/q)/(s² + s/q + 1)` at `s = j·w/w0` both have derivative `j/(w0·q)` at `w = 0`; and `|H(-1)|`
is that band-pass's magnitude at Nyquist. -/
theorem matchedBandPassSimple_real_match (w0 q : ℝ) (h0 : 0 < w0) (hq : 0 < q) :
    1 + (matchedBandPassSimple_real w0 q).a1 + (matchedBandPassSimple_real w0 q).a2 ≠ 0 ∧
      zTransfer_real (matchedBandPassSimple_real w0 q) 1 = 0 ∧
      HasDerivAt (fun w : ℝ => zTransfer_real (matchedBandPassSimple_real w0 q) (exp (w * I)))
        (I / ((w0 * q : ℝ) : ℂ)) 0 ∧
      HasDerivAt (fun w : ℝ => transfer_real (cookbook.bandPassPeak_real q) ((w / w0 : ℝ) * I))
        (I / ((w0 * q : ℝ) : ℂ)) 0 ∧
      ‖zTransfer_real (matchedBandPassSimple_real w0 q) (-1)‖ =
        ‖transfer_real (cookbook.bandPassPeak_real q) ((Real.pi / w0 : ℝ) * I)‖ := by
  obtain ⟨-, h⟩ := matched_real_stable_q w0 q h0 hq
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  have hπ := Real.pi_pos
  have hD := matchedNyquistRoot_real_pos w0 q h0 hq
  have hd : 1 + (matchedBandPassSimple_real w0 q).a1 +
      (matchedBandPassSimple_real w0 q).a2 ≠ 0 := by
    simp only [matchedBandPassSimple_real]; linarith
  have hsum : (matchedBandPassSimple_real w0 q).b0 + (matchedBandPassSimple_real w0 q).b1 +
      (matchedBandPassSimple_real w0 q).b2 = 0 := by simp only [matchedBandPassSimple_real]; ring
  have hdiff : (matchedBandPassSimple_real w0 q).b0 - (matchedBandPassSimple_real w0 q).b2 =
      (1 + (matchedBandPassSimple_real w0 q).a1 + (matchedBandPassSimple_real w0 q).a2) /
        (w0 * q) := by
    simp only [matchedBandPassSimple_real]
    rw [mul_div_cancel₀ _ hπ.ne']; ring
  refine ⟨hd, by rw [zTransfer_real_one, hsum, zero_div, ofReal_zero], ?_, ?_, ?_⟩
  · generalize matchedBandPassSimple_real w0 q = c at hd hsum hdiff
    have hv : HasDerivAt (fun w : ℝ => (exp (w * I))⁻¹) (-I) 0 := by
      have h1 : HasDerivAt (fun w : ℝ => (w : ℂ) * I) I 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I
      have h2 := h1.cexp.fun_inv (exp_ne_zero _)
      simpa using h2
    have hpoly : ∀ x y t : ℂ, HasDerivAt
        (fun w : ℝ => t + x * (exp (w * I))⁻¹ + y * (exp (w * I))⁻¹ ^ 2) (-(x + 2 * y) * I) 0 := by
      intro x y t
      refine (((hv.const_mul x).const_add t).add ((hv.fun_pow 2).const_mul y)).congr_deriv ?_
      simp; ring
    have hd' : (1 : ℂ) + c.a1 + c.a2 ≠ 0 := by exact_mod_cast hd
    have hs' : (c.b0 : ℂ) + c.b1 + c.b2 = 0 := by exact_mod_cast hsum
    have hq' : ((w0 * q : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    have hdf : ((c.b0 : ℂ) - c.b2) * ((w0 * q : ℝ) : ℂ) = 1 + c.a1 + c.a2 := by
      have : (c.b0 - c.b2) * (w0 * q) = 1 + c.a1 + c.a2 := by
        rw [hdiff]; field_simp
      exact_mod_cast this
    refine ((hpoly c.b1 c.b2 c.b0).fun_div (hpoly c.a1 c.a2 1) (by simpa using hd')).congr_deriv ?_
    simp only [ofReal_zero, zero_mul, exp_zero, inv_one, mul_one, one_pow, hs', sub_zero]
    rw [div_eq_div_iff (pow_ne_zero _ hd') hq']
    linear_combination (I * (1 + c.a1 + c.a2)) * hdf -
      (I * ((w0 * q : ℝ) : ℂ) * (1 + c.a1 + c.a2)) * hs'
  · have h1 : HasDerivAt (fun w : ℝ => ((w / w0 : ℝ) : ℂ) * I) ((1 / w0 : ℝ) * I) 0 :=
      (((hasDerivAt_id (0 : ℝ)).div_const w0).ofReal_comp).mul_const I
    have hq' : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
    have hw' : (w0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr h0.ne'
    have hn := (((h1.fun_pow 2).const_mul (0 : ℂ)).add (h1.const_mul ((1 / q : ℝ) : ℂ))).add_const
      (0 : ℂ)
    have hd := (((h1.fun_pow 2).const_mul (1 : ℂ)).add (h1.const_mul ((1 / q : ℝ) : ℂ))).add_const
      (1 : ℂ)
    have hf := hn.fun_div hd (by simp)
    simp only [transfer_real, cookbook.bandPassPeak_real, ofReal_zero, ofReal_one]
    refine hf.congr_deriv ?_
    simp
    field_simp
  · have hs : matchedNyquistRoot_real w0 q ^ 2 = _ := Real.sq_sqrt (by positivity)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm (transfer_real _ _),
      cookbook.normSq_transfer_real_axis, zTransfer_real_neg_one, norm_real, Real.norm_eq_abs,
      sq_abs]
    simp only [matchedBandPassSimple_real, cookbook.bandPassPeak_real]
    generalize matchedA1_real w0 (1 / (2 * q)) = a1 at hl hr
    generalize matchedA2_real w0 (1 / (2 * q)) = a2 at hl hr
    have hn : 1 - a1 + a2 ≠ 0 := by linarith
    generalize ((1 + a1 + a2) / (Real.pi * (w0 / Real.pi) * q) -
      -((1 - a1 + a2) * (w0 / Real.pi / q) / matchedNyquistRoot_real w0 q / 2)) / 2 = b0
    rw [show b0 - -((1 - a1 + a2) * (w0 / Real.pi / q) / matchedNyquistRoot_real w0 q / 2) +
        (-b0 - -((1 - a1 + a2) * (w0 / Real.pi / q) / matchedNyquistRoot_real w0 q / 2)) =
      (1 - a1 + a2) * ((w0 / Real.pi / q) / matchedNyquistRoot_real w0 q) by ring,
      mul_div_cancel_left₀ _ hn, div_pow, hs]
    field_simp
    ring

/-! ## The code's rearranged expressions

The Rust code computes the formulas above rearranged, so that rounding hurts less at low cutoffs.
The definitions below follow the code's expressions on real numbers, with `expm1(x)` as
`e^x - 1` and `0.5·x` as `x/2`. They include the code's limits on `a1`, `a2`, `δ` and the low-pass's
`B1`; on real numbers those change nothing, except `a1` when `1 + a1 + a2` or `1 - a1 + a2` is
below `2^(-52)`. -/

/-- The code's `s0`, for `1 + a1 + a2`. -/
noncomputable def matchedS0_real (w0 ζ : ℝ) : ℝ :=
  if ζ ≤ 1 then
    (Real.exp (-ζ * w0) - 1) * (Real.exp (-ζ * w0) - 1) + 4 * Real.exp (-ζ * w0) *
      (Real.sin (Real.sqrt (1 - ζ * ζ) * w0 / 2) * Real.sin (Real.sqrt (1 - ζ * ζ) * w0 / 2))
  else
    (Real.exp (-w0 / (ζ + Real.sqrt (ζ * ζ - 1))) - 1) *
      (Real.exp (-(ζ + Real.sqrt (ζ * ζ - 1)) * w0) - 1)

/-- `s0 = 1 + a1 + a2`, for every real `w0` and `ζ`: a half-angle identity for `ζ ≤ 1`, and
`(ζ + √(ζ² - 1))·(ζ - √(ζ² - 1)) = 1` for `ζ > 1`. -/
theorem matchedS0_real_eq (w0 ζ : ℝ) :
    matchedS0_real w0 ζ = 1 + matchedA1_real w0 ζ + matchedA2_real w0 ζ := by
  by_cases h : ζ ≤ 1
  · rw [matchedS0_real, ite_eq_left h, matchedA1_real, ite_eq_left h, matchedA2_real,
      show -2 * ζ * w0 = -ζ * w0 + -ζ * w0 by ring, Real.exp_add]
    generalize Real.sqrt (1 - ζ * ζ) * w0 = x
    have h1 : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      rw [Real.sin_sq, ← mul_div_cancel₀ x (two_ne_zero' ℝ), Real.cos_two_mul,
        mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
      ring
    rw [h1]; ring
  · obtain ⟨e1, e2, -⟩ := matched_real_poles_real w0 ζ (not_le.mp h)
    have hr := Real.sqrt_nonneg (ζ * ζ - 1)
    have hr2 : Real.sqrt (ζ * ζ - 1) ^ 2 = ζ * ζ - 1 := Real.sq_sqrt (by nlinarith)
    rw [matchedS0_real, ite_eq_right h, e1, e2]
    generalize Real.sqrt (ζ * ζ - 1) = r at hr hr2
    have hρ : ζ + r ≠ 0 := by linarith
    have e : -w0 / (ζ + r) = (-ζ + r) * w0 := by
      rw [div_eq_iff hρ]; linear_combination (-w0) * hr2
    rw [e, show -(ζ + r) * w0 = (-ζ - r) * w0 by ring]
    ring

/-- The code's `d = -expm1(-2·ζ·w0)`, for `1 - a2`. -/
noncomputable def matchedD_real (w0 ζ : ℝ) : ℝ := -(Real.exp (-2 * ζ * w0) - 1)

/-- `d = 1 - a2`. -/
theorem matchedD_real_eq (w0 ζ : ℝ) : matchedD_real w0 ζ = 1 - matchedA2_real w0 ζ := by
  rw [matchedD_real, matchedA2_real]; ring

/-- The code's `a2`, kept in `[0, 1 - 2^(-53)]`. -/
noncomputable def matchedA2Code_real (w0 ζ : ℝ) : ℝ :=
  if 1 ≤ matchedA2_real w0 ζ then 1 - 2 ^ (-53 : ℤ)
  else if matchedA2_real w0 ζ < 0 then 0 else matchedA2_real w0 ζ

/-- The limits on `a2` change nothing, for `w0 > 0` and `ζ > 0`. -/
theorem matchedA2Code_real_eq (w0 ζ : ℝ) (h0 : 0 < w0) (hζ : 0 < ζ) :
    matchedA2Code_real w0 ζ = matchedA2_real w0 ζ := by
  have h := (abs_lt.mp (matched_real_stable w0 ζ h0 hζ).1).2
  have h' : 0 < matchedA2_real w0 ζ := Real.exp_pos _
  rw [matchedA2Code_real, ite_eq_right h.not_ge, ite_eq_right h'.not_gt]

/-- The code's `a1`: `s0 - (1 + a2)`, kept in `[-l, l]` for `l = 1 + a2 - 2^(-52)`. -/
noncomputable def matchedA1Code_real (w0 ζ : ℝ) : ℝ :=
  let l := 1 + matchedA2Code_real w0 ζ - 2 ^ (-52 : ℤ)
  let a1 := matchedS0_real w0 ζ - (1 + matchedA2_real w0 ζ)
  if a1 < -l then -l else if l < a1 then l else a1

/-- `1 + a1 + a2` and `1 - a1 + a2` are at least `2^(-52)`, so the limits on `a1` change nothing. -/
def matchedMargin_real (w0 ζ : ℝ) : Prop :=
  2 ^ (-52 : ℤ) ≤ 1 + matchedA1_real w0 ζ + matchedA2_real w0 ζ ∧
    2 ^ (-52 : ℤ) ≤ 1 - matchedA1_real w0 ζ + matchedA2_real w0 ζ

/-- The code's `a1` is eq. (12)'s, for `w0 > 0`, `ζ > 0` and `matchedMargin_real w0 ζ`. -/
theorem matchedA1Code_real_eq (w0 ζ : ℝ) (h0 : 0 < w0) (hζ : 0 < ζ)
    (hm : matchedMargin_real w0 ζ) : matchedA1Code_real w0 ζ = matchedA1_real w0 ζ := by
  obtain ⟨h1, h2⟩ := hm
  simp only [matchedA1Code_real, matchedA2Code_real_eq w0 ζ h0 hζ, matchedS0_real_eq]
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  ring

/-- Without that margin, the code's `a1` is within `2^(-52)` of eq. (12)'s, for `w0 > 0` and
`ζ > 0`. -/
theorem matchedA1Code_real_close (w0 ζ : ℝ) (h0 : 0 < w0) (hζ : 0 < ζ) :
    |matchedA1Code_real w0 ζ - matchedA1_real w0 ζ| ≤ 2 ^ (-52 : ℤ) := by
  obtain ⟨h1, h2⟩ := abs_lt.mp (matched_real_stable w0 ζ h0 hζ).2
  have he : (0 : ℝ) < 2 ^ (-52 : ℤ) := by positivity
  simp only [matchedA1Code_real, matchedA2Code_real_eq w0 ζ h0 hζ, matchedS0_real_eq]
  rw [abs_le]
  split_ifs <;> constructor <;> linarith

/-- The code's `φ0 = cos²(w/2)`. -/
theorem phi0_real_eq_code (w : ℝ) : Real.cos (w / 2) * Real.cos (w / 2) = phi0_real w := by
  rw [phi0_real, phi1_real, Real.sin_sq]; ring

/-- The code's `D`, with `m = expm1(-ζ·w0)²`: `m - 4·e·sin(k·w0/2)·sin((ζ²/k)·w0/2)` with
`k = 1 + √(1 - ζ²)` if `ζ ≤ 1`, and `s0 - 4·e·φ1` if not. -/
noncomputable def matchedExcessCode_real (w0 ζ : ℝ) : ℝ :=
  if ζ ≤ 1 then
    (Real.exp (-ζ * w0) - 1) * (Real.exp (-ζ * w0) - 1) - 4 * Real.exp (-ζ * w0) *
      (Real.sin ((1 + Real.sqrt (1 - ζ * ζ)) * w0 / 2) *
        Real.sin (ζ * ζ / (1 + Real.sqrt (1 - ζ * ζ)) * w0 / 2))
  else matchedS0_real w0 ζ - 4 * Real.exp (-ζ * w0) * phi1_real w0

/-- The code's `D` is `1 + a1 + a2 - 4·e·φ1`, for every real `w0` and `ζ ≥ 0`. -/
theorem matchedExcessCode_real_eq (w0 ζ : ℝ) (hζ : 0 ≤ ζ) :
    matchedExcessCode_real w0 ζ = matchedExcess_real w0 ζ := by
  by_cases h : ζ ≤ 1
  · have hr := Real.sqrt_nonneg (1 - ζ * ζ)
    have hr2 : Real.sqrt (1 - ζ * ζ) ^ 2 = 1 - ζ * ζ := Real.sq_sqrt (by nlinarith)
    rw [matchedExcessCode_real, ite_eq_left h, matchedExcess_real, matchedA1_real, ite_eq_left h,
      matchedA2_real, show -2 * ζ * w0 = -ζ * w0 + -ζ * w0 by ring, Real.exp_add]
    generalize Real.sqrt (1 - ζ * ζ) = r at hr hr2
    have hk : 1 + r ≠ 0 := by linarith
    have e : ζ * ζ / (1 + r) = 1 - r := by rw [div_eq_iff hk]; linear_combination hr2
    have hs : Real.sin ((1 + r) * w0 / 2) * Real.sin ((1 - r) * w0 / 2) =
        (Real.cos (r * w0) - Real.cos w0) / 2 := by
      have h1 := Real.cos_sub ((1 + r) * w0 / 2) ((1 - r) * w0 / 2)
      have h2 := Real.cos_add ((1 + r) * w0 / 2) ((1 - r) * w0 / 2)
      rw [show (1 + r) * w0 / 2 - (1 - r) * w0 / 2 = r * w0 by ring] at h1
      rw [show (1 + r) * w0 / 2 + (1 - r) * w0 / 2 = w0 by ring] at h2
      rw [h1, h2]
      ring
    rw [e, hs, cos_eq_phi1_real w0]
    ring
  · rw [matchedExcessCode_real, ite_eq_right h, matchedS0_real_eq, matchedExcess_real]

/-- The code's `m = expm1(-ζ·w0)²`. -/
theorem matchedM_real_eq_code (w0 ζ : ℝ) :
    (Real.exp (-ζ * w0) - 1) * (Real.exp (-ζ * w0) - 1) = matchedM_real w0 ζ := by
  rw [matchedM_real]; ring

/-- The code's `r = D - 2·m·φ1`. -/
noncomputable def matchedRCode_real (w0 ζ : ℝ) : ℝ :=
  matchedExcessCode_real w0 ζ -
    2 * ((Real.exp (-ζ * w0) - 1) * (Real.exp (-ζ * w0) - 1)) * phi1_real w0

/-- `r = 1 + a1 + a2 - 2·(1 + a2)·φ1`, for every real `w0` and `ζ ≥ 0`. -/
theorem matchedRCode_real_eq (w0 ζ : ℝ) (hζ : 0 ≤ ζ) :
    matchedRCode_real w0 ζ = 1 + matchedA1_real w0 ζ + matchedA2_real w0 ζ -
      2 * (1 + matchedA2_real w0 ζ) * phi1_real w0 := by
  have h : matchedA2_real w0 ζ = Real.exp (-ζ * w0) ^ 2 := by
    rw [matchedA2_real, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [matchedRCode_real, matchedExcessCode_real_eq w0 ζ hζ, matchedExcess_real, h]
  ring

/-- `r² + 4·d²·φ0·φ1 = A0·φ0 + A1·φ1 + A2·φ2`, for `r = 1 + a1 + a2 - 2·(1 + a2)·φ1` and
`d = 1 - a2`. -/
theorem matchedP_real_eq (a1 a2 w : ℝ) :
    (1 + a1 + a2 - 2 * (1 + a2) * phi1_real w) * (1 + a1 + a2 - 2 * (1 + a2) * phi1_real w) +
      4 * ((1 - a2) * (1 - a2)) * (phi0_real w * phi1_real w) = denPower_real a1 a2 w := by
  simp only [denPower_real, phiForm_real, phi2_real, phi0_real]
  ring

/-- The code's `δ = D/(2·φ1)`, kept in `[0, m]`. -/
noncomputable def matchedDeltaCode_real (w0 ζ : ℝ) : ℝ :=
  let m := (Real.exp (-ζ * w0) - 1) * (Real.exp (-ζ * w0) - 1)
  let δ := matchedExcessCode_real w0 ζ / (2 * phi1_real w0)
  if δ < 0 then 0 else if m < δ then m else δ

/-- The limits on `δ` change nothing, for `0 < w0 < π` and `ζ > 0`. -/
theorem matchedDeltaCode_real_eq (w0 ζ : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hζ : 0 < ζ) :
    matchedDeltaCode_real w0 ζ = matchedDelta_real w0 ζ := by
  obtain ⟨h1, h2⟩ := matchedDelta_real_mem w0 ζ h0 hπ hζ
  simp only [matchedDeltaCode_real, matchedM_real_eq_code, matchedExcessCode_real_eq w0 ζ hζ.le]
  rw [← matchedDelta_real, ite_eq_right h1.not_gt, ite_eq_right h2.not_gt]

/-- The low-pass's `B1` as the code computes it, with `s = sin(w0/2)` and `t = 2·q·d·s`, kept at 0
or above. -/
noncomputable def matchedLowPassB1Code_real (w0 q : ℝ) : ℝ :=
  let ζ := 1 / (2 * q)
  let s0 := matchedS0_real w0 ζ
  let r := matchedRCode_real w0 ζ
  let t := 2 * q * matchedD_real w0 ζ * Real.sin (w0 / 2)
  let B1 := (Real.cos (w0 / 2) * Real.cos (w0 / 2) * ((t - s0) * (t + s0)) + q * r * (q * r)) /
    phi1_real w0
  if B1 < 0 then 0 else B1

/-- It is eq. (32)'s, and the limit changes nothing, for `0 < w0 < π` and `q > 0`. -/
theorem matchedLowPassB1Code_real_eq (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    matchedLowPassB1Code_real w0 q = matchedLowPassB1_real w0 q := by
  have hB : ∀ a1 a2 : ℝ, phi0_real w0 *
      ((2 * q * (1 - a2) * Real.sin (w0 / 2) - (1 + a1 + a2)) *
        (2 * q * (1 - a2) * Real.sin (w0 / 2) + (1 + a1 + a2))) +
      q * (1 + a1 + a2 - 2 * (1 + a2) * phi1_real w0) *
        (q * (1 + a1 + a2 - 2 * (1 + a2) * phi1_real w0)) =
      denPower_real a1 a2 w0 * q ^ 2 - (1 + a1 + a2) ^ 2 * phi0_real w0 := by
    intro a1 a2
    simp only [denPower_real, phiForm_real, phi2_real, phi0_real, phi1_real]
    ring
  simp only [matchedLowPassB1Code_real, matchedS0_real_eq, matchedD_real_eq, phi0_real_eq_code,
    matchedRCode_real_eq w0 (1 / (2 * q)) (by positivity), hB]
  rw [← matchedLowPassB1_real, ite_eq_right (matchedLowPassB1_real_nonneg w0 q h0 hπ hq).not_gt]

/-- The matched low-pass as the code computes it. -/
noncomputable def matchedLowPassCode_real (w0 q : ℝ) : CoeffsReal :=
  let a1 := matchedA1Code_real w0 (1 / (2 * q))
  let a2 := matchedA2Code_real w0 (1 / (2 * q))
  let b0 := ((1 + a1 + a2) + Real.sqrt (matchedLowPassB1Code_real w0 q)) / 2
  { b0 := b0, b1 := (1 + a1 + a2) - b0, b2 := 0, a1 := a1, a2 := a2 }

/-- The code's low-pass is eqs. (31) to (34), for `0 < w0 < π`, `q > 0` and the margin of
`matchedMargin_real`. -/
theorem matchedLowPassCode_real_eq (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q)
    (hm : matchedMargin_real w0 (1 / (2 * q))) :
    matchedLowPassCode_real w0 q = matchedLowPass_real w0 q := by
  have hζ : 0 < 1 / (2 * q) := by positivity
  simp only [matchedLowPassCode_real, matchedLowPass_real,
    matchedLowPassB1Code_real_eq w0 q h0 hπ hq, matchedA1Code_real_eq w0 _ h0 hζ hm,
    matchedA2Code_real_eq w0 _ h0 hζ]

/-- The matched high-pass as the code computes it. -/
noncomputable def matchedHighPassCode_real (w0 q : ℝ) : CoeffsReal :=
  let ζ := 1 / (2 * q)
  let r := matchedRCode_real w0 ζ
  let d := matchedD_real w0 ζ
  let P := r * r + 4 * (d * d) * (Real.cos (w0 / 2) * Real.cos (w0 / 2) * phi1_real w0)
  let b0 := q * Real.sqrt P / (4 * phi1_real w0)
  { b0 := b0, b1 := -2 * b0, b2 := b0, a1 := matchedA1Code_real w0 ζ,
    a2 := matchedA2Code_real w0 ζ }

/-- The code's high-pass is eq. (36), for `w0 > 0`, `q > 0` and the margin of
`matchedMargin_real`. -/
theorem matchedHighPassCode_real_eq (w0 q : ℝ) (h0 : 0 < w0) (hq : 0 < q)
    (hm : matchedMargin_real w0 (1 / (2 * q))) :
    matchedHighPassCode_real w0 q = matchedHighPass_real w0 q := by
  have hζ : 0 < 1 / (2 * q) := by positivity
  simp only [matchedHighPassCode_real, matchedHighPass_real, matchedA1Code_real_eq w0 _ h0 hζ hm,
    matchedA2Code_real_eq w0 _ h0 hζ, phi0_real_eq_code, matchedD_real_eq,
    matchedRCode_real_eq w0 _ hζ.le, matchedP_real_eq]

/-- The matched band-pass as the code computes it. -/
noncomputable def matchedBandPassCode_real (w0 q : ℝ) : CoeffsReal :=
  let ζ := 1 / (2 * q)
  let e := Real.exp (-ζ * w0)
  let m := (Real.exp (-ζ * w0) - 1) * (Real.exp (-ζ * w0) - 1)
  let δ := matchedDeltaCode_real w0 ζ
  let g := m - δ
  let B1 := 4 * g * (Real.cos (w0 / 2) * Real.cos (w0 / 2) * (m + δ + 4 * e) + phi1_real w0 * g)
  let b1 := -(Real.sqrt B1 / 2)
  let b0 := (Real.sqrt (δ * (δ + 4 * e) + b1 * b1) - b1) / 2
  { b0 := b0, b1 := b1, b2 := -b0 - b1, a1 := matchedA1Code_real w0 ζ,
    a2 := matchedA2Code_real w0 ζ }

/-- The code's band-pass is eqs. (39) to (41), for `0 < w0 < π`, `q > 0` and the margin of
`matchedMargin_real`. -/
theorem matchedBandPassCode_real_eq (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q)
    (hm : matchedMargin_real w0 (1 / (2 * q))) :
    matchedBandPassCode_real w0 q = matchedBandPass_real w0 q := by
  have hζ : 0 < 1 / (2 * q) := by positivity
  obtain ⟨e2, e1⟩ := matchedBeta_real_eq_poles w0 (1 / (2 * q)) (phi1_real_pos w0 h0 hπ).ne'
  simp only [matchedBandPassCode_real, matchedBandPass_real, matchedBandPassB1_real,
    matchedBandPassB2_real, matchedA1Code_real_eq w0 _ h0 hζ hm, matchedA2Code_real_eq w0 _ h0 hζ,
    matchedM_real_eq_code, matchedDeltaCode_real_eq w0 _ h0 hπ hζ, phi0_real_eq_code]
  rw [← matchedBeta1_real, ← matchedBeta2_real, e1, e2]
  simp only [← pow_two]

/-- The matched peaking EQ as the code computes it. -/
noncomputable def matchedPeakCode_real (w0 q G : ℝ) : CoeffsReal :=
  let ζ := matchedPeakZeta_real q G
  let s0 := matchedS0_real w0 ζ
  let e := Real.exp (-ζ * w0)
  let m := (Real.exp (-ζ * w0) - 1) * (Real.exp (-ζ * w0) - 1)
  let δ := matchedDeltaCode_real w0 ζ
  let g := m - δ
  let h := s0 / (2 * phi1_real w0)
  let k := 2 * (Real.cos (w0 / 2) * Real.cos (w0 / 2)) * h
  let c1 := G * G *
    (4 * g * (Real.cos (w0 / 2) * Real.cos (w0 / 2) * (m + δ + 4 * e) + phi1_real w0 * g))
  let c2 := G * G * (δ * (δ + 4 * e))
  let r1 := Real.sqrt (c1 + k * k)
  let w := (s0 + r1) / 2
  let v := c1 / (r1 + k) / 2
  let b0 := (w + Real.sqrt (v * (w + h) + c2)) / 2
  { b0 := b0, b1 := (s0 - r1) / 2, b2 := -(c2 - h * h) / (4 * b0),
    a1 := matchedA1Code_real w0 ζ, a2 := matchedA2Code_real w0 ζ }

/-- The code's peaking EQ is eqs. (44), (45) and (29), for `0 < w0 < π`, `q > 0`, `G > 0` and
the margin of `matchedMargin_real`. -/
theorem matchedPeakCode_real_eq (w0 q G : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q)
    (hG : 0 < G) (hm : matchedMargin_real w0 (matchedPeakZeta_real q G)) :
    matchedPeakCode_real w0 q G = matchedPeak_real w0 q G := by
  have hζ := matchedPeakZeta_real_pos q G hq hG
  have hφ := phi1_real_pos w0 h0 hπ
  have hφ0 : 0 < phi0_real w0 := by
    have := Real.cos_pos_of_mem_Ioo (x := w0 / 2) ⟨by linarith, by linarith⟩
    rw [phi0_real, phi1_real, Real.sin_sq, sub_sub_cancel]
    positivity
  have hs := (abs_lt.mp (matched_real_stable w0 _ h0 hζ).2).1
  obtain ⟨hB1, -⟩ := matchedPeak_real_nonneg w0 q G h0 hπ hq hG
  obtain ⟨e1, e2⟩ := matchedPeakB_real_eq w0 q G hφ.ne'
  have hs' : 0 < 1 + matchedA1_real w0 (matchedPeakZeta_real q G) +
      matchedA2_real w0 (matchedPeakZeta_real q G) := by linarith
  simp only [matchedPeakCode_real, matchedPeak_real, matchedA1Code_real_eq w0 _ h0 hζ hm,
    matchedA2Code_real_eq w0 _ h0 hζ, matchedM_real_eq_code,
    matchedDeltaCode_real_eq w0 _ h0 hπ hζ, phi0_real_eq_code]
  have b1 : ∀ δ e m : ℝ, 4 * (m - δ) * (phi0_real w0 * (m + δ + 4 * e) + phi1_real w0 * (m - δ)) =
      matchedBeta1_real δ e m w0 := fun _ _ _ => rfl
  have b2 : ∀ δ e : ℝ, δ * (δ + 4 * e) = matchedBeta2_real δ e := fun _ _ => rfl
  simp only [b1, b2]
  simp only [matchedS0_real_eq, matchedB2_real, matchedB0_real, matchedB1_real, matchedW_real,
    Real.sqrt_sq hs'.le]
  rw [← e1, ← e2]
  have hr := Real.sqrt_nonneg (matchedPeakB1_real w0 q G)
  have hr2 := Real.sq_sqrt hB1
  generalize Real.sqrt (matchedPeakB1_real w0 q G) = r1 at hr hr2 ⊢
  generalize matchedPeakB1_real w0 q G = B1 at e1 hr2
  generalize matchedPeakB2_real w0 q G = B2 at e2 ⊢
  generalize G * G * matchedBeta1_real _ _ _ w0 = c1 at e1 ⊢
  generalize G * G * matchedBeta2_real _ _ = c2 at e2 ⊢
  generalize 1 + matchedA1_real w0 (matchedPeakZeta_real q G) +
    matchedA2_real w0 (matchedPeakZeta_real q G) = s at hs' e1 e2 ⊢
  rw [phi0_real] at *
  generalize phi1_real w0 = φ at *
  have ks : s = 2 * φ * (s / (2 * φ)) := by field_simp
  have hh : 0 < s / (2 * φ) := by positivity
  generalize s / (2 * φ) = h at *
  have hk : 0 < r1 + 2 * (1 - φ) * h := by positivity
  have hv : c1 / (r1 + 2 * (1 - φ) * h) = r1 - 2 * (1 - φ) * h := by
    rw [div_eq_iff hk.ne']; linear_combination -hr2 - e1
  have kw : (r1 - 2 * (1 - φ) * h) / 2 * ((s + r1) / 2 + h) + c2 = ((s + r1) / 2) ^ 2 + B2 := by
    rw [e2, ks]; ring
  rw [hv, kw]

end conjure_dsp_lib.biquad

end
