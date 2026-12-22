module

public import ConjureDSPLib.Biquad.Exact
public import ConjureDSPLib.Analog.CookbookExact

/-!
# The Audio EQ Cookbook's biquads in exact arithmetic

The formula of `CoeffsF64::band_pass` (`src/biquad/cookbook.rs`) on real numbers, for a real `w0`
(the center frequency in radians per sample) and a real `q`: with `alpha = sin(w0)/(2·q)`
(`cookbookAlpha_real`) and `a0 = 1 + alpha`, `bandPass_real w0 q` has

```text
b0 = alpha/a0    b1 = 0                  b2 = -(alpha/a0)
a1 = -2·cos(w0)/a0                       a2 = (1 - alpha)/a0
```

The digital transfer function at a complex `z` is `zTransfer_real` (`Biquad/Exact.lean`); `j` is
the imaginary unit (`Complex.I`). For `0 < w0 < π` and `q > 0`, this file proves:

1. `cookbookAlpha_real_pos`: `alpha > 0`.
2. `bandPass_real_eq_bilinear`: the coefficients are those of the bilinear transform
   `bilinear_real`, with `K = tan(w0/2)`, of the Cookbook's analog section
   `(s/q)/(s² + s/q + 1)` (`analog.cookbook.bandPassPeak_real q`).
3. `bandPass_real_center`: the transfer function at `z = e^{j·w0}` is 1.
4. `bandPass_real_axis`: at `z = e^{jw}`, for every real `w`, it is
   `j·alpha·sin w / ((cos w - cos w0) + j·alpha·sin w)`; `bandPass_real_norm_le_one`: its
   magnitude there is at most 1.
5. `bandPass_real_dc`, `bandPass_real_nyquist`: it is 0 at `z = 1` and at `z = -1`, and its
   denominator there is not 0.
6. `bandPass_real_stable`: `|a2| < 1` and `|a1| < 1 + a2`.
-/

@[expose] public section

namespace conjure_dsp_lib.biquad

open conjure_dsp_lib.analog Complex

/-- The Cookbook's `alpha = sin(w0)/(2·q)`. -/
noncomputable def cookbookAlpha_real (w0 q : ℝ) : ℝ := Real.sin w0 / (2 * q)

/-- The Cookbook's band-pass with constant 0 dB peak gain, on real numbers, normalized by
`a0 = 1 + alpha`. -/
noncomputable def bandPass_real (w0 q : ℝ) : CoeffsReal where
  b0 := cookbookAlpha_real w0 q / (1 + cookbookAlpha_real w0 q)
  b1 := 0
  b2 := -(cookbookAlpha_real w0 q / (1 + cookbookAlpha_real w0 q))
  a1 := -2 * Real.cos w0 / (1 + cookbookAlpha_real w0 q)
  a2 := (1 - cookbookAlpha_real w0 q) / (1 + cookbookAlpha_real w0 q)

/-- `alpha > 0` for `0 < w0 < π` and `q > 0`. -/
theorem cookbookAlpha_real_pos (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    0 < cookbookAlpha_real w0 q :=
  div_pos (Real.sin_pos_of_pos_of_lt_pi h0 hπ) (by linarith)

/-- **The closed form is the bilinear transform.** For `0 < w0 < π` and `q > 0`, the
coefficients equal those of the bilinear transform, with `K = tan(w0/2)`, of the Cookbook's
analog section `(s/q)/(s² + s/q + 1)`. -/
theorem bandPass_real_eq_bilinear (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    bandPass_real w0 q = bilinear_real (cookbook.bandPassPeak_real q) (Real.tan (w0 / 2)) := by
  have hc : 0 < Real.cos (w0 / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin (w0 / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hp := Real.sin_sq_add_cos_sq (w0 / 2)
  have hsin : Real.sin w0 = 2 * Real.sin (w0 / 2) * Real.cos (w0 / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have hcos : Real.cos w0 = Real.cos (w0 / 2) ^ 2 - Real.sin (w0 / 2) ^ 2 := by
    rw [← Real.cos_two_mul']; congr 1; ring
  simp only [bandPass_real, cookbookAlpha_real, bilinear_real, bilinearA0_real,
    cookbook.bandPassPeak_real, Real.tan_eq_sin_div_cos, hsin, hcos]
  generalize Real.sin (w0 / 2) = s at hs hp
  generalize Real.cos (w0 / 2) = c at hc hp
  -- Both normalizing terms, over a common denominator.
  have hA : 1 + 2 * s * c / (2 * q) = (q + s * c) / q := by field_simp
  have hB : 1 + 1 / q * (s / c) + 1 * (s / c) ^ 2 = (q + s * c) / (q * c ^ 2) := by
    field_simp; linear_combination q * hp
  have hN : 0 < q + s * c := by positivity
  rw [hA, hB]
  congr 1
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; ring
  · field_simp; linear_combination (-q) * hp

/-- **Unit gain at the center.** For `0 < w0 < π` and `q > 0`, the transfer function at
`z = e^{j·w0}` is 1. -/
theorem bandPass_real_center (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    zTransfer_real (bandPass_real w0 q) (exp (w0 * I)) = 1 := by
  have hK : 0 < Real.tan (w0 / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have ha0 : bilinearA0_real (cookbook.bandPassPeak_real q) (Real.tan (w0 / 2)) ≠ 0 := by
    simp only [bilinearA0_real, cookbook.bandPassPeak_real]; positivity
  have hq' : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hq.ne'
  rw [bandPass_real_eq_bilinear w0 q h0 hπ hq, bilinear_real_match _ w0 h0 hπ ha0]
  simp only [transfer_real, cookbook.bandPassPeak_real, I_sq]
  push_cast
  field_simp
  simp

/-- **On the unit circle.** For `0 < w0 < π`, `q > 0` and every real `w`, the transfer function
at `z = e^{jw}` is `j·alpha·sin w / ((cos w - cos w0) + j·alpha·sin w)`. -/
theorem bandPass_real_axis (w0 q w : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    zTransfer_real (bandPass_real w0 q) (exp (w * I)) =
      ((cookbookAlpha_real w0 q * Real.sin w : ℝ) : ℂ) * I /
        (((Real.cos w - Real.cos w0 : ℝ) : ℂ) +
          ((cookbookAlpha_real w0 q * Real.sin w : ℝ) : ℂ) * I) := by
  have hα := cookbookAlpha_real_pos w0 q h0 hπ hq
  have hz : exp (w * I) = (Real.cos w : ℂ) + (Real.sin w : ℂ) * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hw : (exp (w * I))⁻¹ = (Real.cos w : ℂ) - (Real.sin w : ℂ) * I := by
    rw [← exp_neg, show -((w : ℂ) * I) = ((-w : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hzw : exp (w * I) * (exp (w * I))⁻¹ = 1 := mul_inv_cancel₀ (exp_ne_zero _)
  have hA : (1 + (cookbookAlpha_real w0 q : ℂ)) ≠ 0 := by
    exact_mod_cast (by linarith : 1 + cookbookAlpha_real w0 q ≠ 0)
  -- Multiply numerator and denominator by `a0·z/2`.
  have hf : (1 + (cookbookAlpha_real w0 q : ℂ)) * exp (w * I) / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hA (exp_ne_zero _)) two_ne_zero
  rw [zTransfer_real, ← mul_div_mul_left _ _ hf]
  simp only [bandPass_real, ofReal_div, ofReal_neg, ofReal_add, ofReal_sub, ofReal_mul,
    ofReal_one, ofReal_zero, ofReal_ofNat]
  generalize exp (w * I) = z at hz hw hzw
  generalize z⁻¹ = v at hw hzw
  generalize (Real.sin w : ℂ) = s at hz hw
  generalize (Real.cos w : ℂ) = c at hz hw
  generalize (cookbookAlpha_real w0 q : ℂ) = α at hA
  congr 1
  · field_simp
    linear_combination (-α * v) * hzw + α * hz - α * hw
  · field_simp
    linear_combination (-2 * (Real.cos w0 : ℂ) + (1 - α) * v) * hzw + (1 + α) * hz + (1 - α) * hw

/-- **The gain is at most 1.** For `0 < w0 < π`, `q > 0` and every real `w`, the magnitude of
the transfer function at `z = e^{jw}` is at most 1, its value at the center. -/
theorem bandPass_real_norm_le_one (w0 q w : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    ‖zTransfer_real (bandPass_real w0 q) (exp (w * I))‖ ≤ 1 := by
  rw [bandPass_real_axis w0 q w h0 hπ hq, norm_div]
  refine div_le_one_of_le₀ ?_ (norm_nonneg _)
  rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have h := abs_im_le_norm (((Real.cos w - Real.cos w0 : ℝ) : ℂ) +
    ((cookbookAlpha_real w0 q * Real.sin w : ℝ) : ℂ) * I)
  simpa only [add_im, ofReal_im, zero_add, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero] using h

/-- **Stable.** For `0 < w0 < π` and `q > 0`: `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem bandPass_real_stable (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    |(bandPass_real w0 q).a2| < 1 ∧ |(bandPass_real w0 q).a1| < 1 + (bandPass_real w0 q).a2 := by
  rw [bandPass_real_eq_bilinear w0 q h0 hπ hq]
  exact bilinear_real_stable _ _
    (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)) one_pos
    (one_div_pos.mpr hq) one_pos

/-- **Zero at DC.** For `0 < w0 < π` and `q > 0`, the transfer function at `z = 1` is 0, and its
denominator there, `1 + a1 + a2`, is not 0. -/
theorem bandPass_real_dc (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    1 + (bandPass_real w0 q).a1 + (bandPass_real w0 q).a2 ≠ 0 ∧
      zTransfer_real (bandPass_real w0 q) 1 = 0 := by
  obtain ⟨-, h⟩ := bandPass_real_stable w0 q h0 hπ hq
  refine ⟨by linarith [(abs_lt.mp h).1], ?_⟩
  simp [zTransfer_real, bandPass_real]

/-- **Zero at Nyquist.** For `0 < w0 < π` and `q > 0`, the transfer function at `z = -1` is 0,
and its denominator there, `1 - a1 + a2`, is not 0. -/
theorem bandPass_real_nyquist (w0 q : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) (hq : 0 < q) :
    1 - (bandPass_real w0 q).a1 + (bandPass_real w0 q).a2 ≠ 0 ∧
      zTransfer_real (bandPass_real w0 q) (-1) = 0 := by
  obtain ⟨-, h⟩ := bandPass_real_stable w0 q h0 hπ hq
  refine ⟨by linarith [(abs_lt.mp h).2], ?_⟩
  simp [zTransfer_real, bandPass_real]

end conjure_dsp_lib.biquad

end
