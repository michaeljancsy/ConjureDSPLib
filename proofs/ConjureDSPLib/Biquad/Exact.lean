module

public import ConjureDSPLib.Biquad.Textbook
public import ConjureDSPLib.Analog.Exact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The bilinear transform in exact arithmetic

The formulas of `CoeffsF64::bilinear` and `CoeffsF64::bilinear1` (`src/biquad.rs`) on real
numbers, for an analog section `s` (`analog.SectionReal`, `H(x) = N(x)/D(x)` with
`N(x) = n2·x² + n1·x + n0`, `D(x) = d2·x² + d1·x + d0`) and a real `K` (the code's
`k = tan(π·freq_hz/sample_rate_hz)`): with `a0 = d2 + d1·K + d0·K²` (`bilinearA0_real`),
`bilinear_real s K` has

```text
b0 = (n2 + n1·K + n0·K²)/a0    b1 = 2·(n0·K² - n2)/a0    b2 = (n2 - n1·K + n0·K²)/a0
a1 = 2·(d0·K² - d2)/a0         a2 = (d2 - d1·K + d0·K²)/a0
```

and, with `a0 = d1 + d0·K` (`bilinear1A0_real`), `bilinear1_real s K` has
`b0 = (n1 + n0·K)/a0`, `b1 = (n0·K - n1)/a0`, `a1 = (d0·K - d1)/a0` and `b2 = a2 = 0`. The
digital transfer function of coefficients `c` at a complex `z` is
`(b0 + b1·z⁻¹ + b2·z⁻²)/(1 + a1·z⁻¹ + a2·z⁻²)` (`zTransfer_real`), and the substitution is
`x = (1/K)·(1 - w)/(1 + w)` with `w = z⁻¹` (`bilinearS`). `j` is the imaginary unit
(`Complex.I`). Lean's division by zero gives zero. This file proves:

1. `bilinear_real_num_eq`, `bilinear_real_den_eq`: for `K ≠ 0`, `a0 ≠ 0` and `1 + w ≠ 0`, the
   digital numerator and denominator at `w` are `K²·(1 + w)²/a0` times `N(x)` and `D(x)`.
   `bilinear1_real_num_eq`, `bilinear1_real_den_eq`: for the first-order formula, `K·(1 + w)/a0`
   times `n1·x + n0` and `d1·x + d0`.
2. `bilinear_real_transfer`: for `K ≠ 0`, `a0 ≠ 0` and every complex `z ≠ -1`, the digital
   transfer function at `z` is `H(x)` with `x = (1/K)·(1 - z⁻¹)/(1 + z⁻¹)`: the formula is the
   bilinear transform. `bilinear1_real_transfer`: the same for the first-order formula and
   `(n1·x + n0)/(d1·x + d0)`. Helper: `one_add_inv_ne_zero` (`z ≠ -1` gives `1 + z⁻¹ ≠ 0`).
3. `bilinear_real_sums`: `b0 + b1 + b2 = 4·n0·K²/a0`, `1 + a1 + a2 = 4·d0·K²/a0`,
   `b0 - b1 + b2 = 4·n2/a0` and `1 - a1 + a2 = 4·d2/a0`, for `a0 ≠ 0`. `bilinear_real_dc`,
   `bilinear_real_nyquist`: the digital gain at `z = 1`, `(b0 + b1 + b2)/(1 + a1 + a2)`, is
   `n0/d0` (for `K ≠ 0`, `a0 ≠ 0`), and at `z = -1`, `(b0 - b1 + b2)/(1 - a1 + a2)`, is `n2/d2`
   (for `a0 ≠ 0`). `bilinear1_real_dc`, `bilinear1_real_nyquist`: for the first-order formula,
   `(b0 + b1)/(1 + a1) = n0/d0` (for `K ≠ 0`, `a0 ≠ 0`) and `(b0 - b1)/(1 - a1) = n1/d1` (for
   `a0 ≠ 0`).
4. `bilinearS_match`: for `0 < ω0 < π`, `K = tan(ω0/2)` and `z = e^{jω0}`, the substitution
   gives `x = j`. `bilinear_real_match`, `bilinear1_real_match`: the digital transfer function at
   `z = e^{jω0}` is `H(j)` (and `(n1·j + n0)/(d1·j + d0)` for the first-order formula), when
   `a0 ≠ 0`.
5. `bilinear_real_stable`: for `K > 0` and `d2, d1, d0 > 0`, `|a2| < 1` and `|a1| < 1 + a2`.
   `bilinear1_real_stable`: for `K > 0` and `d1, d0 > 0`, `|a1| < 1`.
-/

@[expose] public section

namespace conjure_dsp_lib.biquad

open conjure_dsp_lib.analog Complex

/-- `a0 = d2 + d1·K + d0·K²`, the normalizing term of the second-order formula. -/
def bilinearA0_real (s : SectionReal) (K : ℝ) : ℝ := s.d2 + s.d1 * K + s.d0 * K ^ 2

/-- The second-order bilinear-transform formula on real numbers, normalized by
`bilinearA0_real s K`. -/
noncomputable def bilinear_real (s : SectionReal) (K : ℝ) : CoeffsReal where
  b0 := (s.n2 + s.n1 * K + s.n0 * K ^ 2) / bilinearA0_real s K
  b1 := 2 * (s.n0 * K ^ 2 - s.n2) / bilinearA0_real s K
  b2 := (s.n2 - s.n1 * K + s.n0 * K ^ 2) / bilinearA0_real s K
  a1 := 2 * (s.d0 * K ^ 2 - s.d2) / bilinearA0_real s K
  a2 := (s.d2 - s.d1 * K + s.d0 * K ^ 2) / bilinearA0_real s K

/-- `a0 = d1 + d0·K`, the normalizing term of the first-order formula. -/
def bilinear1A0_real (s : SectionReal) (K : ℝ) : ℝ := s.d1 + s.d0 * K

/-- The first-order bilinear-transform formula on real numbers, normalized by
`bilinear1A0_real s K`; it reads only `n1`, `n0`, `d1` and `d0`. -/
noncomputable def bilinear1_real (s : SectionReal) (K : ℝ) : CoeffsReal where
  b0 := (s.n1 + s.n0 * K) / bilinear1A0_real s K
  b1 := (s.n0 * K - s.n1) / bilinear1A0_real s K
  b2 := 0
  a1 := (s.d0 * K - s.d1) / bilinear1A0_real s K
  a2 := 0

/-- The digital transfer function of coefficients `c` at a complex `z`:
`(b0 + b1·z⁻¹ + b2·z⁻²)/(1 + a1·z⁻¹ + a2·z⁻²)`. -/
noncomputable def zTransfer_real (c : CoeffsReal) (z : ℂ) : ℂ :=
  (c.b0 + c.b1 * z⁻¹ + c.b2 * z⁻¹ ^ 2) / (1 + c.a1 * z⁻¹ + c.a2 * z⁻¹ ^ 2)

/-- The substitution `x = (1/K)·(1 - w)/(1 + w)`. -/
noncomputable def bilinearS (K : ℝ) (w : ℂ) : ℂ := 1 / (K : ℂ) * ((1 - w) / (1 + w))

/-- The digital numerator at `w` is `K²·(1 + w)²/a0` times `N(x)`, `x = bilinearS K w`. -/
theorem bilinear_real_num_eq (s : SectionReal) (K : ℝ) (hK : K ≠ 0)
    (ha0 : bilinearA0_real s K ≠ 0) (w : ℂ) (hw : 1 + w ≠ 0) :
    ((bilinear_real s K).b0 : ℂ) + (bilinear_real s K).b1 * w + (bilinear_real s K).b2 * w ^ 2 =
      (K : ℂ) ^ 2 * (1 + w) ^ 2 / (bilinearA0_real s K : ℂ) *
        (s.n2 * bilinearS K w ^ 2 + s.n1 * bilinearS K w + s.n0) := by
  have hK' : (K : ℂ) ≠ 0 := ofReal_ne_zero.mpr hK
  have ha0' : (bilinearA0_real s K : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha0
  simp only [bilinear_real, bilinearS]
  push_cast
  field_simp
  ring

/-- The digital denominator at `w` is `K²·(1 + w)²/a0` times `D(x)`, `x = bilinearS K w`. -/
theorem bilinear_real_den_eq (s : SectionReal) (K : ℝ) (hK : K ≠ 0)
    (ha0 : bilinearA0_real s K ≠ 0) (w : ℂ) (hw : 1 + w ≠ 0) :
    1 + ((bilinear_real s K).a1 : ℂ) * w + (bilinear_real s K).a2 * w ^ 2 =
      (K : ℂ) ^ 2 * (1 + w) ^ 2 / (bilinearA0_real s K : ℂ) *
        (s.d2 * bilinearS K w ^ 2 + s.d1 * bilinearS K w + s.d0) := by
  have hK' : (K : ℂ) ≠ 0 := ofReal_ne_zero.mpr hK
  have ha0' : (bilinearA0_real s K : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha0
  simp only [bilinear_real, bilinearS]
  push_cast
  field_simp
  simp only [bilinearA0_real]
  push_cast
  ring

/-- The first-order digital numerator at `w` is `K·(1 + w)/a0` times `n1·x + n0`. -/
theorem bilinear1_real_num_eq (s : SectionReal) (K : ℝ) (hK : K ≠ 0)
    (ha0 : bilinear1A0_real s K ≠ 0) (w : ℂ) (hw : 1 + w ≠ 0) :
    ((bilinear1_real s K).b0 : ℂ) + (bilinear1_real s K).b1 * w +
        (bilinear1_real s K).b2 * w ^ 2 =
      (K : ℂ) * (1 + w) / (bilinear1A0_real s K : ℂ) * (s.n1 * bilinearS K w + s.n0) := by
  have hK' : (K : ℂ) ≠ 0 := ofReal_ne_zero.mpr hK
  have ha0' : (bilinear1A0_real s K : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha0
  simp only [bilinear1_real, bilinearS]
  push_cast
  field_simp
  ring

/-- The first-order digital denominator at `w` is `K·(1 + w)/a0` times `d1·x + d0`. -/
theorem bilinear1_real_den_eq (s : SectionReal) (K : ℝ) (hK : K ≠ 0)
    (ha0 : bilinear1A0_real s K ≠ 0) (w : ℂ) (hw : 1 + w ≠ 0) :
    1 + ((bilinear1_real s K).a1 : ℂ) * w + (bilinear1_real s K).a2 * w ^ 2 =
      (K : ℂ) * (1 + w) / (bilinear1A0_real s K : ℂ) * (s.d1 * bilinearS K w + s.d0) := by
  have hK' : (K : ℂ) ≠ 0 := ofReal_ne_zero.mpr hK
  have ha0' : (bilinear1A0_real s K : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha0
  simp only [bilinear1_real, bilinearS]
  push_cast
  field_simp
  simp only [bilinear1A0_real]
  push_cast
  ring

/-- `z ≠ -1` gives `1 + z⁻¹ ≠ 0`. -/
theorem one_add_inv_ne_zero (z : ℂ) (hz : z ≠ -1) : 1 + z⁻¹ ≠ 0 := by
  intro h
  apply hz
  have h1 : z⁻¹ = -1 := by linear_combination h
  rw [← inv_inv z, h1, inv_neg, inv_one]

/-- **The formula is the bilinear transform.** For `K ≠ 0`, `a0 ≠ 0` and every complex
`z ≠ -1`, the digital transfer function at `z` is `H(x)` with
`x = (1/K)·(1 - z⁻¹)/(1 + z⁻¹)`. -/
theorem bilinear_real_transfer (s : SectionReal) (K : ℝ) (hK : K ≠ 0)
    (ha0 : bilinearA0_real s K ≠ 0) (z : ℂ) (hz : z ≠ -1) :
    zTransfer_real (bilinear_real s K) z =
      transfer_real s (1 / (K : ℂ) * ((1 - z⁻¹) / (1 + z⁻¹))) := by
  have hw := one_add_inv_ne_zero z hz
  have hf : (K : ℂ) ^ 2 * (1 + z⁻¹) ^ 2 / (bilinearA0_real s K : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr hK)) (pow_ne_zero _ hw))
      (ofReal_ne_zero.mpr ha0)
  rw [zTransfer_real, bilinear_real_num_eq s K hK ha0 _ hw, bilinear_real_den_eq s K hK ha0 _ hw,
    mul_div_mul_left _ _ hf]
  rfl

/-- **The first-order formula is the bilinear transform.** For `K ≠ 0`, `a0 ≠ 0` and every
complex `z ≠ -1`, the digital transfer function at `z` is `(n1·x + n0)/(d1·x + d0)` with
`x = (1/K)·(1 - z⁻¹)/(1 + z⁻¹)`. -/
theorem bilinear1_real_transfer (s : SectionReal) (K : ℝ) (hK : K ≠ 0)
    (ha0 : bilinear1A0_real s K ≠ 0) (z : ℂ) (hz : z ≠ -1) :
    zTransfer_real (bilinear1_real s K) z =
      (s.n1 * (1 / (K : ℂ) * ((1 - z⁻¹) / (1 + z⁻¹))) + s.n0) /
        (s.d1 * (1 / (K : ℂ) * ((1 - z⁻¹) / (1 + z⁻¹))) + s.d0) := by
  have hw := one_add_inv_ne_zero z hz
  have hf : (K : ℂ) * (1 + z⁻¹) / (bilinear1A0_real s K : ℂ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hK) hw) (ofReal_ne_zero.mpr ha0)
  rw [zTransfer_real, bilinear1_real_num_eq s K hK ha0 _ hw,
    bilinear1_real_den_eq s K hK ha0 _ hw, mul_div_mul_left _ _ hf]
  rfl

/-- **The sums at `z = 1` and `z = -1`**, for `a0 ≠ 0`: `b0 + b1 + b2 = 4·n0·K²/a0`,
`1 + a1 + a2 = 4·d0·K²/a0`, `b0 - b1 + b2 = 4·n2/a0` and `1 - a1 + a2 = 4·d2/a0`. -/
theorem bilinear_real_sums (s : SectionReal) (K : ℝ) (ha0 : bilinearA0_real s K ≠ 0) :
    (bilinear_real s K).b0 + (bilinear_real s K).b1 + (bilinear_real s K).b2 =
        4 * s.n0 * K ^ 2 / bilinearA0_real s K ∧
      1 + (bilinear_real s K).a1 + (bilinear_real s K).a2 =
        4 * s.d0 * K ^ 2 / bilinearA0_real s K ∧
      (bilinear_real s K).b0 - (bilinear_real s K).b1 + (bilinear_real s K).b2 =
        4 * s.n2 / bilinearA0_real s K ∧
      1 - (bilinear_real s K).a1 + (bilinear_real s K).a2 = 4 * s.d2 / bilinearA0_real s K := by
  simp only [bilinear_real]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; simp only [bilinearA0_real]; ring
  · field_simp; ring
  · field_simp; simp only [bilinearA0_real]; ring

/-- **DC.** For `K ≠ 0` and `a0 ≠ 0`, the digital gain at `z = 1` is the analog gain at `0`:
`(b0 + b1 + b2)/(1 + a1 + a2) = n0/d0`. -/
theorem bilinear_real_dc (s : SectionReal) (K : ℝ) (hK : K ≠ 0)
    (ha0 : bilinearA0_real s K ≠ 0) :
    ((bilinear_real s K).b0 + (bilinear_real s K).b1 + (bilinear_real s K).b2) /
        (1 + (bilinear_real s K).a1 + (bilinear_real s K).a2) = s.n0 / s.d0 := by
  obtain ⟨h1, h2, -, -⟩ := bilinear_real_sums s K ha0
  rw [h1, h2, div_div_div_cancel_right₀ ha0, mul_assoc, mul_assoc, mul_div_mul_left _ _
    (by norm_num : (4 : ℝ) ≠ 0), mul_comm s.n0, mul_comm s.d0,
    mul_div_mul_left _ _ (pow_ne_zero _ hK)]

/-- **Nyquist.** For `a0 ≠ 0`, the digital gain at `z = -1` is the analog gain at infinity:
`(b0 - b1 + b2)/(1 - a1 + a2) = n2/d2`. -/
theorem bilinear_real_nyquist (s : SectionReal) (K : ℝ) (ha0 : bilinearA0_real s K ≠ 0) :
    ((bilinear_real s K).b0 - (bilinear_real s K).b1 + (bilinear_real s K).b2) /
        (1 - (bilinear_real s K).a1 + (bilinear_real s K).a2) = s.n2 / s.d2 := by
  obtain ⟨-, -, h3, h4⟩ := bilinear_real_sums s K ha0
  rw [h3, h4, div_div_div_cancel_right₀ ha0, mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

/-- **DC, first order.** For `K ≠ 0` and `a0 ≠ 0`: `(b0 + b1)/(1 + a1) = n0/d0`. -/
theorem bilinear1_real_dc (s : SectionReal) (K : ℝ) (hK : K ≠ 0)
    (ha0 : bilinear1A0_real s K ≠ 0) :
    ((bilinear1_real s K).b0 + (bilinear1_real s K).b1) / (1 + (bilinear1_real s K).a1) =
      s.n0 / s.d0 := by
  have h1 : (bilinear1_real s K).b0 + (bilinear1_real s K).b1 =
      2 * K * s.n0 / bilinear1A0_real s K := by
    simp only [bilinear1_real]; field_simp; ring
  have h2 : 1 + (bilinear1_real s K).a1 = 2 * K * s.d0 / bilinear1A0_real s K := by
    simp only [bilinear1_real]; field_simp; simp only [bilinear1A0_real]; ring
  rw [h1, h2, div_div_div_cancel_right₀ ha0,
    mul_div_mul_left _ _ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hK)]

/-- **Nyquist, first order.** For `a0 ≠ 0`: `(b0 - b1)/(1 - a1) = n1/d1`. -/
theorem bilinear1_real_nyquist (s : SectionReal) (K : ℝ) (ha0 : bilinear1A0_real s K ≠ 0) :
    ((bilinear1_real s K).b0 - (bilinear1_real s K).b1) / (1 - (bilinear1_real s K).a1) =
      s.n1 / s.d1 := by
  have h1 : (bilinear1_real s K).b0 - (bilinear1_real s K).b1 =
      2 * s.n1 / bilinear1A0_real s K := by
    simp only [bilinear1_real]; field_simp; ring
  have h2 : 1 - (bilinear1_real s K).a1 = 2 * s.d1 / bilinear1A0_real s K := by
    simp only [bilinear1_real]; field_simp; simp only [bilinear1A0_real]; ring
  rw [h1, h2, div_div_div_cancel_right₀ ha0, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **The matching frequency maps to `j`.** For `0 < ω0 < π`, with `K = tan(ω0/2)` and
`z = e^{jω0}`: `z ≠ -1` and `(1/K)·(1 - z⁻¹)/(1 + z⁻¹) = j`. -/
theorem bilinearS_match (w0 : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) :
    exp (w0 * I) ≠ -1 ∧ bilinearS (Real.tan (w0 / 2)) (exp (w0 * I))⁻¹ = I := by
  set φ := w0 / 2 with hφ
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hw : (exp (w0 * I))⁻¹ =
      ((2 * Real.cos φ ^ 2 - 1 : ℝ) : ℂ) - ((2 * Real.sin φ * Real.cos φ : ℝ) : ℂ) * I := by
    have e : (w0 : ℂ) = ((2 * φ : ℝ) : ℂ) := by rw [hφ]; push_cast; ring
    rw [← exp_neg, show -((w0 : ℂ) * I) = ((-(2 * φ) : ℝ) : ℂ) * I by rw [e]; push_cast; ring,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_two_mul,
      Real.sin_two_mul]
    push_cast; ring
  have hpyth := Real.sin_sq_add_cos_sq φ
  have hc' : (Real.cos φ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hs' : (Real.sin φ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  -- `1 + z⁻¹ = 2·cos φ·(cos φ - j·sin φ)`, which is not zero.
  have h1w : 1 + (exp (w0 * I))⁻¹ =
      2 * (Real.cos φ : ℂ) * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I) := by
    rw [hw]; push_cast; ring
  have hne : (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hc.ne' this
  have h1w0 : 1 + (exp (w0 * I))⁻¹ ≠ 0 := by
    rw [h1w]; exact mul_ne_zero (mul_ne_zero two_ne_zero hc') hne
  refine ⟨fun h => h1w0 (by rw [h, inv_neg, inv_one]; ring), ?_⟩
  have hpyth' : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by exact_mod_cast hpyth
  have hK : ((Real.tan φ : ℝ) : ℂ) = (Real.sin φ : ℂ) / (Real.cos φ : ℂ) := by
    rw [Real.tan_eq_sin_div_cos, ofReal_div]
  -- `1 - z⁻¹ = 2·sin φ·j·(cos φ - j·sin φ)`.
  have h1mw : 1 - (exp (w0 * I))⁻¹ =
      2 * (Real.sin φ : ℂ) * (I * ((Real.cos φ : ℂ) - (Real.sin φ : ℂ) * I)) := by
    rw [hw]
    simp only [ofReal_sub, ofReal_mul, ofReal_pow, ofReal_one, ofReal_ofNat]
    linear_combination 2 * (Real.sin φ : ℂ) ^ 2 * I_sq - 2 * hpyth'
  rw [bilinearS, hK, h1mw, h1w]
  field_simp

/-- **The matching frequency.** For `0 < ω0 < π`, with `K = tan(ω0/2)` and `a0 ≠ 0`, the
digital transfer function at `z = e^{jω0}` is `H(j)`, the analog response at `s = j`. -/
theorem bilinear_real_match (s : SectionReal) (w0 : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi)
    (ha0 : bilinearA0_real s (Real.tan (w0 / 2)) ≠ 0) :
    zTransfer_real (bilinear_real s (Real.tan (w0 / 2))) (exp (w0 * I)) = transfer_real s I := by
  have hK : Real.tan (w0 / 2) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  obtain ⟨hz, hS⟩ := bilinearS_match w0 h0 hπ
  rw [bilinear_real_transfer s _ hK ha0 _ hz]
  exact congrArg (transfer_real s) hS

/-- **The matching frequency, first order.** For `0 < ω0 < π`, with `K = tan(ω0/2)` and
`a0 ≠ 0`, the first-order digital transfer function at `z = e^{jω0}` is
`(n1·j + n0)/(d1·j + d0)`. -/
theorem bilinear1_real_match (s : SectionReal) (w0 : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi)
    (ha0 : bilinear1A0_real s (Real.tan (w0 / 2)) ≠ 0) :
    zTransfer_real (bilinear1_real s (Real.tan (w0 / 2))) (exp (w0 * I)) =
      (s.n1 * I + s.n0) / (s.d1 * I + s.d0) := by
  have hK : Real.tan (w0 / 2) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  obtain ⟨hz, hS⟩ := bilinearS_match w0 h0 hπ
  rw [bilinear1_real_transfer s _ hK ha0 _ hz]
  simp only [bilinearS] at hS
  rw [hS]

/-- **Stability carries over.** For `K > 0` and a stable analog second-order section
(`d2, d1, d0 > 0`): `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem bilinear_real_stable (s : SectionReal) (K : ℝ) (hK : 0 < K) (hd2 : 0 < s.d2)
    (hd1 : 0 < s.d1) (hd0 : 0 < s.d0) :
    |(bilinear_real s K).a2| < 1 ∧ |(bilinear_real s K).a1| < 1 + (bilinear_real s K).a2 := by
  have hK2 : 0 < s.d0 * K ^ 2 := by positivity
  have hd1K : 0 < s.d1 * K := mul_pos hd1 hK
  have ha0 : 0 < bilinearA0_real s K := by unfold bilinearA0_real; linarith
  simp only [bilinear_real]
  rw [abs_div, abs_div, abs_of_pos ha0]
  constructor
  · rw [div_lt_one ha0, abs_lt]
    unfold bilinearA0_real
    constructor <;> linarith
  · rw [one_add_div ha0.ne', div_lt_div_iff_of_pos_right ha0, abs_lt]
    unfold bilinearA0_real
    constructor <;> linarith

/-- **Stability carries over, first order.** For `K > 0` and a stable analog first-order
section (`d1, d0 > 0`): `|a1| < 1`, so the pole `-a1` is inside the unit circle. -/
theorem bilinear1_real_stable (s : SectionReal) (K : ℝ) (hK : 0 < K) (hd1 : 0 < s.d1)
    (hd0 : 0 < s.d0) : |(bilinear1_real s K).a1| < 1 := by
  have hd0K : 0 < s.d0 * K := mul_pos hd0 hK
  have ha0 : 0 < bilinear1A0_real s K := by unfold bilinear1A0_real; linarith
  simp only [bilinear1_real]
  rw [abs_div, abs_of_pos ha0, div_lt_one ha0, abs_lt]
  unfold bilinear1A0_real
  constructor <;> linarith

end conjure_dsp_lib.biquad

end
