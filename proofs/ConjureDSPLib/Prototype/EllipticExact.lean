module

public import ConjureDSPLib.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The elliptic prototype's formulas, in exact arithmetic

About one Landen step and the algebra of one pole, on real numbers. `s`, `c`, `d` stand for `sn`,
`cn`, `dn` at the pair's point `x`, with modulus `k`, and `s₁`, `c₁`, `d₁` for those at the offset
`y`, with the complementary modulus. Mathlib has no Jacobi elliptic functions, so they are arbitrary
real numbers here. This file proves:

1. `ellipticPole_real_eq_sn`: for `c₁ ≠ 0`, the formula the code uses (`ellipticPole_real`) is `j`
   times the addition theorem's expression for `sn(x + jy)` (DLMF 22.8.1), after Jacobi's imaginary
   transformation (DLMF Table 22.6.1). With `s = 0`, `c = 1` and `d = 1`, the values at `x = 0`, it
   is `-s₁/c₁` (`ellipticPole_real_middle`).
2. `ellipticPole_real_re_neg`, `ellipticPole_real_im_pos`: its real part is negative when `c`, `d`,
   `s₁` and `c₁` are above 0, and its imaginary part is positive when `s`, `c₁` and `d₁` are.
3. `landenTan_real_eq`: the code's formula for the tangent of the angle after an ascending Landen
   step.
-/

@[expose] public section

open Complex (I)

namespace conjure_dsp_lib.prototype

/-- The code's formula for a pole on real numbers: `(-c·d·s₁·c₁ + j·s·d₁)/(c₁² + (k·s·s₁)²)`. -/
noncomputable def ellipticPole_real (k s c d s₁ c₁ d₁ : ℝ) : ℂ :=
  ⟨-(c * d * (s₁ * c₁) / (c₁ * c₁ + k * s * s₁ * (k * s * s₁))),
    s * d₁ / (c₁ * c₁ + k * s * s₁ * (k * s * s₁))⟩

/-- For `c₁ ≠ 0`, the formula's denominator is positive. -/
theorem ellipticPole_real_den_pos (k s s₁ : ℝ) {c₁ : ℝ} (h : c₁ ≠ 0) :
    0 < c₁ * c₁ + k * s * s₁ * (k * s * s₁) :=
  add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)

/-- **The code's pole is `j·sn(x + jy)` by the addition theorem.** For `c₁ ≠ 0`, with
`S = j·s₁/c₁`, `C = 1/c₁` and `D = d₁/c₁` (the values of `sn`, `cn` and `dn` at `jy` by Jacobi's
imaginary transformation), it is `j·(s·C·D + S·c·d)/(1 - k²·s²·S²)`. -/
theorem ellipticPole_real_eq_sn (k s c d s₁ c₁ d₁ : ℝ) (h : c₁ ≠ 0) (S C D : ℂ)
    (hS : S = I * s₁ / c₁) (hC : C = 1 / c₁) (hD : D = d₁ / c₁) :
    ellipticPole_real k s c d s₁ c₁ d₁ =
      I * ((s * C * D + S * c * d) / (1 - k ^ 2 * s ^ 2 * S ^ 2)) := by
  have hc : (c₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
  have hden := (ellipticPole_real_den_pos k s s₁ h).ne'
  have hM : ((c₁ * c₁ + k * s * s₁ * (k * s * s₁) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  have h1 : 1 - (k : ℂ) ^ 2 * s ^ 2 * S ^ 2 =
      ((c₁ * c₁ + k * s * s₁ * (k * s * s₁) : ℝ) : ℂ) / (c₁ : ℂ) ^ 2 := by
    rw [hS]
    push_cast
    field_simp
    linear_combination (-(k : ℂ) ^ 2 * s ^ 2 * s₁ ^ 2) * Complex.I_sq
  have h2 : ellipticPole_real k s c d s₁ c₁ d₁ =
      (-(c * d * (s₁ * c₁)) + I * (s * d₁)) /
        ((c₁ * c₁ + k * s * s₁ * (k * s * s₁) : ℝ) : ℂ) := by
    unfold ellipticPole_real
    generalize c₁ * c₁ + k * s * s₁ * (k * s * s₁) = M
    apply Complex.ext
    · rw [Complex.div_ofReal_re]; simp; ring
    · rw [Complex.div_ofReal_im]; simp
  have h3 : I * (s * C * D + S * c * d) =
      (-(c * d * (s₁ * c₁)) + I * (s * d₁)) / (c₁ : ℂ) ^ 2 := by
    rw [hS, hC, hD]
    field_simp
    linear_combination ((s₁ : ℂ) * c * d * c₁) * Complex.I_sq
  rw [h2, ← mul_div_assoc, h3, h1, div_div_div_cancel_right₀ (pow_ne_zero 2 hc)]

/-- **The real pole.** With `s = 0`, `c = d = 1` and `c₁ ≠ 0`, the pole is `-s₁/c₁`. -/
theorem ellipticPole_real_middle (k s₁ : ℝ) {c₁ : ℝ} (d₁ : ℝ) (h : c₁ ≠ 0) :
    ellipticPole_real k 0 1 1 s₁ c₁ d₁ = ((-(s₁ / c₁) : ℝ) : ℂ) := by
  unfold ellipticPole_real
  apply Complex.ext
  · simp only [Complex.ofReal_re]; field_simp; ring
  · simp

/-- **The real part is negative.** -/
theorem ellipticPole_real_re_neg (k s : ℝ) {c d s₁ c₁ : ℝ} (d₁ : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hs₁ : 0 < s₁) (hc₁ : 0 < c₁) : (ellipticPole_real k s c d s₁ c₁ d₁).re < 0 :=
  neg_lt_zero.mpr (div_pos (by positivity) (ellipticPole_real_den_pos k s s₁ hc₁.ne'))

/-- **The imaginary part is positive.** -/
theorem ellipticPole_real_im_pos (k c d s₁ : ℝ) {s c₁ d₁ : ℝ} (hs : 0 < s) (hc₁ : 0 < c₁)
    (hd₁ : 0 < d₁) : 0 < (ellipticPole_real k s c d s₁ c₁ d₁).im :=
  div_pos (by positivity) (ellipticPole_real_den_pos k s s₁ hc₁.ne')

/-- **The Landen step on the tangent.** For `-π/2 < φ < π/2`, `0 ≤ m ≤ 1` and `m² + m'² = 1`, the
tangent of the new angle `(φ + arcsin(m·sin φ))/2` is `(1 + m)·t/(1 + √(1 + (m'·t)²))`, with
`t = tan φ`: no angle is needed. -/
theorem landenTan_real_eq {φ m m' : ℝ} (h1 : -(Real.pi / 2) < φ) (h2 : φ < Real.pi / 2)
    (h0 : 0 ≤ m) (hm : m ≤ 1) (h : m ^ 2 + m' ^ 2 = 1) :
    Real.tan ((φ + Real.arcsin (m * Real.sin φ)) / 2) =
      (1 + m) * Real.tan φ / (1 + √(1 + (m' * Real.tan φ) ^ 2)) := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  have hsc := Real.sin_sq_add_cos_sq φ
  have hs := abs_le.mp (Real.abs_sin_le_one φ)
  have hψ : Real.sin (Real.arcsin (m * Real.sin φ)) = m * Real.sin φ :=
    Real.sin_arcsin (by nlinarith) (by nlinarith)
  have hC0 : 0 ≤ Real.cos (Real.arcsin (m * Real.sin φ)) := Real.cos_arcsin_nonneg _
  have hC := Real.sin_sq_add_cos_sq (Real.arcsin (m * Real.sin φ))
  rw [hψ] at hC
  generalize Real.arcsin (m * Real.sin φ) = ψ at *
  -- The square root is `cos ψ / cos φ`.
  have hr : √(1 + (m' * Real.tan φ) ^ 2) = Real.cos ψ / Real.cos φ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), Real.tan_eq_sin_div_cos]
    field_simp
    linear_combination hsc - hC + Real.sin φ ^ 2 * h
  -- Sums to products.
  have s1 := Real.sin_add_sin φ ψ
  have s2 := Real.cos_add_cos φ ψ
  have hp : 0 < 2 * Real.cos ((φ + ψ) / 2) * Real.cos ((φ - ψ) / 2) := by rw [← s2]; linarith
  have hx : Real.cos ((φ + ψ) / 2) ≠ 0 := by rintro hx; simp [hx] at hp
  have hy : Real.cos ((φ - ψ) / 2) ≠ 0 := by rintro hy; simp [hy] at hp
  rw [hr, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos φ]
  have hd : 0 < Real.cos φ + Real.cos ψ := by linarith
  have t1 : (1 + m) * (Real.sin φ / Real.cos φ) / (1 + Real.cos ψ / Real.cos φ) =
      (Real.sin φ + Real.sin ψ) / (Real.cos φ + Real.cos ψ) := by
    rw [hψ]; field_simp
  rw [t1, s1, s2]
  field_simp

end conjure_dsp_lib.prototype

end
