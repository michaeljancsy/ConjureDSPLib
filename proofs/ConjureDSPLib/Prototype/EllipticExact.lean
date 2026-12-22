module

public import ConjureDSPLib.Complex.Basic

/-!
# The elliptic prototype's poles from the Jacobi functions, in exact arithmetic

About the algebra of one pole, on real numbers. `s`, `c`, `d` stand for `sn`, `cn`, `dn` at the
pair's point `x`, with modulus `k`, and `s₁`, `c₁`, `d₁` for those at the offset `y`, with the
complementary modulus. Mathlib has no Jacobi elliptic functions, so they are arbitrary real numbers
here. This file proves:

1. `ellipticPole_real_eq_sn`: for `c₁ ≠ 0`, the formula the code uses (`ellipticPole_real`) is `j`
   times the addition theorem's expression for `sn(x + jy)` (DLMF 22.8.1), after Jacobi's imaginary
   transformation (DLMF Table 22.6.1). With `s = 0`, `c = 1` and `d = 1`, the values at `x = 0`, it
   is `-s₁/c₁` (`ellipticPole_real_middle`).
2. `ellipticPole_real_re_neg`, `ellipticPole_real_im_pos`: its real part is negative when `c`, `d`,
   `s₁` and `c₁` are above 0, and its imaginary part is positive when `s`, `c₁` and `d₁` are.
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

end conjure_dsp_lib.prototype

end
