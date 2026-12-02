module

public import Mathlib.Analysis.Complex.Basic

/-!
# Complex numbers in exact arithmetic

The formulas the code computes, on real numbers, are Mathlib's complex multiplication and
division:

1. `mul_real_eq`: `(a·c - b·d) + i(a·d + b·c)` is `(a + ib)·(c + id)`.
2. `div_real_eq`: `((a·c + b·d) + i(b·c - a·d))/(c² + d²)` is `(a + ib)/(c + id)`, for
   `c + id ≠ 0`.
3. `div_real_scaled`: scaling the divisor by any `s ≠ 0` (in the code, a power of two) and the
   quotient by `s` again gives the same quotient.
-/

@[expose] public section

namespace conjure_dsp_lib.complex

/-- Multiplication on real numbers: `(a·c - b·d, a·d + b·c)`. -/
def mul_real (a b c d : ℝ) : ℝ × ℝ := (a * c - b * d, a * d + b * c)

/-- Division on real numbers: `((a·c + b·d)/(c·c + d·d), (b·c - a·d)/(c·c + d·d))`. -/
noncomputable def div_real (a b c d : ℝ) : ℝ × ℝ :=
  ((a * c + b * d) / (c * c + d * d), (b * c - a * d) / (c * c + d * d))

/-- In exact arithmetic, `mul_real` is complex multiplication. -/
theorem mul_real_eq (a b c d : ℝ) :
    (⟨(mul_real a b c d).1, (mul_real a b c d).2⟩ : ℂ) = (⟨a, b⟩ : ℂ) * ⟨c, d⟩ := by
  apply Complex.ext <;> simp [mul_real]

/-- In exact arithmetic, `div_real` is complex division, for a divisor `c + id ≠ 0`. -/
theorem div_real_eq (a b c d : ℝ) (h : (⟨c, d⟩ : ℂ) ≠ 0) :
    (⟨(div_real a b c d).1, (div_real a b c d).2⟩ : ℂ) = (⟨a, b⟩ : ℂ) / ⟨c, d⟩ := by
  have hn : c * c + d * d ≠ 0 := by
    intro h0
    apply h
    have hc : c = 0 := by nlinarith [mul_self_nonneg c, mul_self_nonneg d]
    have hd : d = 0 := by nlinarith [mul_self_nonneg c, mul_self_nonneg d]
    subst hc hd; rfl
  apply Complex.ext <;>
    simp [div_real, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    field_simp

/-- Scaling the divisor by `s ≠ 0` and then the quotient by `s` gives the unscaled quotient. -/
theorem div_real_scaled (a b c d s : ℝ) (hs : s ≠ 0) :
    ((div_real a b (c * s) (d * s)).1 * s, (div_real a b (c * s) (d * s)).2 * s) =
      div_real a b c d := by
  simp only [div_real, Prod.mk.injEq]
  by_cases h : c * c + d * d = 0
  · have h' : c * s * (c * s) + d * s * (d * s) = 0 := by
      rw [show c * s * (c * s) + d * s * (d * s) = (c * c + d * d) * (s * s) by ring, h,
        zero_mul]
    simp [h, h']
  · have h' : c * s * (c * s) + d * s * (d * s) = (c * c + d * d) * (s * s) := by ring
    rw [h']
    constructor <;> field_simp

end conjure_dsp_lib.complex

end
