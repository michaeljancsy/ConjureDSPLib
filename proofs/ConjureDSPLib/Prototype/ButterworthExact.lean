module

public import ConjureDSPLib.Prototype.Basic
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The Butterworth prototype in exact arithmetic

The poles `prototype::butterworth_*` computes, with every operation exact and the real `sin` and
`cos`: `p_i = -sin θ_i + j·cos θ_i`, with `θ_i = π·(2i + 1)/(2n)` (`pairAngle_real`). This file
proves:

1. `norm_butterworthPole_real`, `butterworthPole_real_re_neg`, `butterworthPole_real_im_pos`:
   `|p_i| = 1`; and for `i < n / 2`, `Re p_i < 0` and `Im p_i > 0`. `butterworthPole_real_re_lt`:
   `Re p_k < Re p_i` for `i < k < n / 2`, so pair 0 is nearest the imaginary axis.
2. `butterworthPole_real_eq_exp`: for `n ≥ 1`, `p_i = e^(j·(2k + n - 1)·π/(2n))` with `k = i + 1`.
3. `butterworthPole_real_reflect`, `butterworthPole_real_middle`: `p_(n-1-i)` is the conjugate of
   `p_i`, and for odd `n` the middle pole `p_(n/2)` is `-1`, the value the code writes.
4. `butterworth_real_prod`: for `n ≥ 1` and every complex `s`,
   `∏ (s - p_i)·(-s - p_i) = 1 + (-s²)^n`, over all `n` poles.
5. `butterworth_real_transfer_mul_neg`, `butterworth_real_power`: for `n ≥ 1`, with
   `H(s) = 1/poleProd_real n p s` (`butterworthTransfer_real`, the poles in the layout the code
   writes), `H(s)·H(-s) = 1/(1 + (-s²)^n)` for every complex `s`, and
   `|H(jω)|² = 1/(1 + ω^(2n))` for every real `ω`.
-/

@[expose] public section

namespace conjure_dsp_lib.prototype

open Complex (I)
open scoped ComplexConjugate

/-- Pole `i` of the Butterworth low-pass of order `n`: `-sin θ_i + j·cos θ_i`. -/
noncomputable def butterworthPole_real (n i : ℕ) : ℂ :=
  ⟨-Real.sin (pairAngle_real n i), Real.cos (pairAngle_real n i)⟩

/-- Every pole is on the unit circle. -/
theorem norm_butterworthPole_real (n i : ℕ) : ‖butterworthPole_real n i‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
  simp only [butterworthPole_real]
  linear_combination Real.sin_sq_add_cos_sq (pairAngle_real n i)

/-- The poles of the pairs are in the left half-plane. -/
theorem butterworthPole_real_re_neg {n i : ℕ} (hi : i < n / 2) :
    (butterworthPole_real n i).re < 0 :=
  neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (pairAngle_real_pos (by omega) i)
    (by linarith [pairAngle_real_lt_half_pi hi, Real.pi_pos]))

/-- The poles of the pairs are in the upper half-plane. -/
theorem butterworthPole_real_im_pos {n i : ℕ} (hi : i < n / 2) :
    0 < (butterworthPole_real n i).im :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [pairAngle_real_pos (by omega : 0 < n) i, Real.pi_pos],
    pairAngle_real_lt_half_pi hi⟩

/-- Later pairs are further from the imaginary axis: `Re p_k < Re p_i` for `i < k < n / 2`. -/
theorem butterworthPole_real_re_lt {n i k : ℕ} (hik : i < k) (hk : k < n / 2) :
    (butterworthPole_real n k).re < (butterworthPole_real n i).re :=
  neg_lt_neg (Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [pairAngle_real_pos (by omega : 0 < n) i, Real.pi_pos])
    (pairAngle_real_lt_half_pi hk).le (pairAngle_real_lt (by omega) hik))

/-- `-sin θ + j·cos θ = j·e^(jθ)`. -/
theorem butterworthPole_real_eq_I_mul_exp (n i : ℕ) :
    butterworthPole_real n i = I * Complex.exp (pairAngle_real n i * I) := by
  rw [Complex.exp_mul_I]
  apply Complex.ext <;>
    simp [butterworthPole_real, Complex.sin_ofReal_re, Complex.cos_ofReal_re]

/-- **The published poles.** For `n ≥ 1`, pole `i` is `e^(j·(2k + n - 1)·π/(2n))` with
`k = i + 1`. -/
theorem butterworthPole_real_eq_exp {n : ℕ} (hn : 0 < n) (i : ℕ) :
    butterworthPole_real n i =
      Complex.exp (I * ((2 * ((i + 1 : ℕ) : ℂ) + n - 1) * Real.pi / (2 * n))) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [butterworthPole_real_eq_I_mul_exp]
  nth_rewrite 1 [← Complex.exp_pi_div_two_mul_I]
  rw [← Complex.exp_add]
  congr 1
  unfold pairAngle_real
  push_cast
  field_simp
  ring

/-- Poles `i` and `n - 1 - i` are conjugates. -/
theorem butterworthPole_real_reflect {n i : ℕ} (hi : i < n) :
    butterworthPole_real n (n - 1 - i) = conj (butterworthPole_real n i) := by
  apply Complex.ext <;>
    simp [butterworthPole_real, pairAngle_real_reflect hi, Real.sin_pi_sub, Real.cos_pi_sub]

/-- For odd `n`, the middle pole is `-1`. -/
theorem butterworthPole_real_middle {n : ℕ} (hn : n % 2 = 1) :
    butterworthPole_real n (n / 2) = -1 := by
  apply Complex.ext <;> simp [butterworthPole_real, pairAngle_real_middle hn]

/-- For `n ≥ 1` and every complex `s`, the product of `(s - p_i)·(-s - p_i)` over all `n` poles
is `1 + (-s²)^n`. -/
theorem butterworth_real_prod {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ∏ i ∈ Finset.range n, ((s - butterworthPole_real n i) * (-s - butterworthPole_real n i)) =
      1 + (-s ^ 2) ^ n := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hα : Complex.exp (Real.pi * I / n) ^ n = -1 := by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn0, Complex.exp_pi_mul_I]
  have h := congrArg (Polynomial.eval (-s ^ 2))
    (X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp n hn.ne') hn hα)
  rw [Polynomial.eval_prod] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h
  rw [show 1 + (-s ^ 2) ^ n = (-s ^ 2) ^ n - -1 by ring, h]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsq : butterworthPole_real n i ^ 2 =
      -(Complex.exp (2 * Real.pi * I / n) ^ i * Complex.exp (Real.pi * I / n)) := by
    rw [butterworthPole_real_eq_I_mul_exp, mul_pow, Complex.I_sq, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add, neg_one_mul]
    congr 2
    unfold pairAngle_real
    push_cast
    field_simp
  linear_combination hsq

/-- The Butterworth low-pass of order `n`, from its poles in the layout the code writes, with a
gain of 1: `H(s) = 1/poleProd_real n p s`. -/
noncomputable def butterworthTransfer_real (n : ℕ) (s : ℂ) : ℂ :=
  1 / poleProd_real n (butterworthPole_real n) s

/-- For `n ≥ 1` and every complex `s`, `H(s)·H(-s) = 1/(1 + (-s²)^n)`. (Lean's division by zero
gives zero, so at a pole of `H(s)` or `H(-s)` both sides are zero.) -/
theorem butterworth_real_transfer_mul_neg {n : ℕ} (hn : 0 < n) (s : ℂ) :
    butterworthTransfer_real n s * butterworthTransfer_real n (-s) = 1 / (1 + (-s ^ 2) ^ n) := by
  unfold butterworthTransfer_real
  rw [poleProd_real_eq_prod (fun _ => butterworthPole_real_reflect),
    poleProd_real_eq_prod (fun _ => butterworthPole_real_reflect), div_mul_div_comm, one_mul,
    ← Finset.prod_mul_distrib, butterworth_real_prod hn]

/-- **The Butterworth response.** For `n ≥ 1` and every real `ω`,
`|H(jω)|² = 1/(1 + ω^(2n))`. -/
theorem butterworth_real_power {n : ℕ} (hn : 0 < n) (w : ℝ) :
    Complex.normSq (butterworthTransfer_real n (I * w)) = 1 / (1 + w ^ (2 * n)) := by
  have h : (Complex.normSq (poleProd_real n (butterworthPole_real n) (I * w)) : ℂ) =
      ((1 + w ^ (2 * n) : ℝ) : ℂ) := by
    rw [poleProd_real_axis_normSq (fun _ => butterworthPole_real_reflect),
      butterworth_real_prod hn, mul_pow, Complex.I_sq, pow_mul]
    push_cast
    ring
  rw [butterworthTransfer_real, map_div₀, map_one, Complex.ofReal_injective h]

end conjure_dsp_lib.prototype

end
