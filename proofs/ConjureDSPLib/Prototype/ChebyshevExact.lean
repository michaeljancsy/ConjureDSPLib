module

public import ConjureDSPLib.Prototype.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The Chebyshev prototypes in exact arithmetic

The poles, zeros and gains `prototype::chebyshev1_*` and `prototype::chebyshev2_*` compute, with
every operation exact and the real `sin`, `cos`, `sinh`, `cosh`, `arsinh`, `exp` and square root.
`T_n` is the Chebyshev polynomial of the first kind (Mathlib's `Polynomial.Chebyshev.T`), and
`θ_i = π·(2i + 1)/(2n)` (`pairAngle_real`). This file proves:

1. For the poles both types are built from, `p'_i = -sinh a·sin θ_i + j·cosh a·cos θ_i`
   (`chebyshevPole_real`): the half-planes they are in, their order, the ellipse they lie on, that
   `p'_(n-1-i)` is the conjugate of `p'_i` and that the middle one is `-sinh a`
   (`chebyshevPole_real_re_neg`, `_im_pos`, `_re_lt`, `_ellipse`, `_reflect`, `_middle`);
   `chebyshevPole_real_T_sq`: `T_n(-j·p'_i)² = -sinh(n·a)²`; and `chebyshevPole_real_prod`: for
   `a ≠ 0` and every complex `s`,
   `4^(n-1)·∏ (s - p'_i)·(-s - p'_i) = T_n(-j·s)² + sinh(n·a)²`, over all `n` poles.
2. `rippleFactor_real_pos`, `rippleFactor_real_power`: the ripple factor `ε` of `db` decibels is
   positive for `db > 0`, and `1/(1 + ε²) = 10^(-db/10)` for `db ≥ 0`.
3. Type I, for `ε > 0`: `chebyshev1Pole_real_root` (the poles are roots of `1 + ε²·T_n(-j·s)²`),
   `chebyshev1Gain_real_eq` (the gain is `1/(2^(n-1)·ε)`), `chebyshev1_real_power`
   (`|H(jω)|² = 1/(1 + ε²·T_n(ω)²)`), `chebyshev1_real_pass_band` and `chebyshev1_real_edge`.
4. Type II, for a stop-band factor `e > 0`: `chebyshev2Pole_real_eq_inv` (the poles are
   `1/p'_(n-1-i)`), their half-planes, order, conjugates and middle pole, `chebyshev2Pole_real_root`
   (they are roots of `1 + (1/e)²·T_n(-1/(j·s))²`), `chebyshev2Zero_real_root` (`T_n(1/w_i) = 0`),
   `one_lt_chebyshev2Zero_real`, `chebyshev2_real_zero`, `chebyshev2_real_at_zero`,
   `chebyshev2_real_power` (`|H(jω)|² = T_n(1/ω)²/(T_n(1/ω)² + e²)` for `ω ≠ 0`),
   `chebyshev2_real_stop_band` and `chebyshev2_real_edge`.
-/

@[expose] public section

namespace conjure_dsp_lib.prototype

open Complex (I)
open Polynomial (Chebyshev.T)
open scoped ComplexConjugate

/-! ## The poles both types are built from -/

/-- `-sinh a·sin θ_i + j·cosh a·cos θ_i`, with `θ_i = π·(2i + 1)/(2n)`. -/
noncomputable def chebyshevPole_real (n : ℕ) (a : ℝ) (i : ℕ) : ℂ :=
  ⟨-(Real.sinh a * Real.sin (pairAngle_real n i)), Real.cosh a * Real.cos (pairAngle_real n i)⟩

/-- `θ_i < π` for `i < n`. -/
theorem pairAngle_real_lt_pi {n i : ℕ} (hi : i < n) : pairAngle_real n i < Real.pi := by
  have := pairAngle_real_pos (by omega : 0 < n) (n - 1 - i)
  rw [pairAngle_real_reflect hi] at this
  linarith

/-- For `a > 0`, all `n` poles are in the left half-plane. -/
theorem chebyshevPole_real_re_neg {n i : ℕ} {a : ℝ} (ha : 0 < a) (hi : i < n) :
    (chebyshevPole_real n a i).re < 0 :=
  neg_neg_of_pos (mul_pos (Real.sinh_pos_iff.mpr ha)
    (Real.sin_pos_of_pos_of_lt_pi (pairAngle_real_pos (by omega) i) (pairAngle_real_lt_pi hi)))

/-- `cos θ_i > 0` for `i < n / 2`. -/
theorem cos_pairAngle_real_pos {n i : ℕ} (hi : i < n / 2) : 0 < Real.cos (pairAngle_real n i) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [pairAngle_real_pos (by omega : 0 < n) i, Real.pi_pos],
    pairAngle_real_lt_half_pi hi⟩

/-- The poles of the pairs are in the upper half-plane. -/
theorem chebyshevPole_real_im_pos {n i : ℕ} (a : ℝ) (hi : i < n / 2) :
    0 < (chebyshevPole_real n a i).im :=
  mul_pos (Real.cosh_pos a) (cos_pairAngle_real_pos hi)

/-- `sin θ_i < sin θ_k` for `i < k < n / 2`. -/
theorem sin_pairAngle_real_lt {n i k : ℕ} (hik : i < k) (hk : k < n / 2) :
    Real.sin (pairAngle_real n i) < Real.sin (pairAngle_real n k) :=
  Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (by linarith [pairAngle_real_pos (by omega : 0 < n) i, Real.pi_pos])
    (pairAngle_real_lt_half_pi hk).le (pairAngle_real_lt (by omega) hik)

/-- For `a > 0`, later pairs are further from the imaginary axis: `Re p_k < Re p_i` for
`i < k < n / 2`. -/
theorem chebyshevPole_real_re_lt {n i k : ℕ} {a : ℝ} (ha : 0 < a) (hik : i < k) (hk : k < n / 2) :
    (chebyshevPole_real n a k).re < (chebyshevPole_real n a i).re :=
  neg_lt_neg (mul_lt_mul_of_pos_left (sin_pairAngle_real_lt hik hk) (Real.sinh_pos_iff.mpr ha))

/-- For `a ≠ 0`, the poles lie on the ellipse `(Re p/sinh a)² + (Im p/cosh a)² = 1`. -/
theorem chebyshevPole_real_ellipse (n i : ℕ) {a : ℝ} (ha : a ≠ 0) :
    ((chebyshevPole_real n a i).re / Real.sinh a) ^ 2 +
      ((chebyshevPole_real n a i).im / Real.cosh a) ^ 2 = 1 := by
  have h1 : Real.sinh a ≠ 0 := Real.sinh_ne_zero.mpr ha
  have h2 := (Real.cosh_pos a).ne'
  simp only [chebyshevPole_real]
  rw [neg_div, neg_sq, mul_div_cancel_left₀ _ h1, mul_div_cancel_left₀ _ h2]
  exact Real.sin_sq_add_cos_sq _

/-- Poles `i` and `n - 1 - i` are conjugates. -/
theorem chebyshevPole_real_reflect {n i : ℕ} (a : ℝ) (hi : i < n) :
    chebyshevPole_real n a (n - 1 - i) = conj (chebyshevPole_real n a i) := by
  apply Complex.ext <;>
    simp [chebyshevPole_real, pairAngle_real_reflect hi, Real.sin_pi_sub, Real.cos_pi_sub]

/-- For odd `n`, the middle pole is `-sinh a`. -/
theorem chebyshevPole_real_middle {n : ℕ} (a : ℝ) (hn : n % 2 = 1) :
    chebyshevPole_real n a (n / 2) = -(Real.sinh a : ℂ) := by
  apply Complex.ext <;> simp [chebyshevPole_real, pairAngle_real_middle hn, -Complex.ofReal_sinh]

/-- `-j·p_i = cos(θ_i - j·a)`. -/
theorem chebyshevPole_real_eq_cos (n : ℕ) (a : ℝ) (i : ℕ) :
    -I * chebyshevPole_real n a i = Complex.cos (pairAngle_real n i - a * I) := by
  rw [Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  apply Complex.ext <;>
    simp [chebyshevPole_real, -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_cosh,
      -Complex.ofReal_sinh] <;> ring

/-- `cos(n·θ_i) = 0`, for `n ≥ 1`. -/
theorem cos_nat_mul_pairAngle_real {n : ℕ} (hn : 0 < n) (i : ℕ) :
    Real.cos (n * pairAngle_real n i) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Real.cos_eq_zero_iff]
  refine ⟨i, ?_⟩
  unfold pairAngle_real
  push_cast
  field_simp

/-- For `n ≥ 1` and every pole index, `T_n(-j·p_i)² = -sinh(n·a)²`. -/
theorem chebyshevPole_real_T_sq {n : ℕ} (hn : 0 < n) (a : ℝ) (i : ℕ) :
    (Chebyshev.T ℂ n).eval (-I * chebyshevPole_real n a i) ^ 2 =
      -(Real.sinh (n * a) : ℂ) ^ 2 := by
  have hc := cos_nat_mul_pairAngle_real hn i
  have hs : Real.sin (n * pairAngle_real n i) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (n * pairAngle_real n i)
    rw [hc] at this
    linarith
  rw [chebyshevPole_real_eq_cos, Polynomial.Chebyshev.T_complex_cos]
  have e : ((n : ℤ) : ℂ) * (pairAngle_real n i - a * I) =
      ((n * pairAngle_real n i : ℝ) : ℂ) - ((n * a : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos, hc,
    ← Complex.ofReal_sin, ← Complex.ofReal_sinh]
  have hs' : ((Real.sin (n * pairAngle_real n i) : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  rw [Complex.ofReal_zero, zero_mul, zero_add, mul_pow, mul_pow, hs', Complex.I_sq]
  ring

/-! ## The denominator of the power response -/

/-- Past `n`, the poles repeat with the opposite sign. -/
theorem chebyshevPole_real_add {n : ℕ} (hn : 0 < n) (a : ℝ) (i : ℕ) :
    chebyshevPole_real n a (n + i) = -chebyshevPole_real n a i := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : pairAngle_real n (n + i) = pairAngle_real n i + Real.pi := by
    unfold pairAngle_real
    push_cast
    field_simp
    ring
  apply Complex.ext <;> simp [chebyshevPole_real, h, Real.sin_add_pi, Real.cos_add_pi]

/-- For `a ≠ 0`, the poles `i < 2n` are distinct. -/
theorem chebyshevPole_real_injOn {n : ℕ} {a : ℝ} (ha : a ≠ 0) :
    Set.InjOn (chebyshevPole_real n a) (Finset.range (2 * n)) := by
  intro i hi k hk h
  have hi' := Finset.mem_range.mp hi
  have hk' := Finset.mem_range.mp hk
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs := mul_left_cancel₀ (Real.sinh_ne_zero.mpr ha) (neg_injective (congrArg Complex.re h))
  have hc := mul_left_cancel₀ (Real.cosh_pos a).ne' (congrArg Complex.im h)
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj hc hs)
  have hz : ((i : ℤ) : ℝ) - k = ((2 * n * m : ℤ) : ℝ) := by
    have := Real.pi_pos.ne'
    unfold pairAngle_real at hm
    push_cast
    field_simp at hm
    linarith
  have hz' : (i : ℤ) - k = 2 * n * m := by exact_mod_cast hz
  have hm0 : m = 0 := by
    by_contra h0
    rcases lt_or_gt_of_ne h0 with h1 | h1 <;> nlinarith
  rw [hm0] at hz'
  omega

/-- For `n ≥ 1`, `a ≠ 0` and every complex `s`,
`4^(n-1)·∏ (s - p_i)·(-s - p_i) = T_n(-j·s)² + sinh(n·a)²`, over all `n` poles. -/
theorem chebyshevPole_real_prod {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ≠ 0) (s : ℂ) :
    4 ^ (n - 1) * ∏ i ∈ Finset.range n,
        ((s - chebyshevPole_real n a i) * (-s - chebyshevPole_real n a i)) =
      (Chebyshev.T ℂ n).eval (-I * s) ^ 2 + (Real.sinh (n * a) : ℂ) ^ 2 := by
  set q : ℕ → ℂ := fun i => -I * chebyshevPole_real n a i with hq
  set P : Polynomial ℂ := Chebyshev.T ℂ n ^ 2 + Polynomial.C ((Real.sinh (n * a) : ℂ) ^ 2)
  set R : Polynomial ℂ := Polynomial.C (4 ^ (n - 1)) *
    ∏ i ∈ Finset.range (2 * n), (Polynomial.X - Polynomial.C (q i))
  have hinj : Set.InjOn q (Finset.range (2 * n)) := fun i hi k hk h =>
    chebyshevPole_real_injOn ha hi hk (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h)
  have hTlead : (Chebyshev.T ℂ n ^ 2).leadingCoeff = 4 ^ (n - 1) := by
    rw [Polynomial.leadingCoeff_pow, Polynomial.Chebyshev.leadingCoeff_T, ← pow_mul, mul_comm,
      pow_mul]
    norm_num
  have hTdeg : (Chebyshev.T ℂ n ^ 2).degree = (2 * n : ℕ) := by
    rw [Polynomial.degree_pow, Polynomial.Chebyshev.degree_T]
    simp
  have hlt : (Polynomial.C ((Real.sinh (n * a) : ℂ) ^ 2)).degree <
      (Chebyshev.T ℂ n ^ 2).degree := by
    rw [hTdeg]
    exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < 2 * n))
  have hPdeg : P.degree = (2 * n : ℕ) := by
    rw [← hTdeg]; exact Polynomial.degree_add_eq_left_of_degree_lt hlt
  have hPlead : P.leadingCoeff = 4 ^ (n - 1) := by
    rw [← hTlead]; exact Polynomial.leadingCoeff_add_of_degree_lt' hlt
  have h4 : (4 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hRdeg : R.degree = (2 * n : ℕ) := by
    rw [Polynomial.degree_C_mul h4, Polynomial.degree_prod]
    simp
  have hRlead : R.leadingCoeff = 4 ^ (n - 1) := by
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_prod]
    simp
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, Polynomial.leadingCoeff_zero] at hPlead
    exact h4 hPlead.symm
  have hPR : P = R := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
      ((Finset.range (2 * n)).image q) ?_ ?_
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, ← hPdeg]
      exact Polynomial.degree_sub_lt_left (hPdeg.trans hRdeg.symm) hP0 (hPlead.trans hRlead.symm)
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hR : R.eval (q i) = 0 := by
        rw [Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero hi (by simp), mul_zero]
      rw [hR, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, hq]
      simp only
      rw [chebyshevPole_real_T_sq hn, neg_add_cancel]
  have h := congrArg (Polynomial.eval (-I * s)) hPR
  rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod] at h
  rw [h, two_mul, Finset.prod_range_add, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [hq, chebyshevPole_real_add hn, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  linear_combination (-(s ^ 2) + chebyshevPole_real n a i ^ 2) * Complex.I_sq

/-- For real `ω`, `n ≥ 1` and `a ≠ 0`, the squared magnitude of the denominator at `s = jω` from the
poles in the layout the code writes, times `4^(n-1)`, is `T_n(ω)² + sinh(n·a)²`. -/
theorem chebyshevPole_real_normSq {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ≠ 0) (w : ℝ) :
    4 ^ (n - 1) * Complex.normSq (poleProd_real n (chebyshevPole_real n a) (I * w)) =
      (Chebyshev.T ℝ n).eval w ^ 2 + Real.sinh (n * a) ^ 2 := by
  have h := chebyshevPole_real_prod hn ha (I * w)
  rw [← poleProd_real_axis_normSq (fun _ => chebyshevPole_real_reflect a),
    show -I * (I * (w : ℂ)) = w by linear_combination (-(w : ℂ)) * Complex.I_sq,
    ← Polynomial.Chebyshev.complex_ofReal_eval_T] at h
  exact_mod_cast h

/-- `T_n(0)²` is `0` for odd `n` and `1` for even `n`. -/
theorem chebyshevT_real_zero_sq (n : ℕ) :
    (Chebyshev.T ℝ n).eval 0 ^ 2 = if n % 2 = 1 then 0 else 1 := by
  have h : (Chebyshev.T ℝ n).eval 0 = Real.cos (n * (Real.pi / 2)) := by
    rw [← Real.cos_pi_div_two, Polynomial.Chebyshev.T_real_cos]
    norm_cast
  rw [h]
  split
  · rename_i h1
    have e : (n : ℝ) * (Real.pi / 2) = (2 * (((n / 2 : ℕ) : ℤ) : ℝ) + 1) * Real.pi / 2 := by
      have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n = 2 * (n / 2) + 1)
      rw [Int.cast_natCast]
      linear_combination (Real.pi / 2) * this
    rw [Real.cos_eq_zero_iff.mpr ⟨_, e⟩]
    norm_num
  · have e : (n : ℝ) * (Real.pi / 2) = (n / 2 : ℕ) * Real.pi := by
      have : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
      linear_combination (Real.pi / 2) * this
    rw [e, Real.cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul]
    norm_num

/-- `T_n(x)²` is `4^(n-1)` times the product of `(x² - cos² θ_i)²` over the pairs,
times `x²` for odd `n`. -/
theorem chebyshevT_real_sq_eq_prod (n : ℕ) (x : ℝ) :
    (Chebyshev.T ℝ n).eval x ^ 2 = 4 ^ (n - 1) *
      ((∏ i ∈ Finset.range (n / 2), (x ^ 2 - Real.cos (pairAngle_real n i) ^ 2) ^ 2) *
        if n % 2 = 1 then x ^ 2 else 1) := by
  have e (k : ℕ) : (2 * (k : ℝ) + 1) * Real.pi / (2 * n) = pairAngle_real n k := by
    unfold pairAngle_real; ring
  have hinj := (Finset.range n).nodup_map_iff_injOn.mp (Polynomial.Chebyshev.roots_T_real_nodup n)
  have hroots := Polynomial.Chebyshev.roots_T_real n
  have hcard : (Chebyshev.T ℝ n).roots.card = (Chebyshev.T ℝ n).natDegree := by
    rw [hroots, Finset.card_val, Finset.card_image_of_injOn hinj,
      Polynomial.Chebyshev.natDegree_T]
    simp
  have hT : (Chebyshev.T ℝ n).eval x =
      2 ^ (n - 1) * ∏ i ∈ Finset.range n, (x - Real.cos (pairAngle_real n i)) := by
    have h := congrArg (Polynomial.eval x)
      (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard)
    rw [← h, hroots, Finset.prod_map_val, Finset.prod_image hinj, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_prod, Polynomial.Chebyshev.leadingCoeff_T]
    simp [e]
  have h0 (i : ℕ) : chebyshevPole_real n 0 i = I * (Real.cos (pairAngle_real n i) : ℂ) := by
    apply Complex.ext <;> simp [chebyshevPole_real, -Complex.ofReal_cos]
  have h1 : Complex.normSq (poleProd_real n (chebyshevPole_real n 0) (I * x)) =
      (∏ i ∈ Finset.range n, (x - Real.cos (pairAngle_real n i))) ^ 2 := by
    rw [poleProd_real_eq_prod (fun _ => chebyshevPole_real_reflect 0), map_prod,
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h0, ← mul_sub, Complex.normSq_mul, Complex.normSq_I, one_mul, ← Complex.ofReal_sub,
      Complex.normSq_ofReal, sq]
  have h2 : Complex.normSq (poleProd_real n (chebyshevPole_real n 0) (I * x)) =
      (∏ i ∈ Finset.range (n / 2), (x ^ 2 - Real.cos (pairAngle_real n i) ^ 2) ^ 2) *
        if n % 2 = 1 then x ^ 2 else 1 := by
    rw [poleProd_real, map_mul, map_prod]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have : (I * (x : ℂ) - chebyshevPole_real n 0 i) *
          (I * (x : ℂ) - conj (chebyshevPole_real n 0 i)) =
          ((-(x ^ 2 - Real.cos (pairAngle_real n i) ^ 2) : ℝ) : ℂ) := by
        rw [h0, map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        linear_combination
          ((x : ℂ) ^ 2 - Complex.cos (pairAngle_real n i) ^ 2) * Complex.I_sq
      rw [this, Complex.normSq_ofReal]
      ring
    · split
      · rename_i hodd
        rw [chebyshevPole_real_middle 0 hodd]
        simp [Complex.normSq_ofReal, sq]
      · simp
  rw [hT, mul_pow, ← h1, h2, ← pow_mul, mul_comm (n - 1), pow_mul]
  norm_num

/-! ## The gain at `s = 0` -/

/-- The product of `-p` over all poles of a prototype of order `n`, from the poles in the layout
the code writes: `|p_i|²` for each pair, times `-p_(n/2)` for odd `n`. -/
noncomputable def poleGain_real (n : ℕ) (p : ℕ → ℂ) : ℝ :=
  (∏ i ∈ Finset.range (n / 2), Complex.normSq (p i)) * if n % 2 = 1 then -(p (n / 2)).re else 1

/-- When the middle pole of an odd order is real, `poleGain_real` is the denominator at `s = 0`. -/
theorem poleGain_real_eq {n : ℕ} {p : ℕ → ℂ} (hp : n % 2 = 1 → (p (n / 2)).im = 0) :
    (poleGain_real n p : ℂ) = poleProd_real n p 0 := by
  unfold poleGain_real poleProd_real
  push_cast
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
    ring
  · split
    · rename_i h
      apply Complex.ext <;> simp [hp h]
    · simp

/-- When every pole has a negative real part, `poleGain_real` is positive. -/
theorem poleGain_real_pos {n : ℕ} {p : ℕ → ℂ} (hp : ∀ i < n, (p i).re < 0) :
    0 < poleGain_real n p := by
  refine mul_pos (Finset.prod_pos fun i hi => Complex.normSq_pos.mpr fun h => ?_) ?_
  · have := hp i (by have := Finset.mem_range.mp hi; omega)
    simp [h] at this
  · split
    · exact neg_pos.mpr (hp _ (by omega))
    · exact one_pos

/-- `4^(n-1)` times the squared product of the poles' magnitudes is `T_n(0)² + sinh(n·a)²`. -/
theorem poleGain_real_chebyshev_sq {n : ℕ} (hn : 0 < n) {a : ℝ} (ha : a ≠ 0) :
    4 ^ (n - 1) * poleGain_real n (chebyshevPole_real n a) ^ 2 =
      (if n % 2 = 1 then 0 else 1) + Real.sinh (n * a) ^ 2 := by
  have h := chebyshevPole_real_normSq hn ha 0
  rw [chebyshevT_real_zero_sq, Complex.ofReal_zero, mul_zero, ← poleGain_real_eq,
    Complex.normSq_ofReal, ← sq] at h
  · exact h
  · intro hodd
    simp [chebyshevPole_real_middle a hodd, -Complex.ofReal_sinh]

/-! ## The ripple factor -/

/-- The ripple factor `sqrt(10^(db/10) - 1)` as the code computes it,
`sqrt(e^(db·ln 10/10) - 1)`. -/
noncomputable def rippleFactor_real (db : ℝ) : ℝ := √(Real.exp (db * Real.log 10 / 10) - 1)

/-- It is positive for `db > 0`. -/
theorem rippleFactor_real_pos {db : ℝ} (h : 0 < db) : 0 < rippleFactor_real db :=
  Real.sqrt_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

/-- `1/(1 + ε²) = 10^(-db/10)` for `db ≥ 0`: a level of `-db` decibels. -/
theorem rippleFactor_real_power {db : ℝ} (h : 0 ≤ db) :
    1 / (1 + rippleFactor_real db ^ 2) = (10 : ℝ) ^ (-db / 10) := by
  have h1 : 1 ≤ Real.exp (db * Real.log 10 / 10) := Real.one_le_exp_iff.mpr (by positivity)
  rw [rippleFactor_real, Real.sq_sqrt (by linarith), Real.rpow_def_of_pos (by norm_num),
    add_sub_cancel, one_div, ← Real.exp_neg]
  congr 1
  ring

/-! ## Type I -/

/-- Pole `i` of the type I low-pass of order `n` with ripple factor `ε`. -/
noncomputable def chebyshev1Pole_real (n : ℕ) (ε : ℝ) (i : ℕ) : ℂ :=
  chebyshevPole_real n (Real.arsinh (1 / ε) / n) i

/-- The gain of the type I low-pass, by the formula the code computes. -/
noncomputable def chebyshev1Gain_real (n : ℕ) (ε : ℝ) : ℝ :=
  (if n % 2 = 1 then 1 else 1 / √(1 + ε ^ 2)) * poleGain_real n (chebyshev1Pole_real n ε)

/-- The type I low-pass, from its gain and its poles in the layout the code writes. -/
noncomputable def chebyshev1Transfer_real (n : ℕ) (ε : ℝ) (s : ℂ) : ℂ :=
  chebyshev1Gain_real n ε / poleProd_real n (chebyshev1Pole_real n ε) s

/-- `arsinh x / n > 0` for `x > 0` and `n ≥ 1`. -/
theorem arsinh_div_pos {n : ℕ} {x : ℝ} (hn : 0 < n) (hx : 0 < x) : 0 < Real.arsinh x / n :=
  div_pos (Real.arsinh_pos_iff.mpr hx) (by exact_mod_cast hn)

/-- `sinh(n·(arsinh x / n)) = x`. -/
theorem sinh_nat_mul_arsinh_div {n : ℕ} (hn : 0 < n) (x : ℝ) :
    Real.sinh (n * (Real.arsinh x / n)) = x := by
  rw [mul_div_cancel₀ _ (by exact_mod_cast hn.ne'), Real.sinh_arsinh]

/-- **The published type I pole condition.** For `n ≥ 1` and `ε > 0`, every pole is a root of
`1 + ε²·T_n(-j·s)²`. -/
theorem chebyshev1Pole_real_root {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (i : ℕ) :
    1 + (ε : ℂ) ^ 2 * (Chebyshev.T ℂ n).eval (-I * chebyshev1Pole_real n ε i) ^ 2 = 0 := by
  have h : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  rw [chebyshev1Pole_real, chebyshevPole_real_T_sq hn, sinh_nat_mul_arsinh_div hn]
  push_cast
  field_simp
  ring

/-- For `ε > 0`, all `n` type I poles are in the left half-plane. -/
theorem chebyshev1Pole_real_re_neg {n i : ℕ} {ε : ℝ} (hε : 0 < ε) (hi : i < n) :
    (chebyshev1Pole_real n ε i).re < 0 :=
  chebyshevPole_real_re_neg (arsinh_div_pos (by omega) (by positivity)) hi

/-- **The published type I gain.** For `n ≥ 1` and `ε > 0`, the gain is `1/(2^(n-1)·ε)`. -/
theorem chebyshev1Gain_real_eq {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    chebyshev1Gain_real n ε = 1 / (2 ^ (n - 1) * ε) := by
  have hpos : 0 < chebyshev1Gain_real n ε := by
    refine mul_pos ?_ (poleGain_real_pos fun i => chebyshev1Pole_real_re_neg hε)
    split <;> positivity
  refine (sq_eq_sq₀ hpos.le (by positivity)).mp ?_
  have h := poleGain_real_chebyshev_sq hn
    (arsinh_div_pos hn (by positivity : 0 < 1 / ε)).ne'
  rw [sinh_nat_mul_arsinh_div hn] at h
  have h4 : (2 : ℝ) ^ (n - 1) * 2 ^ (n - 1) = 4 ^ (n - 1) := by rw [← mul_pow]; norm_num
  have h40 : (4 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hg : poleGain_real n (chebyshev1Pole_real n ε) ^ 2 =
      ((if n % 2 = 1 then 0 else 1) + (1 / ε) ^ 2) / 4 ^ (n - 1) := by
    rw [eq_div_iff h40, mul_comm]; exact h
  rw [chebyshev1Gain_real, mul_pow, hg]
  have h5 : (1 / (2 ^ (n - 1) * ε)) ^ 2 = 1 / (4 ^ (n - 1) * ε ^ 2) := by
    rw [← h4]; field_simp
  rw [h5]
  split
  · field_simp
    ring
  · rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring

/-- **The type I response.** For `n ≥ 1`, `ε > 0` and every real `ω`,
`|H(jω)|² = 1/(1 + ε²·T_n(ω)²)`. -/
theorem chebyshev1_real_power {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (w : ℝ) :
    Complex.normSq (chebyshev1Transfer_real n ε (I * w)) =
      1 / (1 + ε ^ 2 * (Chebyshev.T ℝ n).eval w ^ 2) := by
  have h := chebyshevPole_real_normSq hn (arsinh_div_pos hn (by positivity : 0 < 1 / ε)).ne' w
  rw [sinh_nat_mul_arsinh_div hn] at h
  have h4 : (2 : ℝ) ^ (n - 1) * 2 ^ (n - 1) = 4 ^ (n - 1) := by rw [← mul_pow]; norm_num
  have h40 : (4 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hd : Complex.normSq (poleProd_real n (chebyshev1Pole_real n ε) (I * w)) =
      ((Chebyshev.T ℝ n).eval w ^ 2 + (1 / ε) ^ 2) / 4 ^ (n - 1) := by
    rw [eq_div_iff h40, mul_comm]; exact h
  rw [chebyshev1Transfer_real, map_div₀, Complex.normSq_ofReal, chebyshev1Gain_real_eq hn hε, hd,
    div_mul_div_comm, one_mul, mul_mul_mul_comm, h4]
  field_simp
  ring

/-- For `n ≥ 1` and `ε > 0`, the pass band `|ω| ≤ 1` has `1/(1 + ε²) ≤ |H(jω)|² ≤ 1`. -/
theorem chebyshev1_real_pass_band {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) {w : ℝ}
    (hw : |w| ≤ 1) :
    1 / (1 + ε ^ 2) ≤ Complex.normSq (chebyshev1Transfer_real n ε (I * w)) ∧
      Complex.normSq (chebyshev1Transfer_real n ε (I * w)) ≤ 1 := by
  have ht := (sq_le_one_iff_abs_le_one _).mpr (Polynomial.Chebyshev.abs_eval_T_real_le_one n hw)
  rw [chebyshev1_real_power hn hε]
  constructor
  · exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg ε)])
  · exact div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- For `n ≥ 1` and `ε > 0`, `|H(j)|² = 1/(1 + ε²)` at the edge of the pass band. -/
theorem chebyshev1_real_edge {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    Complex.normSq (chebyshev1Transfer_real n ε I) = 1 / (1 + ε ^ 2) := by
  have h := chebyshev1_real_power hn hε 1
  rwa [Complex.ofReal_one, mul_one, Polynomial.Chebyshev.T_eval_one, one_pow, mul_one] at h

/-! ## Type II -/

/-- Pole `i` of the type II low-pass of order `n` with stop-band factor `e`, by the formula the
code computes: `p'/|p'|²`, with `p'` the pole `chebyshevPole_real` for `a = arsinh e / n`. -/
noncomputable def chebyshev2Pole_real (n : ℕ) (e : ℝ) (i : ℕ) : ℂ :=
  ⟨(chebyshevPole_real n (Real.arsinh e / n) i).re /
      Complex.normSq (chebyshevPole_real n (Real.arsinh e / n) i),
    (chebyshevPole_real n (Real.arsinh e / n) i).im /
      Complex.normSq (chebyshevPole_real n (Real.arsinh e / n) i)⟩

/-- Zero `i` of the type II low-pass, `w_i = 1/cos θ_i`, standing for the pair `±j·w_i`. -/
noncomputable def chebyshev2Zero_real (n i : ℕ) : ℝ := 1 / Real.cos (pairAngle_real n i)

/-- The gain of the type II low-pass, by the formula the code computes. -/
noncomputable def chebyshev2Gain_real (n : ℕ) (e : ℝ) : ℝ :=
  (∏ i ∈ Finset.range (n / 2),
      Complex.normSq (chebyshev2Pole_real n e i) / chebyshev2Zero_real n i ^ 2) *
    if n % 2 = 1 then -(chebyshev2Pole_real n e (n / 2)).re else 1

/-- The type II low-pass, from its gain, and its zeros and poles in the layout the code writes. -/
noncomputable def chebyshev2Transfer_real (n : ℕ) (e : ℝ) (s : ℂ) : ℂ :=
  chebyshev2Gain_real n e * (∏ i ∈ Finset.range (n / 2),
      ((s - I * chebyshev2Zero_real n i) * (s + I * chebyshev2Zero_real n i))) /
    poleProd_real n (chebyshev2Pole_real n e) s

/-- `p'/|p'|² = 1/conj p'`. -/
theorem chebyshev2Pole_real_eq (n : ℕ) (e : ℝ) (i : ℕ) :
    chebyshev2Pole_real n e i = (conj (chebyshevPole_real n (Real.arsinh e / n) i))⁻¹ := by
  apply Complex.ext <;> simp [chebyshev2Pole_real, Complex.inv_re, Complex.inv_im]

/-- **The published type II poles.** For `i < n`, `p_i = 1/p'_(n-1-i)`, with `p'` the poles
`chebyshevPole_real` for `a = arsinh e / n`. -/
theorem chebyshev2Pole_real_eq_inv {n i : ℕ} (e : ℝ) (hi : i < n) :
    chebyshev2Pole_real n e i = (chebyshevPole_real n (Real.arsinh e / n) (n - 1 - i))⁻¹ := by
  rw [chebyshev2Pole_real_eq, chebyshevPole_real_reflect _ hi]

/-- Poles `i` and `n - 1 - i` are conjugates. -/
theorem chebyshev2Pole_real_reflect {n i : ℕ} (e : ℝ) (hi : i < n) :
    chebyshev2Pole_real n e (n - 1 - i) = conj (chebyshev2Pole_real n e i) := by
  rw [chebyshev2Pole_real_eq, chebyshev2Pole_real_eq, chebyshevPole_real_reflect _ hi, map_inv₀]

/-- For odd `n`, the middle type II pole is `-1/sinh(arsinh e / n)`. -/
theorem chebyshev2Pole_real_middle {n : ℕ} (e : ℝ) (hn : n % 2 = 1) :
    chebyshev2Pole_real n e (n / 2) = -(1 / Real.sinh (Real.arsinh e / n) : ℝ) := by
  rw [chebyshev2Pole_real_eq, chebyshevPole_real_middle _ hn, map_neg, Complex.conj_ofReal,
    inv_neg, one_div, Complex.ofReal_inv]

/-- For `e > 0`, all type II poles are in the left half-plane. -/
theorem chebyshev2Pole_real_re_neg {n i : ℕ} {e : ℝ} (he : 0 < e) (hi : i < n) :
    (chebyshev2Pole_real n e i).re < 0 := by
  have h := chebyshevPole_real_re_neg (arsinh_div_pos (by omega : 0 < n) he) hi
  refine div_neg_of_neg_of_pos h (Complex.normSq_pos.mpr fun h0 => ?_)
  simp [h0] at h

/-- The type II poles of the pairs are in the upper half-plane. -/
theorem chebyshev2Pole_real_im_pos {n i : ℕ} (e : ℝ) (hi : i < n / 2) :
    0 < (chebyshev2Pole_real n e i).im := by
  have h := chebyshevPole_real_im_pos (Real.arsinh e / n) hi
  refine div_pos h (Complex.normSq_pos.mpr fun h0 => ?_)
  simp [h0] at h

/-- For `e > 0`, later pairs of type II poles are further from the imaginary axis:
`Re p_k < Re p_i` for `i < k < n / 2`. -/
theorem chebyshev2Pole_real_re_lt {n i k : ℕ} {e : ℝ} (he : 0 < e) (hik : i < k)
    (hk : k < n / 2) :
    (chebyshev2Pole_real n e k).re < (chebyshev2Pole_real n e i).re := by
  set a := Real.arsinh e / n with ha
  have hsh : 0 < Real.sinh a := Real.sinh_pos_iff.mpr (arsinh_div_pos (by omega) he)
  have hst := sin_pairAngle_real_lt hik hk
  have hs : 0 < Real.sin (pairAngle_real n i) := Real.sin_pos_of_pos_of_lt_pi
    (pairAngle_real_pos (by omega) i) (pairAngle_real_lt_pi (by omega))
  have hm (j : ℕ) : Complex.normSq (chebyshevPole_real n a j) =
      Real.cosh a ^ 2 - Real.sin (pairAngle_real n j) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [chebyshevPole_real]
    linear_combination Real.cosh a ^ 2 * Real.sin_sq_add_cos_sq (pairAngle_real n j) -
      Real.sin (pairAngle_real n j) ^ 2 * Real.cosh_sq_sub_sinh_sq a
  have hpos (j : ℕ) : 0 < Real.cosh a ^ 2 - Real.sin (pairAngle_real n j) ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq a, Real.sin_sq_le_one (pairAngle_real n j), pow_pos hsh 2]
  simp only [chebyshev2Pole_real, ← ha, hm]
  simp only [chebyshevPole_real]
  rw [neg_div, neg_div, neg_lt_neg_iff]
  exact div_lt_div₀ (mul_lt_mul_of_pos_left hst hsh) (by nlinarith)
    (mul_pos hsh (hs.trans hst)).le (hpos k)

/-- **The published type II pole condition.** For `n ≥ 1` and `e > 0`, with `ε = 1/e`, every pole
`p_i`, `i < n`, is a root of `1 + ε²·T_n(-1/(j·s))²`. -/
theorem chebyshev2Pole_real_root {n i : ℕ} {e : ℝ} (he : 0 < e) (hi : i < n) :
    1 + ((1 / e : ℝ) : ℂ) ^ 2 *
      (Chebyshev.T ℂ n).eval (-1 / (I * chebyshev2Pole_real n e i)) ^ 2 = 0 := by
  have h : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hx : -1 / (I * chebyshev2Pole_real n e i) =
      -(-I * chebyshevPole_real n (Real.arsinh e / n) (n - 1 - i)) := by
    rw [chebyshev2Pole_real_eq_inv e hi, ← div_div, div_inv_eq_mul, neg_div, one_div,
      Complex.inv_I]
    ring
  have hs : (((n : ℤ).negOnePow : ℤ) : ℂ) ^ 2 = 1 := by
    have h2 : ((n : ℤ).negOnePow : ℤ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one]
    exact_mod_cast h2
  rw [hx, Polynomial.Chebyshev.T_eval_neg, mul_pow, hs, one_mul,
    chebyshevPole_real_T_sq (by omega), sinh_nat_mul_arsinh_div (by omega)]
  push_cast
  field_simp
  ring

/-- **The published type II zeros.** For `n ≥ 1`, `T_n(1/w_i) = 0`. -/
theorem chebyshev2Zero_real_root {n : ℕ} (hn : 0 < n) (i : ℕ) :
    (Chebyshev.T ℝ n).eval (1 / chebyshev2Zero_real n i) = 0 := by
  rw [chebyshev2Zero_real, one_div_one_div, Polynomial.Chebyshev.T_real_cos]
  exact cos_nat_mul_pairAngle_real hn i

/-- `w_i > 1` for `i < n / 2`: the zeros are in the stop band. -/
theorem one_lt_chebyshev2Zero_real {n i : ℕ} (hi : i < n / 2) : 1 < chebyshev2Zero_real n i := by
  have hs : 0 < Real.sin (pairAngle_real n i) := Real.sin_pos_of_pos_of_lt_pi
    (pairAngle_real_pos (by omega) i) (pairAngle_real_lt_pi (by omega))
  have hc := cos_pairAngle_real_pos hi
  rw [chebyshev2Zero_real, lt_div_iff₀ hc]
  nlinarith [Real.sin_sq_add_cos_sq (pairAngle_real n i)]

/-- For `i < n / 2`, `H(±j·w_i) = 0`. -/
theorem chebyshev2_real_zero {n i : ℕ} (e : ℝ) (hi : i < n / 2) :
    chebyshev2Transfer_real n e (I * chebyshev2Zero_real n i) = 0 ∧
      chebyshev2Transfer_real n e (-(I * chebyshev2Zero_real n i)) = 0 := by
  constructor <;>
    rw [chebyshev2Transfer_real, Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by simp),
      mul_zero, zero_div]

/-- The gain is `poleGain_real` over the product of the squared zeros. -/
theorem chebyshev2Gain_real_eq (n : ℕ) (e : ℝ) :
    chebyshev2Gain_real n e = poleGain_real n (chebyshev2Pole_real n e) /
      ∏ i ∈ Finset.range (n / 2), chebyshev2Zero_real n i ^ 2 := by
  rw [chebyshev2Gain_real, poleGain_real, Finset.prod_div_distrib]
  ring

/-- For odd `n`, the middle type II pole is real. -/
theorem chebyshev2Pole_real_middle_im {n : ℕ} (e : ℝ) (hn : n % 2 = 1) :
    (chebyshev2Pole_real n e (n / 2)).im = 0 := by
  rw [chebyshev2Pole_real_middle e hn, Complex.neg_im, Complex.ofReal_im, neg_zero]

/-- For `e > 0`, `H(0) = 1`. -/
theorem chebyshev2_real_at_zero {n : ℕ} {e : ℝ} (he : 0 < e) :
    chebyshev2Transfer_real n e 0 = 1 := by
  have hg : (poleGain_real n (chebyshev2Pole_real n e) : ℂ) ≠ 0 := by
    exact_mod_cast (poleGain_real_pos fun i => chebyshev2Pole_real_re_neg he).ne'
  have hz : (∏ i ∈ Finset.range (n / 2), (chebyshev2Zero_real n i : ℂ) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero 2 (by
      exact_mod_cast (one_pos.trans (one_lt_chebyshev2Zero_real (Finset.mem_range.mp hi))).ne')
  have hN : (∏ i ∈ Finset.range (n / 2), ((0 - I * (chebyshev2Zero_real n i : ℂ)) *
      (0 + I * chebyshev2Zero_real n i))) =
      ∏ i ∈ Finset.range (n / 2), (chebyshev2Zero_real n i : ℂ) ^ 2 :=
    Finset.prod_congr rfl fun i _ => by
      linear_combination (-(chebyshev2Zero_real n i : ℂ) ^ 2) * Complex.I_sq
  rw [chebyshev2Transfer_real, hN, chebyshev2Gain_real_eq,
    ← poleGain_real_eq (chebyshev2Pole_real_middle_im e)]
  push_cast
  field_simp

/-- **The type II response.** For `n ≥ 1`, `e > 0` and every real `ω ≠ 0`,
`|H(jω)|² = T_n(1/ω)²/(T_n(1/ω)² + e²)`. -/
theorem chebyshev2_real_power {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 < e) {w : ℝ} (hw : w ≠ 0) :
    Complex.normSq (chebyshev2Transfer_real n e (I * w)) =
      (Chebyshev.T ℝ n).eval (1 / w) ^ 2 / ((Chebyshev.T ℝ n).eval (1 / w) ^ 2 + e ^ 2) := by
  set a := Real.arsinh e / n with ha
  have ha0 : 0 < a := arsinh_div_pos hn he
  have hp0 (i : ℕ) (hi : i < n) : chebyshevPole_real n a i ≠ 0 := fun h => by
    have := chebyshevPole_real_re_neg ha0 hi
    simp [h] at this
  have h4 : (4 : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  -- The product of the squared poles, `Q`.
  set Q : ℂ := ∏ i ∈ Finset.range n, chebyshevPole_real n a i ^ 2 with hQ
  have hQ0 : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    pow_ne_zero 2 (hp0 i (Finset.mem_range.mp hi))
  -- The denominator, through the poles `p'` at `-1/ω`.
  have hD : (Complex.normSq (poleProd_real n (chebyshev2Pole_real n e) (I * w)) : ℂ) * Q =
      ((w ^ 2) ^ n * Complex.normSq (poleProd_real n (chebyshevPole_real n a) (I * (1 / w : ℝ))) :
        ℝ) := by
    rw [poleProd_real_axis_normSq (fun _ => chebyshev2Pole_real_reflect e), Complex.ofReal_mul,
      poleProd_real_axis_normSq (fun _ => chebyshevPole_real_reflect a),
      ← Finset.prod_range_reflect (fun i => (I * w - chebyshev2Pole_real n e i) * _), hQ,
      ← Finset.prod_mul_distrib, Complex.ofReal_pow, ← Finset.card_range n, ← Finset.prod_const,
      Finset.card_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
    have := hp0 i hi'
    rw [chebyshev2Pole_real_eq_inv e (by omega), show n - 1 - (n - 1 - i) = i by omega, ← ha]
    push_cast
    field_simp
    linear_combination (1 - (w : ℂ) ^ 2 * chebyshevPole_real n a i ^ 2) * Complex.I_sq
  have hG : ((poleGain_real n (chebyshev2Pole_real n e) ^ 2 : ℝ) : ℂ) * Q = 1 := by
    rw [Complex.ofReal_pow, poleGain_real_eq (chebyshev2Pole_real_middle_im e),
      poleProd_real_eq_prod (fun _ => chebyshev2Pole_real_reflect e), ← Finset.prod_pow,
      ← Finset.prod_range_reflect (fun i => (0 - chebyshev2Pole_real n e i) ^ 2), hQ,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have := hp0 i hi'
    rw [chebyshev2Pole_real_eq_inv e (by omega), show n - 1 - (n - 1 - i) = i by omega, ← ha]
    field_simp
    ring
  set G := poleGain_real n (chebyshev2Pole_real n e) with hGdef
  have hGpos : 0 < G := poleGain_real_pos fun i => chebyshev2Pole_real_re_neg he
  have hDr : Complex.normSq (poleProd_real n (chebyshev2Pole_real n e) (I * w)) =
      G ^ 2 * ((w ^ 2) ^ n *
        Complex.normSq (poleProd_real n (chebyshevPole_real n a) (I * (1 / w : ℝ)))) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul (G ^ 2), ← hD]
    linear_combination
      (-(Complex.normSq (poleProd_real n (chebyshev2Pole_real n e) (I * w)) : ℂ)) * hG
  have hP := chebyshevPole_real_normSq hn ha0.ne' (1 / w)
  rw [ha, sinh_nat_mul_arsinh_div hn, ← ha] at hP
  -- The numerator is `T_n(1/ω)²`, up to the factors that cancel.
  have hz (i : ℕ) (hi : i ∈ Finset.range (n / 2)) : 0 < chebyshev2Zero_real n i :=
    one_pos.trans (one_lt_chebyshev2Zero_real (Finset.mem_range.mp hi))
  set Z := ∏ i ∈ Finset.range (n / 2), chebyshev2Zero_real n i ^ 2 with hZ
  have hZpos : 0 < Z := Finset.prod_pos fun i hi => pow_pos (hz i hi) 2
  have hWn : (w ^ 2) ^ n =
      (∏ _i ∈ Finset.range (n / 2), (w ^ 2) ^ 2) * if n % 2 = 1 then w ^ 2 else 1 := by
    rw [Finset.prod_const, Finset.card_range]
    conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  have hN : 4 ^ (n - 1) * Complex.normSq (∏ i ∈ Finset.range (n / 2),
        ((I * w - I * chebyshev2Zero_real n i) * (I * w + I * chebyshev2Zero_real n i))) =
      (Chebyshev.T ℝ n).eval (1 / w) ^ 2 * (w ^ 2) ^ n * Z ^ 2 := by
    have hodd : (if n % 2 = 1 then (1 / w) ^ 2 else 1) * (if n % 2 = 1 then w ^ 2 else 1) = 1 := by
      split <;> field_simp
    have hprod : Complex.normSq (∏ i ∈ Finset.range (n / 2),
        ((I * w - I * chebyshev2Zero_real n i) * (I * w + I * chebyshev2Zero_real n i))) =
        (∏ i ∈ Finset.range (n / 2), ((1 / w) ^ 2 - Real.cos (pairAngle_real n i) ^ 2) ^ 2) *
          (∏ _i ∈ Finset.range (n / 2), (w ^ 2) ^ 2) * Z ^ 2 := by
      rw [map_prod, hZ, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hc := (cos_pairAngle_real_pos (Finset.mem_range.mp hi)).ne'
      have : (I * (w : ℂ) - I * chebyshev2Zero_real n i) * (I * w + I * chebyshev2Zero_real n i) =
          ((chebyshev2Zero_real n i ^ 2 - w ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination ((w : ℂ) ^ 2 - (chebyshev2Zero_real n i : ℂ) ^ 2) * Complex.I_sq
      rw [this, Complex.normSq_ofReal, chebyshev2Zero_real]
      field_simp
    rw [chebyshevT_real_sq_eq_prod, hWn, hprod]
    linear_combination (-(4 ^ (n - 1) *
      (∏ i ∈ Finset.range (n / 2), ((1 / w) ^ 2 - Real.cos (pairAngle_real n i) ^ 2) ^ 2) *
      (∏ _i ∈ Finset.range (n / 2), (w ^ 2) ^ 2) * Z ^ 2)) * hodd
  have hS : 0 < (Chebyshev.T ℝ n).eval (1 / w) ^ 2 + e ^ 2 := by positivity
  have hP0 : Complex.normSq (poleProd_real n (chebyshevPole_real n a) (I * (1 / w : ℝ))) ≠ 0 :=
    fun h => by rw [h, mul_zero] at hP; exact hS.ne hP
  have hw2 : (w ^ 2) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hw)
  rw [chebyshev2Transfer_real, map_div₀, map_mul, Complex.normSq_ofReal, chebyshev2Gain_real_eq,
    ← hGdef, ← hZ, hDr, ← hP]
  rw [div_eq_div_iff (by positivity) (mul_ne_zero h4 hP0)]
  have hG0 := hGpos.ne'
  have hZ0 := hZpos.ne'
  generalize Complex.normSq (∏ i ∈ Finset.range (n / 2),
    ((I * w - I * chebyshev2Zero_real n i) * (I * w + I * chebyshev2Zero_real n i))) = N at hN ⊢
  field_simp
  linear_combination hN

/-- For `n ≥ 1` and `e > 0`, the stop band `|ω| ≥ 1` has `|H(jω)|² ≤ 1/(1 + e²)`. -/
theorem chebyshev2_real_stop_band {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 < e) {w : ℝ}
    (hw : 1 ≤ |w|) :
    Complex.normSq (chebyshev2Transfer_real n e (I * w)) ≤ 1 / (1 + e ^ 2) := by
  have hw0 : w ≠ 0 := abs_pos.mp (one_pos.trans_le hw)
  have hx : |1 / w| ≤ 1 := by
    rw [abs_div, abs_one]; exact div_le_one_of_le₀ hw (abs_nonneg w)
  have ht := (sq_le_one_iff_abs_le_one _).mpr (Polynomial.Chebyshev.abs_eval_T_real_le_one n hx)
  rw [chebyshev2_real_power hn he hw0, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg e)]

/-- For `n ≥ 1` and `e > 0`, `|H(j)|² = 1/(1 + e²)` at the edge of the stop band. -/
theorem chebyshev2_real_edge {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 < e) :
    Complex.normSq (chebyshev2Transfer_real n e I) = 1 / (1 + e ^ 2) := by
  have h := chebyshev2_real_power hn he one_ne_zero
  rwa [Complex.ofReal_one, mul_one, div_one, Polynomial.Chebyshev.T_eval_one, one_pow] at h

end conjure_dsp_lib.prototype

end
