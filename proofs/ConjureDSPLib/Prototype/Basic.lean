module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Analog low-pass prototypes in exact arithmetic: what every prototype shares

The layout of the poles, on real and complex numbers: a filter of order `n` has the poles
`p 0, …, p (n - 1)`, with `p (n - 1 - i)` the conjugate of `p i`. The first `n / 2` stand for the
conjugate pairs, and for odd `n` the middle one, `p (n / 2)`, is real. This file proves:

1. `pairAngle_real`, the angle `θ_i = (2i + 1)·π/(2n)`: `pairAngle_real_pos`,
   `pairAngle_real_lt_half_pi` (for `i < n / 2`, `0 < θ_i < π/2`), `pairAngle_real_lt` (`θ_i < θ_k`
   for `i < k`), `pairAngle_real_reflect` (`θ_(n-1-i) = π - θ_i`) and `pairAngle_real_middle`
   (`θ_(n/2) = π/2` for odd `n`).
2. `poleProd_real_eq_prod`: the denominator from the stored poles (`poleProd_real`, a factor
   `(s - p)(s - conj p)` for each pair and `s - r` for the real pole `r` of an odd order) is the
   product of `s - p i` over all `n` poles.
3. `poleProd_real_axis_normSq`: at `s = jω`, its squared magnitude is the product over all `n`
   poles of `(s - p i)·(-s - p i)`.
-/

@[expose] public section

namespace conjure_dsp_lib.prototype

open Complex (I)
open scoped ComplexConjugate

/-- The angle of pole `i` of a filter of order `n`: `θ_i = π·(2i + 1)/(2n)`. -/
noncomputable def pairAngle_real (n i : ℕ) : ℝ := Real.pi * (2 * i + 1) / (2 * n)

/-- `θ_i > 0`, for `n ≥ 1`. -/
theorem pairAngle_real_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < pairAngle_real n i := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold pairAngle_real
  positivity

/-- `θ_i < π/2` for `i < n / 2`. -/
theorem pairAngle_real_lt_half_pi {n i : ℕ} (hi : i < n / 2) :
    pairAngle_real n i < Real.pi / 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h : (2 * i + 1 : ℝ) < n := by exact_mod_cast (by omega : 2 * i + 1 < n)
  unfold pairAngle_real
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_lt_mul_of_pos_left h Real.pi_pos]

/-- `θ_i < θ_k` for `i < k` and `n ≥ 1`. -/
theorem pairAngle_real_lt {n i k : ℕ} (hn : 0 < n) (hik : i < k) :
    pairAngle_real n i < pairAngle_real n k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (i : ℝ) < k := by exact_mod_cast hik
  have := Real.pi_pos
  unfold pairAngle_real
  gcongr

/-- `θ_(n-1-i) = π - θ_i` for `i < n`. -/
theorem pairAngle_real_reflect {n i : ℕ} (hi : i < n) :
    pairAngle_real n (n - 1 - i) = Real.pi - pairAngle_real n i := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h : ((n - 1 - i : ℕ) : ℝ) = n - 1 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  unfold pairAngle_real
  rw [h]
  field_simp
  ring

/-- For odd `n`, the middle angle `θ_(n/2)` is `π/2`. -/
theorem pairAngle_real_middle {n : ℕ} (hn : n % 2 = 1) :
    pairAngle_real n (n / 2) = Real.pi / 2 := by
  have h : (2 * ((n / 2 : ℕ) : ℝ) + 1) = n := by exact_mod_cast (by omega : 2 * (n / 2) + 1 = n)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold pairAngle_real
  rw [h]
  field_simp

/-- The denominator of a prototype of order `n` at the complex number `s`, from the poles in the
layout the code writes: `(s - p i)·(s - conj (p i))` for each pair `i < n / 2`, times
`s - p (n / 2)` for odd `n`. -/
noncomputable def poleProd_real (n : ℕ) (p : ℕ → ℂ) (s : ℂ) : ℂ :=
  (∏ i ∈ Finset.range (n / 2), (s - p i) * (s - conj (p i))) *
    (if n % 2 = 1 then s - p (n / 2) else 1)

/-- When `p (n - 1 - i)` is the conjugate of `p i`, the denominator from the stored poles is the
product of `s - p i` over all `n` poles. -/
theorem poleProd_real_eq_prod {n : ℕ} {p : ℕ → ℂ}
    (hp : ∀ i < n, p (n - 1 - i) = conj (p i)) (s : ℂ) :
    poleProd_real n p s = ∏ i ∈ Finset.range n, (s - p i) := by
  have hback : ∏ i ∈ Finset.range (n / 2), (s - conj (p i)) =
      ∏ i ∈ Finset.range (n / 2), (s - p (n / 2 + n % 2 + i)) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [← hp _ (by omega)]
    congr 2
    omega
  have hsplit : n = n / 2 + n % 2 + n / 2 := by omega
  conv_rhs => rw [hsplit, Finset.prod_range_add, Finset.prod_range_add]
  rw [poleProd_real, Finset.prod_mul_distrib, hback]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  ring

/-- When `p (n - 1 - i)` is the conjugate of `p i`, the squared magnitude of the denominator at
`s = jω` is the product of `(s - p i)·(-s - p i)` over all `n` poles. -/
theorem poleProd_real_axis_normSq {n : ℕ} {p : ℕ → ℂ}
    (hp : ∀ i < n, p (n - 1 - i) = conj (p i)) (w : ℝ) :
    (Complex.normSq (poleProd_real n p (I * w)) : ℂ) =
      ∏ i ∈ Finset.range n, ((I * w - p i) * (-(I * w) - p i)) := by
  rw [poleProd_real_eq_prod hp, Complex.normSq_eq_conj_mul_self, map_prod, mul_comm,
    Finset.prod_mul_distrib]
  congr 1
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [hp i hi']
  simp

end conjure_dsp_lib.prototype

end
