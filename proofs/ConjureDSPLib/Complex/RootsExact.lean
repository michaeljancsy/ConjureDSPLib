module

public import Mathlib.Analysis.Complex.Basic

/-!
# Square root and quadratic roots in exact arithmetic

The formulas of `sqrt_*` and `quad_roots_*` on real numbers, with an exact square root
(`Real.sqrt`) and `hypot(x, y) = √(x² + y²)`, on Mathlib's complex numbers:

1. `csqrt_real_sq`, `csqrt_real_re_nonneg`, `csqrt_real_im_pos`, `csqrt_real_im_neg`: the square
   root formula `csqrt_real x y` squares to `x + iy`, has a real part at least 0, and an imaginary
   part of the sign of `y` when `y ≠ 0`.
2. `normSq_add_sub_normSq_sub`, `normSq_le_quadT_real`, `norm_le_quadT_real`: the sign rule.
   `|b + r|² - |b - r|² = 4·Re(conj(b)·r)`, so `t = b + r` when `Re(conj(b)·r) ≥ 0` and `b - r`
   otherwise has `|t|² ≥ |b|² + |r|²` and `|t| ≥ |b|`.
3. `quadX1_real_root`, `quadX2_real_root`, `quadRoots_real_sum`, `quadRoots_real_prod`: for
   `a ≠ 0` and any `r` with `r² = b² - 4ac`, `x1 = q/a` and `x2 = c/q` (`0` when `q = 0`), with
   `q = -t/2`, are roots of `a·x² + b·x + c`, with `x1 + x2 = -b/a` and `x1·x2 = c/a`
   (`quadQ_real_eq_zero`: `q = 0` only when `b = r = c = 0`).
4. `quadRoots_scaled`: scaling the coefficients by powers of two, as the code does, and scaling the
   roots back gives exactly the same roots.
5. On the way: `sqrtT_real_facts` (away from `x = y = 0`, `t > 0` and `t² = (|x| + h)/2`, with
   `h = √(x² + y²)`, `h² = x² + y²` and `|x| ≤ h`), `re_conj_mul` (`Re(conj(b)·r)` is
   `b.re·r.re + b.im·r.im`), `quadT_real_eq` (`t = b + s` with `s² = r²`) and `quadQ_real_eq`
   (`q² + b·q + a·c = 0`).
-/

@[expose] public section

namespace conjure_dsp_lib.complex

open ComplexConjugate

/-! ## The square root -/

/-- `t = √((|x| + √(x² + y²))/2)`, the larger part of the square root. -/
noncomputable def sqrtT_real (x y : ℝ) : ℝ := Real.sqrt ((|x| + Real.sqrt (x ^ 2 + y ^ 2)) / 2)

/-- The square root formula on real numbers: `0` when `x = y = 0`; otherwise, with
`t = sqrtT_real x y`, `t + i·y/(2t)` when `x ≥ 0`, and `|y|/(2t) + i·(±t)` with the sign of `y`
(`+` for `y = 0`) when `x < 0`. -/
noncomputable def csqrt_real (x y : ℝ) : ℂ :=
  if x = 0 ∧ y = 0 then 0
  else if 0 ≤ x then ⟨sqrtT_real x y, y / (2 * sqrtT_real x y)⟩
  else ⟨|y| / (2 * sqrtT_real x y), if 0 ≤ y then sqrtT_real x y else -sqrtT_real x y⟩

/-- Away from `x = y = 0`, `t > 0`, `t² = (|x| + h)/2` with `h = √(x² + y²)`, `h² = x² + y²`
and `|x| ≤ h`. -/
theorem sqrtT_real_facts (x y : ℝ) (h0 : ¬ (x = 0 ∧ y = 0)) :
    0 < sqrtT_real x y ∧
      sqrtT_real x y ^ 2 = (|x| + Real.sqrt (x ^ 2 + y ^ 2)) / 2 ∧
      Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 ∧ |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) := by
  have hh2 : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hxh : |x| ≤ Real.sqrt (x ^ 2 + y ^ 2) :=
    Real.abs_le_sqrt (by nlinarith [sq_nonneg y])
  have hpos : 0 < (|x| + Real.sqrt (x ^ 2 + y ^ 2)) / 2 := by
    by_contra hn
    have hx0 : |x| = 0 := by linarith [abs_nonneg x, Real.sqrt_nonneg (x ^ 2 + y ^ 2)]
    have hh0 : Real.sqrt (x ^ 2 + y ^ 2) = 0 := by
      linarith [abs_nonneg x, Real.sqrt_nonneg (x ^ 2 + y ^ 2)]
    have hx : x = 0 := abs_eq_zero.mp hx0
    apply h0
    refine ⟨hx, ?_⟩
    rw [hh0, hx] at hh2
    nlinarith [sq_nonneg y]
  refine ⟨Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le, hh2, hxh⟩

/-- **The square root squares to `w`**: `(csqrt_real x y)² = x + iy`. -/
theorem csqrt_real_sq (x y : ℝ) : csqrt_real x y ^ 2 = ⟨x, y⟩ := by
  unfold csqrt_real
  by_cases h0 : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp only [and_self, ↓reduceIte]
    apply Complex.ext <;> simp
  simp only [h0, ↓reduceIte]
  obtain ⟨ht, ht2, hh2, hxh⟩ := sqrtT_real_facts x y h0
  set t := sqrtT_real x y
  set h := Real.sqrt (x ^ 2 + y ^ 2)
  have ht0 : t ≠ 0 := ht.ne'
  by_cases hx : 0 ≤ x
  · simp only [hx, ↓reduceIte]
    rw [abs_of_nonneg hx] at ht2
    apply Complex.ext
    · simp only [sq, Complex.mul_re]
      field_simp
      nlinarith [ht2, hh2]
    · simp only [sq, Complex.mul_im]
      field_simp
      ring
  · simp only [hx, ↓reduceIte]
    rw [abs_of_neg (not_le.mp hx)] at ht2
    apply Complex.ext
    · simp only [sq, Complex.mul_re]
      have hy2 : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
      split_ifs <;> field_simp <;> nlinarith [ht2, hh2, hy2]
    · simp only [sq, Complex.mul_im]
      split_ifs with hy
      · rw [abs_of_nonneg hy]; field_simp; ring
      · rw [abs_of_neg (not_le.mp hy)]; field_simp; ring

/-- **The square root's real part is at least 0.** -/
theorem csqrt_real_re_nonneg (x y : ℝ) : 0 ≤ (csqrt_real x y).re := by
  unfold csqrt_real
  by_cases h0 : x = 0 ∧ y = 0
  · simp only [h0, and_self, ↓reduceIte]; simp
  simp only [h0, ↓reduceIte]
  have ht := (sqrtT_real_facts x y h0).1
  split_ifs <;> first | exact ht.le | exact div_nonneg (abs_nonneg y) (by positivity)

/-- **The square root's imaginary part is positive when `y > 0`.** -/
theorem csqrt_real_im_pos (x y : ℝ) (hy : 0 < y) : 0 < (csqrt_real x y).im := by
  unfold csqrt_real
  have h0 : ¬ (x = 0 ∧ y = 0) := fun h => hy.ne' h.2
  simp only [h0, ↓reduceIte]
  have ht := (sqrtT_real_facts x y h0).1
  split_ifs
  · exact div_pos hy (by positivity)
  · exact ht
  · exact absurd hy.le ‹¬ 0 ≤ y›

/-- **The square root's imaginary part is negative when `y < 0`.** -/
theorem csqrt_real_im_neg (x y : ℝ) (hy : y < 0) : (csqrt_real x y).im < 0 := by
  unfold csqrt_real
  have h0 : ¬ (x = 0 ∧ y = 0) := fun h => hy.ne h.2
  simp only [h0, ↓reduceIte]
  have ht := (sqrtT_real_facts x y h0).1
  split_ifs
  · exact div_neg_of_neg_of_pos hy (by positivity)
  · exact absurd ‹0 ≤ y› (not_le.mpr hy)
  · simpa using ht

/-! ## The sign rule -/

/-- `t = b + r` when `s = b.re·r.re + b.im·r.im ≥ 0`, else `b - r`. (`s = Re(conj(b)·r)`.) -/
noncomputable def quadT_real (b r : ℂ) : ℂ :=
  if 0 ≤ b.re * r.re + b.im * r.im then b + r else b - r

/-- `s` is `Re(conj(b)·r)`. -/
theorem re_conj_mul (b r : ℂ) : (conj b * r).re = b.re * r.re + b.im * r.im := by
  simp [Complex.mul_re]

/-- **`|b + r|² - |b - r|² = 4·Re(conj(b)·r)`.** -/
theorem normSq_add_sub_normSq_sub (b r : ℂ) :
    Complex.normSq (b + r) - Complex.normSq (b - r) = 4 * (conj b * r).re := by
  rw [re_conj_mul]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im]
  ring

/-- **The chosen sign avoids cancellation**: `|t|² ≥ |b|² + |r|²`. -/
theorem normSq_le_quadT_real (b r : ℂ) :
    Complex.normSq b + Complex.normSq r ≤ Complex.normSq (quadT_real b r) := by
  unfold quadT_real
  simp only [Complex.normSq_apply]
  split_ifs with h
  · simp only [Complex.add_re, Complex.add_im]; nlinarith
  · simp only [Complex.sub_re, Complex.sub_im]; nlinarith

/-- **`|t| ≥ |b|`.** -/
theorem norm_le_quadT_real (b r : ℂ) : ‖b‖ ≤ ‖quadT_real b r‖ := by
  have h := normSq_le_quadT_real b r
  have hr := Complex.normSq_nonneg r
  rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm] at h
  nlinarith [norm_nonneg b, norm_nonneg (quadT_real b r)]

/-! ## The quadratic -/

/-- `q = -t/2`. -/
noncomputable def quadQ_real (b r : ℂ) : ℂ := -quadT_real b r / 2

/-- The first root, `x1 = q/a`. -/
noncomputable def quadX1_real (a b r : ℂ) : ℂ := quadQ_real b r / a

/-- The second root, `x2 = c/q`, or `0` when `q = 0`. -/
noncomputable def quadX2_real (b c r : ℂ) : ℂ :=
  if quadQ_real b r = 0 then 0 else c / quadQ_real b r

/-- `t = b + s` with `s = ±r`, so `s² = r²`. -/
theorem quadT_real_eq (b r : ℂ) : ∃ s : ℂ, s ^ 2 = r ^ 2 ∧ quadT_real b r = b + s := by
  unfold quadT_real
  split_ifs
  · exact ⟨r, rfl, rfl⟩
  · exact ⟨-r, by ring, by ring⟩

/-- `q² + b·q + a·c = 0` when `r² = b² - 4ac`. -/
theorem quadQ_real_eq (a b c r : ℂ) (hr : r ^ 2 = b ^ 2 - 4 * a * c) :
    quadQ_real b r ^ 2 + b * quadQ_real b r + a * c = 0 := by
  obtain ⟨s, hs, ht⟩ := quadT_real_eq b r
  unfold quadQ_real
  rw [ht]
  linear_combination (1 / 4 : ℂ) * hs + (1 / 4 : ℂ) * hr

/-- **`q = 0` only when `b = r = 0`**, and then `c = 0` when `a ≠ 0` and `r² = b² - 4ac`. -/
theorem quadQ_real_eq_zero (a b c r : ℂ) (ha : a ≠ 0) (hr : r ^ 2 = b ^ 2 - 4 * a * c)
    (hq : quadQ_real b r = 0) : b = 0 ∧ r = 0 ∧ c = 0 := by
  have ht : quadT_real b r = 0 := by
    unfold quadQ_real at hq
    linear_combination (-2 : ℂ) * hq
  have h := normSq_le_quadT_real b r
  rw [ht, map_zero] at h
  have hb : Complex.normSq b = 0 := le_antisymm (by linarith [Complex.normSq_nonneg r])
    (Complex.normSq_nonneg b)
  have hr0 : Complex.normSq r = 0 := le_antisymm (by linarith [Complex.normSq_nonneg b])
    (Complex.normSq_nonneg r)
  rw [Complex.normSq_eq_zero] at hb hr0
  refine ⟨hb, hr0, ?_⟩
  rw [hb, hr0] at hr
  have : a * c = 0 := by linear_combination (1 / 4 : ℂ) * hr
  exact (mul_eq_zero.mp this).resolve_left ha

/-- **`x1` is a root**: `a·x1² + b·x1 + c = 0`, for `a ≠ 0` and `r² = b² - 4ac`. -/
theorem quadX1_real_root (a b c r : ℂ) (ha : a ≠ 0) (hr : r ^ 2 = b ^ 2 - 4 * a * c) :
    a * quadX1_real a b r ^ 2 + b * quadX1_real a b r + c = 0 := by
  have hq := quadQ_real_eq a b c r hr
  unfold quadX1_real
  field_simp
  linear_combination hq

/-- **`x2` is a root**: `a·x2² + b·x2 + c = 0`, for `a ≠ 0` and `r² = b² - 4ac`. -/
theorem quadX2_real_root (a b c r : ℂ) (ha : a ≠ 0) (hr : r ^ 2 = b ^ 2 - 4 * a * c) :
    a * quadX2_real b c r ^ 2 + b * quadX2_real b c r + c = 0 := by
  have hq := quadQ_real_eq a b c r hr
  unfold quadX2_real
  split_ifs with h0
  · obtain ⟨-, -, hc⟩ := quadQ_real_eq_zero a b c r ha hr h0
    rw [hc]; ring
  · field_simp
    linear_combination c * hq

/-- **`x1 + x2 = -b/a`**, for `a ≠ 0` and `r² = b² - 4ac`. -/
theorem quadRoots_real_sum (a b c r : ℂ) (ha : a ≠ 0) (hr : r ^ 2 = b ^ 2 - 4 * a * c) :
    quadX1_real a b r + quadX2_real b c r = -b / a := by
  have hq := quadQ_real_eq a b c r hr
  unfold quadX1_real quadX2_real
  split_ifs with h0
  · obtain ⟨hb, -, -⟩ := quadQ_real_eq_zero a b c r ha hr h0
    rw [h0, hb]; simp
  · field_simp
    linear_combination hq

/-- **`x1·x2 = c/a`**, for `a ≠ 0` and `r² = b² - 4ac`. -/
theorem quadRoots_real_prod (a b c r : ℂ) (ha : a ≠ 0) (hr : r ^ 2 = b ^ 2 - 4 * a * c) :
    quadX1_real a b r * quadX2_real b c r = c / a := by
  unfold quadX1_real quadX2_real
  split_ifs with h0
  · obtain ⟨-, -, hc⟩ := quadQ_real_eq_zero a b c r ha hr h0
    rw [hc]; simp
  · field_simp

/-! ## Scaling by powers of two -/

/-- **The scaling leaves the roots alone.** For whole `ea`, `ec`, `g`, `t` with `ea + ec = 2g`, let
`α = a·2^-ea`, `β = b·2^-t`, `γ = c·2^-ec` and `ν = 2^(g-t)`, as `quad_roots_f64` scales them. If
`r² = b² - 4ac` then `ρ = r·2^-t` is a square root of the scaled discriminant,
`ρ² = β² - 4·(α·ν)·(γ·ν)`, and the roots computed from the scaled coefficients and `ρ`, times
`2^(t-ea)` and `2^(ec-t)`, are exactly `quadX1_real a b r` and `quadX2_real b c r`. -/
theorem quadRoots_scaled (a b c r : ℂ) (ea ec g t : ℤ) (hg : ea + ec = 2 * g)
    (hr : r ^ 2 = b ^ 2 - 4 * a * c) :
    let α := a * ((2 : ℝ) ^ (-ea) : ℝ)
    let β := b * ((2 : ℝ) ^ (-t) : ℝ)
    let γ := c * ((2 : ℝ) ^ (-ec) : ℝ)
    let ν : ℂ := ((2 : ℝ) ^ (g - t) : ℝ)
    let ρ := r * ((2 : ℝ) ^ (-t) : ℝ)
    ρ ^ 2 = β ^ 2 - 4 * (α * ν) * (γ * ν) ∧
      quadX1_real α β ρ * ((2 : ℝ) ^ (t - ea) : ℝ) = quadX1_real a b r ∧
      quadX2_real β γ ρ * ((2 : ℝ) ^ (ec - t) : ℝ) = quadX2_real b c r := by
  intro α β γ ν ρ
  have hpos : ∀ n : ℤ, (0 : ℝ) < (2 : ℝ) ^ n := fun n => zpow_pos (by norm_num) n
  have hne : ∀ n : ℤ, (((2 : ℝ) ^ n : ℝ) : ℂ) ≠ 0 := fun n =>
    Complex.ofReal_ne_zero.mpr (hpos n).ne'
  have hadd : ∀ m n : ℤ, (((2 : ℝ) ^ m : ℝ) : ℂ) * ((2 : ℝ) ^ n : ℝ) = ((2 : ℝ) ^ (m + n) : ℝ) :=
    fun m n => by rw [← Complex.ofReal_mul, ← zpow_add₀ (by norm_num)]
  have hT : quadT_real β ρ = quadT_real b r * ((2 : ℝ) ^ (-t) : ℝ) := by
    have hs : β.re * ρ.re + β.im * ρ.im =
        (b.re * r.re + b.im * r.im) * ((2 : ℝ) ^ (-t) * (2 : ℝ) ^ (-t)) := by
      simp only [β, ρ, Complex.re_mul_ofReal, Complex.im_mul_ofReal]; ring
    have hiff : 0 ≤ β.re * ρ.re + β.im * ρ.im ↔ 0 ≤ b.re * r.re + b.im * r.im := by
      rw [hs]; exact mul_nonneg_iff_of_pos_right (mul_pos (hpos _) (hpos _))
    unfold quadT_real
    by_cases h : 0 ≤ b.re * r.re + b.im * r.im
    · simp only [hiff, h, ↓reduceIte, β, ρ]; ring
    · simp only [hiff, h, ↓reduceIte, β, ρ]; ring
  have hQ : quadQ_real β ρ = quadQ_real b r * ((2 : ℝ) ^ (-t) : ℝ) := by
    unfold quadQ_real; rw [hT]; ring
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ((2 : ℝ) ^ (-ea) : ℝ) * ((2 : ℝ) ^ (g - t) : ℝ) *
        (((2 : ℝ) ^ (-ec) : ℝ) * ((2 : ℝ) ^ (g - t) : ℝ)) =
        (((2 : ℝ) ^ (-t) : ℝ) : ℂ) * ((2 : ℝ) ^ (-t) : ℝ) := by
      rw [hadd, hadd, hadd, hadd]
      rw [show -ea + (g - t) + (-ec + (g - t)) = -t + -t by omega]
    calc ρ ^ 2 = r ^ 2 * (((2 : ℝ) ^ (-t) : ℝ) * ((2 : ℝ) ^ (-t) : ℝ)) := by simp only [ρ]; ring
      _ = β ^ 2 - 4 * a * c * (((2 : ℝ) ^ (-t) : ℝ) * ((2 : ℝ) ^ (-t) : ℝ)) := by
          rw [hr]; simp only [β]; ring
      _ = _ := by rw [← h1]; simp only [α, γ, ν]; ring
  · unfold quadX1_real
    rw [hQ]
    have h1 : (((2 : ℝ) ^ (-t) : ℝ) : ℂ) * ((2 : ℝ) ^ (t - ea) : ℝ) = ((2 : ℝ) ^ (-ea) : ℝ) := by
      rw [hadd]; congr 2; ring
    calc quadQ_real b r * ((2 : ℝ) ^ (-t) : ℝ) / α * ((2 : ℝ) ^ (t - ea) : ℝ)
        = quadQ_real b r * (((2 : ℝ) ^ (-t) : ℝ) * ((2 : ℝ) ^ (t - ea) : ℝ)) / α := by ring
      _ = quadQ_real b r / a := by rw [h1]; exact mul_div_mul_right _ _ (hne _)
  · unfold quadX2_real
    rw [hQ]
    by_cases h0 : quadQ_real b r = 0
    · simp [h0]
    · have h2 : quadQ_real b r * (((2 : ℝ) ^ (-t) : ℝ) : ℂ) ≠ 0 := mul_ne_zero h0 (hne _)
      simp only [h2, h0, ↓reduceIte]
      have h1 : (((2 : ℝ) ^ (-ec) : ℝ) : ℂ) * ((2 : ℝ) ^ (ec - t) : ℝ) = ((2 : ℝ) ^ (-t) : ℝ) := by
        rw [hadd]; congr 2; ring
      calc γ / (quadQ_real b r * ((2 : ℝ) ^ (-t) : ℝ)) * ((2 : ℝ) ^ (ec - t) : ℝ)
          = c * (((2 : ℝ) ^ (-ec) : ℝ) * ((2 : ℝ) ^ (ec - t) : ℝ)) /
              (quadQ_real b r * ((2 : ℝ) ^ (-t) : ℝ)) := by simp only [γ]; ring
        _ = c / quadQ_real b r := by rw [h1]; exact mul_div_mul_right _ _ (hne _)

end conjure_dsp_lib.complex

end
