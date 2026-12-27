module

public import ConjureDSPLib.Svf.Contraction

/-!
# One contraction for every cutoff and damping of the state-variable filter

`complexPolesContraction` (`Svf/Contraction.lean`) needs complex poles. This file gives a
`Contraction` for every `g > 0` and `k > 0` with `d·(1 + g·(g + k)) = 1`, whether the poles are
complex, real or repeated, with constants that stay small at every cutoff.

With `θ = 2k/(4 + k²)` (`skew`, between 0 and 1/2), it measures a pair by
`N(v₁, v₂) = √(v₁² + v₂² + 2θ·v₁·v₂)`. One step without input lowers `N²` by the factor
`1 - (4/3)·g·k·d²/(4 + k²)` at least (`skewSq_update_le`). `uniformContraction` has
`ρ = √(1 - (2/3)·g·θ·d²)`, which is the square root of that factor, `cInf = 3/2` and `K = 1`.
-/

@[expose] public section

namespace conjure_dsp_lib.svf

/-- `θ = 2k/(4 + k²)`. -/
noncomputable def skew (k : ℝ) : ℝ := 2 * k / (4 + k ^ 2)

/-- `θ·(4 + k²) = 2k`. -/
theorem skew_mul (k : ℝ) : skew k * (4 + k ^ 2) = 2 * k := by
  have : (4 : ℝ) + k ^ 2 ≠ 0 := by positivity
  unfold skew; field_simp

/-- `θ > 0` for `k > 0`. -/
theorem skew_pos (k : ℝ) (hk : 0 < k) : 0 < skew k := by unfold skew; positivity

/-- `θ ≤ 1/2`. -/
theorem skew_le_half (k : ℝ) : skew k ≤ 1 / 2 := by
  unfold skew
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (k - 2)]

/-- The square of the measure: `v₁² + v₂² + 2θ·v₁·v₂`. -/
def skewSq (θ v₁ v₂ : ℝ) : ℝ := v₁ ^ 2 + v₂ ^ 2 + 2 * θ * v₁ * v₂

/-- `(v₁² + v₂²)/2 ≤ v₁² + v₂² + 2θ·v₁·v₂` for `0 ≤ θ ≤ 1/2`. -/
theorem half_le_skewSq (θ v₁ v₂ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    (v₁ ^ 2 + v₂ ^ 2) / 2 ≤ skewSq θ v₁ v₂ := by
  unfold skewSq
  nlinarith [mul_nonneg h0 (sq_nonneg (v₁ + v₂)),
    mul_nonneg (by linarith : 0 ≤ 1 / 2 - θ) (by positivity : 0 ≤ v₁ ^ 2 + v₂ ^ 2)]

/-- `v₁² + v₂² + 2θ·v₁·v₂ ≤ (3/2)·(v₁² + v₂²)` for `0 ≤ θ ≤ 1/2`. -/
theorem skewSq_le (θ v₁ v₂ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 2) :
    skewSq θ v₁ v₂ ≤ 3 / 2 * (v₁ ^ 2 + v₂ ^ 2) := by
  unfold skewSq
  nlinarith [mul_nonneg h0 (sq_nonneg (v₁ - v₂)),
    mul_nonneg (by linarith : 0 ≤ 1 / 2 - θ) (by positivity : 0 ≤ v₁ ^ 2 + v₂ ^ 2)]

/-- **One step without input lowers `N²`** by the factor `1 - (2/3)·g·θ·d²` at least, for `g > 0`,
`k > 0` and `d·(1 + g·(g + k)) = 1`. -/
theorem skewSq_update_le (c : CoeffsReal) (hg : 0 < c.g) (hk : 0 < c.k)
    (hd : c.d * (1 + c.g * (c.g + c.k)) = 1) (v₁ v₂ : ℝ) :
    skewSq (skew c.k) (a11 c * v₁ + a12 c * v₂) (a21 c * v₁ + a22 c * v₂) ≤
      (1 - 2 / 3 * c.g * skew c.k * c.d ^ 2) * skewSq (skew c.k) v₁ v₂ := by
  obtain ⟨g, k, d, mh, mb, ml⟩ := c
  simp only at hg hk hd ⊢
  have hθ := skew_mul k
  have hθ0 := skew_pos k hk
  have hθ1 := skew_le_half k
  generalize skew k = θ at hθ hθ0 hθ1 ⊢
  -- `b` and `l` are the step's band-pass and low-pass values; the old and new states are
  -- `(b, l) ∓ g·(-k·b - l, b)`.
  obtain ⟨b, hb⟩ : ∃ b, b = g * ((-(k + g) * v₁ - v₂) * d) + v₁ := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = g * b + v₂ := ⟨_, rfl⟩
  have e1 : v₁ = (1 + g * k) * b + g * l := by
    rw [hl, hb]; linear_combination (g * ((k + g) * v₁ + v₂)) * hd
  have e2 : v₂ = l - g * b := by rw [hl]; ring
  have n1 : a11 ⟨g, k, d, mh, mb, ml⟩ * v₁ + a12 ⟨g, k, d, mh, mb, ml⟩ * v₂ = 2 * b - v₁ := by
    rw [hb]; simp only [a11, a12]; ring
  have n2 : a21 ⟨g, k, d, mh, mb, ml⟩ * v₁ + a22 ⟨g, k, d, mh, mb, ml⟩ * v₂ = 2 * l - v₂ := by
    rw [hl, hb]; simp only [a21, a22]; ring
  rw [n1, n2]
  -- The drop is `4g·((k - θ)·b² + θk·b·l + θ·l²) ≥ 2gθ·(b² + l²)`.
  have drop : skewSq θ v₁ v₂ - skewSq θ (2 * b - v₁) (2 * l - v₂) =
      4 * g * ((k - θ) * b ^ 2 + θ * k * b * l + θ * l ^ 2) := by
    rw [e1, e2]; unfold skewSq; ring
  have low : θ / 2 * (b ^ 2 + l ^ 2) ≤ (k - θ) * b ^ 2 + θ * k * b * l + θ * l ^ 2 := by
    have e : (k - θ) * b ^ 2 + θ * k * b * l + θ * l ^ 2 - θ / 2 * (b ^ 2 + l ^ 2) =
        θ / 2 * (b ^ 2 + (k * b + l) ^ 2) := by
      linear_combination (-b ^ 2 / 2) * hθ
    have : 0 ≤ θ / 2 * (b ^ 2 + (k * b + l) ^ 2) := by positivity
    linarith
  -- The old state is at most `√2·(1 + g·(g + k))` times `(b, l)`.
  have up : v₁ ^ 2 + v₂ ^ 2 ≤ 2 * (1 + g * (g + k)) ^ 2 * (b ^ 2 + l ^ 2) := by
    have hgk : 0 < g * k := mul_pos hg hk
    have hD : 0 ≤ g ^ 2 * (g * k) := by positivity
    have h1 : (1 + g * k) ^ 2 + g ^ 2 + (g * k) ^ 2 ≤ 2 * (1 + g * (g + k)) ^ 2 := by
      nlinarith [sq_nonneg (g ^ 2), sq_nonneg g, sq_nonneg (g * k)]
    have h2 : 1 + 2 * g ^ 2 ≤ 2 * (1 + g * (g + k)) ^ 2 := by
      nlinarith [sq_nonneg (g ^ 2), sq_nonneg g, sq_nonneg (g * k)]
    have e : v₁ ^ 2 + v₂ ^ 2 = ((1 + g * k) ^ 2 + g ^ 2 + (g * k) ^ 2) * b ^ 2 +
        (1 + 2 * g ^ 2) * l ^ 2 - g ^ 2 * (k * b - l) ^ 2 := by
      rw [e1, e2]; ring
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg b)
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg l)
    have : 0 ≤ g ^ 2 * (k * b - l) ^ 2 := by positivity
    linarith
  have hN : skewSq θ v₁ v₂ ≤ 3 * (1 + g * (g + k)) ^ 2 * (b ^ 2 + l ^ 2) := by
    have := skewSq_le θ v₁ v₂ hθ0.le hθ1
    linarith
  have hN' : d ^ 2 * skewSq θ v₁ v₂ ≤ 3 * (b ^ 2 + l ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hN (sq_nonneg d)
    have e : d ^ 2 * (3 * (1 + g * (g + k)) ^ 2 * (b ^ 2 + l ^ 2)) = 3 * (b ^ 2 + l ^ 2) := by
      linear_combination 3 * (b ^ 2 + l ^ 2) * (d * (1 + g * (g + k)) + 1) * hd
    linarith
  have h1 := mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 4 * g)
  have h2 := mul_le_mul_of_nonneg_left hN' (by positivity : 0 ≤ 2 / 3 * g * θ)
  nlinarith

/-- `(2/3)·g·θ·d²` is positive and at most 1, for `g > 0`, `k > 0` and
`d·(1 + g·(g + k)) = 1`. -/
theorem uniformDrop_mem (c : CoeffsReal) (hg : 0 < c.g) (hk : 0 < c.k)
    (hd : c.d * (1 + c.g * (c.g + c.k)) = 1) :
    0 < 2 / 3 * c.g * skew c.k * c.d ^ 2 ∧ 2 / 3 * c.g * skew c.k * c.d ^ 2 ≤ 1 := by
  obtain ⟨g, k, d, mh, mb, ml⟩ := c
  simp only at hg hk hd ⊢
  have hθ0 := skew_pos k hk
  have hθ1 := skew_le_half k
  have hD : 1 ≤ 1 + g * (g + k) := by nlinarith [mul_pos hg hk, sq_nonneg g]
  have hd0 : 0 < d := by
    by_contra h
    nlinarith
  have hd1 : d ≤ 1 := by nlinarith
  -- `g·d ≤ 1`, since `g ≤ 1 + g²`.
  have hgd : g * d ≤ 1 := by
    have : g ≤ 1 + g * (g + k) := by nlinarith [sq_nonneg (g - 1), mul_pos hg hk]
    nlinarith
  refine ⟨by positivity, ?_⟩
  have h1 : g * d * d ≤ 1 := by nlinarith [mul_pos hg hd0]
  have h2 : 0 ≤ g * d * d := by positivity
  nlinarith

/-- **A `Contraction` for every `g > 0` and `k > 0`** with `d·(1 + g·(g + k)) = 1`: the measure
`√(v₁² + v₂² + 2θ·v₁·v₂)` with `θ = 2k/(4 + k²)`, `ρ = √(1 - (2/3)·g·θ·d²)`, `cInf = 3/2` and
`K = 1`. -/
noncomputable def uniformContraction (c : CoeffsReal) (hg : 0 < c.g) (hk : 0 < c.k)
    (hd : c.d * (1 + c.g * (c.g + c.k)) = 1) : Contraction c where
  N v₁ v₂ := Real.sqrt (skewSq (skew c.k) v₁ v₂)
  ρ := Real.sqrt (1 - 2 / 3 * c.g * skew c.k * c.d ^ 2)
  cInf := 3 / 2
  K := 1
  nonneg _ _ := Real.sqrt_nonneg _
  add_le u₁ u₂ v₁ v₂ := by
    -- The measure is the length of the complex number `√(1 - θ²)·v₁ + j·(v₂ + θ·v₁)`.
    have hθ0 := skew_pos c.k hk
    have hθ1 := skew_le_half c.k
    have h1 : 0 ≤ 1 - skew c.k ^ 2 := by nlinarith
    have e : ∀ v₁ v₂ : ℝ, Real.sqrt (skewSq (skew c.k) v₁ v₂) =
        ‖(⟨Real.sqrt (1 - skew c.k ^ 2) * v₁, v₂ + skew c.k * v₁⟩ : ℂ)‖ := by
      intro v₁ v₂
      rw [Complex.norm_def, Complex.normSq_mk]
      congr 1
      have h := Real.mul_self_sqrt h1
      unfold skewSq
      linear_combination (-v₁ ^ 2) * h
    rw [e, e, e]
    have : (⟨Real.sqrt (1 - skew c.k ^ 2) * (u₁ + v₁), u₂ + v₂ + skew c.k * (u₁ + v₁)⟩ : ℂ) =
        ⟨Real.sqrt (1 - skew c.k ^ 2) * u₁, u₂ + skew c.k * u₁⟩ +
          ⟨Real.sqrt (1 - skew c.k ^ 2) * v₁, v₂ + skew c.k * v₁⟩ := by
      apply Complex.ext <;> simp <;> ring
    rw [this]
    exact norm_add_le _ _
  contract v₁ v₂ := by
    rw [← Real.sqrt_mul (by linarith [(uniformDrop_mem c hg hk hd).2])]
    exact Real.sqrt_le_sqrt (skewSq_update_le c hg hk hd v₁ v₂)
  ρ_nonneg := Real.sqrt_nonneg _
  cInf_nonneg := by norm_num
  K_nonneg := by norm_num
  ρ_lt_one := by
    rw [Real.sqrt_lt' one_pos]
    linarith [(uniformDrop_mem c hg hk hd).1]
  le_fst v₁ v₂ := by
    have h := half_le_skewSq (skew c.k) v₁ v₂ (skew_pos c.k hk).le (skew_le_half c.k)
    have h2 : (2 / 3 * |v₁|) ^ 2 ≤ skewSq (skew c.k) v₁ v₂ := by
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg v₁, sq_nonneg v₂]
    have := Real.le_sqrt_of_sq_le h2
    linarith
  le_snd v₁ v₂ := by
    have h := half_le_skewSq (skew c.k) v₁ v₂ (skew_pos c.k hk).le (skew_le_half c.k)
    have h2 : (2 / 3 * |v₂|) ^ 2 ≤ skewSq (skew c.k) v₁ v₂ := by
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg v₁, sq_nonneg v₂]
    have := Real.le_sqrt_of_sq_le h2
    linarith
  le_sum v₁ v₂ := by
    rw [one_mul]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hθ0 := skew_pos c.k hk
    have hθ1 := skew_le_half c.k
    have h1 : v₁ * v₂ ≤ |v₁| * |v₂| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : 0 ≤ |v₁| * |v₂| := by positivity
    unfold skewSq
    nlinarith [sq_abs v₁, sq_abs v₂, mul_le_mul_of_nonneg_left h1 hθ0.le]

end conjure_dsp_lib.svf

end
