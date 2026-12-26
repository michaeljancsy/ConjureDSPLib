module

public import ConjureDSPLib.Svf.Perturb
public import ConjureDSPLib.Svf.Exact

/-!
# How rounding spreads through the state-variable filter's design formulas

`Near r n x y` says that two positive numbers differ by a factor of at most `rⁿ`, with `r ≥ 1`.
Products and quotients add the exponents, sums of positive numbers keep the larger one, and square
roots halve it, so the exponent counts roundings. `near_abs_sub_le` turns the factor into an
ordinary bound on the difference.
-/

@[expose] public section

namespace conjure_dsp_lib.svf

/-- `x` and `y` are positive and each is at most `rⁿ` times the other. -/
structure Near (r : ℝ) (n : ℕ) (x y : ℝ) : Prop where
  pos_left : 0 < x
  pos_right : 0 < y
  le : x ≤ y * r ^ n
  ge : y ≤ x * r ^ n

namespace Near

variable {r : ℝ} {m n : ℕ} {x y z x' y' : ℝ}

/-- A positive number is `Near` itself. -/
theorem refl (hx : 0 < x) : Near r 0 x x := ⟨hx, hx, by simp, by simp⟩

/-- `Near` is symmetric. -/
theorem symm (h : Near r n x y) : Near r n y x := ⟨h.pos_right, h.pos_left, h.ge, h.le⟩

/-- A larger exponent allows more. -/
theorem mono (hr : 1 ≤ r) (h : Near r m x y) (hmn : m ≤ n) : Near r n x y := by
  have hp := pow_le_pow_right₀ hr hmn
  have := h.pos_left; have := h.pos_right
  exact ⟨h.pos_left, h.pos_right, h.le.trans (by gcongr), h.ge.trans (by gcongr)⟩

/-- The exponents of two steps in a row add. -/
theorem trans (hr : 0 ≤ r) (h : Near r m x y) (h' : Near r n y z) : Near r (m + n) x z := by
  have hm : 0 ≤ r ^ m := by positivity
  have hn : 0 ≤ r ^ n := by positivity
  refine ⟨h.pos_left, h'.pos_right, ?_, ?_⟩
  · calc x ≤ y * r ^ m := h.le
      _ ≤ z * r ^ n * r ^ m := by gcongr; exact h'.le
      _ = z * r ^ (m + n) := by rw [pow_add]; ring
  · calc z ≤ y * r ^ n := h'.ge
      _ ≤ x * r ^ m * r ^ n := by gcongr; exact h.ge
      _ = x * r ^ (m + n) := by rw [pow_add]; ring

/-- The exponents of a product's factors add. -/
theorem mul (hr : 0 ≤ r) (h : Near r m x y) (h' : Near r n x' y') :
    Near r (m + n) (x * x') (y * y') := by
  have a1 := h.pos_left; have a2 := h.pos_right
  have b1 := h'.pos_left; have b2 := h'.pos_right
  refine ⟨mul_pos a1 b1, mul_pos a2 b2, ?_, ?_⟩
  · calc x * x' ≤ (y * r ^ m) * (y' * r ^ n) :=
          mul_le_mul h.le h'.le b1.le (by positivity)
      _ = y * y' * r ^ (m + n) := by rw [pow_add]; ring
  · calc y * y' ≤ (x * r ^ m) * (x' * r ^ n) :=
          mul_le_mul h.ge h'.ge b2.le (by positivity)
      _ = x * x' * r ^ (m + n) := by rw [pow_add]; ring

/-- Inverses keep the exponent. -/
theorem inv (h : Near r n x y) : Near r n x⁻¹ y⁻¹ := by
  have a := h.pos_left; have b := h.pos_right
  refine ⟨inv_pos.2 a, inv_pos.2 b, ?_, ?_⟩
  · rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ a b]; linarith [h.ge]
  · rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ b a]; linarith [h.le]

/-- The exponents of a quotient's two parts add. -/
theorem div (hr : 0 ≤ r) (h : Near r m x y) (h' : Near r n x' y') :
    Near r (m + n) (x / x') (y / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul hr h'.inv

/-- A sum of positive numbers keeps their exponent. -/
theorem add (h : Near r n x y) (h' : Near r n x' y') : Near r n (x + x') (y + y') :=
  ⟨add_pos h.pos_left h'.pos_left, add_pos h.pos_right h'.pos_right,
    by linarith [h.le, h'.le], by linarith [h.ge, h'.ge]⟩

/-- Square roots halve the exponent. -/
theorem sqrt (hr : 0 ≤ r) (h : Near r (2 * n) x y) : Near r n (Real.sqrt x) (Real.sqrt y) := by
  have e : ∀ a : ℝ, 0 ≤ a → Real.sqrt (a * r ^ (2 * n)) = Real.sqrt a * r ^ n := by
    intro a ha
    rw [Real.sqrt_mul ha, mul_comm 2 n, pow_mul, Real.sqrt_sq (by positivity)]
  refine ⟨Real.sqrt_pos.2 h.pos_left, Real.sqrt_pos.2 h.pos_right, ?_, ?_⟩
  · rw [← e y h.pos_right.le]; exact Real.sqrt_le_sqrt h.le
  · rw [← e x h.pos_left.le]; exact Real.sqrt_le_sqrt h.ge

/-- The factor as an ordinary bound: `|x - y| ≤ (rⁿ - 1)·y`. -/
theorem abs_sub_le (hr : 1 ≤ r) (h : Near r n x y) : |x - y| ≤ (r ^ n - 1) * y := by
  have h1 : 1 ≤ r ^ n := one_le_pow₀ hr
  rw [abs_le]
  constructor
  · -- `y - x ≤ y·(1 - 1/rⁿ) ≤ y·(rⁿ - 1)`
    have a := h.ge; have hy := h.pos_right
    by_contra hc
    push Not at hc
    have h2 : x < y * (2 - r ^ n) := by linarith
    have h3 : x * r ^ n < y * (2 - r ^ n) * r ^ n := by gcongr
    nlinarith [mul_nonneg hy.le (sq_nonneg (r ^ n - 1))]
  · linarith [h.le]

end Near

/-- **Every coefficient near gives `d` near.** When the stored `g` and `k` are within `rⁿ` of the
exact ones, and the four operations of `d = 1/(1 + g·(g + k))` each round within a factor `r`, the
stored `d` is within `r^(2n + 4)` of the exact one. -/
theorem near_d {r g k g' k' s p t d : ℝ} {n : ℕ} (hr : 1 ≤ r) (hg : Near r n g' g)
    (hk : Near r n k' k) (hs : Near r 1 s (g' + k')) (hp : Near r 1 p (g' * s))
    (ht : Near r 1 t (1 + p)) (hd : Near r 1 d (1 / t)) :
    Near r (2 * n + 4) d (1 / (1 + g * (g + k))) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have h1 := hs.trans hr0 (hg.add hk)
  have h2 := hp.trans hr0 (hg.mul hr0 h1)
  have h3 := ht.trans hr0 (((Near.refl one_pos).mono hr (Nat.zero_le _)).add h2)
  have h4 := hd.trans hr0 ((Near.refl one_pos).div hr0 h3)
  exact h4.mono hr (by omega)

end conjure_dsp_lib.svf

end
