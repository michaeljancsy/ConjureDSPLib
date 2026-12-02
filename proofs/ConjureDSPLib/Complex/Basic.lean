module

public import ConjureDSPLib.FloatFacts

/-!
# Complex numbers: facts shared by both precisions

1. `unpacked_add_comm`, `unpacked_mul_comm`, `unpacked_neg_neg`: in Lean's model of IEEE 754
   arithmetic (`Float.Model.UnpackedFloat`, used for both binary64 and binary32), addition and
   multiplication commute and negation undoes itself, for every value: NaN, infinities and signed
   zeros included.
2. `sumOfProducts_error`: the real-number argument for a sum of two rounded products, `x·y ± z·w`
   with three roundings: within `(2u + u²)·(|x·y| + |z·w|) + 4η` of the exact value.
3. `quotient_error`: the real-number argument for the division `(a·c + b·d)/(c·c + d·d)` with
   rounded numerator, denominator and quotient: within `6u·P/Q + 5η/Q + η` of the exact quotient,
   with `P = |a·c| + |b·d|` and `Q = c² + d²`, when `u ≤ 1/32` and `4η ≤ u²·Q`.
4. `scaled_error`: the same bound for the division with the divisor scaled by `s > 0` and the
   quotient scaled back: `6u·P/Q + s·(5η/Q' + η)`, `Q'` the scaled denominator.
-/

@[expose] public section

namespace conjure_dsp_lib.complex

open Float.Model (UnpackedFloat)

/-! ## Lean's float model -/

/-- Addition in Lean's unpacked float model commutes, for every pair of values. -/
theorem unpacked_add_comm (spec : Float.Model.Format) (x y : UnpackedFloat) :
    UnpackedFloat.add spec x y = UnpackedFloat.add spec y x := by
  cases x <;> cases y <;> simp only [UnpackedFloat.add]
  all_goals first
    | (rename_i s₁ s₂; cases s₁ <;> cases s₂ <;> rfl)
    | (rw [min_comm, Int.add_comm])

/-- Multiplying signs commutes. -/
theorem sign_mul_comm (a b : UnpackedFloat.Sign) : a * b = b * a := by
  cases a <;> cases b <;> rfl

/-- Multiplication in Lean's unpacked float model commutes, for every pair of values. -/
theorem unpacked_mul_comm (spec : Float.Model.Format) (x y : UnpackedFloat) :
    UnpackedFloat.mul spec x y = UnpackedFloat.mul spec y x := by
  cases x <;> cases y <;> simp only [UnpackedFloat.mul]
  all_goals first
    | (rw [sign_mul_comm, Nat.mul_comm, Int.add_comm])
    | (rw [sign_mul_comm])

/-- Negating a sign twice gives it back. -/
theorem sign_neg_neg (s : UnpackedFloat.Sign) : - -s = s := by
  cases s <;> rfl

/-- Negating twice in Lean's unpacked float model gives the value back. -/
theorem unpacked_neg_neg (x : UnpackedFloat) : x.neg.neg = x := by
  cases x <;> simp only [UnpackedFloat.neg, sign_neg_neg]

/-! ## Rounding errors, on real numbers -/

/-- **A sum of two rounded products.** If `p` and `q` are `x` and `y` each rounded once
(`|p - x| ≤ u·|x| + η`, and the same for `q`), and `s` is `p + q` rounded once, then `s` is within
`(2u + u²)·(|x| + |y|) + 4η` of `x + y`, for `0 ≤ u ≤ 1/2` and `η ≥ 0`. (For a difference
`x·y - z·w`, take `y` and `q` negated.) -/
theorem sumOfProducts_error (u η x y p q s : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 2) (hη : 0 ≤ η)
    (hp : |p - x| ≤ u * |x| + η) (hq : |q - y| ≤ u * |y| + η)
    (hs : |s - (p + q)| ≤ u * |p + q| + η) :
    |s - (x + y)| ≤ (2 * u + u ^ 2) * (|x| + |y|) + 4 * η := by
  have hpx : |p| ≤ (1 + u) * |x| + η := by
    have := abs_sub_abs_le_abs_sub p x; linarith
  have hqy : |q| ≤ (1 + u) * |y| + η := by
    have := abs_sub_abs_le_abs_sub q y; linarith
  have hpq : |p + q| ≤ (1 + u) * (|x| + |y|) + 2 * η := by
    have := abs_add_le p q; linarith
  have h3 : |s - (x + y)| ≤ |s - (p + q)| + |p - x| + |q - y| := by
    have e : s - (x + y) = (s - (p + q)) + (p - x) + (q - y) := by ring
    rw [e]
    have := abs_add_le (s - (p + q)) (p - x)
    have := abs_add_le (s - (p + q) + (p - x)) (q - y)
    linarith
  have hu' : u * |p + q| ≤ u * ((1 + u) * (|x| + |y|) + 2 * η) :=
    mul_le_mul_of_nonneg_left hpq hu
  have huη : u * η ≤ η / 2 := by nlinarith
  nlinarith [abs_nonneg x, abs_nonneg y]

/-- **The quotient of the division.** Let `N` be the exact numerator, `P ≥ |N|` and `Q > 0` the
exact denominator; let `n` and `d` be within `(2u + u²)·P + 4η` and `(2u + u²)·Q + 4η` of `N` and
`Q`, and `x` be `n/d` rounded once (`|x - n/d| ≤ u·|n/d| + η`). If `0 ≤ u ≤ 1/32`, `η ≥ 0` and
`4η ≤ u²·Q` (the denominator is not tiny), then `x` is within `6u·P/Q + 5η/Q + η` of `N/Q`. -/
theorem quotient_error (u η N P Q n d x : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 32) (hη : 0 ≤ η)
    (hNP : |N| ≤ P) (hQ : 0 < Q) (hsmall : 4 * η ≤ u ^ 2 * Q)
    (hn : |n - N| ≤ (2 * u + u ^ 2) * P + 4 * η)
    (hd : |d - Q| ≤ (2 * u + u ^ 2) * Q + 4 * η)
    (hx : |x - n / d| ≤ u * |n / d| + η) :
    |x - N / Q| ≤ 6 * u * (P / Q) + 5 * η / Q + η := by
  have hP : 0 ≤ P := (abs_nonneg N).trans hNP
  set e := 2 * u + u ^ 2 with he
  set L := 1 - 2 * u - 2 * u ^ 2 with hLdef
  have hL : 0 < L := by nlinarith
  have hdL : L * Q ≤ d := by
    have := (abs_le.mp hd).1; nlinarith
  have hd0 : 0 < d := lt_of_lt_of_le (mul_pos hL hQ) hdL
  set B := (2 * e + u ^ 2) * P + 4 * η with hB
  have hB0 : 0 ≤ B := by positivity
  -- The numerator of `n/d - N/Q` over the common denominator `d·Q`.
  have hA : |(n - N) * Q - N * (d - Q)| ≤ B * Q := by
    have h1 : |(n - N) * Q - N * (d - Q)| ≤ |n - N| * Q + |N| * |d - Q| := by
      have := abs_sub ((n - N) * Q) (N * (d - Q))
      rw [abs_mul, abs_mul, abs_of_pos hQ] at this
      exact this
    have h2 : |n - N| * Q ≤ (e * P + 4 * η) * Q := mul_le_mul_of_nonneg_right hn hQ.le
    have h3 : |N| * |d - Q| ≤ P * (e * Q + 4 * η) :=
      mul_le_mul hNP hd (abs_nonneg _) hP
    have h4 : 4 * η * P ≤ u ^ 2 * Q * P := mul_le_mul_of_nonneg_right hsmall hP
    nlinarith
  have hE1 : |n / d - N / Q| ≤ B / (L * Q) := by
    rw [div_sub_div _ _ hd0.ne' hQ.ne', abs_div, abs_of_pos (mul_pos hd0 hQ),
      div_le_div_iff₀ (mul_pos hd0 hQ) (mul_pos hL hQ),
      show n * Q - d * N = (n - N) * Q - N * (d - Q) by ring]
    have := mul_le_mul_of_nonneg_right hA (mul_pos hL hQ).le
    have h5 : B * Q * (L * Q) ≤ B * (d * Q) := by
      have := mul_le_mul_of_nonneg_left hdL (mul_nonneg hB0 hQ.le)
      nlinarith
    linarith
  have hNQ : |N / Q| ≤ P / Q := by
    rw [abs_div, abs_of_pos hQ]; exact div_le_div_of_nonneg_right hNP hQ.le
  have hnd : |n / d| ≤ P / Q + B / (L * Q) := by
    have := abs_sub_abs_le_abs_sub (n / d) (N / Q); linarith
  have htri : |x - N / Q| ≤ |x - n / d| + |n / d - N / Q| := by
    have e : x - N / Q = (x - n / d) + (n / d - N / Q) := by ring
    rw [e]; exact abs_add_le _ _
  set R := P / Q with hR
  set H := η / Q with hH
  have hR0 : 0 ≤ R := div_nonneg hP hQ.le
  have hH0 : 0 ≤ H := div_nonneg hη hQ.le
  have hBLQ : B / (L * Q) = ((2 * e + u ^ 2) * R + 4 * H) / L := by
    rw [hB, hR, hH]; field_simp
  rw [hBLQ] at hE1 hnd
  have hu2 : u * |n / d| ≤ u * (R + ((2 * e + u ^ 2) * R + 4 * H) / L) :=
    mul_le_mul_of_nonneg_left hnd hu
  -- What is left: `u·R + (1 + u)·E1 ≤ 6u·R + 5H`, with `E1 = ((2e + u²)·R + 4H)/L`.
  have key : (1 + u) * (((2 * e + u ^ 2) * R + 4 * H) / L) ≤ 5 * u * R + 5 * H := by
    rw [mul_div_assoc', div_le_iff₀ hL]
    have c1 : (1 + u) * (2 * e + u ^ 2) ≤ 5 * u * L := by
      rw [he, hLdef]; nlinarith
    have c2 : (1 + u) * 4 ≤ 5 * L := by rw [hLdef]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right c1 hR0, mul_le_mul_of_nonneg_right c2 hH0]
  have h5H : 5 * η / Q = 5 * H := by rw [hH]; ring
  rw [h5H]
  nlinarith

/-- The scaled division's error, from the unscaled one's: if `x` is within
`6u·P'/Q' + 5η/Q' + η` of `N'/Q'`, where `N'`, `P'`, `Q'` are `N`, `P`, `Q` for `c·s`, `d·s`
(`s > 0`), then `x·s` is within `6u·P/Q + s·(5η/Q' + η)` of `N/Q`. Stated for the real part's
`N = A·C + B·D`, `P = |A·C| + |B·D|`; the imaginary part's is the same with `A, B` replaced by
`B, -A`. -/
theorem scaled_error (u η A B C D s x : ℝ) (hs : 0 < s)
    (hQs : 0 < (C * s) * (C * s) + (D * s) * (D * s))
    (h : |x - (A * (C * s) + B * (D * s)) / ((C * s) * (C * s) + (D * s) * (D * s))| ≤
      6 * u * ((|A * (C * s)| + |B * (D * s)|) / ((C * s) * (C * s) + (D * s) * (D * s))) +
      5 * η / ((C * s) * (C * s) + (D * s) * (D * s)) + η) :
    |x * s - (A * C + B * D) / (C * C + D * D)| ≤
      6 * u * ((|A * C| + |B * D|) / (C * C + D * D)) +
      s * (5 * η / ((C * s) * (C * s) + (D * s) * (D * s)) + η) := by
  have hQ : 0 < C * C + D * D := by
    have e : (C * s) * (C * s) + (D * s) * (D * s) = (C * C + D * D) * (s * s) := by ring
    rw [e] at hQs
    exact pos_of_mul_pos_left hQs (mul_self_nonneg s)
  have e1 : (A * C + B * D) / (C * C + D * D) =
      (A * (C * s) + B * (D * s)) / ((C * s) * (C * s) + (D * s) * (D * s)) * s := by
    field_simp
  have e2 : (|A * C| + |B * D|) / (C * C + D * D) =
      (|A * (C * s)| + |B * (D * s)|) / ((C * s) * (C * s) + (D * s) * (D * s)) * s := by
    rw [abs_mul A (C * s), abs_mul B (D * s), abs_mul C s, abs_mul D s, abs_of_pos hs,
      abs_mul A C, abs_mul B D]
    field_simp
  rw [e1, e2, ← sub_mul, abs_mul, abs_of_pos hs]
  nlinarith

end conjure_dsp_lib.complex

end
