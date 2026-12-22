module

public import ConjureDSPLib.Clip.Basic
public import ConjureDSPLib.Complex.Basic

/-!
# The Jacobi elliptic functions: facts shared by both precisions

1. Lean's float model, for every value (NaN, infinities and both zeros included): a product or a
   quotient with its first or second factor, or its numerator, negated is the result negated
   (`unpacked_mul_neg`, `unpacked_div_neg`).
2. On real numbers, one step of the descending Landen transformation as the code writes it
   (`landen_real`): it keeps the two quadratic relations of `sn`, `cn` and `dn`
   (`landen_real_sq`) and their differential equations (`landen_real_hasDerivAt`).
-/

@[expose] public section

namespace conjure_dsp_lib.special

open Float.Model (UnpackedFloat)
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## Lean's float model -/

/-- Multiplying by a negated sign negates the product's sign. -/
theorem sign_mul_neg (a b : UnpackedFloat.Sign) : a * (-b) = -(a * b) := by
  cases a <;> cases b <;> rfl

/-- Dividing a negated sign negates the quotient's sign. -/
theorem sign_div_neg (a b : UnpackedFloat.Sign) : -a / b = -(a / b) := by
  cases a <;> cases b <;> rfl

/-- Multiplying by a negated value in Lean's unpacked float model negates the product, for every
pair of values. -/
theorem unpacked_mul_neg (spec : Float.Model.Format) (x y : UnpackedFloat) :
    UnpackedFloat.mul spec x y.neg = (UnpackedFloat.mul spec x y).neg := by
  cases x <;> cases y <;>
    simp only [UnpackedFloat.mul, UnpackedFloat.neg, sign_mul_neg, clip.roundWithAccuracy_neg]

/-- Dividing a negated value in Lean's unpacked float model negates the quotient, for every pair of
values. -/
theorem unpacked_div_neg (spec : Float.Model.Format) (x y : UnpackedFloat) :
    UnpackedFloat.div spec x.neg y = (UnpackedFloat.div spec x y).neg := by
  cases x <;> cases y <;>
    simp only [UnpackedFloat.div, UnpackedFloat.neg, sign_div_neg, clip.roundWithAccuracy_neg]

/-- Applying a negated sign to an integer negates it. -/
theorem sign_neg_apply (s : UnpackedFloat.Sign) (n : ℤ) : (-s).apply n = -s.apply n := by
  cases s
  · exact (neg_neg n).symm
  · rfl

/-! ## Real numbers -/

/-- One step of the second loop in exact arithmetic: `(s, c, d)` at step `n` from those at step
`n + 1`, with `a = aₙ`, `b = bₙ` and `A = aₙ₊₁`. -/
noncomputable def landen_real (a b A : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a * v.1 / (A + (a - b) / 2 * v.1 ^ 2),
    A * (v.2.1 * v.2.2) / (A + (a - b) / 2 * v.1 ^ 2),
    (A * v.2.1 ^ 2 + b * v.1 ^ 2) / (A * v.2.1 ^ 2 + a * v.1 ^ 2))

/-- With `s² + c² = 1` and `A = (a + b)/2`, the two denominators are the same number. -/
theorem landen_real_den {a b A s c : ℝ} (hA : A = (a + b) / 2) (h : s ^ 2 + c ^ 2 = 1) :
    A * c ^ 2 + a * s ^ 2 = A + (a - b) / 2 * s ^ 2 := by
  subst hA; linear_combination (a + b) / 2 * h

/-- The denominators are above 0. -/
theorem landen_real_den_pos {a b A s : ℝ} (hb : 0 < b) (hab : b ≤ a) (hA : A = (a + b) / 2) :
    0 < A + (a - b) / 2 * s ^ 2 := by
  have h1 : 0 ≤ (a - b) / 2 * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg s)
  linarith

/-- **One step keeps the quadratic relations.** For `0 < b ≤ a` and `A = (a + b)/2`, if
`s² + c² = 1` and `(A·d)² = a·b·s² + A²·c²`, then the new values have `s² + c² = 1` and
`(a·d)² = b²·s² + a²·c²`. With `a = 1` and `b = k'` the second is `dn² = k'²·sn² + cn²`, that is
`dn² = 1 - k²·sn²` for `k² + k'² = 1`. -/
theorem landen_real_sq {a b A : ℝ} {v : ℝ × ℝ × ℝ} (hb : 0 < b) (hab : b ≤ a)
    (hA : A = (a + b) / 2) (h1 : v.1 ^ 2 + v.2.1 ^ 2 = 1)
    (h2 : (A * v.2.2) ^ 2 = a * b * v.1 ^ 2 + A ^ 2 * v.2.1 ^ 2) :
    (landen_real a b A v).1 ^ 2 + (landen_real a b A v).2.1 ^ 2 = 1 ∧
      (a * (landen_real a b A v).2.2) ^ 2 =
        b ^ 2 * (landen_real a b A v).1 ^ 2 + a ^ 2 * (landen_real a b A v).2.1 ^ 2 := by
  obtain ⟨s, c, d⟩ := v
  simp only [landen_real] at *
  rw [landen_real_den hA h1]
  have hD := (landen_real_den_pos (s := s) hb hab hA).ne'
  have hc : c ^ 2 = 1 - s ^ 2 := by linarith
  have h3 : (A * (c * d)) ^ 2 = c ^ 2 * (a * b * s ^ 2 + A ^ 2 * c ^ 2) := by rw [← h2]; ring
  constructor
  · rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hD), h3, hc, hA]; ring
  · rw [div_pow, div_pow, h3, mul_div_assoc', div_pow, mul_div_assoc', mul_div_assoc', ← add_div,
      div_left_inj' (pow_ne_zero 2 hD), hc, hA]
    ring

/-- **One step keeps the differential equations.** For `0 < b ≤ a` and `A = (a + b)/2`, if
functions with `s² + c² = 1` have at `u` the derivatives `A·c·d`, `-(A·s·d)` and
`-(((a - b)/2)²/A·(s·c))`, then the new values have the derivatives `a·c·d`, `-(a·s·d)` and
`-((a² - b²)/a·(s·c))`. With `a = 1` and `b = k'` these are `sn' = cn·dn`, `cn' = -sn·dn` and
`dn' = -k²·sn·cn` for `k² + k'² = 1`. -/
theorem landen_real_hasDerivAt {a b A u : ℝ} {s c d : ℝ → ℝ} (hb : 0 < b) (hab : b ≤ a)
    (hA : A = (a + b) / 2) (h1 : ∀ x, s x ^ 2 + c x ^ 2 = 1)
    (hs : HasDerivAt s (A * (c u * d u)) u) (hc : HasDerivAt c (-(A * (s u * d u))) u)
    (hd : HasDerivAt d (-(((a - b) / 2) ^ 2 / A * (s u * c u))) u)
    (h2 : (A * d u) ^ 2 = a * b * s u ^ 2 + A ^ 2 * c u ^ 2) :
    let S x := (landen_real a b A (s x, c x, d x)).1
    let C x := (landen_real a b A (s x, c x, d x)).2.1
    let D x := (landen_real a b A (s x, c x, d x)).2.2
    HasDerivAt S (a * (C u * D u)) u ∧ HasDerivAt C (-(a * (S u * D u))) u ∧
      HasDerivAt D (-((a ^ 2 - b ^ 2) / a * (S u * C u))) u := by
  intro S C D
  have hA0 : 0 < A := by linarith
  have ha0 : 0 < a := by linarith
  have hpos : ∀ x, 0 < A + (a - b) / 2 * s x ^ 2 := fun x => landen_real_den_pos hb hab hA
  -- `D` with the shorter denominator.
  have hDx : D = fun x => (A - (a - b) / 2 * s x ^ 2) / (A + (a - b) / 2 * s x ^ 2) := by
    funext x
    change (A * c x ^ 2 + b * s x ^ 2) / (A * c x ^ 2 + a * s x ^ 2) = _
    rw [landen_real_den hA (h1 x)]
    congr 1
    rw [show c x ^ 2 = 1 - s x ^ 2 by linarith [h1 x], hA]; ring
  have hq := (hs.pow 2).const_mul ((a - b) / 2)
  have hden := hq.const_add A
  have hn := (hpos u).ne'
  have hcu : c u ^ 2 = 1 - s u ^ 2 := by linarith [h1 u]
  have hS := (hs.const_mul a).div hden hn
  have hC := ((hc.mul hd).const_mul A).div hden hn
  have hD := (hq.const_sub A).div hden hn
  rw [hDx]
  refine ⟨hS.congr_deriv ?_, hC.congr_deriv ?_, hD.congr_deriv ?_⟩
  · change _ = a * (A * (c u * d u) / (A + (a - b) / 2 * s u ^ 2) *
      ((A - (a - b) / 2 * s u ^ 2) / (A + (a - b) / 2 * s u ^ 2)))
    simp only [Pi.pow_apply]
    field_simp
    ring
  · change _ = -(a * (a * s u / (A + (a - b) / 2 * s u ^ 2) *
      ((A - (a - b) / 2 * s u ^ 2) / (A + (a - b) / 2 * s u ^ 2))))
    simp only [Pi.pow_apply, Pi.mul_apply]
    have e : ∀ x y z : ℝ, -(a * (a * x / z * (y / z))) = -(a * (a * x) * y) / z ^ 2 := by
      intros; ring
    rw [e]
    congr 1
    have e' : A * (-(A * (s u * d u)) * d u + c u * -(((a - b) / 2) ^ 2 / A * (s u * c u))) =
        -(s u * (A * d u) ^ 2) - ((a - b) / 2) ^ 2 * (s u * c u ^ 2) := by
      field_simp
      ring
    rw [e']
    generalize s u = x at *
    generalize c u = y at *
    generalize d u = z at *
    push_cast
    subst hA
    linear_combination (-x * ((a + b) / 2 + (a - b) / 2 * x ^ 2) - (a - b) * x * y ^ 2) * h2 +
      (-x * (((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2) * ((a + b) / 2 + (a - b) / 2 * x ^ 2) -
        (a - b) * x * (a * b * x ^ 2 + ((a + b) / 2) ^ 2 * (y ^ 2 + 1 - x ^ 2))) * hcu
  · change _ = -((a ^ 2 - b ^ 2) / a * (a * s u / (A + (a - b) / 2 * s u ^ 2) *
      (A * (c u * d u) / (A + (a - b) / 2 * s u ^ 2))))
    simp only [Pi.pow_apply]
    rw [show a ^ 2 - b ^ 2 = 4 * A * ((a - b) / 2) by rw [hA]; ring]
    field_simp
    ring

end conjure_dsp_lib.special
