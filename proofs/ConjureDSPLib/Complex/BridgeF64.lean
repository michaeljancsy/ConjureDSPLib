module

public import ConjureDSPLib.Complex.SpecF64
public import ConjureDSPLib.Complex.Exact
public import ConjureDSPLib.MidSide.BridgeF64
public import ConjureDSPLib.Delay.InterpInputF64

/-!
# Complex numbers in f64: values and rounding errors

What the binary64 formulas of `SpecF64.lean` give, as real numbers. With `a`, `b`, `c`, `d` the
parts of `z` and `w` and `A`, `B`, `C`, `D` their values, `u = 2^-53` and `η = 2^-1075`, this file
proves:

1. `cmul_one_f64`: multiplying a finite `z` by `1 + 0i` gives parts with exactly the values of
   `z`'s parts; each part is bit for bit `z`'s when its value is not zero.
2. `cnormSqr_f64_nonneg`: for finite parts, a finite squared magnitude is at least 0.
3. `cmul_f64_re_error`, `cmul_f64_im_error`: for finite parts and a finite part of the product,
   the real part is within `(2u + u²)·(|A·C| + |B·D|) + 4η` of `A·C - B·D`, and the imaginary
   part within `(2u + u²)·(|A·D| + |B·C|) + 4η` of `A·D + B·C`. (`2u + u²` is at most the
   `γ₂ = 2u/(1 - 2u)` of the usual analysis, `twoU_add_sq_le_gamma2_f64`.)
4. `cdivUnscaled_f64_re_error`, `cdivUnscaled_f64_im_error`: the division without scaling, for
   finite parts, a finite computed denominator and part of the quotient, and
   `4η ≤ u²·(C² + D²)`: each part within `6u·P/Q + 5η/Q + η` of the exact part, with
   `Q = C² + D²` and `P = |A·C| + |B·D|` (real part) or `|B·C| + |A·D|` (imaginary part).
5. `cdiv_f64_eq_scaled`: for finite `c`, `d`, not both of value 0, the division scales the divisor
   (`cdivScaled_f64 (divShift_f64 w)`).
6. `cdivScaled_f64_re_error`, `cdivScaled_f64_im_error`, `cdiv_f64_re_error`,
   `cdiv_f64_im_error`: the division with scaling by `scalbn(·, n)`, under the hypothesis that
   each of the four `scalbn` calls gives a finite result with exactly its argument's value times
   `2^n` (`scalbn` is an unknown function in the model), with the same bound for the parts of the
   quotient except that the underflow term is `2^n·(5η/Q' + η)`, `Q'` the scaled denominator.
7. `mul_one_f64`, `one_mul_f64`: `x * 1.0 = x` and `1.0 * x = x` for every `x`, NaN, infinities
   and signed zeros included (with `unpack_one_f64`, the unpacked form of `1.0`, and
   `one_div_one_f64`, `1.0 / 1.0 = 1.0`).
-/

@[expose] public section

open Aeneas Aeneas.Std
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.complex

/-! ## Constants and zero tests -/

/-- The binary64 number 1 (bits `0x3FF0000000000000`). -/
def one_f64 : Float := Float.ofBits 0x3FF0000000000000

/-- The constant 1 is finite. -/
theorem one_isFinite_f64 : one_f64.isFinite = true := by decide

/-- The constant `+0` is finite. -/
theorem zero_isFinite_f64 : zero_f64.isFinite = true := by decide

/-- The constant 1 has the value 1. -/
theorem real_f64_one : real_f64 one_f64 = 1 := by
  have h : Model.toDyadic? (toModel (ofFloat one_f64 : Binary64)) =
      some ⟨false, 2 ^ 52, -52⟩ := by decide
  unfold real_f64 toReal
  rw [Model.toReal_eq, h]
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  norm_num

/-- The value of a binary64 number is the real value of its unpacked form in Lean's model. -/
theorem real_f64_eq_unpacked (x : Float) :
    real_f64 x = Model.unpackedToReal x.toModel.unpack := by
  unfold real_f64 toReal
  rw [Model.toReal_eq_unpackedToReal_toModel (by decide), toModel_ofFloat]
  rfl

/-- The constant `+0` unpacks to the positive zero. -/
theorem unpack_zero_f64 : zero_f64.toModel.unpack = .zero .positive := rfl

/-- The constant `+0` has the value 0. -/
theorem real_f64_zero : real_f64 zero_f64 = 0 := by
  rw [real_f64_eq_unpacked, unpack_zero_f64, Model.unpackedToReal_zero]

/-- A finite binary64 number of nonzero value compares unequal to `+0`. -/
theorem bne_zero_f64 (x : Float) (hx : x.isFinite = true) (h : real_f64 x ≠ 0) :
    (x != zero_f64) = true := by
  have hz := unpack_zero_f64
  rw [real_f64_eq_unpacked] at h
  simp only [Float.isFinite, Float.Model.isFinite] at hx
  change (!(x.toModel.unpack.beq zero_f64.toModel.unpack)) = true
  rw [hz]
  cases hu : x.toModel.unpack with
  | zero s => rw [hu, Model.unpackedToReal_zero] at h; exact absurd rfl h
  | finite s m e hm => cases s <;> rfl
  | _ => simp [hu, Float.Model.UnpackedFloat.isFinite] at hx

/-! ## Multiplying by one -/

/-- Rounding the value of a finite binary64 number gives it back. -/
theorem roundAt_real_f64 (x : Float) (hx : x.isFinite = true) :
    Model.roundAt FloatFormat.binary64 (real_f64 x) = real_f64 x :=
  Model.roundAt_of_genericFormat _ (mid_side.genericFormat_real_f64 x hx)

/-- `x * 1` is finite with the value of `x`, for finite `x`. -/
theorem mul_one_exact_f64 (x : Float) (hx : x.isFinite = true) :
    (x * one_f64).isFinite = true ∧ real_f64 (x * one_f64) = real_f64 x := by
  have hb : |real_f64 x * real_f64 one_f64| ≤ maxFinite_f64 := by
    rw [real_f64_one, mul_one]; exact abs_real_le_maxFinite_f64 x hx
  have hf := isFinite_mul_f64 x one_f64 hx one_isFinite_f64 hb
  refine ⟨hf, ?_⟩
  rw [real_mul_f64 x one_f64 hx one_isFinite_f64 hf, real_f64_one, mul_one, roundAt_real_f64 x hx]

/-- `1.0` unpacks to the finite positive value `2^52 · 2^-52`. -/
theorem unpack_one_f64 :
    one_f64.toModel.unpack = .finite .positive (2 ^ 52) (-52) (by decide) := by
  rfl

/-- `1.0 / 1.0 = 1.0` in binary64. -/
theorem one_div_one_f64 : one_f64 / one_f64 = one_f64 := by
  decide

/-- **Multiplying by one changes nothing**, in binary64: `x * 1.0 = x` as Lean floats, for every
`x`, NaN, infinities and both zeros included. -/
theorem mul_one_f64 (x : Float) : x * one_f64 = x := by
  by_cases hf : x.isFinite = true
  · by_cases h0 : real_f64 x = 0
    · obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f64 x hf h0
      change Float.ofModel (Float.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
        one_f64.toModel.unpack)) = x
      apply ofModel_pack_eq_of_unpack_f64
      rw [hs, unpack_one_f64]
      cases s <;> rfl
    · obtain ⟨-, hr⟩ := mul_one_exact_f64 x hf
      exact mid_side.eq_of_real_f64_eq _ _ hr (by rw [hr]; exact h0)
  · have hu : x.toModel.unpack.isFinite = false := by
      simpa [Float.isFinite, Float.Model.isFinite] using hf
    change Float.ofModel (Float.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
      one_f64.toModel.unpack)) = x
    apply ofModel_pack_eq_of_unpack_f64
    rw [unpack_one_f64]
    cases hx : x.toModel.unpack with
    | infinity s => cases s <;> rfl
    | notANumber => rfl
    | zero s => rw [hx] at hu; simp [Float.Model.UnpackedFloat.isFinite] at hu
    | finite s m e hm => rw [hx] at hu; simp [Float.Model.UnpackedFloat.isFinite] at hu

/-- `1.0 * x = x` in binary64, for every `x`. -/
theorem one_mul_f64 (x : Float) : one_f64 * x = x := by
  rw [mul_comm_f64]; exact mul_one_f64 x

/-- `x * 0` is finite with the value 0, for finite `x`. -/
theorem mul_zero_exact_f64 (x : Float) (hx : x.isFinite = true) :
    (x * zero_f64).isFinite = true ∧ real_f64 (x * zero_f64) = 0 := by
  have hb : |real_f64 x * real_f64 zero_f64| ≤ maxFinite_f64 := by
    rw [real_f64_zero, mul_zero, abs_zero, maxFinite_f64_eq]; positivity
  have hf := isFinite_mul_f64 x zero_f64 hx zero_isFinite_f64 hb
  refine ⟨hf, ?_⟩
  rw [real_mul_f64 x zero_f64 hx zero_isFinite_f64 hf, real_f64_zero, mul_zero]
  simp

/-- **Multiplying by one**, in binary64. For finite `z`, both parts of `z · (1 + 0i)` (computed
as `a * 1 - b * 0` and `a * 0 + b * 1`) are finite with exactly the values of `z`'s parts, and
each is `z`'s part itself, bit for bit, when that value is not 0. (When it is 0, the part is a
zero, possibly of the other sign.) -/
theorem cmul_one_f64 (z : ComplexF64) (ha : z.re.isFinite = true) (hb : z.im.isFinite = true) :
    let p := cmul_f64 z { re := one_f64, im := zero_f64 }
    p.re.isFinite = true ∧ real_f64 p.re = real_f64 z.re ∧
      (real_f64 z.re ≠ 0 → p.re = z.re) ∧
    p.im.isFinite = true ∧ real_f64 p.im = real_f64 z.im ∧
      (real_f64 z.im ≠ 0 → p.im = z.im) := by
  intro p
  obtain ⟨ha1, ra1⟩ := mul_one_exact_f64 z.re ha
  obtain ⟨hb0, rb0⟩ := mul_zero_exact_f64 z.im hb
  obtain ⟨ha0, ra0⟩ := mul_zero_exact_f64 z.re ha
  obtain ⟨hb1, rb1⟩ := mul_one_exact_f64 z.im hb
  have hre : p.re.isFinite = true ∧ real_f64 p.re = real_f64 z.re := by
    have hbd : |real_f64 (z.re * one_f64) - real_f64 (z.im * zero_f64)| ≤ maxFinite_f64 := by
      rw [ra1, rb0, sub_zero]; exact abs_real_le_maxFinite_f64 _ ha
    have hf := isFinite_sub_f64 _ _ ha1 hb0 hbd
    refine ⟨hf, ?_⟩
    change real_f64 (z.re * one_f64 - z.im * zero_f64) = _
    rw [real_sub_f64 _ _ ha1 hb0 hf, ra1, rb0, sub_zero, roundAt_real_f64 _ ha]
  have him : p.im.isFinite = true ∧ real_f64 p.im = real_f64 z.im := by
    have hbd : |real_f64 (z.re * zero_f64) + real_f64 (z.im * one_f64)| ≤ maxFinite_f64 := by
      rw [ra0, rb1, zero_add]; exact abs_real_le_maxFinite_f64 _ hb
    have hf := isFinite_add_f64 _ _ ha0 hb1 hbd
    refine ⟨hf, ?_⟩
    change real_f64 (z.re * zero_f64 + z.im * one_f64) = _
    rw [real_add_f64 _ _ ha0 hb1 hf, ra0, rb1, zero_add, roundAt_real_f64 _ hb]
  refine ⟨hre.1, hre.2, fun h => ?_, him.1, him.2, fun h => ?_⟩
  · exact mid_side.eq_of_real_f64_eq _ _ hre.2 (by rw [hre.2]; exact h)
  · exact mid_side.eq_of_real_f64_eq _ _ him.2 (by rw [him.2]; exact h)

/-! ## The squared magnitude -/

/-- **The squared magnitude is not negative**, in binary64: for finite parts, when
`a * a + b * b` is finite, its value is at least 0. -/
theorem cnormSqr_f64_nonneg (z : ComplexF64) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hr : (cnormSqr_f64 z).isFinite = true) :
    0 ≤ real_f64 (cnormSqr_f64 z) := by
  unfold cnormSqr_f64 at hr ⊢
  have hfa : (z.re * z.re).isFinite = true := by
    by_contra h
    have := isFinite_add_eq_false_f64 (z.re * z.re) (z.im * z.im) (Or.inl (by simpa using h))
    rw [this] at hr; exact absurd hr (by simp)
  have hfb : (z.im * z.im).isFinite = true := by
    by_contra h
    have := isFinite_add_eq_false_f64 (z.re * z.re) (z.im * z.im) (Or.inr (by simpa using h))
    rw [this] at hr; exact absurd hr (by simp)
  rw [real_add_f64 _ _ hfa hfb hr, real_mul_f64 _ _ ha ha hfa, real_mul_f64 _ _ hb hb hfb]
  apply Model.roundAt_nonneg
  exact add_nonneg (Model.roundAt_nonneg _ (mul_self_nonneg _))
    (Model.roundAt_nonneg _ (mul_self_nonneg _))

/-! ## Rounding error of the product -/

/-- `2u + u²` is at most `γ₂ = 2u/(1 - 2u)`, binary64's `u`. -/
theorem twoU_add_sq_le_gamma2_f64 :
    2 * unitRoundoff_f64 + unitRoundoff_f64 ^ 2 ≤
      2 * unitRoundoff_f64 / (1 - 2 * unitRoundoff_f64) := by
  have h0 : 0 ≤ unitRoundoff_f64 := by rw [unitRoundoff_f64_eq]; positivity
  have h1 := unitRoundoff_f64_le
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- Both operands of a finite sum are finite. -/
theorem isFinite_of_add_f64 (x y : Float) (h : (x + y).isFinite = true) :
    x.isFinite = true ∧ y.isFinite = true := by
  constructor <;> by_contra hc <;>
  · have := isFinite_add_eq_false_f64 x y (by simp_all)
    simp_all

/-- Both operands of a finite difference are finite. -/
theorem isFinite_of_sub_f64 (x y : Float) (h : (x - y).isFinite = true) :
    x.isFinite = true ∧ y.isFinite = true := by
  constructor <;> by_contra hc <;>
  · have := isFinite_sub_eq_false_f64 x y (by simp_all)
    simp_all

/-- The dividend of a finite quotient is finite. -/
theorem isFinite_of_div_f64 (x y : Float) (h : (x / y).isFinite = true) : x.isFinite = true := by
  by_contra hc
  have := isFinite_div_eq_false_f64 x y (by simpa using hc)
  simp_all

/-- `x * y + z * w` with three roundings, binary64: within `(2u + u²)·(|X·Y| + |Z·W|) + 4η` of
`X·Y + Z·W`, when the result is finite. -/
theorem sumOfProducts_add_f64 (x y z w : Float) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hz : z.isFinite = true) (hw : w.isFinite = true) (hr : (x * y + z * w).isFinite = true) :
    |real_f64 (x * y + z * w) - (real_f64 x * real_f64 y + real_f64 z * real_f64 w)| ≤
      (2 * unitRoundoff_f64 + unitRoundoff_f64 ^ 2) *
        (|real_f64 x * real_f64 y| + |real_f64 z * real_f64 w|) + 4 * underflowErr_f64 := by
  obtain ⟨h1, h2⟩ := isFinite_of_add_f64 _ _ hr
  exact sumOfProducts_error _ _ _ _ _ _ _ (by rw [unitRoundoff_f64_eq]; positivity)
    (by linarith [unitRoundoff_f64_le]) underflowErr_f64_nonneg
    (abs_real_mul_sub_le_f64 x y hx hy h1) (abs_real_mul_sub_le_f64 z w hz hw h2)
    (abs_real_add_sub_le_f64 _ _ h1 h2 hr)

/-- `x * y - z * w` with three roundings, binary64: within `(2u + u²)·(|X·Y| + |Z·W|) + 4η` of
`X·Y - Z·W`, when the result is finite. -/
theorem sumOfProducts_sub_f64 (x y z w : Float) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hz : z.isFinite = true) (hw : w.isFinite = true) (hr : (x * y - z * w).isFinite = true) :
    |real_f64 (x * y - z * w) - (real_f64 x * real_f64 y - real_f64 z * real_f64 w)| ≤
      (2 * unitRoundoff_f64 + unitRoundoff_f64 ^ 2) *
        (|real_f64 x * real_f64 y| + |real_f64 z * real_f64 w|) + 4 * underflowErr_f64 := by
  obtain ⟨h1, h2⟩ := isFinite_of_sub_f64 _ _ hr
  have hq := abs_real_mul_sub_le_f64 z w hz hw h2
  have hs := abs_real_sub_sub_le_f64 _ _ h1 h2 hr
  have h := sumOfProducts_error unitRoundoff_f64 underflowErr_f64
    (real_f64 x * real_f64 y) (-(real_f64 z * real_f64 w)) (real_f64 (x * y))
    (-real_f64 (z * w)) (real_f64 (x * y - z * w)) (by rw [unitRoundoff_f64_eq]; positivity)
    (by linarith [unitRoundoff_f64_le]) underflowErr_f64_nonneg
    (abs_real_mul_sub_le_f64 x y hx hy h1)
    (by rw [show -real_f64 (z * w) - -(real_f64 z * real_f64 w) =
        -(real_f64 (z * w) - real_f64 z * real_f64 w) by ring, abs_neg, abs_neg]; exact hq)
    (by rw [← sub_eq_add_neg]; exact hs)
  rw [abs_neg, ← sub_eq_add_neg] at h
  exact h

/-- **Rounding error of the real part of a product**, binary64: for finite parts and a finite
real part, `a * c - b * d` is within `(2u + u²)·(|A·C| + |B·D|) + 4η` of `A·C - B·D`. -/
theorem cmul_f64_re_error (z w : ComplexF64) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hc : w.re.isFinite = true) (hd : w.im.isFinite = true)
    (hr : (cmul_f64 z w).re.isFinite = true) :
    |real_f64 (cmul_f64 z w).re -
        (real_f64 z.re * real_f64 w.re - real_f64 z.im * real_f64 w.im)| ≤
      (2 * unitRoundoff_f64 + unitRoundoff_f64 ^ 2) *
        (|real_f64 z.re * real_f64 w.re| + |real_f64 z.im * real_f64 w.im|) +
      4 * underflowErr_f64 :=
  sumOfProducts_sub_f64 _ _ _ _ ha hc hb hd hr

/-- **Rounding error of the imaginary part of a product**, binary64: for finite parts and a
finite imaginary part, `a * d + b * c` is within `(2u + u²)·(|A·D| + |B·C|) + 4η` of
`A·D + B·C`. -/
theorem cmul_f64_im_error (z w : ComplexF64) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hc : w.re.isFinite = true) (hd : w.im.isFinite = true)
    (hr : (cmul_f64 z w).im.isFinite = true) :
    |real_f64 (cmul_f64 z w).im -
        (real_f64 z.re * real_f64 w.im + real_f64 z.im * real_f64 w.re)| ≤
      (2 * unitRoundoff_f64 + unitRoundoff_f64 ^ 2) *
        (|real_f64 z.re * real_f64 w.im| + |real_f64 z.im * real_f64 w.re|) +
      4 * underflowErr_f64 :=
  sumOfProducts_add_f64 _ _ _ _ ha hd hb hc hr

/-! ## Rounding error of the division -/

/-- binary64's unit roundoff is at most `1/32`. -/
theorem unitRoundoff_f64_le_32 : unitRoundoff_f64 ≤ 1 / 32 := by
  rw [unitRoundoff_f64_eq]; norm_num

/-- binary64's underflow error is positive. -/
theorem underflowErr_f64_pos : 0 < underflowErr_f64 := by
  rw [underflowErr_f64_eq]; positivity

/-- One part of the unscaled division, binary64, as a real-number bound: `(x * y ± z * w) / den`
with `den = c * c + d * d`. Shared by the real and the imaginary part. -/
theorem quotient_f64 (num den : Float) (c d : Float) (N P : ℝ)
    (hc : c.isFinite = true) (hd : d.isFinite = true) (hden : den = c * c + d * d)
    (hnum : num.isFinite = true)
    (hn : |real_f64 num - N| ≤ (2 * unitRoundoff_f64 + unitRoundoff_f64 ^ 2) * P +
      4 * underflowErr_f64)
    (hNP : |N| ≤ P)
    (hdf : den.isFinite = true) (hr : (num / den).isFinite = true)
    (hsmall : 4 * underflowErr_f64 ≤
      unitRoundoff_f64 ^ 2 * (real_f64 c * real_f64 c + real_f64 d * real_f64 d)) :
    |real_f64 (num / den) - N / (real_f64 c * real_f64 c + real_f64 d * real_f64 d)| ≤
      6 * unitRoundoff_f64 * (P / (real_f64 c * real_f64 c + real_f64 d * real_f64 d)) +
      5 * underflowErr_f64 / (real_f64 c * real_f64 c + real_f64 d * real_f64 d) +
      underflowErr_f64 := by
  have hu : 0 ≤ unitRoundoff_f64 := by rw [unitRoundoff_f64_eq]; positivity
  have hQ : 0 < real_f64 c * real_f64 c + real_f64 d * real_f64 d := by
    by_contra h
    have := underflowErr_f64_pos
    nlinarith [mul_self_nonneg (real_f64 c), mul_self_nonneg (real_f64 d), sq_nonneg unitRoundoff_f64]
  have hdq := sumOfProducts_add_f64 c c d d hc hc hd hd (hden ▸ hdf)
  rw [abs_mul_self, abs_mul_self] at hdq
  rw [← hden] at hdq
  exact quotient_error _ _ _ _ _ _ _ _ hu unitRoundoff_f64_le_32 underflowErr_f64_nonneg hNP hQ
    hsmall hn hdq (abs_real_div_sub_le_f64 _ _ hnum hdf hr)

/-- **Rounding error of the unscaled division, real part**, binary64. For finite `a`, `b`, `c`,
`d`, a finite computed denominator `c * c + d * d`, a finite real part, and
`4η ≤ u²·(C² + D²)` (the denominator is not tiny): the real part
`(a * c + b * d) / (c * c + d * d)` is within `6u·P/Q + 5η/Q + η` of `(A·C + B·D)/Q`, with
`Q = C² + D²` and `P = |A·C| + |B·D|`. -/
theorem cdivUnscaled_f64_re_error (a b c d : Float) (ha : a.isFinite = true)
    (hb : b.isFinite = true) (hc : c.isFinite = true) (hd : d.isFinite = true)
    (hden : (c * c + d * d).isFinite = true) (hr : (cdivUnscaled_f64 a b c d).re.isFinite = true)
    (hsmall : 4 * underflowErr_f64 ≤
      unitRoundoff_f64 ^ 2 * (real_f64 c * real_f64 c + real_f64 d * real_f64 d)) :
    |real_f64 (cdivUnscaled_f64 a b c d).re -
        (real_f64 a * real_f64 c + real_f64 b * real_f64 d) /
          (real_f64 c * real_f64 c + real_f64 d * real_f64 d)| ≤
      6 * unitRoundoff_f64 * ((|real_f64 a * real_f64 c| + |real_f64 b * real_f64 d|) /
          (real_f64 c * real_f64 c + real_f64 d * real_f64 d)) +
        5 * underflowErr_f64 / (real_f64 c * real_f64 c + real_f64 d * real_f64 d) +
        underflowErr_f64 := by
  have hnum := isFinite_of_div_f64 _ _ hr
  exact quotient_f64 (a * c + b * d) (c * c + d * d) c d _ _ hc hd rfl hnum
    (sumOfProducts_add_f64 a c b d ha hc hb hd hnum) (abs_add_le _ _) hden hr hsmall

/-- **Rounding error of the unscaled division, imaginary part**, binary64. Under the same
conditions, with a finite imaginary part: `(b * c - a * d) / (c * c + d * d)` is within
`6u·P/Q + 5η/Q + η` of `(B·C - A·D)/Q`, with `P = |B·C| + |A·D|`. -/
theorem cdivUnscaled_f64_im_error (a b c d : Float) (ha : a.isFinite = true)
    (hb : b.isFinite = true) (hc : c.isFinite = true) (hd : d.isFinite = true)
    (hden : (c * c + d * d).isFinite = true) (hr : (cdivUnscaled_f64 a b c d).im.isFinite = true)
    (hsmall : 4 * underflowErr_f64 ≤
      unitRoundoff_f64 ^ 2 * (real_f64 c * real_f64 c + real_f64 d * real_f64 d)) :
    |real_f64 (cdivUnscaled_f64 a b c d).im -
        (real_f64 b * real_f64 c - real_f64 a * real_f64 d) /
          (real_f64 c * real_f64 c + real_f64 d * real_f64 d)| ≤
      6 * unitRoundoff_f64 * ((|real_f64 b * real_f64 c| + |real_f64 a * real_f64 d|) /
          (real_f64 c * real_f64 c + real_f64 d * real_f64 d)) +
        5 * underflowErr_f64 / (real_f64 c * real_f64 c + real_f64 d * real_f64 d) +
        underflowErr_f64 := by
  have hnum := isFinite_of_div_f64 _ _ hr
  exact quotient_f64 (b * c - a * d) (c * c + d * d) c d _ _ hc hd rfl hnum
    (sumOfProducts_sub_f64 b c a d hb hc ha hd hnum) (abs_sub _ _) hden hr hsmall

/-! ## The division with scaling -/

/-- **Which branch the division takes**, binary64: when `c` and `d` are finite and not both of
value 0, `cdiv_f64` scales the divisor by `scalbn(·, n)` with `n = divShift_f64 w`. -/
theorem cdiv_f64_eq_scaled (z w : ComplexF64) (hc : w.re.isFinite = true)
    (hd : w.im.isFinite = true) (h0 : real_f64 w.re ≠ 0 ∨ real_f64 w.im ≠ 0) :
    cdiv_f64 z w = cdivScaled_f64 (divShift_f64 w) z w := by
  have hb : (w.re != zero_f64 || w.im != zero_f64) = true := by
    rcases h0 with h | h
    · rw [bne_zero_f64 _ hc h, Bool.true_or]
    · rw [bne_zero_f64 _ hd h, Bool.or_true]
  unfold cdiv_f64
  rw [hc, hd, hb]
  rfl

/-- The hypothesis that libm's `scalbn(x, n)`, an unknown function in the model, gives a finite
result whose value is exactly `x`'s value times `2^n`. (IEEE 754's `scaleB` does, unless the
result overflows or is rounded below the normal range; that libm's `scalbn` does is not proved
here.) -/
def ScalesExactly_f64 (x : Float) (n : Std.I32) : Prop :=
  (libm.scalbnModel_f64 x n).isFinite = true ∧
    real_f64 (libm.scalbnModel_f64 x n) = real_f64 x * (2 : ℝ) ^ n.val

/-- **Rounding error of the division, real part**, binary64, for any shift `n` (in the code,
`n = divShift_f64 w`). Let `a`, `b` be finite, `s = 2^n`, and `cₛ`, `dₛ` the results of
`scalbn(c, n)`, `scalbn(d, n)`. Suppose `scalbn` scales exactly where the division calls it
(`ScalesExactly_f64` for `c`, `d` and the real part `q` of the unscaled quotient of `a + ib` by
`cₛ + idₛ`), the computed `cₛ * cₛ + dₛ * dₛ` and `q` are finite, and
`4η ≤ u²·Q'` with `Q' = (C·s)² + (D·s)²`. Then the real part of `cdivScaled_f64 n z w` is finite and
within `6u·(|A·C| + |B·D|)/(C² + D²) + s·(5η/Q' + η)` of `(A·C + B·D)/(C² + D²)`. -/
theorem cdivScaled_f64_re_error (n : Std.I32) (z w : ComplexF64) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hcs : ScalesExactly_f64 w.re n) (hds : ScalesExactly_f64 w.im n)
    (hden : (libm.scalbnModel_f64 w.re n * libm.scalbnModel_f64 w.re n +
      libm.scalbnModel_f64 w.im n * libm.scalbnModel_f64 w.im n).isFinite = true)
    (hq : (cdivUnscaled_f64 z.re z.im (libm.scalbnModel_f64 w.re n)
      (libm.scalbnModel_f64 w.im n)).re.isFinite = true)
    (hqs : ScalesExactly_f64 (cdivUnscaled_f64 z.re z.im (libm.scalbnModel_f64 w.re n)
      (libm.scalbnModel_f64 w.im n)).re n)
    (hsmall : 4 * underflowErr_f64 ≤ unitRoundoff_f64 ^ 2 *
      ((real_f64 w.re * (2 : ℝ) ^ n.val) * (real_f64 w.re * (2 : ℝ) ^ n.val) +
        (real_f64 w.im * (2 : ℝ) ^ n.val) * (real_f64 w.im * (2 : ℝ) ^ n.val))) :
    (cdivScaled_f64 n z w).re.isFinite = true ∧
    |real_f64 (cdivScaled_f64 n z w).re -
        (real_f64 z.re * real_f64 w.re + real_f64 z.im * real_f64 w.im) /
          (real_f64 w.re * real_f64 w.re + real_f64 w.im * real_f64 w.im)| ≤
      6 * unitRoundoff_f64 * ((|real_f64 z.re * real_f64 w.re| +
          |real_f64 z.im * real_f64 w.im|) /
          (real_f64 w.re * real_f64 w.re + real_f64 w.im * real_f64 w.im)) +
        (2 : ℝ) ^ n.val * (5 * underflowErr_f64 /
          ((real_f64 w.re * (2 : ℝ) ^ n.val) * (real_f64 w.re * (2 : ℝ) ^ n.val) +
            (real_f64 w.im * (2 : ℝ) ^ n.val) * (real_f64 w.im * (2 : ℝ) ^ n.val)) +
          underflowErr_f64) := by
  refine ⟨hqs.1, ?_⟩
  have hs : (0 : ℝ) < (2 : ℝ) ^ n.val := zpow_pos (by norm_num) _
  have hcore := cdivUnscaled_f64_re_error z.re z.im _ _ ha hb hcs.1 hds.1 hden hq
    (by rw [hcs.2, hds.2]; exact hsmall)
  rw [hcs.2, hds.2] at hcore
  have hQs : 0 < (real_f64 w.re * (2 : ℝ) ^ n.val) * (real_f64 w.re * (2 : ℝ) ^ n.val) +
      (real_f64 w.im * (2 : ℝ) ^ n.val) * (real_f64 w.im * (2 : ℝ) ^ n.val) := by
    by_contra h
    have := underflowErr_f64_pos
    nlinarith [sq_nonneg unitRoundoff_f64]
  have h := scaled_error _ _ _ _ _ _ _ _ hs hQs hcore
  change |real_f64 (libm.scalbnModel_f64 _ n) - _| ≤ _
  rw [hqs.2]
  exact h

/-- **Rounding error of the division, imaginary part**, binary64: the same as
`cdivScaled_f64_re_error` for the imaginary part, which is within
`6u·(|B·C| + |A·D|)/(C² + D²) + s·(5η/Q' + η)` of `(B·C - A·D)/(C² + D²)`. -/
theorem cdivScaled_f64_im_error (n : Std.I32) (z w : ComplexF64) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hcs : ScalesExactly_f64 w.re n) (hds : ScalesExactly_f64 w.im n)
    (hden : (libm.scalbnModel_f64 w.re n * libm.scalbnModel_f64 w.re n +
      libm.scalbnModel_f64 w.im n * libm.scalbnModel_f64 w.im n).isFinite = true)
    (hq : (cdivUnscaled_f64 z.re z.im (libm.scalbnModel_f64 w.re n)
      (libm.scalbnModel_f64 w.im n)).im.isFinite = true)
    (hqs : ScalesExactly_f64 (cdivUnscaled_f64 z.re z.im (libm.scalbnModel_f64 w.re n)
      (libm.scalbnModel_f64 w.im n)).im n)
    (hsmall : 4 * underflowErr_f64 ≤ unitRoundoff_f64 ^ 2 *
      ((real_f64 w.re * (2 : ℝ) ^ n.val) * (real_f64 w.re * (2 : ℝ) ^ n.val) +
        (real_f64 w.im * (2 : ℝ) ^ n.val) * (real_f64 w.im * (2 : ℝ) ^ n.val))) :
    (cdivScaled_f64 n z w).im.isFinite = true ∧
    |real_f64 (cdivScaled_f64 n z w).im -
        (real_f64 z.im * real_f64 w.re - real_f64 z.re * real_f64 w.im) /
          (real_f64 w.re * real_f64 w.re + real_f64 w.im * real_f64 w.im)| ≤
      6 * unitRoundoff_f64 * ((|real_f64 z.im * real_f64 w.re| +
          |real_f64 z.re * real_f64 w.im|) /
          (real_f64 w.re * real_f64 w.re + real_f64 w.im * real_f64 w.im)) +
        (2 : ℝ) ^ n.val * (5 * underflowErr_f64 /
          ((real_f64 w.re * (2 : ℝ) ^ n.val) * (real_f64 w.re * (2 : ℝ) ^ n.val) +
            (real_f64 w.im * (2 : ℝ) ^ n.val) * (real_f64 w.im * (2 : ℝ) ^ n.val)) +
          underflowErr_f64) := by
  refine ⟨hqs.1, ?_⟩
  have hs : (0 : ℝ) < (2 : ℝ) ^ n.val := zpow_pos (by norm_num) _
  have hcore := cdivUnscaled_f64_im_error z.re z.im _ _ ha hb hcs.1 hds.1 hden hq
    (by rw [hcs.2, hds.2]; exact hsmall)
  rw [hcs.2, hds.2] at hcore
  have hQs : 0 < (real_f64 w.re * (2 : ℝ) ^ n.val) * (real_f64 w.re * (2 : ℝ) ^ n.val) +
      (real_f64 w.im * (2 : ℝ) ^ n.val) * (real_f64 w.im * (2 : ℝ) ^ n.val) := by
    by_contra h
    have := underflowErr_f64_pos
    nlinarith [sq_nonneg unitRoundoff_f64]
  -- The imaginary part is the real part's formula with `(A, B)` replaced by `(B, -A)`.
  have e1 : ∀ t : ℝ, real_f64 z.im * (real_f64 w.re * t) - real_f64 z.re * (real_f64 w.im * t) =
      real_f64 z.im * (real_f64 w.re * t) + (-real_f64 z.re) * (real_f64 w.im * t) :=
    fun t => by ring
  have e2 : ∀ t : ℝ, |real_f64 z.re * (real_f64 w.im * t)| =
      |(-real_f64 z.re) * (real_f64 w.im * t)| := fun t => by rw [neg_mul, abs_neg]
  rw [e1, e2] at hcore
  have h := scaled_error _ _ _ _ _ _ _ _ hs hQs hcore
  rw [show real_f64 z.im * real_f64 w.re + -real_f64 z.re * real_f64 w.im =
      real_f64 z.im * real_f64 w.re - real_f64 z.re * real_f64 w.im by ring,
    neg_mul, abs_neg] at h
  change |real_f64 (libm.scalbnModel_f64 _ n) - _| ≤ _
  rw [hqs.2]
  exact h

/-- **Rounding error of `div_f64`, real part.** For finite `a`, `b`, `c`, `d` with `c` and `d` not
both of value 0, the division scales by `n = divShift_f64 w` (`cdiv_f64_eq_scaled`), and under
the hypotheses of `cdivScaled_f64_re_error` for that `n`, the real part of `cdiv_f64 z w` is finite
and within `6u·(|A·C| + |B·D|)/(C² + D²) + 2^n·(5η/Q' + η)` of `(A·C + B·D)/(C² + D²)`. -/
theorem cdiv_f64_re_error (z w : ComplexF64) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hc : w.re.isFinite = true) (hd : w.im.isFinite = true)
    (h0 : real_f64 w.re ≠ 0 ∨ real_f64 w.im ≠ 0)
    (hcs : ScalesExactly_f64 w.re (divShift_f64 w))
    (hds : ScalesExactly_f64 w.im (divShift_f64 w))
    (hden : (libm.scalbnModel_f64 w.re (divShift_f64 w) *
        libm.scalbnModel_f64 w.re (divShift_f64 w) +
      libm.scalbnModel_f64 w.im (divShift_f64 w) *
        libm.scalbnModel_f64 w.im (divShift_f64 w)).isFinite = true)
    (hq : (cdivUnscaled_f64 z.re z.im (libm.scalbnModel_f64 w.re (divShift_f64 w))
      (libm.scalbnModel_f64 w.im (divShift_f64 w))).re.isFinite = true)
    (hqs : ScalesExactly_f64 (cdivUnscaled_f64 z.re z.im
      (libm.scalbnModel_f64 w.re (divShift_f64 w))
      (libm.scalbnModel_f64 w.im (divShift_f64 w))).re (divShift_f64 w))
    (hsmall : 4 * underflowErr_f64 ≤ unitRoundoff_f64 ^ 2 *
      ((real_f64 w.re * (2 : ℝ) ^ (divShift_f64 w).val) *
          (real_f64 w.re * (2 : ℝ) ^ (divShift_f64 w).val) +
        (real_f64 w.im * (2 : ℝ) ^ (divShift_f64 w).val) *
          (real_f64 w.im * (2 : ℝ) ^ (divShift_f64 w).val))) :
    (cdiv_f64 z w).re.isFinite = true ∧
    |real_f64 (cdiv_f64 z w).re -
        (real_f64 z.re * real_f64 w.re + real_f64 z.im * real_f64 w.im) /
          (real_f64 w.re * real_f64 w.re + real_f64 w.im * real_f64 w.im)| ≤
      6 * unitRoundoff_f64 * ((|real_f64 z.re * real_f64 w.re| +
          |real_f64 z.im * real_f64 w.im|) /
          (real_f64 w.re * real_f64 w.re + real_f64 w.im * real_f64 w.im)) +
        (2 : ℝ) ^ (divShift_f64 w).val * (5 * underflowErr_f64 /
          ((real_f64 w.re * (2 : ℝ) ^ (divShift_f64 w).val) *
              (real_f64 w.re * (2 : ℝ) ^ (divShift_f64 w).val) +
            (real_f64 w.im * (2 : ℝ) ^ (divShift_f64 w).val) *
              (real_f64 w.im * (2 : ℝ) ^ (divShift_f64 w).val)) +
          underflowErr_f64) := by
  rw [cdiv_f64_eq_scaled z w hc hd h0]
  exact cdivScaled_f64_re_error _ z w ha hb hcs hds hden hq hqs hsmall

/-- **Rounding error of `div_f64`, imaginary part**: the same as `cdiv_f64_re_error` for the
imaginary part, within `6u·(|B·C| + |A·D|)/(C² + D²) + 2^n·(5η/Q' + η)` of
`(B·C - A·D)/(C² + D²)`. -/
theorem cdiv_f64_im_error (z w : ComplexF64) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hc : w.re.isFinite = true) (hd : w.im.isFinite = true)
    (h0 : real_f64 w.re ≠ 0 ∨ real_f64 w.im ≠ 0)
    (hcs : ScalesExactly_f64 w.re (divShift_f64 w))
    (hds : ScalesExactly_f64 w.im (divShift_f64 w))
    (hden : (libm.scalbnModel_f64 w.re (divShift_f64 w) *
        libm.scalbnModel_f64 w.re (divShift_f64 w) +
      libm.scalbnModel_f64 w.im (divShift_f64 w) *
        libm.scalbnModel_f64 w.im (divShift_f64 w)).isFinite = true)
    (hq : (cdivUnscaled_f64 z.re z.im (libm.scalbnModel_f64 w.re (divShift_f64 w))
      (libm.scalbnModel_f64 w.im (divShift_f64 w))).im.isFinite = true)
    (hqs : ScalesExactly_f64 (cdivUnscaled_f64 z.re z.im
      (libm.scalbnModel_f64 w.re (divShift_f64 w))
      (libm.scalbnModel_f64 w.im (divShift_f64 w))).im (divShift_f64 w))
    (hsmall : 4 * underflowErr_f64 ≤ unitRoundoff_f64 ^ 2 *
      ((real_f64 w.re * (2 : ℝ) ^ (divShift_f64 w).val) *
          (real_f64 w.re * (2 : ℝ) ^ (divShift_f64 w).val) +
        (real_f64 w.im * (2 : ℝ) ^ (divShift_f64 w).val) *
          (real_f64 w.im * (2 : ℝ) ^ (divShift_f64 w).val))) :
    (cdiv_f64 z w).im.isFinite = true ∧
    |real_f64 (cdiv_f64 z w).im -
        (real_f64 z.im * real_f64 w.re - real_f64 z.re * real_f64 w.im) /
          (real_f64 w.re * real_f64 w.re + real_f64 w.im * real_f64 w.im)| ≤
      6 * unitRoundoff_f64 * ((|real_f64 z.im * real_f64 w.re| +
          |real_f64 z.re * real_f64 w.im|) /
          (real_f64 w.re * real_f64 w.re + real_f64 w.im * real_f64 w.im)) +
        (2 : ℝ) ^ (divShift_f64 w).val * (5 * underflowErr_f64 /
          ((real_f64 w.re * (2 : ℝ) ^ (divShift_f64 w).val) *
              (real_f64 w.re * (2 : ℝ) ^ (divShift_f64 w).val) +
            (real_f64 w.im * (2 : ℝ) ^ (divShift_f64 w).val) *
              (real_f64 w.im * (2 : ℝ) ^ (divShift_f64 w).val)) +
          underflowErr_f64) := by
  rw [cdiv_f64_eq_scaled z w hc hd h0]
  exact cdivScaled_f64_im_error _ z w ha hb hcs hds hden hq hqs hsmall

end conjure_dsp_lib.complex

end
