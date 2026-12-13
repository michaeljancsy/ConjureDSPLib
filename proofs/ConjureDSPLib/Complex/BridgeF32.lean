module

public import ConjureDSPLib.Complex.SpecF32
public import ConjureDSPLib.Complex.Exact
public import ConjureDSPLib.MidSide.BridgeF32
public import ConjureDSPLib.Delay.InterpInputF32

/-!
# Complex numbers in f32: values and rounding errors

What the binary32 formulas of `SpecF32.lean` give, as real numbers. With `a`, `b`, `c`, `d` the
parts of `z` and `w` and `A`, `B`, `C`, `D` their values, `u = 2^-24` and `η = 2^-150`, this file
proves:

1. `cmul_one_f32`: multiplying a finite `z` by `1 + 0i` gives parts with exactly the values of
   `z`'s parts; each part is bit for bit `z`'s when its value is not zero.
2. `cnormSqr_f32_nonneg`: for finite parts, a finite squared magnitude is at least 0.
3. `cmul_f32_re_error`, `cmul_f32_im_error`: for finite parts and a finite part of the product,
   the real part is within `(2u + u²)·(|A·C| + |B·D|) + 4η` of `A·C - B·D`, and the imaginary
   part within `(2u + u²)·(|A·D| + |B·C|) + 4η` of `A·D + B·C`. (`2u + u²` is at most the
   `γ₂ = 2u/(1 - 2u)` of the usual analysis, `twoU_add_sq_le_gamma2_f32`.)
4. `cdivUnscaled_f32_re_error`, `cdivUnscaled_f32_im_error`: the division without scaling, for
   finite parts, a finite computed denominator and part of the quotient, and
   `4η ≤ u²·(C² + D²)`: each part within `6u·P/Q + 5η/Q + η` of the exact part, with
   `Q = C² + D²` and `P = |A·C| + |B·D|` (real part) or `|B·C| + |A·D|` (imaginary part).
5. `cdiv_f32_eq_scaled`: for finite `c`, `d`, not both of value 0, the division scales the divisor
   (`cdivScaled_f32 (divShift_f32 w)`).
6. `cdivScaled_f32_re_error`, `cdivScaled_f32_im_error`, `cdiv_f32_re_error`,
   `cdiv_f32_im_error`: the division with scaling by `scalbn(·, n)`, under the hypothesis that
   each of the four `scalbn` calls gives a finite result with exactly its argument's value times
   `2^n` (`scalbn` is an unknown function in the model), with the same bound for the parts of the
   quotient except that the underflow term is `2^n·(5η/Q' + η)`, `Q'` the scaled denominator.
7. `mul_one_f32`, `one_mul_f32`: `x * 1.0 = x` and `1.0 * x = x` for every `x`, NaN, infinities
   and signed zeros included (with `unpack_one_f32`, the unpacked form of `1.0`, and
   `one_div_one_f32`, `1.0 / 1.0 = 1.0`).
-/

@[expose] public section

open Aeneas Aeneas.Std
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.complex

/-! ## Constants and zero tests -/

/-- The binary32 number 1 (bits `0x3F800000`). -/
def one_f32 : Float32 := Float32.ofBits 0x3F800000

/-- The constant 1 is finite. -/
theorem one_isFinite_f32 : one_f32.isFinite = true := by decide

/-- The constant `+0` is finite. -/
theorem zero_isFinite_f32 : zero_f32.isFinite = true := by decide

/-- The constant 1 has the value 1. -/
theorem real_f32_one : real_f32 one_f32 = 1 := by
  have h : Model.toDyadic? (toModel (ofFloat32 one_f32 : Binary32)) =
      some ⟨false, 2 ^ 23, -23⟩ := by decide
  unfold real_f32 toReal
  rw [Model.toReal_eq, h]
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  norm_num

/-- The value of a binary32 number is the real value of its unpacked form in Lean's model. -/
theorem real_f32_eq_unpacked (x : Float32) :
    real_f32 x = Model.unpackedToReal x.toModel.unpack := by
  unfold real_f32 toReal
  rw [Model.toReal_eq_unpackedToReal_toModel (by decide), toModel_ofFloat32]
  rfl

/-- The constant `+0` unpacks to the positive zero. -/
theorem unpack_zero_f32 : zero_f32.toModel.unpack = .zero .positive := rfl

/-- The constant `+0` has the value 0. -/
theorem real_f32_zero : real_f32 zero_f32 = 0 := by
  rw [real_f32_eq_unpacked, unpack_zero_f32, Model.unpackedToReal_zero]

/-- A finite binary32 number of nonzero value compares unequal to `+0`. -/
theorem bne_zero_f32 (x : Float32) (hx : x.isFinite = true) (h : real_f32 x ≠ 0) :
    (x != zero_f32) = true := by
  have hz := unpack_zero_f32
  rw [real_f32_eq_unpacked] at h
  simp only [Float32.isFinite, Float32.Model.isFinite] at hx
  change (!(x.toModel.unpack.beq zero_f32.toModel.unpack)) = true
  rw [hz]
  cases hu : x.toModel.unpack with
  | zero s => rw [hu, Model.unpackedToReal_zero] at h; exact absurd rfl h
  | finite s m e hm => cases s <;> rfl
  | _ => simp [hu, Float.Model.UnpackedFloat.isFinite] at hx

/-! ## Multiplying by one -/

/-- Rounding the value of a finite binary32 number gives it back. -/
theorem roundAt_real_f32 (x : Float32) (hx : x.isFinite = true) :
    Model.roundAt FloatFormat.binary32 (real_f32 x) = real_f32 x :=
  Model.roundAt_of_genericFormat _ (mid_side.genericFormat_real_f32 x hx)

/-- `x * 1` is finite with the value of `x`, for finite `x`. -/
theorem mul_one_exact_f32 (x : Float32) (hx : x.isFinite = true) :
    (x * one_f32).isFinite = true ∧ real_f32 (x * one_f32) = real_f32 x := by
  have hb : |real_f32 x * real_f32 one_f32| ≤ maxFinite_f32 := by
    rw [real_f32_one, mul_one]; exact abs_real_le_maxFinite_f32 x hx
  have hf := isFinite_mul_f32 x one_f32 hx one_isFinite_f32 hb
  refine ⟨hf, ?_⟩
  rw [real_mul_f32 x one_f32 hx one_isFinite_f32 hf, real_f32_one, mul_one, roundAt_real_f32 x hx]

/-- `1.0` unpacks to the finite positive value `2^23 · 2^-23`. -/
theorem unpack_one_f32 :
    one_f32.toModel.unpack = .finite .positive (2 ^ 23) (-23) (by decide) := by
  rfl

/-- `1.0 / 1.0 = 1.0` in binary32. -/
theorem one_div_one_f32 : one_f32 / one_f32 = one_f32 := by
  decide

/-- **Multiplying by one changes nothing**, in binary32: `x * 1.0 = x` as Lean floats, for every
`x`, NaN, infinities and both zeros included. -/
theorem mul_one_f32 (x : Float32) : x * one_f32 = x := by
  by_cases hf : x.isFinite = true
  · by_cases h0 : real_f32 x = 0
    · obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f32 x hf h0
      change Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
        one_f32.toModel.unpack)) = x
      apply ofModel_pack_eq_of_unpack_f32
      rw [hs, unpack_one_f32]
      cases s <;> rfl
    · obtain ⟨-, hr⟩ := mul_one_exact_f32 x hf
      exact mid_side.eq_of_real_f32_eq _ _ hr (by rw [hr]; exact h0)
  · have hu : x.toModel.unpack.isFinite = false := by
      simpa [Float32.isFinite, Float32.Model.isFinite] using hf
    change Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
      one_f32.toModel.unpack)) = x
    apply ofModel_pack_eq_of_unpack_f32
    rw [unpack_one_f32]
    cases hx : x.toModel.unpack with
    | infinity s => cases s <;> rfl
    | notANumber => rfl
    | zero s => rw [hx] at hu; simp [Float.Model.UnpackedFloat.isFinite] at hu
    | finite s m e hm => rw [hx] at hu; simp [Float.Model.UnpackedFloat.isFinite] at hu

/-- `1.0 * x = x` in binary32, for every `x`. -/
theorem one_mul_f32 (x : Float32) : one_f32 * x = x := by
  rw [mul_comm_f32]; exact mul_one_f32 x

/-- `x * 0` is finite with the value 0, for finite `x`. -/
theorem mul_zero_exact_f32 (x : Float32) (hx : x.isFinite = true) :
    (x * zero_f32).isFinite = true ∧ real_f32 (x * zero_f32) = 0 := by
  have hb : |real_f32 x * real_f32 zero_f32| ≤ maxFinite_f32 := by
    rw [real_f32_zero, mul_zero, abs_zero, maxFinite_f32_eq]; positivity
  have hf := isFinite_mul_f32 x zero_f32 hx zero_isFinite_f32 hb
  refine ⟨hf, ?_⟩
  rw [real_mul_f32 x zero_f32 hx zero_isFinite_f32 hf, real_f32_zero, mul_zero]
  simp

/-- **Multiplying by one**, in binary32. For finite `z`, both parts of `z · (1 + 0i)` (computed
as `a * 1 - b * 0` and `a * 0 + b * 1`) are finite with exactly the values of `z`'s parts, and
each is `z`'s part itself, bit for bit, when that value is not 0. (When it is 0, the part is a
zero, possibly of the other sign.) -/
theorem cmul_one_f32 (z : ComplexF32) (ha : z.re.isFinite = true) (hb : z.im.isFinite = true) :
    let p := cmul_f32 z { re := one_f32, im := zero_f32 }
    p.re.isFinite = true ∧ real_f32 p.re = real_f32 z.re ∧
      (real_f32 z.re ≠ 0 → p.re = z.re) ∧
    p.im.isFinite = true ∧ real_f32 p.im = real_f32 z.im ∧
      (real_f32 z.im ≠ 0 → p.im = z.im) := by
  intro p
  obtain ⟨ha1, ra1⟩ := mul_one_exact_f32 z.re ha
  obtain ⟨hb0, rb0⟩ := mul_zero_exact_f32 z.im hb
  obtain ⟨ha0, ra0⟩ := mul_zero_exact_f32 z.re ha
  obtain ⟨hb1, rb1⟩ := mul_one_exact_f32 z.im hb
  have hre : p.re.isFinite = true ∧ real_f32 p.re = real_f32 z.re := by
    have hbd : |real_f32 (z.re * one_f32) - real_f32 (z.im * zero_f32)| ≤ maxFinite_f32 := by
      rw [ra1, rb0, sub_zero]; exact abs_real_le_maxFinite_f32 _ ha
    have hf := isFinite_sub_f32 _ _ ha1 hb0 hbd
    refine ⟨hf, ?_⟩
    change real_f32 (z.re * one_f32 - z.im * zero_f32) = _
    rw [real_sub_f32 _ _ ha1 hb0 hf, ra1, rb0, sub_zero, roundAt_real_f32 _ ha]
  have him : p.im.isFinite = true ∧ real_f32 p.im = real_f32 z.im := by
    have hbd : |real_f32 (z.re * zero_f32) + real_f32 (z.im * one_f32)| ≤ maxFinite_f32 := by
      rw [ra0, rb1, zero_add]; exact abs_real_le_maxFinite_f32 _ hb
    have hf := isFinite_add_f32 _ _ ha0 hb1 hbd
    refine ⟨hf, ?_⟩
    change real_f32 (z.re * zero_f32 + z.im * one_f32) = _
    rw [real_add_f32 _ _ ha0 hb1 hf, ra0, rb1, zero_add, roundAt_real_f32 _ hb]
  refine ⟨hre.1, hre.2, fun h => ?_, him.1, him.2, fun h => ?_⟩
  · exact mid_side.eq_of_real_f32_eq _ _ hre.2 (by rw [hre.2]; exact h)
  · exact mid_side.eq_of_real_f32_eq _ _ him.2 (by rw [him.2]; exact h)

/-! ## The squared magnitude -/

/-- **The squared magnitude is not negative**, in binary32: for finite parts, when
`a * a + b * b` is finite, its value is at least 0. -/
theorem cnormSqr_f32_nonneg (z : ComplexF32) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hr : (cnormSqr_f32 z).isFinite = true) :
    0 ≤ real_f32 (cnormSqr_f32 z) := by
  unfold cnormSqr_f32 at hr ⊢
  have hfa : (z.re * z.re).isFinite = true := by
    by_contra h
    have := isFinite_add_eq_false_f32 (z.re * z.re) (z.im * z.im) (Or.inl (by simpa using h))
    rw [this] at hr; exact absurd hr (by simp)
  have hfb : (z.im * z.im).isFinite = true := by
    by_contra h
    have := isFinite_add_eq_false_f32 (z.re * z.re) (z.im * z.im) (Or.inr (by simpa using h))
    rw [this] at hr; exact absurd hr (by simp)
  rw [real_add_f32 _ _ hfa hfb hr, real_mul_f32 _ _ ha ha hfa, real_mul_f32 _ _ hb hb hfb]
  apply Model.roundAt_nonneg
  exact add_nonneg (Model.roundAt_nonneg _ (mul_self_nonneg _))
    (Model.roundAt_nonneg _ (mul_self_nonneg _))

/-! ## Rounding error of the product -/

/-- `2u + u²` is at most `γ₂ = 2u/(1 - 2u)`, binary32's `u`. -/
theorem twoU_add_sq_le_gamma2_f32 :
    2 * unitRoundoff_f32 + unitRoundoff_f32 ^ 2 ≤
      2 * unitRoundoff_f32 / (1 - 2 * unitRoundoff_f32) := by
  have h0 : 0 ≤ unitRoundoff_f32 := by rw [unitRoundoff_f32_eq]; positivity
  have h1 := unitRoundoff_f32_le
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- Both operands of a finite sum are finite. -/
theorem isFinite_of_add_f32 (x y : Float32) (h : (x + y).isFinite = true) :
    x.isFinite = true ∧ y.isFinite = true := by
  constructor <;> by_contra hc <;>
  · have := isFinite_add_eq_false_f32 x y (by simp_all)
    simp_all

/-- Both operands of a finite difference are finite. -/
theorem isFinite_of_sub_f32 (x y : Float32) (h : (x - y).isFinite = true) :
    x.isFinite = true ∧ y.isFinite = true := by
  constructor <;> by_contra hc <;>
  · have := isFinite_sub_eq_false_f32 x y (by simp_all)
    simp_all

/-- The dividend of a finite quotient is finite. -/
theorem isFinite_of_div_f32 (x y : Float32) (h : (x / y).isFinite = true) : x.isFinite = true := by
  by_contra hc
  have := isFinite_div_eq_false_f32 x y (by simpa using hc)
  simp_all

/-- `x * y + z * w` with three roundings, binary32: within `(2u + u²)·(|X·Y| + |Z·W|) + 4η` of
`X·Y + Z·W`, when the result is finite. -/
theorem sumOfProducts_add_f32 (x y z w : Float32) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hz : z.isFinite = true) (hw : w.isFinite = true) (hr : (x * y + z * w).isFinite = true) :
    |real_f32 (x * y + z * w) - (real_f32 x * real_f32 y + real_f32 z * real_f32 w)| ≤
      (2 * unitRoundoff_f32 + unitRoundoff_f32 ^ 2) *
        (|real_f32 x * real_f32 y| + |real_f32 z * real_f32 w|) + 4 * underflowErr_f32 := by
  obtain ⟨h1, h2⟩ := isFinite_of_add_f32 _ _ hr
  exact sumOfProducts_error _ _ _ _ _ _ _ (by rw [unitRoundoff_f32_eq]; positivity)
    (by linarith [unitRoundoff_f32_le]) underflowErr_f32_nonneg
    (abs_real_mul_sub_le_f32 x y hx hy h1) (abs_real_mul_sub_le_f32 z w hz hw h2)
    (abs_real_add_sub_le_f32 _ _ h1 h2 hr)

/-- `x * y - z * w` with three roundings, binary32: within `(2u + u²)·(|X·Y| + |Z·W|) + 4η` of
`X·Y - Z·W`, when the result is finite. -/
theorem sumOfProducts_sub_f32 (x y z w : Float32) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hz : z.isFinite = true) (hw : w.isFinite = true) (hr : (x * y - z * w).isFinite = true) :
    |real_f32 (x * y - z * w) - (real_f32 x * real_f32 y - real_f32 z * real_f32 w)| ≤
      (2 * unitRoundoff_f32 + unitRoundoff_f32 ^ 2) *
        (|real_f32 x * real_f32 y| + |real_f32 z * real_f32 w|) + 4 * underflowErr_f32 := by
  obtain ⟨h1, h2⟩ := isFinite_of_sub_f32 _ _ hr
  have hq := abs_real_mul_sub_le_f32 z w hz hw h2
  have hs := abs_real_sub_sub_le_f32 _ _ h1 h2 hr
  have h := sumOfProducts_error unitRoundoff_f32 underflowErr_f32
    (real_f32 x * real_f32 y) (-(real_f32 z * real_f32 w)) (real_f32 (x * y))
    (-real_f32 (z * w)) (real_f32 (x * y - z * w)) (by rw [unitRoundoff_f32_eq]; positivity)
    (by linarith [unitRoundoff_f32_le]) underflowErr_f32_nonneg
    (abs_real_mul_sub_le_f32 x y hx hy h1)
    (by rw [show -real_f32 (z * w) - -(real_f32 z * real_f32 w) =
        -(real_f32 (z * w) - real_f32 z * real_f32 w) by ring, abs_neg, abs_neg]; exact hq)
    (by rw [← sub_eq_add_neg]; exact hs)
  rw [abs_neg, ← sub_eq_add_neg] at h
  exact h

/-- **Rounding error of the real part of a product**, binary32: for finite parts and a finite
real part, `a * c - b * d` is within `(2u + u²)·(|A·C| + |B·D|) + 4η` of `A·C - B·D`. -/
theorem cmul_f32_re_error (z w : ComplexF32) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hc : w.re.isFinite = true) (hd : w.im.isFinite = true)
    (hr : (cmul_f32 z w).re.isFinite = true) :
    |real_f32 (cmul_f32 z w).re -
        (real_f32 z.re * real_f32 w.re - real_f32 z.im * real_f32 w.im)| ≤
      (2 * unitRoundoff_f32 + unitRoundoff_f32 ^ 2) *
        (|real_f32 z.re * real_f32 w.re| + |real_f32 z.im * real_f32 w.im|) +
      4 * underflowErr_f32 :=
  sumOfProducts_sub_f32 _ _ _ _ ha hc hb hd hr

/-- **Rounding error of the imaginary part of a product**, binary32: for finite parts and a
finite imaginary part, `a * d + b * c` is within `(2u + u²)·(|A·D| + |B·C|) + 4η` of
`A·D + B·C`. -/
theorem cmul_f32_im_error (z w : ComplexF32) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hc : w.re.isFinite = true) (hd : w.im.isFinite = true)
    (hr : (cmul_f32 z w).im.isFinite = true) :
    |real_f32 (cmul_f32 z w).im -
        (real_f32 z.re * real_f32 w.im + real_f32 z.im * real_f32 w.re)| ≤
      (2 * unitRoundoff_f32 + unitRoundoff_f32 ^ 2) *
        (|real_f32 z.re * real_f32 w.im| + |real_f32 z.im * real_f32 w.re|) +
      4 * underflowErr_f32 :=
  sumOfProducts_add_f32 _ _ _ _ ha hd hb hc hr

/-! ## Rounding error of the division -/

/-- binary32's unit roundoff is at most `1/32`. -/
theorem unitRoundoff_f32_le_32 : unitRoundoff_f32 ≤ 1 / 32 := by
  rw [unitRoundoff_f32_eq]; norm_num

/-- binary32's underflow error is positive. -/
theorem underflowErr_f32_pos : 0 < underflowErr_f32 := by
  rw [underflowErr_f32_eq]; positivity

/-- One part of the unscaled division, binary32, as a real-number bound: `(x * y ± z * w) / den`
with `den = c * c + d * d`. Shared by the real and the imaginary part. -/
theorem quotient_f32 (num den : Float32) (c d : Float32) (N P : ℝ)
    (hc : c.isFinite = true) (hd : d.isFinite = true) (hden : den = c * c + d * d)
    (hnum : num.isFinite = true)
    (hn : |real_f32 num - N| ≤ (2 * unitRoundoff_f32 + unitRoundoff_f32 ^ 2) * P +
      4 * underflowErr_f32)
    (hNP : |N| ≤ P)
    (hdf : den.isFinite = true) (hr : (num / den).isFinite = true)
    (hsmall : 4 * underflowErr_f32 ≤
      unitRoundoff_f32 ^ 2 * (real_f32 c * real_f32 c + real_f32 d * real_f32 d)) :
    |real_f32 (num / den) - N / (real_f32 c * real_f32 c + real_f32 d * real_f32 d)| ≤
      6 * unitRoundoff_f32 * (P / (real_f32 c * real_f32 c + real_f32 d * real_f32 d)) +
      5 * underflowErr_f32 / (real_f32 c * real_f32 c + real_f32 d * real_f32 d) +
      underflowErr_f32 := by
  have hu : 0 ≤ unitRoundoff_f32 := by rw [unitRoundoff_f32_eq]; positivity
  have hQ : 0 < real_f32 c * real_f32 c + real_f32 d * real_f32 d := by
    by_contra h
    have := underflowErr_f32_pos
    nlinarith [mul_self_nonneg (real_f32 c), mul_self_nonneg (real_f32 d), sq_nonneg unitRoundoff_f32]
  have hdq := sumOfProducts_add_f32 c c d d hc hc hd hd (hden ▸ hdf)
  rw [abs_mul_self, abs_mul_self] at hdq
  rw [← hden] at hdq
  exact quotient_error _ _ _ _ _ _ _ _ hu unitRoundoff_f32_le_32 underflowErr_f32_nonneg hNP hQ
    hsmall hn hdq (abs_real_div_sub_le_f32 _ _ hnum hdf hr)

/-- **Rounding error of the unscaled division, real part**, binary32. For finite `a`, `b`, `c`,
`d`, a finite computed denominator `c * c + d * d`, a finite real part, and
`4η ≤ u²·(C² + D²)` (the denominator is not tiny): the real part
`(a * c + b * d) / (c * c + d * d)` is within `6u·P/Q + 5η/Q + η` of `(A·C + B·D)/Q`, with
`Q = C² + D²` and `P = |A·C| + |B·D|`. -/
theorem cdivUnscaled_f32_re_error (a b c d : Float32) (ha : a.isFinite = true)
    (hb : b.isFinite = true) (hc : c.isFinite = true) (hd : d.isFinite = true)
    (hden : (c * c + d * d).isFinite = true) (hr : (cdivUnscaled_f32 a b c d).re.isFinite = true)
    (hsmall : 4 * underflowErr_f32 ≤
      unitRoundoff_f32 ^ 2 * (real_f32 c * real_f32 c + real_f32 d * real_f32 d)) :
    |real_f32 (cdivUnscaled_f32 a b c d).re -
        (real_f32 a * real_f32 c + real_f32 b * real_f32 d) /
          (real_f32 c * real_f32 c + real_f32 d * real_f32 d)| ≤
      6 * unitRoundoff_f32 * ((|real_f32 a * real_f32 c| + |real_f32 b * real_f32 d|) /
          (real_f32 c * real_f32 c + real_f32 d * real_f32 d)) +
        5 * underflowErr_f32 / (real_f32 c * real_f32 c + real_f32 d * real_f32 d) +
        underflowErr_f32 := by
  have hnum := isFinite_of_div_f32 _ _ hr
  exact quotient_f32 (a * c + b * d) (c * c + d * d) c d _ _ hc hd rfl hnum
    (sumOfProducts_add_f32 a c b d ha hc hb hd hnum) (abs_add_le _ _) hden hr hsmall

/-- **Rounding error of the unscaled division, imaginary part**, binary32. Under the same
conditions, with a finite imaginary part: `(b * c - a * d) / (c * c + d * d)` is within
`6u·P/Q + 5η/Q + η` of `(B·C - A·D)/Q`, with `P = |B·C| + |A·D|`. -/
theorem cdivUnscaled_f32_im_error (a b c d : Float32) (ha : a.isFinite = true)
    (hb : b.isFinite = true) (hc : c.isFinite = true) (hd : d.isFinite = true)
    (hden : (c * c + d * d).isFinite = true) (hr : (cdivUnscaled_f32 a b c d).im.isFinite = true)
    (hsmall : 4 * underflowErr_f32 ≤
      unitRoundoff_f32 ^ 2 * (real_f32 c * real_f32 c + real_f32 d * real_f32 d)) :
    |real_f32 (cdivUnscaled_f32 a b c d).im -
        (real_f32 b * real_f32 c - real_f32 a * real_f32 d) /
          (real_f32 c * real_f32 c + real_f32 d * real_f32 d)| ≤
      6 * unitRoundoff_f32 * ((|real_f32 b * real_f32 c| + |real_f32 a * real_f32 d|) /
          (real_f32 c * real_f32 c + real_f32 d * real_f32 d)) +
        5 * underflowErr_f32 / (real_f32 c * real_f32 c + real_f32 d * real_f32 d) +
        underflowErr_f32 := by
  have hnum := isFinite_of_div_f32 _ _ hr
  exact quotient_f32 (b * c - a * d) (c * c + d * d) c d _ _ hc hd rfl hnum
    (sumOfProducts_sub_f32 b c a d hb hc ha hd hnum) (abs_sub _ _) hden hr hsmall

/-! ## The division with scaling -/

/-- **Which branch the division takes**, binary32: when `c` and `d` are finite and not both of
value 0, `cdiv_f32` scales the divisor by `scalbn(·, n)` with `n = divShift_f32 w`. -/
theorem cdiv_f32_eq_scaled (z w : ComplexF32) (hc : w.re.isFinite = true)
    (hd : w.im.isFinite = true) (h0 : real_f32 w.re ≠ 0 ∨ real_f32 w.im ≠ 0) :
    cdiv_f32 z w = cdivScaled_f32 (divShift_f32 w) z w := by
  have hb : (w.re != zero_f32 || w.im != zero_f32) = true := by
    rcases h0 with h | h
    · rw [bne_zero_f32 _ hc h, Bool.true_or]
    · rw [bne_zero_f32 _ hd h, Bool.or_true]
  unfold cdiv_f32
  rw [hc, hd, hb]
  rfl

/-- The hypothesis that libm's `scalbn(x, n)`, an unknown function in the model, gives a finite
result whose value is exactly `x`'s value times `2^n`. (IEEE 754's `scaleB` does, unless the
result overflows or is rounded below the normal range; that libm's `scalbn` does is not proved
here.) -/
def ScalesExactly_f32 (x : Float32) (n : Std.I32) : Prop :=
  (libm.scalbnModel_f32 x n).isFinite = true ∧
    real_f32 (libm.scalbnModel_f32 x n) = real_f32 x * (2 : ℝ) ^ n.val

/-- **Rounding error of the division, real part**, binary32, for any shift `n` (in the code,
`n = divShift_f32 w`). Let `a`, `b` be finite, `s = 2^n`, and `cₛ`, `dₛ` the results of
`scalbn(c, n)`, `scalbn(d, n)`. Suppose `scalbn` scales exactly where the division calls it
(`ScalesExactly_f32` for `c`, `d` and the real part `q` of the unscaled quotient of `a + ib` by
`cₛ + idₛ`), the computed `cₛ * cₛ + dₛ * dₛ` and `q` are finite, and
`4η ≤ u²·Q'` with `Q' = (C·s)² + (D·s)²`. Then the real part of `cdivScaled_f32 n z w` is finite and
within `6u·(|A·C| + |B·D|)/(C² + D²) + s·(5η/Q' + η)` of `(A·C + B·D)/(C² + D²)`. -/
theorem cdivScaled_f32_re_error (n : Std.I32) (z w : ComplexF32) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hcs : ScalesExactly_f32 w.re n) (hds : ScalesExactly_f32 w.im n)
    (hden : (libm.scalbnModel_f32 w.re n * libm.scalbnModel_f32 w.re n +
      libm.scalbnModel_f32 w.im n * libm.scalbnModel_f32 w.im n).isFinite = true)
    (hq : (cdivUnscaled_f32 z.re z.im (libm.scalbnModel_f32 w.re n)
      (libm.scalbnModel_f32 w.im n)).re.isFinite = true)
    (hqs : ScalesExactly_f32 (cdivUnscaled_f32 z.re z.im (libm.scalbnModel_f32 w.re n)
      (libm.scalbnModel_f32 w.im n)).re n)
    (hsmall : 4 * underflowErr_f32 ≤ unitRoundoff_f32 ^ 2 *
      ((real_f32 w.re * (2 : ℝ) ^ n.val) * (real_f32 w.re * (2 : ℝ) ^ n.val) +
        (real_f32 w.im * (2 : ℝ) ^ n.val) * (real_f32 w.im * (2 : ℝ) ^ n.val))) :
    (cdivScaled_f32 n z w).re.isFinite = true ∧
    |real_f32 (cdivScaled_f32 n z w).re -
        (real_f32 z.re * real_f32 w.re + real_f32 z.im * real_f32 w.im) /
          (real_f32 w.re * real_f32 w.re + real_f32 w.im * real_f32 w.im)| ≤
      6 * unitRoundoff_f32 * ((|real_f32 z.re * real_f32 w.re| +
          |real_f32 z.im * real_f32 w.im|) /
          (real_f32 w.re * real_f32 w.re + real_f32 w.im * real_f32 w.im)) +
        (2 : ℝ) ^ n.val * (5 * underflowErr_f32 /
          ((real_f32 w.re * (2 : ℝ) ^ n.val) * (real_f32 w.re * (2 : ℝ) ^ n.val) +
            (real_f32 w.im * (2 : ℝ) ^ n.val) * (real_f32 w.im * (2 : ℝ) ^ n.val)) +
          underflowErr_f32) := by
  refine ⟨hqs.1, ?_⟩
  have hs : (0 : ℝ) < (2 : ℝ) ^ n.val := zpow_pos (by norm_num) _
  have hcore := cdivUnscaled_f32_re_error z.re z.im _ _ ha hb hcs.1 hds.1 hden hq
    (by rw [hcs.2, hds.2]; exact hsmall)
  rw [hcs.2, hds.2] at hcore
  have hQs : 0 < (real_f32 w.re * (2 : ℝ) ^ n.val) * (real_f32 w.re * (2 : ℝ) ^ n.val) +
      (real_f32 w.im * (2 : ℝ) ^ n.val) * (real_f32 w.im * (2 : ℝ) ^ n.val) := by
    by_contra h
    have := underflowErr_f32_pos
    nlinarith [sq_nonneg unitRoundoff_f32]
  have h := scaled_error _ _ _ _ _ _ _ _ hs hQs hcore
  change |real_f32 (libm.scalbnModel_f32 _ n) - _| ≤ _
  rw [hqs.2]
  exact h

/-- **Rounding error of the division, imaginary part**, binary32: the same as
`cdivScaled_f32_re_error` for the imaginary part, which is within
`6u·(|B·C| + |A·D|)/(C² + D²) + s·(5η/Q' + η)` of `(B·C - A·D)/(C² + D²)`. -/
theorem cdivScaled_f32_im_error (n : Std.I32) (z w : ComplexF32) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hcs : ScalesExactly_f32 w.re n) (hds : ScalesExactly_f32 w.im n)
    (hden : (libm.scalbnModel_f32 w.re n * libm.scalbnModel_f32 w.re n +
      libm.scalbnModel_f32 w.im n * libm.scalbnModel_f32 w.im n).isFinite = true)
    (hq : (cdivUnscaled_f32 z.re z.im (libm.scalbnModel_f32 w.re n)
      (libm.scalbnModel_f32 w.im n)).im.isFinite = true)
    (hqs : ScalesExactly_f32 (cdivUnscaled_f32 z.re z.im (libm.scalbnModel_f32 w.re n)
      (libm.scalbnModel_f32 w.im n)).im n)
    (hsmall : 4 * underflowErr_f32 ≤ unitRoundoff_f32 ^ 2 *
      ((real_f32 w.re * (2 : ℝ) ^ n.val) * (real_f32 w.re * (2 : ℝ) ^ n.val) +
        (real_f32 w.im * (2 : ℝ) ^ n.val) * (real_f32 w.im * (2 : ℝ) ^ n.val))) :
    (cdivScaled_f32 n z w).im.isFinite = true ∧
    |real_f32 (cdivScaled_f32 n z w).im -
        (real_f32 z.im * real_f32 w.re - real_f32 z.re * real_f32 w.im) /
          (real_f32 w.re * real_f32 w.re + real_f32 w.im * real_f32 w.im)| ≤
      6 * unitRoundoff_f32 * ((|real_f32 z.im * real_f32 w.re| +
          |real_f32 z.re * real_f32 w.im|) /
          (real_f32 w.re * real_f32 w.re + real_f32 w.im * real_f32 w.im)) +
        (2 : ℝ) ^ n.val * (5 * underflowErr_f32 /
          ((real_f32 w.re * (2 : ℝ) ^ n.val) * (real_f32 w.re * (2 : ℝ) ^ n.val) +
            (real_f32 w.im * (2 : ℝ) ^ n.val) * (real_f32 w.im * (2 : ℝ) ^ n.val)) +
          underflowErr_f32) := by
  refine ⟨hqs.1, ?_⟩
  have hs : (0 : ℝ) < (2 : ℝ) ^ n.val := zpow_pos (by norm_num) _
  have hcore := cdivUnscaled_f32_im_error z.re z.im _ _ ha hb hcs.1 hds.1 hden hq
    (by rw [hcs.2, hds.2]; exact hsmall)
  rw [hcs.2, hds.2] at hcore
  have hQs : 0 < (real_f32 w.re * (2 : ℝ) ^ n.val) * (real_f32 w.re * (2 : ℝ) ^ n.val) +
      (real_f32 w.im * (2 : ℝ) ^ n.val) * (real_f32 w.im * (2 : ℝ) ^ n.val) := by
    by_contra h
    have := underflowErr_f32_pos
    nlinarith [sq_nonneg unitRoundoff_f32]
  -- The imaginary part is the real part's formula with `(A, B)` replaced by `(B, -A)`.
  have e1 : ∀ t : ℝ, real_f32 z.im * (real_f32 w.re * t) - real_f32 z.re * (real_f32 w.im * t) =
      real_f32 z.im * (real_f32 w.re * t) + (-real_f32 z.re) * (real_f32 w.im * t) :=
    fun t => by ring
  have e2 : ∀ t : ℝ, |real_f32 z.re * (real_f32 w.im * t)| =
      |(-real_f32 z.re) * (real_f32 w.im * t)| := fun t => by rw [neg_mul, abs_neg]
  rw [e1, e2] at hcore
  have h := scaled_error _ _ _ _ _ _ _ _ hs hQs hcore
  rw [show real_f32 z.im * real_f32 w.re + -real_f32 z.re * real_f32 w.im =
      real_f32 z.im * real_f32 w.re - real_f32 z.re * real_f32 w.im by ring,
    neg_mul, abs_neg] at h
  change |real_f32 (libm.scalbnModel_f32 _ n) - _| ≤ _
  rw [hqs.2]
  exact h

/-- **Rounding error of `div_f32`, real part.** For finite `a`, `b`, `c`, `d` with `c` and `d` not
both of value 0, the division scales by `n = divShift_f32 w` (`cdiv_f32_eq_scaled`), and under
the hypotheses of `cdivScaled_f32_re_error` for that `n`, the real part of `cdiv_f32 z w` is finite
and within `6u·(|A·C| + |B·D|)/(C² + D²) + 2^n·(5η/Q' + η)` of `(A·C + B·D)/(C² + D²)`. -/
theorem cdiv_f32_re_error (z w : ComplexF32) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hc : w.re.isFinite = true) (hd : w.im.isFinite = true)
    (h0 : real_f32 w.re ≠ 0 ∨ real_f32 w.im ≠ 0)
    (hcs : ScalesExactly_f32 w.re (divShift_f32 w))
    (hds : ScalesExactly_f32 w.im (divShift_f32 w))
    (hden : (libm.scalbnModel_f32 w.re (divShift_f32 w) *
        libm.scalbnModel_f32 w.re (divShift_f32 w) +
      libm.scalbnModel_f32 w.im (divShift_f32 w) *
        libm.scalbnModel_f32 w.im (divShift_f32 w)).isFinite = true)
    (hq : (cdivUnscaled_f32 z.re z.im (libm.scalbnModel_f32 w.re (divShift_f32 w))
      (libm.scalbnModel_f32 w.im (divShift_f32 w))).re.isFinite = true)
    (hqs : ScalesExactly_f32 (cdivUnscaled_f32 z.re z.im
      (libm.scalbnModel_f32 w.re (divShift_f32 w))
      (libm.scalbnModel_f32 w.im (divShift_f32 w))).re (divShift_f32 w))
    (hsmall : 4 * underflowErr_f32 ≤ unitRoundoff_f32 ^ 2 *
      ((real_f32 w.re * (2 : ℝ) ^ (divShift_f32 w).val) *
          (real_f32 w.re * (2 : ℝ) ^ (divShift_f32 w).val) +
        (real_f32 w.im * (2 : ℝ) ^ (divShift_f32 w).val) *
          (real_f32 w.im * (2 : ℝ) ^ (divShift_f32 w).val))) :
    (cdiv_f32 z w).re.isFinite = true ∧
    |real_f32 (cdiv_f32 z w).re -
        (real_f32 z.re * real_f32 w.re + real_f32 z.im * real_f32 w.im) /
          (real_f32 w.re * real_f32 w.re + real_f32 w.im * real_f32 w.im)| ≤
      6 * unitRoundoff_f32 * ((|real_f32 z.re * real_f32 w.re| +
          |real_f32 z.im * real_f32 w.im|) /
          (real_f32 w.re * real_f32 w.re + real_f32 w.im * real_f32 w.im)) +
        (2 : ℝ) ^ (divShift_f32 w).val * (5 * underflowErr_f32 /
          ((real_f32 w.re * (2 : ℝ) ^ (divShift_f32 w).val) *
              (real_f32 w.re * (2 : ℝ) ^ (divShift_f32 w).val) +
            (real_f32 w.im * (2 : ℝ) ^ (divShift_f32 w).val) *
              (real_f32 w.im * (2 : ℝ) ^ (divShift_f32 w).val)) +
          underflowErr_f32) := by
  rw [cdiv_f32_eq_scaled z w hc hd h0]
  exact cdivScaled_f32_re_error _ z w ha hb hcs hds hden hq hqs hsmall

/-- **Rounding error of `div_f32`, imaginary part**: the same as `cdiv_f32_re_error` for the
imaginary part, within `6u·(|B·C| + |A·D|)/(C² + D²) + 2^n·(5η/Q' + η)` of
`(B·C - A·D)/(C² + D²)`. -/
theorem cdiv_f32_im_error (z w : ComplexF32) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hc : w.re.isFinite = true) (hd : w.im.isFinite = true)
    (h0 : real_f32 w.re ≠ 0 ∨ real_f32 w.im ≠ 0)
    (hcs : ScalesExactly_f32 w.re (divShift_f32 w))
    (hds : ScalesExactly_f32 w.im (divShift_f32 w))
    (hden : (libm.scalbnModel_f32 w.re (divShift_f32 w) *
        libm.scalbnModel_f32 w.re (divShift_f32 w) +
      libm.scalbnModel_f32 w.im (divShift_f32 w) *
        libm.scalbnModel_f32 w.im (divShift_f32 w)).isFinite = true)
    (hq : (cdivUnscaled_f32 z.re z.im (libm.scalbnModel_f32 w.re (divShift_f32 w))
      (libm.scalbnModel_f32 w.im (divShift_f32 w))).im.isFinite = true)
    (hqs : ScalesExactly_f32 (cdivUnscaled_f32 z.re z.im
      (libm.scalbnModel_f32 w.re (divShift_f32 w))
      (libm.scalbnModel_f32 w.im (divShift_f32 w))).im (divShift_f32 w))
    (hsmall : 4 * underflowErr_f32 ≤ unitRoundoff_f32 ^ 2 *
      ((real_f32 w.re * (2 : ℝ) ^ (divShift_f32 w).val) *
          (real_f32 w.re * (2 : ℝ) ^ (divShift_f32 w).val) +
        (real_f32 w.im * (2 : ℝ) ^ (divShift_f32 w).val) *
          (real_f32 w.im * (2 : ℝ) ^ (divShift_f32 w).val))) :
    (cdiv_f32 z w).im.isFinite = true ∧
    |real_f32 (cdiv_f32 z w).im -
        (real_f32 z.im * real_f32 w.re - real_f32 z.re * real_f32 w.im) /
          (real_f32 w.re * real_f32 w.re + real_f32 w.im * real_f32 w.im)| ≤
      6 * unitRoundoff_f32 * ((|real_f32 z.im * real_f32 w.re| +
          |real_f32 z.re * real_f32 w.im|) /
          (real_f32 w.re * real_f32 w.re + real_f32 w.im * real_f32 w.im)) +
        (2 : ℝ) ^ (divShift_f32 w).val * (5 * underflowErr_f32 /
          ((real_f32 w.re * (2 : ℝ) ^ (divShift_f32 w).val) *
              (real_f32 w.re * (2 : ℝ) ^ (divShift_f32 w).val) +
            (real_f32 w.im * (2 : ℝ) ^ (divShift_f32 w).val) *
              (real_f32 w.im * (2 : ℝ) ^ (divShift_f32 w).val)) +
          underflowErr_f32) := by
  rw [cdiv_f32_eq_scaled z w hc hd h0]
  exact cdivScaled_f32_im_error _ z w ha hb hcs hds hden hq hqs hsmall

end conjure_dsp_lib.complex

end
