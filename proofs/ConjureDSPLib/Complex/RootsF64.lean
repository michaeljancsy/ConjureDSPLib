module

public import ConjureDSPLib.Complex.BridgeF64
public import ConjureDSPLib.Special.Basic

/-!
# Square root and quadratic roots in f64: what the translated Rust does

About `sqrt_f64` and `quad_roots_f64` from `src/complex.rs`, as Aeneas translated them, each
operation in Lean's `Float` (IEEE binary64). libm's `sqrt` and `hypot` are the unknown functions
`libm.sqrtModel_f64` and `libm.hypotModel_f64` (`Code/FunsExternal.lean`). This file proves:

1. `sqrt_f64_eq`, `quad_roots_f64_eq`: each function never fails and returns exactly the formula
   below (`csqrt_f64`, `cquadRoots_f64`), in the code's order and grouping.
2. `cquadRoots_f64_real_im_zero`: for real coefficients (finite real parts, imaginary parts zeros),
   `a.re` of nonzero value, a computed `d` whose real part is finite with a value from 0 to
   `maxFinite/2`, and a finite computed `q.re`, there are two roots, both with an imaginary part
   that is a zero (finite, of value 0), under hypotheses about libm's `sqrt`, `hypot` and `scalbn`
   (`SqrtRounded_f64`, `HypotOfZero_f64`, `ScalbnKeepsZero_f64`, `DividesExactly_f64`). On the way:
   `csqrt_f64_im_zero` (the square root of a number of value from 0 to `maxFinite/2` with a zero
   imaginary part has a zero imaginary part) and `cdiv_f64_im_zero` (a real number divided by a real
   number has a zero imaginary part).
3. Facts about single binary64 numbers: `beq_zero_f64` (comparing with `+0`),
   `isNaN_false_of_beq_zero_f64` and `is_sign_negative_of_beq_zero_f64` (a number equal to `+0` is
   not a NaN, so Rust's `is_sign_negative` returns its sign bit), `mul_zero_f64`, `zero_mul_f64`,
   `add_zero_zero_f64`, `sub_zero_zero_f64`, `zero_div_f64` (zeros stay zeros), `two_eta_le_abs_f64`
   (a nonzero finite number is at least `2η` in size) and `abs_eq_self_f64` (Rust's `abs` of a
   positive number is the number).
4. Facts about the constants: `two_isFinite_f64`, `four_isFinite_f64`, `negHalf_isFinite_f64` (2, 4
   and `-0.5` are finite), `real_two_f64` (2 has the value 2) and `maxFinite_f64_pos` (the largest
   finite value is positive).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.complex

/-! ## The formulas -/

/-- The binary64 number 2 (bits `0x4000000000000000`). -/
def two_f64 : Float := Float.ofBits 4611686018427387904

/-- The binary64 number 4 (bits `0x4010000000000000`). -/
def four_f64 : Float := Float.ofBits 4616189618054758400

/-- The binary64 number `-0.5` (bits `0xBFE0000000000000`). -/
def negHalf_f64 : Float := Float.ofBits 13826050856027422720

/-- The complex number `+0 + i·(+0)`. -/
def czero_f64 : ComplexF64 := { re := zero_f64, im := zero_f64 }

/-- The square root when `x` and `y` are not both zero: with
`t = sqrt((|x| + hypot(x, y)) / 2)`, `(t, y / (2 * t))` when `x >= 0`, else
`(|y| / (2 * t), s)` with `s = -t` when `y < 0`, or `y == 0` and the sign bit of `y` is set,
and `s = t` otherwise (so `+t` for a NaN `y`); libm's `sqrt` and `hypot` are unknown functions. -/
def csqrtMain_f64 (x y : Float) : ComplexF64 :=
  let t := libm.sqrtModel_f64 ((core.f64.abs x + libm.hypotModel_f64 x y) / two_f64)
  if x >= zero_f64 then { re := t, im := y / (two_f64 * t) }
  else
    { re := core.f64.abs y / (two_f64 * t),
      im := if y < zero_f64 then -t
        else if (y == zero_f64 && core.f64.signBit y) = true then -t else t }

/-- The principal square root in binary64: `(+0, y)` when `x == 0` and `y == 0` (IEEE
comparisons), else `csqrtMain_f64 x y`. -/
def csqrt_f64 (w : ComplexF64) : ComplexF64 :=
  if w.re == zero_f64 && w.im == zero_f64 then { re := zero_f64, im := w.im }
  else csqrtMain_f64 w.re w.im

/-- The discriminant `d = b·b - (a·c)·4`, with the complex operations of `SpecF64.lean`. -/
def quadDisc_f64 (a b c : ComplexF64) : ComplexF64 :=
  csub_f64 (cmul_f64 b b) (cscale_f64 (cmul_f64 a c) four_f64)

/-- `t = b + r` when `s = b.re * r.re + b.im * r.im >= 0`, else `b - r`, with `r = csqrt_f64 d`. -/
def quadT_f64 (a b c : ComplexF64) : ComplexF64 :=
  let r := csqrt_f64 (quadDisc_f64 a b c)
  if b.re * r.re + b.im * r.im >= zero_f64 then cadd_f64 b r else csub_f64 b r

/-- `q = t · (-0.5)`, both parts scaled. -/
def quadQ_f64 (a b c : ComplexF64) : ComplexF64 := cscale_f64 (quadT_f64 a b c) negHalf_f64

/-- The roots in binary64. When `a == 0` (both parts compare equal to 0): no root when `b == 0`,
else one root `(-c) / b`. Otherwise two roots, `x1 = q / a` and `x2 = c / q`, or `(+0, +0)` when
`q == 0`. Unused roots are `(+0, +0)`. -/
def cquadRoots_f64 (a b c : ComplexF64) : QuadRootsF64 :=
  if a.re == zero_f64 && a.im == zero_f64 then
    if b.re == zero_f64 && b.im == zero_f64 then
      { count := 0#usize, x1 := czero_f64, x2 := czero_f64 }
    else { count := 1#usize, x1 := cdiv_f64 (cneg_f64 c) b, x2 := czero_f64 }
  else
    let q := quadQ_f64 a b c
    { count := 2#usize, x1 := cdiv_f64 q a,
      x2 := if q.re == zero_f64 && q.im == zero_f64 then czero_f64 else cdiv_f64 c q }

/-! ## What the translated code computes -/

/-- A number that compares equal to `+0` is not a NaN. -/
theorem isNaN_false_of_beq_zero_f64 (y : Float) (h : (y == zero_f64) = true) :
    y.isNaN = false := by
  change y.toModel.unpack.beq zero_f64.toModel.unpack = true at h
  rw [unpack_zero_f64] at h
  unfold Float.isNaN
  cases hu : y.toModel.unpack <;>
    simp only [Float.Model.isNaN, hu, Float.Model.UnpackedFloat.isNaN]
  rw [hu] at h
  exact absurd h (by decide)

/-- For a number that compares equal to `+0`, Rust's `is_sign_negative` returns its sign bit. -/
theorem is_sign_negative_of_beq_zero_f64 (y : Float) (h : (y == zero_f64) = true) :
    core.f64.is_sign_negative y = ok (core.f64.signBit y) := by
  simp [core.f64.is_sign_negative, isNaN_false_of_beq_zero_f64 y h]

/-- The Rust square root is exactly `csqrt_f64`, and cannot fail (with libm's `sqrt` and `hypot`
modelled as unknown functions that always return). -/
theorem sqrt_f64_eq (w : ComplexF64) : sqrt_f64 w = ok (csqrt_f64 w) := by
  unfold sqrt_f64 csqrt_f64 csqrtMain_f64
  by_cases h4 : w.im < zero_f64 <;>
    cases h1 : (w.re == zero_f64) <;> cases h2 : (w.im == zero_f64) <;>
    cases h3 : (w.re >= zero_f64 : Bool) <;>
    simp_all [lift, zero_f64, two_f64, libm.math.hypot.hypot, libm.math.sqrt.sqrt,
      is_sign_negative_of_beq_zero_f64] <;>
    first
    | exact ⟨rfl, rfl⟩
    | (by_cases h5 : core.f64.signBit w.im = true <;>
        simp only [h5, ↓reduceIte, Bool.false_eq_true] <;> rfl)

/-- The Rust roots are exactly `cquadRoots_f64`, and cannot fail. -/
theorem quad_roots_f64_eq (a b c : ComplexF64) :
    quad_roots_f64 a b c = ok (cquadRoots_f64 a b c) := by
  unfold quad_roots_f64 cquadRoots_f64 quadQ_f64 quadT_f64 quadDisc_f64
  simp only [mul_f64_eq, scale_f64_eq, sub_f64_eq, sqrt_f64_eq, neg_f64_eq, add_f64_eq,
    div_f64_eq, bind_ok,
    show ∀ x y z w : Float, Float.add (Float.mul x y) (Float.mul z w) = x * y + z * w from
      fun _ _ _ _ => rfl]
  cases h1 : (a.re == zero_f64) <;> cases h2 : (a.im == zero_f64) <;>
    cases h3 : (b.re == zero_f64) <;> cases h4 : (b.im == zero_f64) <;>
    simp_all [zero_f64, four_f64, negHalf_f64, czero_f64] <;>
    split_ifs <;> simp_all

/-! ## Hypotheses about libm -/

/-- The hypothesis that libm's `sqrt` is correctly rounded on finite numbers of value at least
0: it returns a finite number whose value is `√x` rounded to nearest. (IEEE 754 requires this of
its square root; that libm's `sqrt` does it is not proved here.) -/
def SqrtRounded_f64 : Prop :=
  ∀ x : Float, x.isFinite = true → 0 ≤ real_f64 x →
    (libm.sqrtModel_f64 x).isFinite = true ∧
      real_f64 (libm.sqrtModel_f64 x) = Model.roundAt FloatFormat.binary64 (Real.sqrt (real_f64 x))

/-- The hypothesis that libm's `hypot(x, y)`, for finite `x` and a zero `y`, returns a finite
number of value `|x|`. (Not proved here.) -/
def HypotOfZero_f64 : Prop :=
  ∀ x y : Float, x.isFinite = true → y.isFinite = true → real_f64 y = 0 →
    (libm.hypotModel_f64 x y).isFinite = true ∧ real_f64 (libm.hypotModel_f64 x y) = |real_f64 x|

/-- The hypothesis that libm's `scalbn(x, n)`, for a zero `x`, returns a zero (finite, of value
0), for every `n`. (Not proved here.) -/
def ScalbnKeepsZero_f64 : Prop :=
  ∀ (x : Float) (n : Std.I32), x.isFinite = true → real_f64 x = 0 →
    (libm.scalbnModel_f64 x n).isFinite = true ∧ real_f64 (libm.scalbnModel_f64 x n) = 0

/-- The hypothesis that `div_f64`'s scaling of the divisor `w` works: with `n = divShift_f64 w`,
`c' = scalbn(c, n)` and `d' = scalbn(d, n)`, `ScalesExactly_f64 c n`, the computed
`c' * c' + d' * d'` is finite, and `4η ≤ u²·(C'² + D'²)` (`C'`, `D'` the values of `c'`, `d'`). -/
def DividesExactly_f64 (w : ComplexF64) : Prop :=
  ScalesExactly_f64 w.re (divShift_f64 w) ∧
    (libm.scalbnModel_f64 w.re (divShift_f64 w) * libm.scalbnModel_f64 w.re (divShift_f64 w) +
      libm.scalbnModel_f64 w.im (divShift_f64 w) *
        libm.scalbnModel_f64 w.im (divShift_f64 w)).isFinite = true ∧
    4 * underflowErr_f64 ≤ unitRoundoff_f64 ^ 2 *
      (real_f64 (libm.scalbnModel_f64 w.re (divShift_f64 w)) *
          real_f64 (libm.scalbnModel_f64 w.re (divShift_f64 w)) +
        real_f64 (libm.scalbnModel_f64 w.im (divShift_f64 w)) *
          real_f64 (libm.scalbnModel_f64 w.im (divShift_f64 w)))

/-! ## Zeros -/

/-- The constant 2 is finite. -/
theorem two_isFinite_f64 : two_f64.isFinite = true := by decide

/-- The constant 4 is finite. -/
theorem four_isFinite_f64 : four_f64.isFinite = true := by decide

/-- The constant `-0.5` is finite. -/
theorem negHalf_isFinite_f64 : negHalf_f64.isFinite = true := by decide

/-- The constant 2 has the value 2. -/
theorem real_two_f64 : real_f64 two_f64 = 2 := by
  rw [special.real_f64_of_unpack (m := 2 ^ 52) (e := -51) (h := by norm_num) rfl]; norm_num

/-- The largest finite value is positive. -/
theorem maxFinite_f64_pos : 0 < maxFinite_f64 := by
  rw [maxFinite_f64_eq]; positivity

/-- A finite number of value 0 compares equal to `+0`. -/
theorem beq_zero_f64 (x : Float) (hx : x.isFinite = true) (h : real_f64 x = 0) :
    (x == zero_f64) = true := by
  obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f64 x hx h
  change x.toModel.unpack.beq zero_f64.toModel.unpack = true
  rw [hs, unpack_zero_f64]
  cases s <;> rfl

/-- `x * y` is a zero (finite, of value 0) when `x` is finite and `y` a zero. -/
theorem mul_zero_f64 (x y : Float) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (h0 : real_f64 y = 0) : (x * y).isFinite = true ∧ real_f64 (x * y) = 0 := by
  have hf := isFinite_mul_f64 x y hx hy (by rw [h0, mul_zero, abs_zero]; exact maxFinite_f64_pos.le)
  refine ⟨hf, ?_⟩
  rw [real_mul_f64 x y hx hy hf, h0, mul_zero]
  simp

/-- `y * x` is a zero when `y` is a zero and `x` is finite. -/
theorem zero_mul_f64 (y x : Float) (hy : y.isFinite = true) (h0 : real_f64 y = 0)
    (hx : x.isFinite = true) : (y * x).isFinite = true ∧ real_f64 (y * x) = 0 := by
  rw [mul_comm_f64]; exact mul_zero_f64 x y hx hy h0

/-- The sum of two zeros is a zero. -/
theorem add_zero_zero_f64 (x y : Float) (hx : x.isFinite = true) (hx0 : real_f64 x = 0)
    (hy : y.isFinite = true) (hy0 : real_f64 y = 0) :
    (x + y).isFinite = true ∧ real_f64 (x + y) = 0 := by
  have hf := isFinite_add_f64 x y hx hy
    (by rw [hx0, hy0, add_zero, abs_zero]; exact maxFinite_f64_pos.le)
  refine ⟨hf, ?_⟩
  rw [real_add_f64 x y hx hy hf, hx0, hy0, add_zero]
  simp

/-- The difference of two zeros is a zero. -/
theorem sub_zero_zero_f64 (x y : Float) (hx : x.isFinite = true) (hx0 : real_f64 x = 0)
    (hy : y.isFinite = true) (hy0 : real_f64 y = 0) :
    (x - y).isFinite = true ∧ real_f64 (x - y) = 0 := by
  have hf := isFinite_sub_f64 x y hx hy
    (by rw [hx0, hy0, sub_zero, abs_zero]; exact maxFinite_f64_pos.le)
  refine ⟨hf, ?_⟩
  rw [real_sub_f64 x y hx hy hf, hx0, hy0, sub_zero]
  simp

/-- A zero divided by a finite number of nonzero value is a zero. -/
theorem zero_div_f64 (x y : Float) (hx : x.isFinite = true) (hx0 : real_f64 x = 0)
    (hy : y.isFinite = true) (hy0 : real_f64 y ≠ 0) :
    (x / y).isFinite = true ∧ real_f64 (x / y) = 0 := by
  have hf := isFinite_div_f64 x y hx hy hy0
    (by rw [hx0, zero_div, abs_zero]; exact maxFinite_f64_pos.le)
  refine ⟨hf, ?_⟩
  rw [real_div_f64 x y hx hy hf, hx0, zero_div]
  simp

/-- A finite number of nonzero value is at least `2η` (the smallest subnormal) in size. -/
theorem two_eta_le_abs_f64 (x : Float) (hx : x.isFinite = true) (h0 : real_f64 x ≠ 0) :
    2 * underflowErr_f64 ≤ |real_f64 x| := by
  have h := Model.bpow_minSubnormalExponent_le_abs_toReal (isFinite_ofFloat x hx) h0
  exact (Model.two_mul_underflowErrorAt FloatFormat.binary64).trans_le h

/-- Rust's `abs` of a finite number of positive value is the number itself. -/
theorem abs_eq_self_f64 (x : Float) (hx : x.isFinite = true) (h : 0 < real_f64 x) :
    core.f64.abs x = x := by
  have hfm : x.toModel.unpack.isFinite = true := by
    simpa only [Float.isFinite, Float.Model.isFinite] using hx
  rw [real_f64_eq_unpacked] at h
  change Float.ofModel (Float.Model.pack x.toModel.unpack.abs) = x
  apply ofModel_pack_eq_of_unpack_f64
  cases hu : x.toModel.unpack with
  | zero s => rw [hu, Model.unpackedToReal_zero] at h; exact absurd h (lt_irrefl 0)
  | finite s m e hm =>
    cases s with
    | positive => rfl
    | negative =>
      rw [hu] at h
      exact absurd h (not_lt.mpr (special.unpackedToReal_finite_neg m e hm).le)
  | _ => rw [hu] at hfm; simp [Float.Model.UnpackedFloat.isFinite] at hfm

/-! ## The square root of a real number -/

/-- **The square root of a number at least 0 has imaginary part `±0`**, binary64. For finite `x`
of value `X` with `0 ≤ X ≤ maxFinite/2` and a zero `y`, the imaginary part of `csqrt_f64 (x, y)`
is a zero (finite, of value 0), given `SqrtRounded_f64` and `HypotOfZero_f64`. -/
theorem csqrt_f64_im_zero (w : ComplexF64) (hx : w.re.isFinite = true)
    (hX : 0 ≤ real_f64 w.re) (hXm : 2 * real_f64 w.re ≤ maxFinite_f64)
    (hy : w.im.isFinite = true) (hy0 : real_f64 w.im = 0)
    (hsqrt : SqrtRounded_f64) (hhyp : HypotOfZero_f64) :
    (csqrt_f64 w).im.isFinite = true ∧ real_f64 (csqrt_f64 w).im = 0 := by
  unfold csqrt_f64
  rcases hX.lt_or_eq with hpos | hzero
  · rw [show (w.re == zero_f64) = false by simpa [bne] using bne_zero_f64 _ hx hpos.ne',
      Bool.false_and]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold csqrtMain_f64
    have hge : w.re >= zero_f64 := by
      change zero_f64 ≤ w.re
      rw [special.le_iff_real_f64 _ _ zero_isFinite_f64 hx (by rw [real_f64_zero]) hX,
        real_f64_zero]
      exact hX
    simp only [hge, ↓reduceIte]
    rw [abs_eq_self_f64 _ hx hpos]
    obtain ⟨hhf, hhv⟩ := hhyp w.re w.im hx hy hy0
    rw [abs_of_pos hpos] at hhv
    have hu := unitRoundoff_f64_eq
    have hη := underflowErr_f64_eq
    have hηX := two_eta_le_abs_f64 _ hx hpos.ne'
    rw [abs_of_pos hpos] at hηX
    -- `s = x + hypot(x, y)`: finite, value `roundAt(2X)`, more than `2η`.
    have hsf : (w.re + libm.hypotModel_f64 w.re w.im).isFinite = true :=
      isFinite_add_f64 _ _ hx hhf (by rw [hhv, abs_of_nonneg (by linarith)]; linarith)
    have hsv := real_add_f64 _ _ hx hhf hsf
    rw [hhv] at hsv
    have hserr := Model.abs_roundAt_sub_le_unitRoundoffAt FloatFormat.binary64
      (real_f64 w.re + real_f64 w.re)
    rw [← hsv] at hserr
    have hs2 : 2 * underflowErr_f64 < real_f64 (w.re + libm.hypotModel_f64 w.re w.im) := by
      rw [show |real_f64 w.re + real_f64 w.re| = real_f64 w.re + real_f64 w.re from
        abs_of_pos (by linarith)] at hserr
      have := (abs_le.mp hserr).1
      change -(unitRoundoff_f64 * _ + underflowErr_f64) ≤ _ at this
      have hu16 : unitRoundoff_f64 ≤ 1 / 16 := unitRoundoff_f64_le
      have hu0 : 0 ≤ unitRoundoff_f64 := by rw [hu]; positivity
      have hη0 := underflowErr_f64_pos
      nlinarith [mul_le_mul_of_nonneg_right hu16
        (show 0 ≤ real_f64 w.re + real_f64 w.re by linarith)]
    -- `a = s / 2`: finite, positive.
    have h2f := two_isFinite_f64
    have haf : ((w.re + libm.hypotModel_f64 w.re w.im) / two_f64).isFinite = true := by
      apply isFinite_div_f64 _ _ hsf h2f (by rw [real_two_f64]; norm_num)
      rw [real_two_f64, abs_div, abs_two]
      have := abs_real_le_maxFinite_f64 _ hsf
      linarith [abs_nonneg (real_f64 (w.re + libm.hypotModel_f64 w.re w.im))]
    have hav := real_div_f64 _ _ hsf h2f haf
    rw [real_two_f64] at hav
    have hapos : 0 < real_f64 ((w.re + libm.hypotModel_f64 w.re w.im) / two_f64) := by
      rw [hav]
      apply Model.roundAt_pos
      change underflowErr_f64 < _
      linarith
    -- `t = sqrt(a)`: finite, positive, at most `4·2^512`.
    obtain ⟨htf, htv⟩ := hsqrt _ haf hapos.le
    set a := (w.re + libm.hypotModel_f64 w.re w.im) / two_f64 with ha_def
    set t := libm.sqrtModel_f64 a with ht_def
    have haη := two_eta_le_abs_f64 _ haf hapos.ne'
    rw [abs_of_pos hapos] at haη
    have hamax := abs_real_le_maxFinite_f64 _ haf
    rw [abs_of_pos hapos, maxFinite_f64_eq] at hamax
    have hsqrt_le : Real.sqrt (real_f64 a) ≤ 2 ^ 512 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc real_f64 a ≤ (2 ^ 53 - 1) * 2 ^ 971 := hamax
        _ ≤ 2 ^ 53 * 2 ^ 971 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = ((2 : ℝ) ^ 512) ^ 2 := by rw [← pow_add, ← pow_mul]
    have hsqrt_ge : underflowErr_f64 < Real.sqrt (real_f64 a) := by
      have h4 : underflowErr_f64 < 1 / 4 :=
        lt_of_le_of_lt underflowErr_f64_le (by norm_num)
      have h0 := underflowErr_f64_pos
      have hs : Real.sqrt (real_f64 a) ^ 2 = real_f64 a := Real.sq_sqrt hapos.le
      have hs0 := Real.sqrt_nonneg (real_f64 a)
      by_contra hn
      push Not at hn
      nlinarith [mul_le_mul hn hn hs0 h0.le]
    have htpos : 0 < real_f64 t := by rw [htv]; exact Model.roundAt_pos _ hsqrt_ge
    have hterr := Model.abs_roundAt_sub_le_unitRoundoffAt FloatFormat.binary64
      (Real.sqrt (real_f64 a))
    rw [← htv, abs_of_nonneg (Real.sqrt_nonneg _)] at hterr
    have htle : real_f64 t ≤ 4 * 2 ^ 512 := by
      have := (abs_le.mp hterr).2
      change _ ≤ unitRoundoff_f64 * _ + underflowErr_f64 at this
      have hu1 : unitRoundoff_f64 ≤ 1 := by rw [hu]; norm_num
      have hu0 : 0 ≤ unitRoundoff_f64 := by rw [hu]; positivity
      have hη1 : underflowErr_f64 ≤ 1 := underflowErr_f64_le.trans (by norm_num)
      have h1 : (1 : ℝ) ≤ 2 ^ 512 := one_le_pow₀ (by norm_num)
      have hus : unitRoundoff_f64 * Real.sqrt (real_f64 a) ≤ 1 * 2 ^ 512 :=
        mul_le_mul hu1 hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
      calc real_f64 t ≤ Real.sqrt (real_f64 a) +
            (unitRoundoff_f64 * Real.sqrt (real_f64 a) + underflowErr_f64) := by
            linarith only [this]
        _ ≤ 2 ^ 512 + (1 * 2 ^ 512 + 1) := add_le_add hsqrt_le (add_le_add hus hη1)
        _ ≤ 4 * 2 ^ 512 := by generalize (2 : ℝ) ^ 512 = M at h1 ⊢; linarith only [h1]
    -- `2 * t`: finite, positive.
    have h2tf : (two_f64 * t).isFinite = true := by
      apply isFinite_mul_f64 _ _ h2f htf
      rw [real_two_f64, abs_mul, abs_two, abs_of_pos htpos]
      have := maxFinite_f64_ge
      have h515 : (2 : ℝ) ^ 512 ≤ 2 ^ 1020 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      generalize (2 : ℝ) ^ 512 = M at h515 htle
      generalize (2 : ℝ) ^ 1020 = N at h515 this
      linarith only [this, h515, htle]
    have h2tv := real_mul_f64 _ _ h2f htf h2tf
    rw [real_two_f64] at h2tv
    have h2tpos : 0 < real_f64 (two_f64 * t) := by
      rw [h2tv]
      have hm := Model.roundAt_mono FloatFormat.binary64
        (show real_f64 t ≤ 2 * real_f64 t by linarith)
      rw [roundAt_real_f64 _ htf] at hm
      linarith
    exact zero_div_f64 _ _ hy hy0 h2tf h2tpos.ne'
  · rw [beq_zero_f64 _ hx hzero.symm, beq_zero_f64 _ hy hy0]
    simp only [Bool.and_self, ↓reduceIte]
    exact ⟨hy, hy0⟩

/-! ## The division by a real number -/

/-- **A real number divided by a real number has imaginary part `±0`**, binary64: for finite
`z.re`, `w.re`, the value of `w.re` nonzero, zeros `z.im` and `w.im`, and `DividesExactly_f64 w`,
the imaginary part of `cdiv_f64 z w` is a zero, given `ScalbnKeepsZero_f64`. -/
theorem cdiv_f64_im_zero (z w : ComplexF64) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hb0 : real_f64 z.im = 0)
    (hc : w.re.isFinite = true) (hc0 : real_f64 w.re ≠ 0)
    (hd : w.im.isFinite = true) (hd0 : real_f64 w.im = 0)
    (hdiv : DividesExactly_f64 w) (hscal : ScalbnKeepsZero_f64) :
    (cdiv_f64 z w).im.isFinite = true ∧ real_f64 (cdiv_f64 z w).im = 0 := by
  rw [cdiv_f64_eq_scaled z w hc hd (Or.inl hc0)]
  obtain ⟨hcs, hden, hsmall⟩ := hdiv
  set n := divShift_f64 w
  set c' := libm.scalbnModel_f64 w.re n
  set d' := libm.scalbnModel_f64 w.im n
  obtain ⟨hd'f, hd'0⟩ := hscal w.im n hd hd0
  have hc'f : c'.isFinite = true := hcs.1
  -- The numerator `b * c' - a * d'` is a zero.
  obtain ⟨h1f, h10⟩ := zero_mul_f64 z.im c' hb hb0 hc'f
  obtain ⟨h2f, h20⟩ := mul_zero_f64 z.re d' ha hd'f hd'0
  obtain ⟨hnf, hn0⟩ := sub_zero_zero_f64 _ _ h1f h10 h2f h20
  -- The denominator is positive.
  have hdq := sumOfProducts_add_f64 c' c' d' d' hc'f hc'f hd'f hd'f hden
  rw [abs_mul_self, abs_mul_self] at hdq
  have hden0 : real_f64 (c' * c' + d' * d') ≠ 0 := by
    have hu := unitRoundoff_f64_eq
    have hη := underflowErr_f64_pos
    have hQ : 0 < real_f64 c' * real_f64 c' + real_f64 d' * real_f64 d' := by
      by_contra h
      nlinarith [mul_self_nonneg (real_f64 c'), mul_self_nonneg (real_f64 d'),
        sq_nonneg unitRoundoff_f64]
    have := (abs_le.mp hdq).1
    have hu16 : unitRoundoff_f64 ≤ 1 / 16 := by rw [hu]; norm_num
    have hu0 : 0 ≤ unitRoundoff_f64 := by rw [hu]; positivity
    intro h0
    rw [h0] at this
    nlinarith [mul_le_mul_of_nonneg_left hu16 hu0]
  obtain ⟨hqf, hq0⟩ := zero_div_f64 _ _ hnf hn0 hden hden0
  exact hscal _ n hqf hq0

/-! ## Real coefficients -/

/-- **Real coefficients give roots with imaginary part `±0`**, binary64. Let `a`, `b`, `c` have
finite real parts and zeros (finite, of value 0) as imaginary parts, with `a.re` of nonzero value.
Suppose the computed discriminant `d = quadDisc_f64 a b c` has a finite real part of value `D`
with `0 ≤ D ≤ maxFinite/2`, the computed `q = quadQ_f64 a b c` has a finite real part,
`DividesExactly_f64 a`, and `DividesExactly_f64 q` when `q.re`'s value is not 0. Then, given
`SqrtRounded_f64`, `HypotOfZero_f64` and `ScalbnKeepsZero_f64`, `cquadRoots_f64 a b c` has two
roots, both with an imaginary part that is a zero. -/
theorem cquadRoots_f64_real_im_zero (a b c : ComplexF64)
    (ha : a.re.isFinite = true) (ha0 : real_f64 a.re ≠ 0)
    (hai : a.im.isFinite = true) (hai0 : real_f64 a.im = 0)
    (hb : b.re.isFinite = true) (hbi : b.im.isFinite = true) (hbi0 : real_f64 b.im = 0)
    (hc : c.re.isFinite = true) (hci : c.im.isFinite = true) (hci0 : real_f64 c.im = 0)
    (hd : (quadDisc_f64 a b c).re.isFinite = true) (hD : 0 ≤ real_f64 (quadDisc_f64 a b c).re)
    (hDm : 2 * real_f64 (quadDisc_f64 a b c).re ≤ maxFinite_f64)
    (hq : (quadQ_f64 a b c).re.isFinite = true)
    (hdiva : DividesExactly_f64 a)
    (hdivq : real_f64 (quadQ_f64 a b c).re ≠ 0 → DividesExactly_f64 (quadQ_f64 a b c))
    (hsqrt : SqrtRounded_f64) (hhyp : HypotOfZero_f64) (hscal : ScalbnKeepsZero_f64) :
    (cquadRoots_f64 a b c).count = 2#usize ∧
    (cquadRoots_f64 a b c).x1.im.isFinite = true ∧ real_f64 (cquadRoots_f64 a b c).x1.im = 0 ∧
    (cquadRoots_f64 a b c).x2.im.isFinite = true ∧ real_f64 (cquadRoots_f64 a b c).x2.im = 0 := by
  -- The discriminant's imaginary part is a zero.
  have hdi : (quadDisc_f64 a b c).im.isFinite = true ∧ real_f64 (quadDisc_f64 a b c).im = 0 := by
    unfold quadDisc_f64 csub_f64 cmul_f64 cscale_f64
    dsimp only
    obtain ⟨p1f, p10⟩ := mul_zero_f64 b.re b.im hb hbi hbi0
    obtain ⟨p2f, p20⟩ := zero_mul_f64 b.im b.re hbi hbi0 hb
    obtain ⟨s1f, s10⟩ := add_zero_zero_f64 _ _ p1f p10 p2f p20
    obtain ⟨p3f, p30⟩ := mul_zero_f64 a.re c.im ha hci hci0
    obtain ⟨p4f, p40⟩ := zero_mul_f64 a.im c.re hai hai0 hc
    obtain ⟨s2f, s20⟩ := add_zero_zero_f64 _ _ p3f p30 p4f p40
    obtain ⟨s3f, s30⟩ := zero_mul_f64 _ four_f64 s2f s20 four_isFinite_f64
    exact sub_zero_zero_f64 _ _ s1f s10 s3f s30
  -- So is the square root's.
  obtain ⟨hri, hri0⟩ := csqrt_f64_im_zero _ hd hD hDm hdi.1 hdi.2 hsqrt hhyp
  -- And `q`'s.
  have hqi : (quadQ_f64 a b c).im.isFinite = true ∧ real_f64 (quadQ_f64 a b c).im = 0 := by
    have hti : (quadT_f64 a b c).im.isFinite = true ∧ real_f64 (quadT_f64 a b c).im = 0 := by
      unfold quadT_f64
      dsimp only
      split
      · exact add_zero_zero_f64 _ _ hbi hbi0 hri hri0
      · exact sub_zero_zero_f64 _ _ hbi hbi0 hri hri0
    exact zero_mul_f64 _ negHalf_f64 hti.1 hti.2 negHalf_isFinite_f64
  have hnz : (a.re == zero_f64 && a.im == zero_f64) = false := by
    rw [show (a.re == zero_f64) = false by simpa [bne] using bne_zero_f64 _ ha ha0,
      Bool.false_and]
  have hx1 := cdiv_f64_im_zero _ _ hq hqi.1 hqi.2 ha ha0 hai hai0 hdiva hscal
  have hx2 : (if ((quadQ_f64 a b c).re == zero_f64 && (quadQ_f64 a b c).im == zero_f64) = true
      then czero_f64 else cdiv_f64 c (quadQ_f64 a b c)).im.isFinite = true ∧
      real_f64 (if ((quadQ_f64 a b c).re == zero_f64 && (quadQ_f64 a b c).im == zero_f64) = true
        then czero_f64 else cdiv_f64 c (quadQ_f64 a b c)).im = 0 := by
    split
    · exact ⟨zero_isFinite_f64, real_f64_zero⟩
    · rename_i hne
      have hq0 : real_f64 (quadQ_f64 a b c).re ≠ 0 := by
        intro h0
        apply hne
        rw [beq_zero_f64 _ hq h0, beq_zero_f64 _ hqi.1 hqi.2, Bool.and_self]
      exact cdiv_f64_im_zero _ _ hc hci hci0 hq hq0 hqi.1 hqi.2 (hdivq hq0) hscal
  have e : cquadRoots_f64 a b c = QuadRootsF64.mk 2#usize (cdiv_f64 (quadQ_f64 a b c) a)
      (if ((quadQ_f64 a b c).re == zero_f64 && (quadQ_f64 a b c).im == zero_f64) = true
        then czero_f64 else cdiv_f64 c (quadQ_f64 a b c)) := by
    unfold cquadRoots_f64
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  rw [e]
  exact ⟨rfl, hx1.1, hx1.2, hx2.1, hx2.2⟩

end conjure_dsp_lib.complex

end
