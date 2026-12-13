module

public import ConjureDSPLib.Complex.BridgeF32
public import ConjureDSPLib.Special.Basic

/-!
# Square root and quadratic roots in f32: what the translated Rust does

About `sqrt_f32` and `quad_roots_f32` from `src/complex.rs`, as Aeneas translated them, each
operation in Lean's `Float32` (IEEE binary32). libm's `sqrtf` and `hypotf` are the unknown functions
`libm.sqrtModel_f32` and `libm.hypotModel_f32` (`Code/FunsExternal.lean`). This file proves:

1. `sqrt_f32_eq`, `quad_roots_f32_eq`: each function never fails and returns exactly the formula
   below (`csqrt_f32`, `cquadRoots_f32`), in the code's order and grouping.
2. `cquadRoots_f32_real_im_zero`: for real coefficients (finite real parts, imaginary parts zeros),
   `a.re` of nonzero value, a computed `d` whose real part is finite with a value from 0 to
   `maxFinite/2`, and a finite computed `q.re`, there are two roots, both with an imaginary part
   that is a zero (finite, of value 0), under hypotheses about libm's `sqrtf`, `hypotf` and
   `scalbnf` (`SqrtRounded_f32`, `HypotOfZero_f32`, `ScalbnKeepsZero_f32`, `DividesExactly_f32`). On
   the way: `csqrt_f32_im_zero` (the square root of a number of value from 0 to `maxFinite/2` with a
   zero imaginary part has a zero imaginary part) and `cdiv_f32_im_zero` (a real number divided by a
   real number has a zero imaginary part).
3. Facts about single binary32 numbers: `beq_zero_f32` (comparing with `+0`),
   `isNaN_false_of_beq_zero_f32` and `is_sign_negative_of_beq_zero_f32` (a number equal to `+0` is
   not a NaN, so Rust's `is_sign_negative` returns its sign bit), `mul_zero_f32`, `zero_mul_f32`,
   `add_zero_zero_f32`, `sub_zero_zero_f32`, `zero_div_f32` (zeros stay zeros), `two_eta_le_abs_f32`
   (a nonzero finite number is at least `2η` in size) and `abs_eq_self_f32` (Rust's `abs` of a
   positive number is the number).
4. Facts about the constants: `two_isFinite_f32`, `four_isFinite_f32`, `negHalf_isFinite_f32` (2, 4
   and `-0.5` are finite), `real_two_f32` (2 has the value 2) and `maxFinite_f32_pos` (the largest
   finite value is positive).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.complex

/-! ## The formulas -/

/-- The binary32 number 2 (bits `0x40000000`). -/
def two_f32 : Float32 := Float32.ofBits 1073741824

/-- The binary32 number 4 (bits `0x40800000`). -/
def four_f32 : Float32 := Float32.ofBits 1082130432

/-- The binary32 number `-0.5` (bits `0xBF000000`). -/
def negHalf_f32 : Float32 := Float32.ofBits 3204448256

/-- The complex number `+0 + i·(+0)`. -/
def czero_f32 : ComplexF32 := { re := zero_f32, im := zero_f32 }

/-- The square root when `x` and `y` are not both zero: with
`t = sqrtf((|x| + hypotf(x, y)) / 2)`, `(t, y / (2 * t))` when `x >= 0`, else
`(|y| / (2 * t), s)` with `s = -t` when `y < 0`, or `y == 0` and the sign bit of `y` is set,
and `s = t` otherwise (so `+t` for a NaN `y`); libm's `sqrtf` and `hypotf` are unknown functions. -/
def csqrtMain_f32 (x y : Float32) : ComplexF32 :=
  let t := libm.sqrtModel_f32 ((core.f32.abs x + libm.hypotModel_f32 x y) / two_f32)
  if x >= zero_f32 then { re := t, im := y / (two_f32 * t) }
  else
    { re := core.f32.abs y / (two_f32 * t),
      im := if y < zero_f32 then -t
        else if (y == zero_f32 && core.f32.signBit y) = true then -t else t }

/-- The principal square root in binary32: `(+0, y)` when `x == 0` and `y == 0` (IEEE
comparisons), else `csqrtMain_f32 x y`. -/
def csqrt_f32 (w : ComplexF32) : ComplexF32 :=
  if w.re == zero_f32 && w.im == zero_f32 then { re := zero_f32, im := w.im }
  else csqrtMain_f32 w.re w.im

/-- The discriminant `d = b·b - (a·c)·4`, with the complex operations of `SpecF32.lean`. -/
def quadDisc_f32 (a b c : ComplexF32) : ComplexF32 :=
  csub_f32 (cmul_f32 b b) (cscale_f32 (cmul_f32 a c) four_f32)

/-- `t = b + r` when `s = b.re * r.re + b.im * r.im >= 0`, else `b - r`, with `r = csqrt_f32 d`. -/
def quadT_f32 (a b c : ComplexF32) : ComplexF32 :=
  let r := csqrt_f32 (quadDisc_f32 a b c)
  if b.re * r.re + b.im * r.im >= zero_f32 then cadd_f32 b r else csub_f32 b r

/-- `q = t · (-0.5)`, both parts scaled. -/
def quadQ_f32 (a b c : ComplexF32) : ComplexF32 := cscale_f32 (quadT_f32 a b c) negHalf_f32

/-- The roots in binary32. When `a == 0` (both parts compare equal to 0): no root when `b == 0`,
else one root `(-c) / b`. Otherwise two roots, `x1 = q / a` and `x2 = c / q`, or `(+0, +0)` when
`q == 0`. Unused roots are `(+0, +0)`. -/
def cquadRoots_f32 (a b c : ComplexF32) : QuadRootsF32 :=
  if a.re == zero_f32 && a.im == zero_f32 then
    if b.re == zero_f32 && b.im == zero_f32 then
      { count := 0#usize, x1 := czero_f32, x2 := czero_f32 }
    else { count := 1#usize, x1 := cdiv_f32 (cneg_f32 c) b, x2 := czero_f32 }
  else
    let q := quadQ_f32 a b c
    { count := 2#usize, x1 := cdiv_f32 q a,
      x2 := if q.re == zero_f32 && q.im == zero_f32 then czero_f32 else cdiv_f32 c q }

/-! ## What the translated code computes -/

/-- A number that compares equal to `+0` is not a NaN. -/
theorem isNaN_false_of_beq_zero_f32 (y : Float32) (h : (y == zero_f32) = true) :
    y.isNaN = false := by
  change y.toModel.unpack.beq zero_f32.toModel.unpack = true at h
  rw [unpack_zero_f32] at h
  unfold Float32.isNaN
  cases hu : y.toModel.unpack <;>
    simp only [Float32.Model.isNaN, hu, Float.Model.UnpackedFloat.isNaN]
  rw [hu] at h
  exact absurd h (by decide)

/-- For a number that compares equal to `+0`, Rust's `is_sign_negative` returns its sign bit. -/
theorem is_sign_negative_of_beq_zero_f32 (y : Float32) (h : (y == zero_f32) = true) :
    core.f32.is_sign_negative y = ok (core.f32.signBit y) := by
  simp [core.f32.is_sign_negative, isNaN_false_of_beq_zero_f32 y h]

/-- The Rust square root is exactly `csqrt_f32`, and cannot fail (with libm's `sqrtf` and `hypotf`
modelled as unknown functions that always return). -/
theorem sqrt_f32_eq (w : ComplexF32) : sqrt_f32 w = ok (csqrt_f32 w) := by
  unfold sqrt_f32 csqrt_f32 csqrtMain_f32
  by_cases h4 : w.im < zero_f32 <;>
    cases h1 : (w.re == zero_f32) <;> cases h2 : (w.im == zero_f32) <;>
    cases h3 : (w.re >= zero_f32 : Bool) <;>
    simp_all [lift, zero_f32, two_f32, libm.math.hypotf.hypotf, libm.math.sqrt.sqrtf,
      is_sign_negative_of_beq_zero_f32] <;>
    first
    | exact ⟨rfl, rfl⟩
    | (by_cases h5 : core.f32.signBit w.im = true <;>
        simp only [h5, ↓reduceIte, Bool.false_eq_true] <;> rfl)

/-- The Rust roots are exactly `cquadRoots_f32`, and cannot fail. -/
theorem quad_roots_f32_eq (a b c : ComplexF32) :
    quad_roots_f32 a b c = ok (cquadRoots_f32 a b c) := by
  unfold quad_roots_f32 cquadRoots_f32 quadQ_f32 quadT_f32 quadDisc_f32
  simp only [mul_f32_eq, scale_f32_eq, sub_f32_eq, sqrt_f32_eq, neg_f32_eq, add_f32_eq,
    div_f32_eq, bind_ok,
    show ∀ x y z w : Float32, Float32.add (Float32.mul x y) (Float32.mul z w) = x * y + z * w from
      fun _ _ _ _ => rfl]
  cases h1 : (a.re == zero_f32) <;> cases h2 : (a.im == zero_f32) <;>
    cases h3 : (b.re == zero_f32) <;> cases h4 : (b.im == zero_f32) <;>
    simp_all [zero_f32, four_f32, negHalf_f32, czero_f32] <;>
    split_ifs <;> simp_all

/-! ## Hypotheses about libm -/

/-- The hypothesis that libm's `sqrtf` is correctly rounded on finite numbers of value at least
0: it returns a finite number whose value is `√x` rounded to nearest. (IEEE 754 requires this of
its square root; that libm's `sqrtf` does it is not proved here.) -/
def SqrtRounded_f32 : Prop :=
  ∀ x : Float32, x.isFinite = true → 0 ≤ real_f32 x →
    (libm.sqrtModel_f32 x).isFinite = true ∧
      real_f32 (libm.sqrtModel_f32 x) = Model.roundAt FloatFormat.binary32 (Real.sqrt (real_f32 x))

/-- The hypothesis that libm's `hypotf(x, y)`, for finite `x` and a zero `y`, returns a finite
number of value `|x|`. (Not proved here.) -/
def HypotOfZero_f32 : Prop :=
  ∀ x y : Float32, x.isFinite = true → y.isFinite = true → real_f32 y = 0 →
    (libm.hypotModel_f32 x y).isFinite = true ∧ real_f32 (libm.hypotModel_f32 x y) = |real_f32 x|

/-- The hypothesis that libm's `scalbnf(x, n)`, for a zero `x`, returns a zero (finite, of value
0), for every `n`. (Not proved here.) -/
def ScalbnKeepsZero_f32 : Prop :=
  ∀ (x : Float32) (n : Std.I32), x.isFinite = true → real_f32 x = 0 →
    (libm.scalbnModel_f32 x n).isFinite = true ∧ real_f32 (libm.scalbnModel_f32 x n) = 0

/-- The hypothesis that `div_f32`'s scaling of the divisor `w` works: with `n = divShift_f32 w`,
`c' = scalbnf(c, n)` and `d' = scalbnf(d, n)`, `ScalesExactly_f32 c n`, the computed
`c' * c' + d' * d'` is finite, and `4η ≤ u²·(C'² + D'²)` (`C'`, `D'` the values of `c'`, `d'`). -/
def DividesExactly_f32 (w : ComplexF32) : Prop :=
  ScalesExactly_f32 w.re (divShift_f32 w) ∧
    (libm.scalbnModel_f32 w.re (divShift_f32 w) * libm.scalbnModel_f32 w.re (divShift_f32 w) +
      libm.scalbnModel_f32 w.im (divShift_f32 w) *
        libm.scalbnModel_f32 w.im (divShift_f32 w)).isFinite = true ∧
    4 * underflowErr_f32 ≤ unitRoundoff_f32 ^ 2 *
      (real_f32 (libm.scalbnModel_f32 w.re (divShift_f32 w)) *
          real_f32 (libm.scalbnModel_f32 w.re (divShift_f32 w)) +
        real_f32 (libm.scalbnModel_f32 w.im (divShift_f32 w)) *
          real_f32 (libm.scalbnModel_f32 w.im (divShift_f32 w)))

/-! ## Zeros -/

/-- The constant 2 is finite. -/
theorem two_isFinite_f32 : two_f32.isFinite = true := by decide

/-- The constant 4 is finite. -/
theorem four_isFinite_f32 : four_f32.isFinite = true := by decide

/-- The constant `-0.5` is finite. -/
theorem negHalf_isFinite_f32 : negHalf_f32.isFinite = true := by decide

/-- The constant 2 has the value 2. -/
theorem real_two_f32 : real_f32 two_f32 = 2 := by
  rw [special.real_f32_of_unpack (m := 2 ^ 23) (e := -22) (h := by norm_num) rfl]; norm_num

/-- The largest finite value is positive. -/
theorem maxFinite_f32_pos : 0 < maxFinite_f32 := by
  rw [maxFinite_f32_eq]; positivity

/-- A finite number of value 0 compares equal to `+0`. -/
theorem beq_zero_f32 (x : Float32) (hx : x.isFinite = true) (h : real_f32 x = 0) :
    (x == zero_f32) = true := by
  obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f32 x hx h
  change x.toModel.unpack.beq zero_f32.toModel.unpack = true
  rw [hs, unpack_zero_f32]
  cases s <;> rfl

/-- `x * y` is a zero (finite, of value 0) when `x` is finite and `y` a zero. -/
theorem mul_zero_f32 (x y : Float32) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (h0 : real_f32 y = 0) : (x * y).isFinite = true ∧ real_f32 (x * y) = 0 := by
  have hf := isFinite_mul_f32 x y hx hy (by rw [h0, mul_zero, abs_zero]; exact maxFinite_f32_pos.le)
  refine ⟨hf, ?_⟩
  rw [real_mul_f32 x y hx hy hf, h0, mul_zero]
  simp

/-- `y * x` is a zero when `y` is a zero and `x` is finite. -/
theorem zero_mul_f32 (y x : Float32) (hy : y.isFinite = true) (h0 : real_f32 y = 0)
    (hx : x.isFinite = true) : (y * x).isFinite = true ∧ real_f32 (y * x) = 0 := by
  rw [mul_comm_f32]; exact mul_zero_f32 x y hx hy h0

/-- The sum of two zeros is a zero. -/
theorem add_zero_zero_f32 (x y : Float32) (hx : x.isFinite = true) (hx0 : real_f32 x = 0)
    (hy : y.isFinite = true) (hy0 : real_f32 y = 0) :
    (x + y).isFinite = true ∧ real_f32 (x + y) = 0 := by
  have hf := isFinite_add_f32 x y hx hy
    (by rw [hx0, hy0, add_zero, abs_zero]; exact maxFinite_f32_pos.le)
  refine ⟨hf, ?_⟩
  rw [real_add_f32 x y hx hy hf, hx0, hy0, add_zero]
  simp

/-- The difference of two zeros is a zero. -/
theorem sub_zero_zero_f32 (x y : Float32) (hx : x.isFinite = true) (hx0 : real_f32 x = 0)
    (hy : y.isFinite = true) (hy0 : real_f32 y = 0) :
    (x - y).isFinite = true ∧ real_f32 (x - y) = 0 := by
  have hf := isFinite_sub_f32 x y hx hy
    (by rw [hx0, hy0, sub_zero, abs_zero]; exact maxFinite_f32_pos.le)
  refine ⟨hf, ?_⟩
  rw [real_sub_f32 x y hx hy hf, hx0, hy0, sub_zero]
  simp

/-- A zero divided by a finite number of nonzero value is a zero. -/
theorem zero_div_f32 (x y : Float32) (hx : x.isFinite = true) (hx0 : real_f32 x = 0)
    (hy : y.isFinite = true) (hy0 : real_f32 y ≠ 0) :
    (x / y).isFinite = true ∧ real_f32 (x / y) = 0 := by
  have hf := isFinite_div_f32 x y hx hy hy0
    (by rw [hx0, zero_div, abs_zero]; exact maxFinite_f32_pos.le)
  refine ⟨hf, ?_⟩
  rw [real_div_f32 x y hx hy hf, hx0, zero_div]
  simp

/-- A finite number of nonzero value is at least `2η` (the smallest subnormal) in size. -/
theorem two_eta_le_abs_f32 (x : Float32) (hx : x.isFinite = true) (h0 : real_f32 x ≠ 0) :
    2 * underflowErr_f32 ≤ |real_f32 x| := by
  have h := Model.bpow_minSubnormalExponent_le_abs_toReal (isFinite_ofFloat32 x hx) h0
  exact (Model.two_mul_underflowErrorAt FloatFormat.binary32).trans_le h

/-- Rust's `abs` of a finite number of positive value is the number itself. -/
theorem abs_eq_self_f32 (x : Float32) (hx : x.isFinite = true) (h : 0 < real_f32 x) :
    core.f32.abs x = x := by
  have hfm : x.toModel.unpack.isFinite = true := by
    simpa only [Float32.isFinite, Float32.Model.isFinite] using hx
  rw [real_f32_eq_unpacked] at h
  change Float32.ofModel (Float32.Model.pack x.toModel.unpack.abs) = x
  apply ofModel_pack_eq_of_unpack_f32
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

/-- **The square root of a number at least 0 has imaginary part `±0`**, binary32. For finite `x`
of value `X` with `0 ≤ X ≤ maxFinite/2` and a zero `y`, the imaginary part of `csqrt_f32 (x, y)`
is a zero (finite, of value 0), given `SqrtRounded_f32` and `HypotOfZero_f32`. -/
theorem csqrt_f32_im_zero (w : ComplexF32) (hx : w.re.isFinite = true)
    (hX : 0 ≤ real_f32 w.re) (hXm : 2 * real_f32 w.re ≤ maxFinite_f32)
    (hy : w.im.isFinite = true) (hy0 : real_f32 w.im = 0)
    (hsqrt : SqrtRounded_f32) (hhyp : HypotOfZero_f32) :
    (csqrt_f32 w).im.isFinite = true ∧ real_f32 (csqrt_f32 w).im = 0 := by
  unfold csqrt_f32
  rcases hX.lt_or_eq with hpos | hzero
  · rw [show (w.re == zero_f32) = false by simpa [bne] using bne_zero_f32 _ hx hpos.ne',
      Bool.false_and]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold csqrtMain_f32
    have hge : w.re >= zero_f32 := by
      change zero_f32 ≤ w.re
      rw [special.le_iff_real_f32 _ _ zero_isFinite_f32 hx (by rw [real_f32_zero]) hX,
        real_f32_zero]
      exact hX
    simp only [hge, ↓reduceIte]
    rw [abs_eq_self_f32 _ hx hpos]
    obtain ⟨hhf, hhv⟩ := hhyp w.re w.im hx hy hy0
    rw [abs_of_pos hpos] at hhv
    have hu := unitRoundoff_f32_eq
    have hη := underflowErr_f32_eq
    have hηX := two_eta_le_abs_f32 _ hx hpos.ne'
    rw [abs_of_pos hpos] at hηX
    -- `s = x + hypot(x, y)`: finite, value `roundAt(2X)`, more than `2η`.
    have hsf : (w.re + libm.hypotModel_f32 w.re w.im).isFinite = true :=
      isFinite_add_f32 _ _ hx hhf (by rw [hhv, abs_of_nonneg (by linarith)]; linarith)
    have hsv := real_add_f32 _ _ hx hhf hsf
    rw [hhv] at hsv
    have hserr := Model.abs_roundAt_sub_le_unitRoundoffAt FloatFormat.binary32
      (real_f32 w.re + real_f32 w.re)
    rw [← hsv] at hserr
    have hs2 : 2 * underflowErr_f32 < real_f32 (w.re + libm.hypotModel_f32 w.re w.im) := by
      rw [show |real_f32 w.re + real_f32 w.re| = real_f32 w.re + real_f32 w.re from
        abs_of_pos (by linarith)] at hserr
      have := (abs_le.mp hserr).1
      change -(unitRoundoff_f32 * _ + underflowErr_f32) ≤ _ at this
      have hu16 : unitRoundoff_f32 ≤ 1 / 16 := unitRoundoff_f32_le
      have hu0 : 0 ≤ unitRoundoff_f32 := by rw [hu]; positivity
      have hη0 := underflowErr_f32_pos
      nlinarith [mul_le_mul_of_nonneg_right hu16
        (show 0 ≤ real_f32 w.re + real_f32 w.re by linarith)]
    -- `a = s / 2`: finite, positive.
    have h2f := two_isFinite_f32
    have haf : ((w.re + libm.hypotModel_f32 w.re w.im) / two_f32).isFinite = true := by
      apply isFinite_div_f32 _ _ hsf h2f (by rw [real_two_f32]; norm_num)
      rw [real_two_f32, abs_div, abs_two]
      have := abs_real_le_maxFinite_f32 _ hsf
      linarith [abs_nonneg (real_f32 (w.re + libm.hypotModel_f32 w.re w.im))]
    have hav := real_div_f32 _ _ hsf h2f haf
    rw [real_two_f32] at hav
    have hapos : 0 < real_f32 ((w.re + libm.hypotModel_f32 w.re w.im) / two_f32) := by
      rw [hav]
      apply Model.roundAt_pos
      change underflowErr_f32 < _
      linarith
    -- `t = sqrt(a)`: finite, positive, at most `4·2^64`.
    obtain ⟨htf, htv⟩ := hsqrt _ haf hapos.le
    set a := (w.re + libm.hypotModel_f32 w.re w.im) / two_f32 with ha_def
    set t := libm.sqrtModel_f32 a with ht_def
    have haη := two_eta_le_abs_f32 _ haf hapos.ne'
    rw [abs_of_pos hapos] at haη
    have hamax := abs_real_le_maxFinite_f32 _ haf
    rw [abs_of_pos hapos, maxFinite_f32_eq] at hamax
    have hsqrt_le : Real.sqrt (real_f32 a) ≤ 2 ^ 64 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc real_f32 a ≤ (2 ^ 24 - 1) * 2 ^ 104 := hamax
        _ ≤ 2 ^ 24 * 2 ^ 104 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = ((2 : ℝ) ^ 64) ^ 2 := by rw [← pow_add, ← pow_mul]
    have hsqrt_ge : underflowErr_f32 < Real.sqrt (real_f32 a) := by
      have h4 : underflowErr_f32 < 1 / 4 :=
        by rw [underflowErr_f32_eq]; norm_num
      have h0 := underflowErr_f32_pos
      have hs : Real.sqrt (real_f32 a) ^ 2 = real_f32 a := Real.sq_sqrt hapos.le
      have hs0 := Real.sqrt_nonneg (real_f32 a)
      by_contra hn
      push Not at hn
      nlinarith [mul_le_mul hn hn hs0 h0.le]
    have htpos : 0 < real_f32 t := by rw [htv]; exact Model.roundAt_pos _ hsqrt_ge
    have hterr := Model.abs_roundAt_sub_le_unitRoundoffAt FloatFormat.binary32
      (Real.sqrt (real_f32 a))
    rw [← htv, abs_of_nonneg (Real.sqrt_nonneg _)] at hterr
    have htle : real_f32 t ≤ 4 * 2 ^ 64 := by
      have := (abs_le.mp hterr).2
      change _ ≤ unitRoundoff_f32 * _ + underflowErr_f32 at this
      have hu1 : unitRoundoff_f32 ≤ 1 := by rw [hu]; norm_num
      have hu0 : 0 ≤ unitRoundoff_f32 := by rw [hu]; positivity
      have hη1 : underflowErr_f32 ≤ 1 := by rw [underflowErr_f32_eq]; norm_num
      have h1 : (1 : ℝ) ≤ 2 ^ 64 := one_le_pow₀ (by norm_num)
      have hus : unitRoundoff_f32 * Real.sqrt (real_f32 a) ≤ 1 * 2 ^ 64 :=
        mul_le_mul hu1 hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
      calc real_f32 t ≤ Real.sqrt (real_f32 a) +
            (unitRoundoff_f32 * Real.sqrt (real_f32 a) + underflowErr_f32) := by
            linarith only [this]
        _ ≤ 2 ^ 64 + (1 * 2 ^ 64 + 1) := add_le_add hsqrt_le (add_le_add hus hη1)
        _ ≤ 4 * 2 ^ 64 := by generalize (2 : ℝ) ^ 64 = M at h1 ⊢; linarith only [h1]
    -- `2 * t`: finite, positive.
    have h2tf : (two_f32 * t).isFinite = true := by
      apply isFinite_mul_f32 _ _ h2f htf
      rw [real_two_f32, abs_mul, abs_two, abs_of_pos htpos]
      have := maxFinite_f32_ge
      have h515 : (2 : ℝ) ^ 64 ≤ 2 ^ 124 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      generalize (2 : ℝ) ^ 64 = M at h515 htle
      generalize (2 : ℝ) ^ 124 = N at h515 this
      linarith only [this, h515, htle]
    have h2tv := real_mul_f32 _ _ h2f htf h2tf
    rw [real_two_f32] at h2tv
    have h2tpos : 0 < real_f32 (two_f32 * t) := by
      rw [h2tv]
      have hm := Model.roundAt_mono FloatFormat.binary32
        (show real_f32 t ≤ 2 * real_f32 t by linarith)
      rw [roundAt_real_f32 _ htf] at hm
      linarith
    exact zero_div_f32 _ _ hy hy0 h2tf h2tpos.ne'
  · rw [beq_zero_f32 _ hx hzero.symm, beq_zero_f32 _ hy hy0]
    simp only [Bool.and_self, ↓reduceIte]
    exact ⟨hy, hy0⟩

/-! ## The division by a real number -/

/-- **A real number divided by a real number has imaginary part `±0`**, binary32: for finite
`z.re`, `w.re`, the value of `w.re` nonzero, zeros `z.im` and `w.im`, and `DividesExactly_f32 w`,
the imaginary part of `cdiv_f32 z w` is a zero, given `ScalbnKeepsZero_f32`. -/
theorem cdiv_f32_im_zero (z w : ComplexF32) (ha : z.re.isFinite = true)
    (hb : z.im.isFinite = true) (hb0 : real_f32 z.im = 0)
    (hc : w.re.isFinite = true) (hc0 : real_f32 w.re ≠ 0)
    (hd : w.im.isFinite = true) (hd0 : real_f32 w.im = 0)
    (hdiv : DividesExactly_f32 w) (hscal : ScalbnKeepsZero_f32) :
    (cdiv_f32 z w).im.isFinite = true ∧ real_f32 (cdiv_f32 z w).im = 0 := by
  rw [cdiv_f32_eq_scaled z w hc hd (Or.inl hc0)]
  obtain ⟨hcs, hden, hsmall⟩ := hdiv
  set n := divShift_f32 w
  set c' := libm.scalbnModel_f32 w.re n
  set d' := libm.scalbnModel_f32 w.im n
  obtain ⟨hd'f, hd'0⟩ := hscal w.im n hd hd0
  have hc'f : c'.isFinite = true := hcs.1
  -- The numerator `b * c' - a * d'` is a zero.
  obtain ⟨h1f, h10⟩ := zero_mul_f32 z.im c' hb hb0 hc'f
  obtain ⟨h2f, h20⟩ := mul_zero_f32 z.re d' ha hd'f hd'0
  obtain ⟨hnf, hn0⟩ := sub_zero_zero_f32 _ _ h1f h10 h2f h20
  -- The denominator is positive.
  have hdq := sumOfProducts_add_f32 c' c' d' d' hc'f hc'f hd'f hd'f hden
  rw [abs_mul_self, abs_mul_self] at hdq
  have hden0 : real_f32 (c' * c' + d' * d') ≠ 0 := by
    have hu := unitRoundoff_f32_eq
    have hη := underflowErr_f32_pos
    have hQ : 0 < real_f32 c' * real_f32 c' + real_f32 d' * real_f32 d' := by
      by_contra h
      nlinarith [mul_self_nonneg (real_f32 c'), mul_self_nonneg (real_f32 d'),
        sq_nonneg unitRoundoff_f32]
    have := (abs_le.mp hdq).1
    have hu16 : unitRoundoff_f32 ≤ 1 / 16 := by rw [hu]; norm_num
    have hu0 : 0 ≤ unitRoundoff_f32 := by rw [hu]; positivity
    intro h0
    rw [h0] at this
    nlinarith [mul_le_mul_of_nonneg_left hu16 hu0]
  obtain ⟨hqf, hq0⟩ := zero_div_f32 _ _ hnf hn0 hden hden0
  exact hscal _ n hqf hq0

/-! ## Real coefficients -/

/-- **Real coefficients give roots with imaginary part `±0`**, binary32. Let `a`, `b`, `c` have
finite real parts and zeros (finite, of value 0) as imaginary parts, with `a.re` of nonzero value.
Suppose the computed discriminant `d = quadDisc_f32 a b c` has a finite real part of value `D`
with `0 ≤ D ≤ maxFinite/2`, the computed `q = quadQ_f32 a b c` has a finite real part,
`DividesExactly_f32 a`, and `DividesExactly_f32 q` when `q.re`'s value is not 0. Then, given
`SqrtRounded_f32`, `HypotOfZero_f32` and `ScalbnKeepsZero_f32`, `cquadRoots_f32 a b c` has two
roots, both with an imaginary part that is a zero. -/
theorem cquadRoots_f32_real_im_zero (a b c : ComplexF32)
    (ha : a.re.isFinite = true) (ha0 : real_f32 a.re ≠ 0)
    (hai : a.im.isFinite = true) (hai0 : real_f32 a.im = 0)
    (hb : b.re.isFinite = true) (hbi : b.im.isFinite = true) (hbi0 : real_f32 b.im = 0)
    (hc : c.re.isFinite = true) (hci : c.im.isFinite = true) (hci0 : real_f32 c.im = 0)
    (hd : (quadDisc_f32 a b c).re.isFinite = true) (hD : 0 ≤ real_f32 (quadDisc_f32 a b c).re)
    (hDm : 2 * real_f32 (quadDisc_f32 a b c).re ≤ maxFinite_f32)
    (hq : (quadQ_f32 a b c).re.isFinite = true)
    (hdiva : DividesExactly_f32 a)
    (hdivq : real_f32 (quadQ_f32 a b c).re ≠ 0 → DividesExactly_f32 (quadQ_f32 a b c))
    (hsqrt : SqrtRounded_f32) (hhyp : HypotOfZero_f32) (hscal : ScalbnKeepsZero_f32) :
    (cquadRoots_f32 a b c).count = 2#usize ∧
    (cquadRoots_f32 a b c).x1.im.isFinite = true ∧ real_f32 (cquadRoots_f32 a b c).x1.im = 0 ∧
    (cquadRoots_f32 a b c).x2.im.isFinite = true ∧ real_f32 (cquadRoots_f32 a b c).x2.im = 0 := by
  -- The discriminant's imaginary part is a zero.
  have hdi : (quadDisc_f32 a b c).im.isFinite = true ∧ real_f32 (quadDisc_f32 a b c).im = 0 := by
    unfold quadDisc_f32 csub_f32 cmul_f32 cscale_f32
    dsimp only
    obtain ⟨p1f, p10⟩ := mul_zero_f32 b.re b.im hb hbi hbi0
    obtain ⟨p2f, p20⟩ := zero_mul_f32 b.im b.re hbi hbi0 hb
    obtain ⟨s1f, s10⟩ := add_zero_zero_f32 _ _ p1f p10 p2f p20
    obtain ⟨p3f, p30⟩ := mul_zero_f32 a.re c.im ha hci hci0
    obtain ⟨p4f, p40⟩ := zero_mul_f32 a.im c.re hai hai0 hc
    obtain ⟨s2f, s20⟩ := add_zero_zero_f32 _ _ p3f p30 p4f p40
    obtain ⟨s3f, s30⟩ := zero_mul_f32 _ four_f32 s2f s20 four_isFinite_f32
    exact sub_zero_zero_f32 _ _ s1f s10 s3f s30
  -- So is the square root's.
  obtain ⟨hri, hri0⟩ := csqrt_f32_im_zero _ hd hD hDm hdi.1 hdi.2 hsqrt hhyp
  -- And `q`'s.
  have hqi : (quadQ_f32 a b c).im.isFinite = true ∧ real_f32 (quadQ_f32 a b c).im = 0 := by
    have hti : (quadT_f32 a b c).im.isFinite = true ∧ real_f32 (quadT_f32 a b c).im = 0 := by
      unfold quadT_f32
      dsimp only
      split
      · exact add_zero_zero_f32 _ _ hbi hbi0 hri hri0
      · exact sub_zero_zero_f32 _ _ hbi hbi0 hri hri0
    exact zero_mul_f32 _ negHalf_f32 hti.1 hti.2 negHalf_isFinite_f32
  have hnz : (a.re == zero_f32 && a.im == zero_f32) = false := by
    rw [show (a.re == zero_f32) = false by simpa [bne] using bne_zero_f32 _ ha ha0,
      Bool.false_and]
  have hx1 := cdiv_f32_im_zero _ _ hq hqi.1 hqi.2 ha ha0 hai hai0 hdiva hscal
  have hx2 : (if ((quadQ_f32 a b c).re == zero_f32 && (quadQ_f32 a b c).im == zero_f32) = true
      then czero_f32 else cdiv_f32 c (quadQ_f32 a b c)).im.isFinite = true ∧
      real_f32 (if ((quadQ_f32 a b c).re == zero_f32 && (quadQ_f32 a b c).im == zero_f32) = true
        then czero_f32 else cdiv_f32 c (quadQ_f32 a b c)).im = 0 := by
    split
    · exact ⟨zero_isFinite_f32, real_f32_zero⟩
    · rename_i hne
      have hq0 : real_f32 (quadQ_f32 a b c).re ≠ 0 := by
        intro h0
        apply hne
        rw [beq_zero_f32 _ hq h0, beq_zero_f32 _ hqi.1 hqi.2, Bool.and_self]
      exact cdiv_f32_im_zero _ _ hc hci hci0 hq hq0 hqi.1 hqi.2 (hdivq hq0) hscal
  have e : cquadRoots_f32 a b c = QuadRootsF32.mk 2#usize (cdiv_f32 (quadQ_f32 a b c) a)
      (if ((quadQ_f32 a b c).re == zero_f32 && (quadQ_f32 a b c).im == zero_f32) = true
        then czero_f32 else cdiv_f32 c (quadQ_f32 a b c)) := by
    unfold cquadRoots_f32
    simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  rw [e]
  exact ⟨rfl, hx1.1, hx1.2, hx2.1, hx2.2⟩

end conjure_dsp_lib.complex

end
