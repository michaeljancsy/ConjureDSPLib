module

public import ConjureDSPLib.Complex.DiscF64
public import ConjureDSPLib.Special.Basic

/-!
# Square root and quadratic roots in f64: what the translated Rust does

About `sqrt_f64` and `quad_roots_f64` from `src/complex.rs`, as Aeneas translated them, each
operation in Lean's `Float` (IEEE binary64). libm's `sqrt` and `hypot` are the unknown functions
`libm.sqrtModel_f64` and `libm.hypotModel_f64` (`Code/FunsExternal.lean`). This file proves:

1. `sqrt_f64_eq`, `exponent_f64_eq`, `scale_exponent_f64_eq`, `quad_roots_f64_eq`: each function
   never fails and returns exactly the formula below (`csqrt_f64`, `expo_f64`, `cscalbn_f64`,
   `cquadRoots_f64`), in the code's order and grouping, with libm's `ilogb` and `scalbn` as unknown
   functions. The discriminant is that of `Complex/DiscF64.lean`, of coefficients scaled by powers
   of two; `quadRoots_scaled` (`RootsExact.lean`) is that the scaling leaves the exact roots alone.
2. `cquadRoots_f64_real_im_zero`: for real coefficients there are two roots, both with an imaginary
   part that is a zero (finite, of value 0), under the conditions stated there on the scaled
   coefficients and hypotheses about libm's `sqrt`, `hypot` and `scalbn` (`SqrtRounded_f64`,
   `HypotOfZero_f64`, `ScalbnKeepsZero_f64`, `DividesExactly_f64`). On the way:
   `csqrt_f64_im_zero` (the square root of a number of value from 0 to `maxFinite/2` with a zero
   imaginary part has a zero imaginary part) and `cdiv_f64_im_zero` (a real number divided by a real
   number has a zero imaginary part).
3. Facts about single binary64 numbers: `beq_zero_f64` (comparing with `+0`),
   `isNaN_false_of_beq_zero_f64` (a number equal to `+0` is not a NaN, so Rust's
   `is_sign_negative` does not fail on it), `mul_zero_f64`, `zero_mul_f64`,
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

/-- The exponent of the larger part of `z`: libm's `ilogb` (an unknown function) of
`max(|z.re|, |z.im|)` when both parts are finite and not both equal to 0; `-100000`, standing for a
zero, when both are 0; 0 when a part is infinite or NaN. -/
def expo_f64 (z : ComplexF64) : Std.I32 :=
  if z.re.isFinite && z.im.isFinite then
    if z.re == zero_f64 && z.im == zero_f64 then (-100000)#i32
    else libm.ilogbModel_f64 (core.f64.max (core.f64.abs z.re) (core.f64.abs z.im))
  else 0#i32

/-- Both parts through libm's `scalbn(·, n)`, an unknown function. -/
def cscalbn_f64 (z : ComplexF64) (n : Std.I32) : ComplexF64 :=
  { re := libm.scalbnModel_f64 z.re n, im := libm.scalbnModel_f64 z.im n }

/-- `n` halved, rounding down (the arithmetic shift `n >> 1`). -/
def halve_i32 (n : Std.I32) : Std.I32 := ⟨n.bv.sshiftRight 1⟩

/-- The exponent taken out of `b`, and of the roots' `q`: the larger of that of `b` and the mean of
those of `a` and `c`, rounded down. The sum wraps. -/
def quadShift_f64 (a b c : ComplexF64) : Std.I32 :=
  let g := halve_i32 (core.num.I32.wrapping_add (expo_f64 a) (expo_f64 c))
  if expo_f64 b >= g then expo_f64 b else g

/-- `-n`, wrapping. -/
def wneg_i32 (n : Std.I32) : Std.I32 := core.num.I32.wrapping_sub 0#i32 n

/-- `z` scaled by `2^-e`, `e` its exponent: how `a` and `c` are scaled. -/
def cunit_f64 (z : ComplexF64) : ComplexF64 := cscalbn_f64 z (wneg_i32 (expo_f64 z))

/-- `b` scaled by `2^-t`, `t = quadShift_f64 a b c`. -/
def quadB_f64 (a b c : ComplexF64) : ComplexF64 :=
  cscalbn_f64 b (wneg_i32 (quadShift_f64 a b c))

/-- `a` scaled by `2^(ec - 2t)`, for the discriminant; `ec` is the exponent of `c`. -/
def quadA_f64 (a b c : ComplexF64) : ComplexF64 :=
  cscalbn_f64 a (core.num.I32.wrapping_sub
    (core.num.I32.wrapping_sub (expo_f64 c) (quadShift_f64 a b c)) (quadShift_f64 a b c))

/-- The discriminant of the scaled coefficients. -/
def quadDisc_f64 (a b c : ComplexF64) : ComplexF64 :=
  discr_f64 (quadA_f64 a b c) (quadB_f64 a b c) (cunit_f64 c)

/-- With `β = quadB_f64 a b c` and `r = csqrt_f64 d`: `β + r` when
`s = β.re * r.re + β.im * r.im >= 0`, else `β - r`. -/
def quadT_f64 (a b c : ComplexF64) : ComplexF64 :=
  let β := quadB_f64 a b c
  let r := csqrt_f64 (quadDisc_f64 a b c)
  if β.re * r.re + β.im * r.im >= zero_f64 then cadd_f64 β r else csub_f64 β r

/-- `q = quadT_f64 · (-0.5)`, both parts scaled. -/
def quadQ_f64 (a b c : ComplexF64) : ComplexF64 := cscale_f64 (quadT_f64 a b c) negHalf_f64

/-- The roots in binary64. When `a == 0` (both parts compare equal to 0): no root when `b == 0`,
else one root `(-c') / b'` scaled by `2^(ec - eb)`, `c'` and `b'` being `c` and `b` scaled by
`2^-ec` and `2^-eb`. Otherwise two roots: `x1 = q / cunit_f64 a` scaled by `2^(t - ea)`, and
`x2 = cunit_f64 c / q` scaled by `2^(ec - t)`, or `(+0, +0)` when `q == 0`. Unused roots are
`(+0, +0)`. -/
def cquadRoots_f64 (a b c : ComplexF64) : QuadRootsF64 :=
  if a.re == zero_f64 && a.im == zero_f64 then
    if b.re == zero_f64 && b.im == zero_f64 then
      { count := 0#usize, x1 := czero_f64, x2 := czero_f64 }
    else
      { count := 1#usize,
        x1 := cscalbn_f64
          (cdiv_f64 (cneg_f64 (cunit_f64 c)) (cunit_f64 b))
          (core.num.I32.wrapping_sub (expo_f64 c) (expo_f64 b)),
        x2 := czero_f64 }
  else
    let t := quadShift_f64 a b c
    let q := quadQ_f64 a b c
    { count := 2#usize,
      x1 := cscalbn_f64 (cdiv_f64 q (cunit_f64 a)) (core.num.I32.wrapping_sub t (expo_f64 a)),
      x2 := if q.re == zero_f64 && q.im == zero_f64 then czero_f64
        else cscalbn_f64 (cdiv_f64 (cunit_f64 c) q) (core.num.I32.wrapping_sub (expo_f64 c) t) }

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

/-- The Rust square root is exactly `csqrt_f64`, and cannot fail (with libm's `sqrt` and `hypot`
modeled as unknown functions that always return). -/
theorem sqrt_f64_eq (w : ComplexF64) : sqrt_f64 w = ok (csqrt_f64 w) := by
  unfold sqrt_f64 csqrt_f64 csqrtMain_f64
  by_cases h4 : w.im < zero_f64 <;>
    cases h1 : (w.re == zero_f64) <;> cases h2 : (w.im == zero_f64) <;>
    cases h3 : (w.re >= zero_f64 : Bool) <;>
    simp_all [lift, zero_f64, two_f64, libm.math.hypot.hypot, libm.math.sqrt.sqrt,
      core.f64.is_sign_negative, isNaN_false_of_beq_zero_f64] <;>
    first
    | exact ⟨rfl, rfl⟩
    | (by_cases h5 : core.f64.signBit w.im = true <;>
        simp only [h5, ↓reduceIte, Bool.false_eq_true] <;> rfl)

/-- The Rust exponent is exactly `expo_f64`, and cannot fail (with libm's `ilogb` modeled as an
unknown function that always returns). -/
theorem exponent_f64_eq (z : ComplexF64) : exponent_f64 z = ok (expo_f64 z) := by
  unfold exponent_f64 expo_f64
  cases h1 : z.re.isFinite <;> cases h2 : z.im.isFinite <;>
    cases h3 : (z.re == zero_f64) <;> cases h4 : (z.im == zero_f64) <;>
    simp_all [lift, zero_f64, core.f64.is_finite, libm.math.ilogb.ilogb, global_simps]

/-- The Rust scaling is exactly `cscalbn_f64`, and cannot fail. -/
theorem scale_exponent_f64_eq (z : ComplexF64) (n : Std.I32) :
    scale_exponent_f64 z n = ok (cscalbn_f64 z n) := by
  simp only [scale_exponent_f64, libm.math.scalbn.scalbn, bind_ok, cscalbn_f64]

/-- The shift `n >> 1` never fails and is `halve_i32`. -/
theorem shift_one_eq (n : Std.I32) : (n >>> 1#i32 : Result Std.I32) = ok (halve_i32 n) := rfl

/-- A choice between two results that both succeed. -/
theorem ite_ok {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then ok x else ok y) = ok (if p then x else y) := by split_ifs <;> rfl

/-- Two nested tests choosing a field, as one test of both. -/
theorem quadRoots_ite (p q : Bool) (n : Std.Usize) (x z w : ComplexF64) :
    (if p = true then (if q = true then QuadRootsF64.mk n x z else QuadRootsF64.mk n x w)
      else QuadRootsF64.mk n x w) = QuadRootsF64.mk n x (if (p && q) = true then z else w) := by
  cases p <;> cases q <;> rfl

/-- The Rust roots are exactly `cquadRoots_f64`, and cannot fail (with libm's `ilogb`, `scalbn`,
`sqrt` and `hypot` modeled as unknown functions that always return). -/
theorem quad_roots_f64_eq (a b c : ComplexF64) :
    quad_roots_f64 a b c = ok (cquadRoots_f64 a b c) := by
  unfold quad_roots_f64
  simp only [exponent_f64_eq, scale_exponent_f64_eq, div_f64_eq, neg_f64_eq, lift, bind_ok,
    shift_one_eq, disc_f64_eq, sqrt_f64_eq, add_f64_eq, sub_f64_eq, scale_f64_eq, ite_ok]
  have e : zero_f64 = Float.ofBits 0 := rfl
  unfold cquadRoots_f64
  simp only [e]
  cases h1 : (a.re == Float.ofBits 0) <;> cases h2 : (a.im == Float.ofBits 0) <;>
    cases h3 : (b.re == Float.ofBits 0) <;> cases h4 : (b.im == Float.ofBits 0) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and] <;>
    first
    | rfl
    | exact congrArg ok (quadRoots_ite _ _ _ _ _ _)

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

/-- `scalbn` keeps the imaginary part a zero. -/
theorem cscalbn_f64_im_zero (hscal : ScalbnKeepsZero_f64) (z : ComplexF64) (n : Std.I32)
    (h : z.im.isFinite = true) (h0 : real_f64 z.im = 0) :
    (cscalbn_f64 z n).im.isFinite = true ∧ real_f64 (cscalbn_f64 z n).im = 0 :=
  hscal z.im n h h0

/-- `x` is a zero: finite, of value 0. -/
def IsZero_f64 (x : Float) : Prop := x.isFinite = true ∧ real_f64 x = 0

/-- The product and its error are zeros when a factor is a zero and the other is finite, of size at
most `2^990`. -/
theorem twoProd_f64_zero {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hxm : |real_f64 x| ≤ 2 ^ (990 : ℤ)) (hym : |real_f64 y| ≤ 2 ^ (990 : ℤ))
    (h : real_f64 x = 0 ∨ real_f64 y = 0) :
    IsZero_f64 (twoProd_f64 x y).1 ∧ IsZero_f64 (twoProd_f64 x y).2 := by
  have mul : ∀ u v : Float, u.isFinite = true → v.isFinite = true →
      (real_f64 u = 0 ∨ real_f64 v = 0) → IsZero_f64 (u * v) := by
    intro u v hu hv h
    rcases h with h | h
    · exact zero_mul_f64 u v hu h hv
    · exact mul_zero_f64 u v hu hv h
  have sub : ∀ u v : Float, IsZero_f64 u → IsZero_f64 v → IsZero_f64 (u - v) :=
    fun u v hu hv => sub_zero_zero_f64 u v hu.1 hu.2 hv.1 hv.2
  have split : ∀ z : Float, z.isFinite = true → |real_f64 z| ≤ 2 ^ (990 : ℤ) →
      (splitPair_f64 z).1.isFinite = true ∧ (splitPair_f64 z).2.isFinite = true ∧
      (real_f64 z = 0 → real_f64 (splitPair_f64 z).1 = 0 ∧ real_f64 (splitPair_f64 z).2 = 0) := by
    intro z hz hzm
    obtain ⟨f1, f2, v1, v2⟩ := splitPair_f64_real z hz hzm
    have r0 : rn 0 = 0 := Model.roundAt_zero _
    refine ⟨f1, f2, fun h0 => ?_⟩
    rw [v1, v2, h0]
    simp only [mul_zero, r0, sub_zero, and_self]
  obtain ⟨x1, x2, xz⟩ := split x hx hxm
  obtain ⟨y1, y2, yz⟩ := split y hy hym
  have h11 := mul _ _ x1 y1 (h.imp (fun h => (xz h).1) (fun h => (yz h).1))
  have h12 := mul _ _ x1 y2 (h.imp (fun h => (xz h).1) (fun h => (yz h).2))
  have h21 := mul _ _ x2 y1 (h.imp (fun h => (xz h).2) (fun h => (yz h).1))
  have h22 := mul _ _ x2 y2 (h.imp (fun h => (xz h).2) (fun h => (yz h).2))
  have hp := mul x y hx hy h
  exact ⟨hp, sub _ _ h22 (sub _ _ (sub _ _ (sub _ _ hp h11) h21) h12)⟩

/-- Adding such a product to a sum of zeros leaves zeros. -/
theorem addProduct_f64_zero {t : Float × Float} {x y : Float} (ht : IsZero_f64 t.1)
    (ht' : IsZero_f64 t.2) (h : IsZero_f64 (twoProd_f64 x y).1 ∧ IsZero_f64 (twoProd_f64 x y).2) :
    IsZero_f64 (addProduct_f64 t x y).1 ∧ IsZero_f64 (addProduct_f64 t x y).2 := by
  have add : ∀ u v : Float, IsZero_f64 u → IsZero_f64 v → IsZero_f64 (u + v) :=
    fun u v hu hv => add_zero_zero_f64 u v hu.1 hu.2 hv.1 hv.2
  have sub : ∀ u v : Float, IsZero_f64 u → IsZero_f64 v → IsZero_f64 (u - v) :=
    fun u v hu hv => sub_zero_zero_f64 u v hu.1 hu.2 hv.1 hv.2
  have hs := add _ _ ht h.1
  have hsum : IsZero_f64 (twoSum_f64 t.1 (twoProd_f64 x y).1).1 ∧
      IsZero_f64 (twoSum_f64 t.1 (twoProd_f64 x y).1).2 := by
    unfold twoSum_f64
    dsimp only
    split
    · exact ⟨hs, sub _ _ h.1 (sub _ _ hs ht)⟩
    · exact ⟨hs, sub _ _ ht (sub _ _ hs h.1)⟩
  exact ⟨hsum.1, add _ _ ht' (add _ _ h.2 hsum.2)⟩

/-- **Real coefficients give a real discriminant**, binary64: when the imaginary parts are zeros and
the real parts are finite, of size at most `2^980`, the computed imaginary part is a zero. -/
theorem discr_f64_im_zero (a b c : ComplexF64)
    (ha : a.re.isFinite = true) (ham : |real_f64 a.re| ≤ 2 ^ (980 : ℤ))
    (hai : a.im.isFinite = true) (hai0 : real_f64 a.im = 0)
    (hb : b.re.isFinite = true) (hbm : |real_f64 b.re| ≤ 2 ^ (980 : ℤ))
    (hbi : b.im.isFinite = true) (hbi0 : real_f64 b.im = 0)
    (hc : c.re.isFinite = true) (hcm : |real_f64 c.re| ≤ 2 ^ (980 : ℤ))
    (hci : c.im.isFinite = true) (hci0 : real_f64 c.im = 0) :
    (discr_f64 a b c).im.isFinite = true ∧ real_f64 (discr_f64 a b c).im = 0 := by
  obtain ⟨⟨k4f, k4v⟩, ⟨k5f, k5v⟩, ⟨k2f, k2v⟩⟩ := disc_constants_f64
  have scale : ∀ k x : Float, k.isFinite = true → |real_f64 k| ≤ 2 ^ (2 : ℤ) → x.isFinite = true →
      |real_f64 x| ≤ 2 ^ (980 : ℤ) →
      (k * x).isFinite = true ∧ |real_f64 (k * x)| ≤ 2 ^ (990 : ℤ) := by
    intro k x hk hkm hx hxm
    have h : |real_f64 k * real_f64 x| ≤ 2 ^ (990 : ℤ) := by
      rw [abs_mul]
      calc |real_f64 k| * |real_f64 x| ≤ 2 ^ (2 : ℤ) * 2 ^ (980 : ℤ) :=
            mul_le_mul hkm hxm (abs_nonneg _) (by positivity)
        _ = 2 ^ (982 : ℤ) := by rw [← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨f, v⟩ := mul_ok_f64 hk hx (h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    exact ⟨f, by rw [v]; exact abs_rn_le _ (by norm_num) h⟩
  have zero_le : ∀ x : Float, real_f64 x = 0 → |real_f64 x| ≤ 2 ^ (990 : ℤ) := by
    intro x h; rw [h, abs_zero]; positivity
  obtain ⟨arf, arm⟩ := scale _ _ k4f (by rw [k4v]; norm_num) ha ham
  obtain ⟨brf, brm⟩ := scale _ _ k2f (by rw [k2v]; norm_num) hb hbm
  obtain ⟨aif, ai0⟩ := mul_zero_f64 _ _ k5f hai hai0
  have nf := isFinite_neg_f64 _ aif
  have n0 : real_f64 (-(Float.ofBits 4616189618054758400 * a.im)) = 0 := by
    rw [real_neg_f64 _ aif, ai0, neg_zero]
  have hcm' : |real_f64 c.re| ≤ 2 ^ (990 : ℤ) :=
    hcm.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have h1 := twoProd_f64_zero brf hbi brm (zero_le _ hbi0) (Or.inr hbi0)
  have h2 := addProduct_f64_zero h1.1 h1.2
    (twoProd_f64_zero arf hci arm (zero_le _ hci0) (Or.inr hci0))
  have h3 := addProduct_f64_zero h2.1 h2.2
    (twoProd_f64_zero nf hc (zero_le _ n0) hcm' (Or.inl n0))
  unfold discr_f64
  dsimp only
  split_ifs with hz
  · rw [Bool.and_eq_true] at hz
    exact zero_of_beq_f64 _ hz.2
  · exact add_zero_zero_f64 _ _ h3.1.1 h3.1.2 h3.2.1 h3.2.2

/-- **Real coefficients give roots with imaginary part `±0`**, binary64. Let `a`, `b`, `c` have
zeros (finite, of value 0) as imaginary parts and `a.re` be finite, of nonzero value. Write `α =
cunit_f64 a`, `β = quadB_f64 a b c`, `γ = cunit_f64 c` and `δ = quadA_f64 a b c` for the scaled
coefficients. Suppose the real parts of `β`, `γ` and `δ` are finite, of size at most `2^980`; that
of `α` is finite, of nonzero value; the computed discriminant `d = quadDisc_f64 a b c` has a finite
real part of value `D` with `0 ≤ D ≤ maxFinite/2`; the computed `q = quadQ_f64 a b c` has a finite
real part; `DividesExactly_f64 α`, and `DividesExactly_f64 q` when `q.re`'s value is not 0. Then,
given `SqrtRounded_f64`, `HypotOfZero_f64` and `ScalbnKeepsZero_f64`, `cquadRoots_f64 a b c` has two
roots, both with an imaginary part that is a zero. -/
theorem cquadRoots_f64_real_im_zero (a b c : ComplexF64)
    (ha : a.re.isFinite = true) (ha0 : real_f64 a.re ≠ 0)
    (hai : a.im.isFinite = true) (hai0 : real_f64 a.im = 0)
    (hbi : b.im.isFinite = true) (hbi0 : real_f64 b.im = 0)
    (hci : c.im.isFinite = true) (hci0 : real_f64 c.im = 0)
    (hβ : (quadB_f64 a b c).re.isFinite = true)
    (hβm : |real_f64 (quadB_f64 a b c).re| ≤ 2 ^ (980 : ℤ))
    (hγ : (cunit_f64 c).re.isFinite = true)
    (hγm : |real_f64 (cunit_f64 c).re| ≤ 2 ^ (980 : ℤ))
    (hδ : (quadA_f64 a b c).re.isFinite = true)
    (hδm : |real_f64 (quadA_f64 a b c).re| ≤ 2 ^ (980 : ℤ))
    (hα : (cunit_f64 a).re.isFinite = true) (hα0 : real_f64 (cunit_f64 a).re ≠ 0)
    (hd : (quadDisc_f64 a b c).re.isFinite = true)
    (hD : 0 ≤ real_f64 (quadDisc_f64 a b c).re)
    (hDm : 2 * real_f64 (quadDisc_f64 a b c).re ≤ maxFinite_f64)
    (hq : (quadQ_f64 a b c).re.isFinite = true)
    (hdiva : DividesExactly_f64 (cunit_f64 a))
    (hdivq : real_f64 (quadQ_f64 a b c).re ≠ 0 → DividesExactly_f64 (quadQ_f64 a b c))
    (hsqrt : SqrtRounded_f64) (hhyp : HypotOfZero_f64) (hscal : ScalbnKeepsZero_f64) :
    (cquadRoots_f64 a b c).count = 2#usize ∧
    (cquadRoots_f64 a b c).x1.im.isFinite = true ∧ real_f64 (cquadRoots_f64 a b c).x1.im = 0 ∧
    (cquadRoots_f64 a b c).x2.im.isFinite = true ∧ real_f64 (cquadRoots_f64 a b c).x2.im = 0 := by
  -- The scaled coefficients are real.
  obtain ⟨hαi, hαi0⟩ : (cunit_f64 a).im.isFinite = true ∧ real_f64 (cunit_f64 a).im = 0 :=
    cscalbn_f64_im_zero hscal a _ hai hai0
  obtain ⟨hβi, hβi0⟩ : (quadB_f64 a b c).im.isFinite = true ∧ real_f64 (quadB_f64 a b c).im = 0 :=
    cscalbn_f64_im_zero hscal b _ hbi hbi0
  obtain ⟨hγi, hγi0⟩ : (cunit_f64 c).im.isFinite = true ∧ real_f64 (cunit_f64 c).im = 0 :=
    cscalbn_f64_im_zero hscal c _ hci hci0
  obtain ⟨hδi, hδi0⟩ : (quadA_f64 a b c).im.isFinite = true ∧ real_f64 (quadA_f64 a b c).im = 0 :=
    cscalbn_f64_im_zero hscal a _ hai hai0
  -- The discriminant's imaginary part is a zero.
  have hdi : (quadDisc_f64 a b c).im.isFinite = true ∧ real_f64 (quadDisc_f64 a b c).im = 0 :=
    discr_f64_im_zero _ _ _ hδ hδm hδi hδi0 hβ hβm hβi hβi0 hγ hγm hγi hγi0
  -- So is the square root's.
  obtain ⟨hri, hri0⟩ := csqrt_f64_im_zero (quadDisc_f64 a b c) hd hD hDm hdi.1 hdi.2 hsqrt hhyp
  -- And `q`'s.
  have hqi : (quadQ_f64 a b c).im.isFinite = true ∧ real_f64 (quadQ_f64 a b c).im = 0 := by
    have hti : (quadT_f64 a b c).im.isFinite = true ∧ real_f64 (quadT_f64 a b c).im = 0 := by
      unfold quadT_f64
      dsimp only
      split
      · exact add_zero_zero_f64 _ _ hβi hβi0 hri hri0
      · exact sub_zero_zero_f64 _ _ hβi hβi0 hri hri0
    exact zero_mul_f64 _ negHalf_f64 hti.1 hti.2 negHalf_isFinite_f64
  have hnz : (a.re == zero_f64 && a.im == zero_f64) = false := by
    rw [show (a.re == zero_f64) = false by simpa [bne] using bne_zero_f64 _ ha ha0,
      Bool.false_and]
  unfold cquadRoots_f64
  simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨y1, y10⟩ := cdiv_f64_im_zero _ _ hq hqi.1 hqi.2 hα hα0 hαi hαi0 hdiva hscal
  obtain ⟨x1, x10⟩ := cscalbn_f64_im_zero hscal _
    (core.num.I32.wrapping_sub (quadShift_f64 a b c) (expo_f64 a)) y1 y10
  refine ⟨trivial, x1, x10, ?_⟩
  split
  · exact ⟨zero_isFinite_f64, real_f64_zero⟩
  · rename_i hne
    have hq0 : real_f64 (quadQ_f64 a b c).re ≠ 0 := by
      intro h0
      apply hne
      rw [beq_zero_f64 _ hq h0, beq_zero_f64 _ hqi.1 hqi.2, Bool.and_self]
    obtain ⟨y2, y20⟩ := cdiv_f64_im_zero _ _ hγ hγi hγi0 hq hq0 hqi.1 hqi.2 (hdivq hq0) hscal
    exact cscalbn_f64_im_zero hscal _ _ y2 y20

end conjure_dsp_lib.complex

end
