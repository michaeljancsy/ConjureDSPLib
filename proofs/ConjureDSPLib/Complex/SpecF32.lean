module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.FmaFacts
public import ConjureDSPLib.Complex.Basic

/-!
# Complex numbers in f32: what the translated Rust does

About `ComplexF32::new`, `add_f32`, `sub_f32`, `neg_f32`, `conj_f32`, `scale_f32`, `norm_sqr_f32`,
`mul_f32`, `mul_fma_f32` and `div_f32` from `src/complex.rs`, as Aeneas translated them. This file
proves:

1. `ComplexF32.new_eq`, `add_f32_eq`, `sub_f32_eq`, `neg_f32_eq`, `conj_f32_eq`, `scale_f32_eq`,
   `norm_sqr_f32_eq`, `mul_f32_eq`, `mul_fma_f32_eq`, `div_f32_eq`: each function never fails and
   returns exactly the formula below (`cadd_f32` and the others), each operation in Lean's `Float32`
   (IEEE binary32), in the code's order and grouping. Division calls libm's `ilogb` and
   `scalbn`, modelled as unknown functions (`libm.ilogbModel_f32`, `libm.scalbnModel_f32`,
   `Code/FunsExternal.lean`).
2. Exact identities, bit for bit, for every argument (infinities and signed zeros included;
   a NaN only as the model's single NaN):
   `cconj_cconj_f32` (the conjugate of the conjugate is the number itself), `cadd_comm_f32` and
   `cmul_comm_f32` (addition and multiplication commute).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.complex

/-- The binary32 number `+0` (bits `0`), the constant the translated division compares with. -/
def zero_f32 : Float32 := Float32.ofBits 0

/-- `z + w` in binary32: `(a + c, b + d)`. -/
def cadd_f32 (z w : ComplexF32) : ComplexF32 := { re := z.re + w.re, im := z.im + w.im }

/-- `z - w` in binary32: `(a - c, b - d)`. -/
def csub_f32 (z w : ComplexF32) : ComplexF32 := { re := z.re - w.re, im := z.im - w.im }

/-- `-z` in binary32: `(-a, -b)`. -/
def cneg_f32 (z : ComplexF32) : ComplexF32 := { re := -z.re, im := -z.im }

/-- The conjugate in binary32: `(a, -b)`. -/
def cconj_f32 (z : ComplexF32) : ComplexF32 := { re := z.re, im := -z.im }

/-- `z` times a real `r` in binary32: `(a * r, b * r)`. -/
def cscale_f32 (z : ComplexF32) (r : Float32) : ComplexF32 := { re := z.re * r, im := z.im * r }

/-- The squared magnitude in binary32: `a * a + b * b`. -/
def cnormSqr_f32 (z : ComplexF32) : Float32 := z.re * z.re + z.im * z.im

/-- `z · w` in binary32: `re = a * c - b * d`, `im = a * d + b * c`. -/
def cmul_f32 (z w : ComplexF32) : ComplexF32 :=
  { re := z.re * w.re - z.im * w.im, im := z.re * w.im + z.im * w.re }

/-- `z · w` in binary32 with fused multiply-adds: `re = fma(a, c, -(b * d))`,
`im = fma(a, d, b * c)`, each `fma` rounded once. -/
def cmulFma_f32 (z w : ComplexF32) : ComplexF32 :=
  { re := z.re.fma w.re (-(z.im * w.im)), im := z.re.fma w.im (z.im * w.re) }

/-- The division without scaling, in binary32: `re = (a * c + b * d) / (c * c + d * d)`,
`im = (b * c - a * d) / (c * c + d * d)`. -/
def cdivUnscaled_f32 (a b c d : Float32) : ComplexF32 :=
  { re := (a * c + b * d) / (c * c + d * d), im := (b * c - a * d) / (c * c + d * d) }

/-- The power of two the division scales by: `nk = 0.wrapping_sub(ilogb(max(|c|, |d|)))`, with
libm's `ilogb` an unknown function. -/
def divShift_f32 (w : ComplexF32) : Std.I32 :=
  core.num.I32.wrapping_sub 0#i32
    (libm.ilogbModel_f32 (core.f32.max (core.f32.abs w.re) (core.f32.abs w.im)))

/-- The division with the divisor scaled by `scalbn(·, n)`: the unscaled division of `z` by
`(scalbn(c, n), scalbn(d, n))`, each part of the quotient then scaled by `scalbn(·, n)`; libm's
`scalbn` is an unknown function. -/
def cdivScaled_f32 (n : Std.I32) (z w : ComplexF32) : ComplexF32 :=
  let q := cdivUnscaled_f32 z.re z.im (libm.scalbnModel_f32 w.re n) (libm.scalbnModel_f32 w.im n)
  { re := libm.scalbnModel_f32 q.re n, im := libm.scalbnModel_f32 q.im n }

/-- `z / w` in binary32: when `c` and `d` are finite and not both zero, the scaled division with
`n = divShift_f32 w`; otherwise the unscaled one. -/
def cdiv_f32 (z w : ComplexF32) : ComplexF32 :=
  if w.re.isFinite && w.im.isFinite && (w.re != zero_f32 || w.im != zero_f32) then
    cdivScaled_f32 (divShift_f32 w) z w
  else cdivUnscaled_f32 z.re z.im w.re w.im

/-! ## What the translated code computes -/

/-- `ComplexF32::new` never fails and builds the number from its two parts. -/
theorem ComplexF32.new_eq (re im : Float32) : ComplexF32.new re im = ok { re := re, im := im } :=
  rfl

/-- The Rust addition is exactly `cadd_f32`, and cannot fail. -/
theorem add_f32_eq (z w : ComplexF32) : add_f32 z w = ok (cadd_f32 z w) := rfl

/-- The Rust subtraction is exactly `csub_f32`, and cannot fail. -/
theorem sub_f32_eq (z w : ComplexF32) : sub_f32 z w = ok (csub_f32 z w) := rfl

/-- The Rust negation is exactly `cneg_f32`, and cannot fail. -/
theorem neg_f32_eq (z : ComplexF32) : neg_f32 z = ok (cneg_f32 z) := rfl

/-- The Rust conjugate is exactly `cconj_f32`, and cannot fail. -/
theorem conj_f32_eq (z : ComplexF32) : conj_f32 z = ok (cconj_f32 z) := rfl

/-- The Rust scaling is exactly `cscale_f32`, and cannot fail. -/
theorem scale_f32_eq (z : ComplexF32) (r : Float32) : scale_f32 z r = ok (cscale_f32 z r) := rfl

/-- The Rust squared magnitude is exactly `cnormSqr_f32`, and cannot fail. -/
theorem norm_sqr_f32_eq (z : ComplexF32) : norm_sqr_f32 z = ok (cnormSqr_f32 z) := rfl

/-- The Rust multiplication is exactly `cmul_f32`, and cannot fail. -/
theorem mul_f32_eq (z w : ComplexF32) : mul_f32 z w = ok (cmul_f32 z w) := rfl

/-- The Rust fused multiplication is exactly `cmulFma_f32`, and cannot fail. -/
theorem mul_fma_f32_eq (z w : ComplexF32) : mul_fma_f32 z w = ok (cmulFma_f32 z w) := by
  simp only [mul_fma_f32, lift, bind_ok]
  rfl

/-- The Rust division is exactly `cdiv_f32`, and cannot fail (with libm's `ilogb` and `scalbn`
modelled as unknown functions that always return). -/
theorem div_f32_eq (z w : ComplexF32) : div_f32 z w = ok (cdiv_f32 z w) := by
  unfold div_f32 cdiv_f32
  cases h1 : w.re.isFinite <;> cases h2 : w.im.isFinite <;>
    cases h3 : (w.re != zero_f32) <;> cases h4 : (w.im != zero_f32) <;>
    simp_all [lift, zero_f32, core.f32.is_finite, div_unscaled_f32, cdivUnscaled_f32,
      cdivScaled_f32, divShift_f32, libm.math.ilogbf.ilogbf, libm.math.scalbn.scalbnf] <;>
    exact ⟨rfl, rfl⟩

/-! ## Exact identities -/

/-- Two binary32 numbers with the same unpacked value in Lean's model are the same number. -/
theorem eq_of_unpack_eq_f32 (x y : Float32) (h : x.toModel.unpack = y.toModel.unpack) : x = y := by
  have hm : x.toModel = y.toModel := by
    rw [← Model.toFloat32Model_ofFloat32Model x.toModel, ← Model.toFloat32Model_ofFloat32Model y.toModel,
      Model.toFloat32Model_eq_iff]
    exact h
  cases x; cases y; cases hm; rfl

/-- Lean's binary32 negation negates the unpacked value. -/
theorem unpack_neg_f32 (x : Float32) : (-x).toModel.unpack = x.toModel.unpack.neg := by
  change (Float32.Model.pack x.toModel.unpack.neg).unpack = _
  change Model.toModel (Model.ofFloat32Model (Float32.Model.pack x.toModel.unpack.neg)) = _
  rw [Model.ofFloat32Model_pack]
  change Model.toModel (Model.ofModel FloatFormat.binary32 (Float.Model.UnpackedFloat.neg
    (Model.toModel (Model.ofFloat32Model x.toModel)))) = _
  rw [toModel_ofModel_neg_toModel (by decide), Model.toModel_neg (by decide)]
  rfl

/-- Negating a binary32 number twice gives it back, bit for bit. -/
theorem neg_neg_f32 (x : Float32) : -(-x) = x := by
  apply eq_of_unpack_eq_f32
  rw [unpack_neg_f32, unpack_neg_f32, unpacked_neg_neg]

/-- Binary32 addition commutes, bit for bit. -/
theorem add_comm_f32 (x y : Float32) : x + y = y + x := by
  change Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.add _ x.toModel.unpack
    y.toModel.unpack)) = Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.add _
    y.toModel.unpack x.toModel.unpack))
  rw [unpacked_add_comm]

/-- Binary32 multiplication commutes, bit for bit. -/
theorem mul_comm_f32 (x y : Float32) : x * y = y * x := by
  change Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
    y.toModel.unpack)) = Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.mul _
    y.toModel.unpack x.toModel.unpack))
  rw [unpacked_mul_comm]

/-- **The conjugate of the conjugate**, in binary32: `cconj_f32 (cconj_f32 z) = z`, bit for bit,
for every `z`. -/
theorem cconj_cconj_f32 (z : ComplexF32) : cconj_f32 (cconj_f32 z) = z := by
  simp only [cconj_f32, neg_neg_f32]

/-- **Addition commutes**, in binary32, bit for bit, for every `z` and `w`. -/
theorem cadd_comm_f32 (z w : ComplexF32) : cadd_f32 z w = cadd_f32 w z := by
  simp only [cadd_f32, add_comm_f32 z.re, add_comm_f32 z.im]

/-- **Multiplication commutes**, in binary32, bit for bit, for every `z` and `w`: each product
and each sum commutes. -/
theorem cmul_comm_f32 (z w : ComplexF32) : cmul_f32 z w = cmul_f32 w z := by
  simp only [cmul_f32, mul_comm_f32 z.re, mul_comm_f32 z.im, add_comm_f32 (w.re * z.im)]

end conjure_dsp_lib.complex

end
