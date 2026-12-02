module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.FmaFacts
public import ConjureDSPLib.Complex.Basic

/-!
# Complex numbers in f64: what the translated Rust does

About `ComplexF64::new`, `add_f64`, `sub_f64`, `neg_f64`, `conj_f64`, `scale_f64`, `norm_sqr_f64`,
`mul_f64`, `mul_fma_f64` and `div_f64` from `src/complex.rs`, as Aeneas translated them. This file
proves:

1. `ComplexF64.new_eq`, `add_f64_eq`, `sub_f64_eq`, `neg_f64_eq`, `conj_f64_eq`, `scale_f64_eq`,
   `norm_sqr_f64_eq`, `mul_f64_eq`, `mul_fma_f64_eq`, `div_f64_eq`: each function never fails and
   returns exactly the formula below (`cadd_f64` and the others), each operation in Lean's `Float`
   (IEEE binary64), in the code's order and grouping. Division calls libm's `ilogb` and
   `scalbn`, modelled as unknown functions (`libm.ilogbModel_f64`, `libm.scalbnModel_f64`,
   `Code/FunsExternal.lean`).
2. Exact identities, bit for bit, for every argument (infinities and signed zeros included;
   a NaN only as the model's single NaN):
   `cconj_cconj_f64` (the conjugate of the conjugate is the number itself), `cadd_comm_f64` and
   `cmul_comm_f64` (addition and multiplication commute).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.complex

/-- The binary64 number `+0` (bits `0`), the constant the translated division compares with. -/
def zero_f64 : Float := Float.ofBits 0

/-- `z + w` in binary64: `(a + c, b + d)`. -/
def cadd_f64 (z w : ComplexF64) : ComplexF64 := { re := z.re + w.re, im := z.im + w.im }

/-- `z - w` in binary64: `(a - c, b - d)`. -/
def csub_f64 (z w : ComplexF64) : ComplexF64 := { re := z.re - w.re, im := z.im - w.im }

/-- `-z` in binary64: `(-a, -b)`. -/
def cneg_f64 (z : ComplexF64) : ComplexF64 := { re := -z.re, im := -z.im }

/-- The conjugate in binary64: `(a, -b)`. -/
def cconj_f64 (z : ComplexF64) : ComplexF64 := { re := z.re, im := -z.im }

/-- `z` times a real `r` in binary64: `(a * r, b * r)`. -/
def cscale_f64 (z : ComplexF64) (r : Float) : ComplexF64 := { re := z.re * r, im := z.im * r }

/-- The squared magnitude in binary64: `a * a + b * b`. -/
def cnormSqr_f64 (z : ComplexF64) : Float := z.re * z.re + z.im * z.im

/-- `z · w` in binary64: `re = a * c - b * d`, `im = a * d + b * c`. -/
def cmul_f64 (z w : ComplexF64) : ComplexF64 :=
  { re := z.re * w.re - z.im * w.im, im := z.re * w.im + z.im * w.re }

/-- `z · w` in binary64 with fused multiply-adds: `re = fma(a, c, -(b * d))`,
`im = fma(a, d, b * c)`, each `fma` rounded once. -/
def cmulFma_f64 (z w : ComplexF64) : ComplexF64 :=
  { re := z.re.fma w.re (-(z.im * w.im)), im := z.re.fma w.im (z.im * w.re) }

/-- The division without scaling, in binary64: `re = (a * c + b * d) / (c * c + d * d)`,
`im = (b * c - a * d) / (c * c + d * d)`. -/
def cdivUnscaled_f64 (a b c d : Float) : ComplexF64 :=
  { re := (a * c + b * d) / (c * c + d * d), im := (b * c - a * d) / (c * c + d * d) }

/-- The power of two the division scales by: `nk = 0.wrapping_sub(ilogb(max(|c|, |d|)))`, with
libm's `ilogb` an unknown function. -/
def divShift_f64 (w : ComplexF64) : Std.I32 :=
  core.num.I32.wrapping_sub 0#i32
    (libm.ilogbModel_f64 (core.f64.max (core.f64.abs w.re) (core.f64.abs w.im)))

/-- The division with the divisor scaled by `scalbn(·, n)`: the unscaled division of `z` by
`(scalbn(c, n), scalbn(d, n))`, each part of the quotient then scaled by `scalbn(·, n)`; libm's
`scalbn` is an unknown function. -/
def cdivScaled_f64 (n : Std.I32) (z w : ComplexF64) : ComplexF64 :=
  let q := cdivUnscaled_f64 z.re z.im (libm.scalbnModel_f64 w.re n) (libm.scalbnModel_f64 w.im n)
  { re := libm.scalbnModel_f64 q.re n, im := libm.scalbnModel_f64 q.im n }

/-- `z / w` in binary64: when `c` and `d` are finite and not both zero, the scaled division with
`n = divShift_f64 w`; otherwise the unscaled one. -/
def cdiv_f64 (z w : ComplexF64) : ComplexF64 :=
  if w.re.isFinite && w.im.isFinite && (w.re != zero_f64 || w.im != zero_f64) then
    cdivScaled_f64 (divShift_f64 w) z w
  else cdivUnscaled_f64 z.re z.im w.re w.im

/-! ## What the translated code computes -/

/-- `ComplexF64::new` never fails and builds the number from its two parts. -/
theorem ComplexF64.new_eq (re im : Float) : ComplexF64.new re im = ok { re := re, im := im } :=
  rfl

/-- The Rust addition is exactly `cadd_f64`, and cannot fail. -/
theorem add_f64_eq (z w : ComplexF64) : add_f64 z w = ok (cadd_f64 z w) := rfl

/-- The Rust subtraction is exactly `csub_f64`, and cannot fail. -/
theorem sub_f64_eq (z w : ComplexF64) : sub_f64 z w = ok (csub_f64 z w) := rfl

/-- The Rust negation is exactly `cneg_f64`, and cannot fail. -/
theorem neg_f64_eq (z : ComplexF64) : neg_f64 z = ok (cneg_f64 z) := rfl

/-- The Rust conjugate is exactly `cconj_f64`, and cannot fail. -/
theorem conj_f64_eq (z : ComplexF64) : conj_f64 z = ok (cconj_f64 z) := rfl

/-- The Rust scaling is exactly `cscale_f64`, and cannot fail. -/
theorem scale_f64_eq (z : ComplexF64) (r : Float) : scale_f64 z r = ok (cscale_f64 z r) := rfl

/-- The Rust squared magnitude is exactly `cnormSqr_f64`, and cannot fail. -/
theorem norm_sqr_f64_eq (z : ComplexF64) : norm_sqr_f64 z = ok (cnormSqr_f64 z) := rfl

/-- The Rust multiplication is exactly `cmul_f64`, and cannot fail. -/
theorem mul_f64_eq (z w : ComplexF64) : mul_f64 z w = ok (cmul_f64 z w) := rfl

/-- The Rust fused multiplication is exactly `cmulFma_f64`, and cannot fail. -/
theorem mul_fma_f64_eq (z w : ComplexF64) : mul_fma_f64 z w = ok (cmulFma_f64 z w) := by
  simp only [mul_fma_f64, lift, bind_ok]
  rfl

/-- The Rust division is exactly `cdiv_f64`, and cannot fail (with libm's `ilogb` and `scalbn`
modelled as unknown functions that always return). -/
theorem div_f64_eq (z w : ComplexF64) : div_f64 z w = ok (cdiv_f64 z w) := by
  unfold div_f64 cdiv_f64
  cases h1 : w.re.isFinite <;> cases h2 : w.im.isFinite <;>
    cases h3 : (w.re != zero_f64) <;> cases h4 : (w.im != zero_f64) <;>
    simp_all [lift, zero_f64, core.f64.is_finite, div_unscaled_f64, cdivUnscaled_f64,
      cdivScaled_f64, divShift_f64, libm.math.ilogb.ilogb, libm.math.scalbn.scalbn] <;>
    exact ⟨rfl, rfl⟩

/-! ## Exact identities -/

/-- Two binary64 numbers with the same unpacked value in Lean's model are the same number. -/
theorem eq_of_unpack_eq_f64 (x y : Float) (h : x.toModel.unpack = y.toModel.unpack) : x = y := by
  have hm : x.toModel = y.toModel := by
    rw [← Model.toFloatModel_ofFloatModel x.toModel, ← Model.toFloatModel_ofFloatModel y.toModel,
      Model.toFloatModel_eq_iff]
    exact h
  cases x; cases y; cases hm; rfl

/-- Lean's binary64 negation negates the unpacked value. -/
theorem unpack_neg_f64 (x : Float) : (-x).toModel.unpack = x.toModel.unpack.neg := by
  change (Float.Model.pack x.toModel.unpack.neg).unpack = _
  change Model.toModel (Model.ofFloatModel (Float.Model.pack x.toModel.unpack.neg)) = _
  rw [Model.ofFloatModel_pack]
  change Model.toModel (Model.ofModel FloatFormat.binary64 (Float.Model.UnpackedFloat.neg
    (Model.toModel (Model.ofFloatModel x.toModel)))) = _
  rw [toModel_ofModel_neg_toModel (by decide), Model.toModel_neg (by decide)]
  rfl

/-- Negating a binary64 number twice gives it back, bit for bit. -/
theorem neg_neg_f64 (x : Float) : -(-x) = x := by
  apply eq_of_unpack_eq_f64
  rw [unpack_neg_f64, unpack_neg_f64, unpacked_neg_neg]

/-- Binary64 addition commutes, bit for bit. -/
theorem add_comm_f64 (x y : Float) : x + y = y + x := by
  change Float.ofModel (Float.Model.pack (Float.Model.UnpackedFloat.add _ x.toModel.unpack
    y.toModel.unpack)) = Float.ofModel (Float.Model.pack (Float.Model.UnpackedFloat.add _
    y.toModel.unpack x.toModel.unpack))
  rw [unpacked_add_comm]

/-- Binary64 multiplication commutes, bit for bit. -/
theorem mul_comm_f64 (x y : Float) : x * y = y * x := by
  change Float.ofModel (Float.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
    y.toModel.unpack)) = Float.ofModel (Float.Model.pack (Float.Model.UnpackedFloat.mul _
    y.toModel.unpack x.toModel.unpack))
  rw [unpacked_mul_comm]

/-- **The conjugate of the conjugate**, in binary64: `cconj_f64 (cconj_f64 z) = z`, bit for bit,
for every `z`. -/
theorem cconj_cconj_f64 (z : ComplexF64) : cconj_f64 (cconj_f64 z) = z := by
  simp only [cconj_f64, neg_neg_f64]

/-- **Addition commutes**, in binary64, bit for bit, for every `z` and `w`. -/
theorem cadd_comm_f64 (z w : ComplexF64) : cadd_f64 z w = cadd_f64 w z := by
  simp only [cadd_f64, add_comm_f64 z.re, add_comm_f64 z.im]

/-- **Multiplication commutes**, in binary64, bit for bit, for every `z` and `w`: each product
and each sum commutes. -/
theorem cmul_comm_f64 (z w : ComplexF64) : cmul_f64 z w = cmul_f64 w z := by
  simp only [cmul_f64, mul_comm_f64 z.re, mul_comm_f64 z.im, add_comm_f64 (w.re * z.im)]

end conjure_dsp_lib.complex

end
