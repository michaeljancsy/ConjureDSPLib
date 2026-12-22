module

public import ConjureDSPLib.Clip.Basic
public import ConjureDSPLib.Complex.BridgeF64

/-!
# The soft clippers in f64: what the translated Rust does

About the `f64` functions of `src/clip.rs`, as Aeneas translated them. This file proves:

1. `cubic_f64_eq`, `tanh_f64_eq`, `algebraic_f64_eq`, `arctan_f64_eq`: each curve never fails and
   is exactly `cubicOut_f64`, `tanhOut_f64`, `algebraicOut_f64` or `arctanOut_f64`, the stated
   operations in Lean's `Float` (IEEE binary64).
2. `process_cubic_f64_spec`, `process_tanh_f64_spec`, `process_algebraic_f64_spec`,
   `process_arctan_f64_spec`: the block functions never fail, for any slice, and replace every
   sample `x` by `post * f(pre * x)`, `f` the curve of 1.

`tanh`, `atan` and `sqrt` are libm's, modeled as unknown functions that always return
(`Code/FunsExternal.lean`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex (one_f64 zero_f64)

namespace conjure_dsp_lib.clip

/-- The binary64 number -1. -/
def neg_one_f64 : Float := Float.ofBits 0xBFF0000000000000

/-- The binary64 number `2.0 / 3.0`, the cubic's limit. -/
def two_thirds_f64 : Float := Float.ofBits 0x4000000000000000 / Float.ofBits 0x4008000000000000

/-- `y` limited by comparisons to `2.0 / 3.0` in size: `2.0 / 3.0` if `y` is above it,
`-(2.0 / 3.0)` if `y` is below that, else `y` (so a NaN stays NaN). -/
def cubicLimit_f64 (y : Float) : Float :=
  if two_thirds_f64 < y then two_thirds_f64
  else if y < -two_thirds_f64 then -two_thirds_f64
  else y

/-- The cubic in binary64: `-(2.0 / 3.0)` if `v <= -1`, `2.0 / 3.0` if `v >= 1`, and
`v - ((v * v) * v) / 3`, limited to `2.0 / 3.0` in size, otherwise. -/
def cubicOut_f64 (v : Float) : Float :=
  if v ≤ neg_one_f64 then -two_thirds_f64
  else if one_f64 ≤ v then two_thirds_f64
  else cubicLimit_f64 (v - v * v * v / Float.ofBits 0x4008000000000000)

/-- The hyperbolic tangent in binary64: libm's `tanh`. -/
noncomputable def tanhOut_f64 (v : Float) : Float := libm.tanhModel_f64 v

/-- The algebraic curve in binary64, with `s = 1 + v * v`: `v / sqrt(s)`, except that when `s` is
`+∞` it is 1 if `v > 0` and -1 if not. -/
def algebraicOut_f64 (v : Float) : Float :=
  if (one_f64 + v * v) == core.f64.F64.INFINITY then
    if zero_f64 < v then one_f64 else neg_one_f64
  else v / libm.sqrtModel_f64 (one_f64 + v * v)

/-- The scaled arctangent in binary64: `(2 / PI) * atan((PI / 2) * v)`, with libm's `atan`. -/
noncomputable def arctanOut_f64 (v : Float) : Float :=
  Float.ofBits 0x4000000000000000 / core.f64.consts.PI *
    libm.atanModel_f64 (core.f64.consts.PI / Float.ofBits 0x4000000000000000 * v)

/-- The Rust cubic is exactly `cubicOut_f64`, and cannot fail. -/
theorem cubic_f64_eq (v : Float) : cubic_f64 v = ok (cubicOut_f64 v) := by
  simp only [cubic_f64, TWO_THIRDS_F64, bind_ok]
  change (if v ≤ neg_one_f64 then ok (-two_thirds_f64) else if one_f64 ≤ v then ok two_thirds_f64
    else if two_thirds_f64 < v - v * v * v / Float.ofBits 0x4008000000000000 then ok two_thirds_f64
    else if v - v * v * v / Float.ofBits 0x4008000000000000 < -two_thirds_f64
      then ok (-two_thirds_f64)
    else ok (v - v * v * v / Float.ofBits 0x4008000000000000)) = _
  unfold cubicOut_f64 cubicLimit_f64
  split_ifs <;> rfl

/-- The Rust `tanh_f64` is exactly `tanhOut_f64`, and cannot fail. -/
theorem tanh_f64_eq (v : Float) : tanh_f64 v = ok (tanhOut_f64 v) := rfl

/-- The Rust algebraic curve is exactly `algebraicOut_f64`, and cannot fail. -/
theorem algebraic_f64_eq (v : Float) : algebraic_f64 v = ok (algebraicOut_f64 v) := by
  simp only [algebraic_f64, libm.math.sqrt.sqrt, bind_ok]
  change (if (one_f64 + v * v) == core.f64.F64.INFINITY then
      if zero_f64 < v then ok one_f64 else ok neg_one_f64
    else ok (v / libm.sqrtModel_f64 (one_f64 + v * v))) = _
  unfold algebraicOut_f64
  split_ifs <;> rfl

/-- The Rust scaled arctangent is exactly `arctanOut_f64`, and cannot fail. -/
theorem arctan_f64_eq (v : Float) : arctan_f64 v = ok (arctanOut_f64 v) := by
  simp only [arctan_f64, PI_OVER_2_F64, TWO_OVER_PI_F64, libm.math.atan.atan, bind_ok]
  rfl

/-- The block cubic never fails, and replaces every sample `x` by
`post * cubicOut_f64 (pre * x)`. -/
theorem process_cubic_f64_spec (pre post : Float) (buf : Slice Float) :
    process_cubic_f64 pre post buf ⦃ fun r =>
      r.val = buf.val.map (fun x => post * cubicOut_f64 (pre * x)) ⦄ := by
  have h : (fun x : Slice Float × Std.Usize => process_cubic_f64_loop.body pre post x.1 x.2) =
      mapBody (fun x => post * cubicOut_f64 (pre * x)) := by
    funext x
    unfold process_cubic_f64_loop.body mapBody
    simp only [cubic_f64_eq, bind_ok]
    rfl
  have := mapLoop_spec (fun x => post * cubicOut_f64 (pre * x)) buf
  rw [← h] at this
  exact this

/-- The block `tanh` never fails, and replaces every sample `x` by
`post * tanhOut_f64 (pre * x)`. -/
theorem process_tanh_f64_spec (pre post : Float) (buf : Slice Float) :
    process_tanh_f64 pre post buf ⦃ fun r =>
      r.val = buf.val.map (fun x => post * tanhOut_f64 (pre * x)) ⦄ := by
  have h : (fun x : Slice Float × Std.Usize => process_tanh_f64_loop.body pre post x.1 x.2) =
      mapBody (fun x => post * tanhOut_f64 (pre * x)) := by
    funext x
    unfold process_tanh_f64_loop.body mapBody
    simp only [tanh_f64_eq, bind_ok]
    rfl
  have := mapLoop_spec (fun x => post * tanhOut_f64 (pre * x)) buf
  rw [← h] at this
  exact this

/-- The block algebraic curve never fails, and replaces every sample `x` by
`post * algebraicOut_f64 (pre * x)`. -/
theorem process_algebraic_f64_spec (pre post : Float) (buf : Slice Float) :
    process_algebraic_f64 pre post buf ⦃ fun r =>
      r.val = buf.val.map (fun x => post * algebraicOut_f64 (pre * x)) ⦄ := by
  have h : (fun x : Slice Float × Std.Usize => process_algebraic_f64_loop.body pre post x.1 x.2) =
      mapBody (fun x => post * algebraicOut_f64 (pre * x)) := by
    funext x
    unfold process_algebraic_f64_loop.body mapBody
    simp only [algebraic_f64_eq, bind_ok]
    rfl
  have := mapLoop_spec (fun x => post * algebraicOut_f64 (pre * x)) buf
  rw [← h] at this
  exact this

/-- The block scaled arctangent never fails, and replaces every sample `x` by
`post * arctanOut_f64 (pre * x)`. -/
theorem process_arctan_f64_spec (pre post : Float) (buf : Slice Float) :
    process_arctan_f64 pre post buf ⦃ fun r =>
      r.val = buf.val.map (fun x => post * arctanOut_f64 (pre * x)) ⦄ := by
  have h : (fun x : Slice Float × Std.Usize => process_arctan_f64_loop.body pre post x.1 x.2) =
      mapBody (fun x => post * arctanOut_f64 (pre * x)) := by
    funext x
    unfold process_arctan_f64_loop.body mapBody
    simp only [arctan_f64_eq, bind_ok]
    rfl
  have := mapLoop_spec (fun x => post * arctanOut_f64 (pre * x)) buf
  rw [← h] at this
  exact this

end conjure_dsp_lib.clip

end
