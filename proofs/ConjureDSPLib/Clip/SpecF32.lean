module

public import ConjureDSPLib.Clip.Basic
public import ConjureDSPLib.Complex.BridgeF32

/-!
# The soft clippers in f32: what the translated Rust does

About the `f32` functions of `src/clip.rs`, as Aeneas translated them. This file proves:

1. `cubic_f32_eq`, `tanh_f32_eq`, `algebraic_f32_eq`, `arctan_f32_eq`: each curve never fails and
   is exactly `cubicOut_f32`, `tanhOut_f32`, `algebraicOut_f32` or `arctanOut_f32`, the stated
   operations in Lean's `Float32` (IEEE binary32).
2. `process_cubic_f32_spec`, `process_tanh_f32_spec`, `process_algebraic_f32_spec`,
   `process_arctan_f32_spec`: the block functions never fail, for any slice, and replace every
   sample `x` by `post * f(pre * x)`, `f` the curve of 1.

`tanhf`, `atanf` and `sqrtf` are libm's, modeled as unknown functions that always return
(`Code/FunsExternal.lean`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex (one_f32 zero_f32)

namespace conjure_dsp_lib.clip

/-- The binary32 number -1. -/
def neg_one_f32 : Float32 := Float32.ofBits 0xBF800000

/-- The binary32 number `2.0 / 3.0`, the cubic's limit. -/
def two_thirds_f32 : Float32 := Float32.ofBits 0x40000000 / Float32.ofBits 0x40400000

/-- The cubic in binary32: `-(2.0 / 3.0)` if `v <= -1`, `2.0 / 3.0` if `v >= 1`, and
`v - ((v * v) * v) / 3` otherwise. -/
def cubicOut_f32 (v : Float32) : Float32 :=
  if v ≤ neg_one_f32 then -two_thirds_f32
  else if one_f32 ≤ v then two_thirds_f32
  else v - v * v * v / Float32.ofBits 0x40400000

/-- The hyperbolic tangent in binary32: libm's `tanhf`. -/
noncomputable def tanhOut_f32 (v : Float32) : Float32 := libm.tanhModel_f32 v

/-- The algebraic curve in binary32, with `s = 1 + v * v`: `v / sqrt(s)`, except that when `s` is
`+∞` it is 1 if `v > 0` and -1 if not. -/
def algebraicOut_f32 (v : Float32) : Float32 :=
  if (one_f32 + v * v) == core.f32.F32.INFINITY then
    if zero_f32 < v then one_f32 else neg_one_f32
  else v / libm.sqrtModel_f32 (one_f32 + v * v)

/-- The scaled arctangent in binary32: `(2 / PI) * atan((PI / 2) * v)`, with libm's `atanf`. -/
noncomputable def arctanOut_f32 (v : Float32) : Float32 :=
  Float32.ofBits 0x40000000 / core.f32.consts.PI *
    libm.atanModel_f32 (core.f32.consts.PI / Float32.ofBits 0x40000000 * v)

/-- The Rust cubic is exactly `cubicOut_f32`, and cannot fail. -/
theorem cubic_f32_eq (v : Float32) : cubic_f32 v = ok (cubicOut_f32 v) := by
  simp only [cubic_f32, TWO_THIRDS_F32, bind_ok]
  change (if v ≤ neg_one_f32 then ok (-two_thirds_f32) else if one_f32 ≤ v then ok two_thirds_f32
    else ok (v - v * v * v / Float32.ofBits 0x40400000)) = _
  unfold cubicOut_f32
  split_ifs <;> rfl

/-- The Rust `tanh_f32` is exactly `tanhOut_f32`, and cannot fail. -/
theorem tanh_f32_eq (v : Float32) : tanh_f32 v = ok (tanhOut_f32 v) := rfl

/-- The Rust algebraic curve is exactly `algebraicOut_f32`, and cannot fail. -/
theorem algebraic_f32_eq (v : Float32) : algebraic_f32 v = ok (algebraicOut_f32 v) := by
  simp only [algebraic_f32, libm.math.sqrt.sqrtf, bind_ok]
  change (if (one_f32 + v * v) == core.f32.F32.INFINITY then
      if zero_f32 < v then ok one_f32 else ok neg_one_f32
    else ok (v / libm.sqrtModel_f32 (one_f32 + v * v))) = _
  unfold algebraicOut_f32
  split_ifs <;> rfl

/-- The Rust scaled arctangent is exactly `arctanOut_f32`, and cannot fail. -/
theorem arctan_f32_eq (v : Float32) : arctan_f32 v = ok (arctanOut_f32 v) := by
  simp only [arctan_f32, PI_OVER_2_F32, TWO_OVER_PI_F32, libm.math.atanf.atanf, bind_ok]
  rfl

/-- The block cubic never fails, and replaces every sample `x` by
`post * cubicOut_f32 (pre * x)`. -/
theorem process_cubic_f32_spec (pre post : Float32) (buf : Slice Float32) :
    process_cubic_f32 pre post buf ⦃ fun r =>
      r.val = buf.val.map (fun x => post * cubicOut_f32 (pre * x)) ⦄ := by
  have h : (fun x : Slice Float32 × Std.Usize => process_cubic_f32_loop.body pre post x.1 x.2) =
      mapBody (fun x => post * cubicOut_f32 (pre * x)) := by
    funext x
    unfold process_cubic_f32_loop.body mapBody
    simp only [cubic_f32_eq, bind_ok]
    rfl
  have := mapLoop_spec (fun x => post * cubicOut_f32 (pre * x)) buf
  rw [← h] at this
  exact this

/-- The block `tanh` never fails, and replaces every sample `x` by
`post * tanhOut_f32 (pre * x)`. -/
theorem process_tanh_f32_spec (pre post : Float32) (buf : Slice Float32) :
    process_tanh_f32 pre post buf ⦃ fun r =>
      r.val = buf.val.map (fun x => post * tanhOut_f32 (pre * x)) ⦄ := by
  have h : (fun x : Slice Float32 × Std.Usize => process_tanh_f32_loop.body pre post x.1 x.2) =
      mapBody (fun x => post * tanhOut_f32 (pre * x)) := by
    funext x
    unfold process_tanh_f32_loop.body mapBody
    simp only [tanh_f32_eq, bind_ok]
    rfl
  have := mapLoop_spec (fun x => post * tanhOut_f32 (pre * x)) buf
  rw [← h] at this
  exact this

/-- The block algebraic curve never fails, and replaces every sample `x` by
`post * algebraicOut_f32 (pre * x)`. -/
theorem process_algebraic_f32_spec (pre post : Float32) (buf : Slice Float32) :
    process_algebraic_f32 pre post buf ⦃ fun r =>
      r.val = buf.val.map (fun x => post * algebraicOut_f32 (pre * x)) ⦄ := by
  have h : (fun x : Slice Float32 × Std.Usize => process_algebraic_f32_loop.body pre post x.1 x.2) =
      mapBody (fun x => post * algebraicOut_f32 (pre * x)) := by
    funext x
    unfold process_algebraic_f32_loop.body mapBody
    simp only [algebraic_f32_eq, bind_ok]
    rfl
  have := mapLoop_spec (fun x => post * algebraicOut_f32 (pre * x)) buf
  rw [← h] at this
  exact this

/-- The block scaled arctangent never fails, and replaces every sample `x` by
`post * arctanOut_f32 (pre * x)`. -/
theorem process_arctan_f32_spec (pre post : Float32) (buf : Slice Float32) :
    process_arctan_f32 pre post buf ⦃ fun r =>
      r.val = buf.val.map (fun x => post * arctanOut_f32 (pre * x)) ⦄ := by
  have h : (fun x : Slice Float32 × Std.Usize => process_arctan_f32_loop.body pre post x.1 x.2) =
      mapBody (fun x => post * arctanOut_f32 (pre * x)) := by
    funext x
    unfold process_arctan_f32_loop.body mapBody
    simp only [arctan_f32_eq, bind_ok]
    rfl
  have := mapLoop_spec (fun x => post * arctanOut_f32 (pre * x)) buf
  rw [← h] at this
  exact this

end conjure_dsp_lib.clip

end
