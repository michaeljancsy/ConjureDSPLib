module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Complex.RootsF32
public import ConjureDSPLib.Gain.SpecF32
public import ConjureDSPLib.Prototype.SpecF64

/-!
# Analog low-pass prototypes in f32: a constant they share

`real_f32_negOne`: the constant `negOne_f32` has the value `-1`. The f32 designers of
`src/prototype.rs` compute in f64 (`SpecF64.lean`) and convert the finished values.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.prototype

/-- The binary32 number `-1` (bits `0xBF800000`). -/
def negOne_f32 : Float32 := Float32.ofBits 0xBF800000

/-- The constant `-1` has the value `-1`. -/
theorem real_f32_negOne : real_f32 negOne_f32 = -1 := by
  have h : Model.toDyadic? (toModel (ofFloat32 negOne_f32 : Binary32)) =
      some ⟨true, 2 ^ 23, -23⟩ := by decide
  unfold real_f32 toReal
  rw [Model.toReal_eq, h]
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  norm_num

end conjure_dsp_lib.prototype

end
