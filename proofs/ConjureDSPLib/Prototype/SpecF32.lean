module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Complex.RootsF32
public import ConjureDSPLib.Gain.SpecF32
public import ConjureDSPLib.Prototype.SpecF64

/-!
# Analog low-pass prototypes in f32: what every prototype shares

About `pair_angle_f32` and `ripple_factor_f32` from `src/prototype.rs`, as Aeneas translated them
(`pole_count` is in `SpecF64.lean`). This file proves:

1. `pair_angle_f32_eq`: for `i < n / 2`, never fails and returns exactly `pairAngle_f32 n i`,
   `PI * castNat_f32 (2 * i + 1) / (2 * castNat_f32 n)` in Lean's `Float32` (IEEE binary32).
2. `real_f32_negOne`: the constant `negOne_f32` has the value `-1`.
3. `ripple_factor_f32_eq`: never fails, and returns exactly `rippleFactor_f32 db`,
   `sqrt(expm1(db * LN_10 / 10))` in binary32, with libm's `sqrtf` and `expm1f` modeled as unknown
   functions.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.gain (castNat_f32 usize_toFloat32_eq_castNat_f32)
open conjure_dsp_lib.complex (two_f32)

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

/-- The angle of pair `i` of a filter of order `n` in binary32:
`PI * castNat_f32 (2 * i + 1) / (2 * castNat_f32 n)`, multiplication first. -/
def pairAngle_f32 (n i : ℕ) : Float32 :=
  core.f32.consts.PI * castNat_f32 (2 * i + 1) / (two_f32 * castNat_f32 n)

/-- For `i < n / 2`, `pair_angle_f32` never fails and returns exactly `pairAngle_f32 n i`. -/
theorem pair_angle_f32_eq (n i : Std.Usize) (hi : i.val < n.val / 2) :
    pair_angle_f32 n i ⦃ r => r = pairAngle_f32 n.val i.val ⦄ := by
  unfold pair_angle_f32
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  simp only [lift, bind_ok, WP.spec_ok, usize_toFloat32_eq_castNat_f32, h2, h1]
  rfl

/-- The binary32 number 10 (bits `0x41200000`). -/
def ten_f32 : Float32 := Float32.ofBits 0x41200000

/-- The ripple factor of `db` decibels in binary32: `sqrt(expm1(db * LN_10 / 10))`,
multiplication first. -/
def rippleFactor_f32 (db : Float32) : Float32 :=
  libm.sqrtModel_f32 (libm.expm1Model_f32 (db * core.f32.consts.LN_10 / ten_f32))

/-- `ripple_factor_f32` never fails, and returns exactly `rippleFactor_f32 db`. -/
theorem ripple_factor_f32_eq (db : Float32) :
    ripple_factor_f32 db = ok (rippleFactor_f32 db) := by
  unfold ripple_factor_f32
  rw [libm.math.expm1f.expm1f, bind_ok]
  rfl

end conjure_dsp_lib.prototype

end
