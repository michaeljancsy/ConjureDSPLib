module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Complex.RootsF64
public import ConjureDSPLib.Gain.SpecF64

/-!
# Analog low-pass prototypes in f64: what every prototype shares

About `pole_count` and `pair_angle_f64` from `src/prototype.rs`, as Aeneas translated them. This
file proves:

1. `pole_count_eq`: never fails, for any order `n`, and returns `n / 2 + n % 2`
   (`poleCount n`).
2. `pair_angle_f64_eq`: for `i < n / 2`, never fails and returns exactly `pairAngle_f64 n i`,
   `PI * castNat_f64 (2 * i + 1) / (2 * castNat_f64 n)` in Lean's `Float` (IEEE binary64).
3. `real_f64_negOne`: the constant `negOne_f64` has the value `-1`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.gain (castNat_f64 usize_toFloat_eq_castNat_f64)
open conjure_dsp_lib.complex (two_f64)

namespace conjure_dsp_lib.prototype

/-- The number of stored poles of a filter of order `n`: one per conjugate pair, and the real
pole of an odd order. -/
def poleCount (n : ℕ) : ℕ := n / 2 + n % 2

/-- `pole_count` never fails, for any `n`, and returns `poleCount n`. -/
theorem pole_count_eq (n : Std.Usize) : pole_count n ⦃ r => r.val = poleCount n.val ⦄ := by
  unfold pole_count poleCount
  step*

/-- The binary64 number `-1` (bits `0xBFF0000000000000`). -/
def negOne_f64 : Float := Float.ofBits 0xBFF0000000000000

/-- The constant `-1` has the value `-1`. -/
theorem real_f64_negOne : real_f64 negOne_f64 = -1 := by
  have h : Model.toDyadic? (toModel (ofFloat negOne_f64 : Binary64)) =
      some ⟨true, 2 ^ 52, -52⟩ := by decide
  unfold real_f64 toReal
  rw [Model.toReal_eq, h]
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  norm_num

/-- The angle of pair `i` of a filter of order `n` in binary64:
`PI * castNat_f64 (2 * i + 1) / (2 * castNat_f64 n)`, multiplication first. -/
def pairAngle_f64 (n i : ℕ) : Float :=
  core.f64.consts.PI * castNat_f64 (2 * i + 1) / (two_f64 * castNat_f64 n)

/-- For `i < n / 2`, `pair_angle_f64` never fails and returns exactly `pairAngle_f64 n i`. -/
theorem pair_angle_f64_eq (n i : Std.Usize) (hi : i.val < n.val / 2) :
    pair_angle_f64 n i ⦃ r => r = pairAngle_f64 n.val i.val ⦄ := by
  unfold pair_angle_f64
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  simp only [lift, bind_ok, WP.spec_ok, usize_toFloat_eq_castNat_f64, h2, h1]
  rfl

end conjure_dsp_lib.prototype

end
