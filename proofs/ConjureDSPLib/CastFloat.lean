module

public import ConjureDSPLib.CastToF32
public import ConjureDSPLib.Complex.ErrorFree
public import ConjureDSPLib.Complex.BridgeF32
public import ConjureDSPLib.Complex.BridgeF64
public import ConjureDSPLib.FmaFacts
public import ConjureDSPLib.MidSide.BridgeF32

/-!
# Rust's `as f64` from `f32`

Aeneas translates `x as f64`, for an `f32`, to `Float32.castToFloat x`. `castToFloat_real` proves
that for finite `x` it is finite and has exactly the value of `x`. The other direction is in
`CastToF32.lean`.
-/

@[expose] public section

open Aeneas Aeneas.Std
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib

/-- The binary64 word of `x as f64` is the packed rounding of the unpacked `x`. -/
theorem toModel_castToFloat (x : Float32) :
    toModel (ofFloat (Float32.castToFloat x) : Binary64) =
      Model.ofModel FloatFormat.binary64
        (FloatCasts.roundToFormat (FloatFormat.toModel FloatFormat.binary64)
          x.toModel.unpack) := by
  rw [toModel_ofFloat]
  change Model.ofFloatModel (Float.Model.pack _) = _
  rw [Model.ofFloatModel_pack]
  rfl

/-- **`as f64` is exact**: for finite `x`, `x as f64` is finite and has the value of `x`. -/
theorem castToFloat_real (x : Float32) (hx : x.isFinite = true) :
    (Float32.castToFloat x).isFinite = true ∧
      real_f64 (Float32.castToFloat x) = real_f32 x := by
  have hu : x.toModel.unpack.isFinite = true := by
    simpa only [Float32.isFinite, Float32.Model.isFinite] using hx
  have hmax : maxFinite_f32 ≤ maxFinite_f64 := by
    rw [maxFinite_f32_eq, maxFinite_f64_eq]
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      (by positivity) (by norm_num)
  have hb := (abs_real_le_maxFinite_f32 x hx).trans hmax
  have hg : Model.roundAt FloatFormat.binary64 (real_f32 x) = real_f32 x := by
    obtain ⟨m, e, hv, hm, he⟩ := clip.exists_mantissa_of_genericFormat FloatFormat.binary32 _
      (mid_side.genericFormat_real_f32 x hx)
    rw [show FloatFormat.binary32.fracWidth + 1 = 24 by decide] at hm
    rw [show FloatFormat.binary32.minSubnormalExponent = -149 by decide] at he
    have hm' : |m| < 2 ^ 24 := by exact_mod_cast hm
    rw [hv]
    exact complex.rn_of_onGrid (complex.onGrid_int m e (by omega) (by omega))
  rw [complex.real_f32_eq_unpacked] at hb hg ⊢
  obtain ⟨f, v⟩ := ofModel_roundToFormat_real FloatFormat.binary64 (by decide)
    (by intro s; cases s <;> decide) _ hu hb
  rw [← toModel_castToFloat] at f v
  exact ⟨(isFinite_ofFloat_iff _).mp f, v.trans hg⟩

end conjure_dsp_lib

end
