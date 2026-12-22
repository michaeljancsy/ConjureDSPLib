module

public import ConjureDSPLib.Complex.ErrorFree
public import ConjureDSPLib.Complex.BridgeF32
public import ConjureDSPLib.Complex.BridgeF64
public import ConjureDSPLib.FmaFacts
public import ConjureDSPLib.MidSide.BridgeF32

/-!
# Rust's `as f32` and `as f64` between floats

Aeneas translates `x as f32`, for an `f64`, to `Float.castToFloat32 x`, and `x as f64`, for an
`f32`, to `Float32.castToFloat x`. This file proves, for finite `x`:

1. `castToFloat32_real`: when the value of `x` is at most the largest finite binary32 number in
   size, `x as f32` is finite and its value is that of `x` rounded to the nearest binary32 number
   (ties to even).
2. `castToFloat_real`: `x as f64` is finite and has exactly the value of `x`.
3. `castToFloat32_zero`: `as f32` keeps zeros (finite, of value 0).
-/

@[expose] public section

open Aeneas Aeneas.Std
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib

/-- Rounding a finite unpacked number to a format is FloatLib's rounding of its exact value. -/
theorem ofModel_roundToFormat (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (s : Float.Model.UnpackedFloat.Sign) (m : ℕ) (e : ℤ) (h : 0 < m) :
    Model.ofModel fmt (FloatCasts.roundToFormat (FloatFormat.toModel fmt) (.finite s m e h)) =
      Model.roundDyadic fmt ⟨Model.modelSignBit s, m, e⟩ := by
  have hs : Model.modelSign (Model.modelSignBit s) = s := by cases s <;> rfl
  simp only [Model.roundDyadic, hfmt, ite_true, Model.ieeeRoundDyadic, hs]
  rfl

/-- The binary32 word of `x as f32` is the packed rounding of the unpacked `x`. -/
theorem toModel_castToFloat32 (x : Float) :
    toModel (ofFloat32 (Float.castToFloat32 x) : Binary32) =
      Model.ofModel FloatFormat.binary32
        (FloatCasts.roundToFormat (FloatFormat.toModel FloatFormat.binary32)
          x.toModel.unpack) := by
  rw [toModel_ofFloat32]
  change Model.ofFloat32Model (Float32.Model.pack _) = _
  rw [Model.ofFloat32Model_pack]
  rfl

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

/-- Rounding a finite unpacked number `u` to a format: finite, of value that of `u` rounded, when
that is at most the largest finite number in size. -/
theorem ofModel_roundToFormat_real (fmt : FloatFormat) (hfmt : fmt.isIEEE = true)
    (hzero : ∀ s, Model.isFinite (Model.ofModel fmt (.zero s)) = true)
    (u : Float.Model.UnpackedFloat) (hu : u.isFinite = true)
    (h : |Model.unpackedToReal u| ≤ Model.toReal (Model.posMaxFinite fmt)) :
    Model.isFinite (Model.ofModel fmt (FloatCasts.roundToFormat (FloatFormat.toModel fmt) u)) =
        true ∧
      Model.toReal (Model.ofModel fmt (FloatCasts.roundToFormat (FloatFormat.toModel fmt) u)) =
        Model.roundAt fmt (Model.unpackedToReal u) := by
  cases u with
  | notANumber => simp [Float.Model.UnpackedFloat.isFinite] at hu
  | infinity _ => simp [Float.Model.UnpackedFloat.isFinite] at hu
  | zero s =>
    rw [Model.unpackedToReal_zero, Model.roundAt_zero]
    exact ⟨hzero s, Model.toReal_ofModel_zero fmt
      (FloatFormat.supportsSignedZero_eq_true_of_isIEEE fmt hfmt) s⟩
  | finite s m e hm =>
    have hv : (⟨Model.modelSignBit s, m, e⟩ : Numerics.Dyadic).toReal =
        Model.unpackedToReal (.finite s m e hm) := by
      rw [Model.unpackedToReal_finite]
      cases s <;>
        simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand, Model.modelSignBit,
          Flocq.bpow_binaryRadix]
    rw [ofModel_roundToFormat fmt hfmt]
    rw [← hv] at h ⊢
    have hf := Model.isFinite_roundDyadic_of_isIEEE_of_abs_toReal_le_posMaxFinite fmt hfmt _ h
    exact ⟨hf, Model.toReal_roundDyadic_eq_roundAt fmt hfmt _ hf⟩

/-- **`as f32` rounds to nearest**: for finite `x` of size at most the largest finite binary32
number, `x as f32` is finite, of value that of `x` rounded to binary32. -/
theorem castToFloat32_real (x : Float) (hx : x.isFinite = true)
    (h : |real_f64 x| ≤ maxFinite_f32) :
    (Float.castToFloat32 x).isFinite = true ∧
      real_f32 (Float.castToFloat32 x) = Model.roundAt FloatFormat.binary32 (real_f64 x) := by
  have hu : x.toModel.unpack.isFinite = true := by
    simpa only [Float.isFinite, Float.Model.isFinite] using hx
  rw [complex.real_f64_eq_unpacked] at h ⊢
  obtain ⟨f, v⟩ := ofModel_roundToFormat_real FloatFormat.binary32 (by decide)
    (by intro s; cases s <;> decide) _ hu h
  rw [← toModel_castToFloat32] at f v
  exact ⟨(isFinite_ofFloat32_iff _).mp f, v⟩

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

/-- `x as f32` of a zero is a zero. -/
theorem castToFloat32_zero (x : Float) (hx : x.isFinite = true) (h : real_f64 x = 0) :
    (Float.castToFloat32 x).isFinite = true ∧ real_f32 (Float.castToFloat32 x) = 0 := by
  obtain ⟨f, v⟩ := castToFloat32_real x hx (by
    rw [h, abs_zero, maxFinite_f32_eq]; positivity)
  exact ⟨f, by rw [v, h]; exact Model.roundAt_zero _⟩

end conjure_dsp_lib

end
