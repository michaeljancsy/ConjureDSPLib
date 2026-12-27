module

public import ConjureDSPLib.Cast
public import ConjureDSPLib.FloatFacts
public import ConjureDSPLib.FmaFacts

/-!
# Rust's `as f32` from `f64`

Aeneas translates `x as f32`, for an `f64`, to `Float.castToFloat32 x`. This file proves, for
finite `x`:

1. `castToFloat32_real`: when the value of `x` is at most the largest finite binary32 number in
   size, `x as f32` is finite and its value is that of `x` rounded to the nearest binary32 number
   (ties to even). `castToFloat32_real_of_finite`: the same whenever `x as f32` is finite.
2. `castToFloat32_zero`: `as f32` keeps zeros (finite, of value 0).

`ofModel_roundToFormat_real`, the rounding itself, is for any format.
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
  rw [real_f64_eq_unpack] at h ⊢
  obtain ⟨f, v⟩ := ofModel_roundToFormat_real FloatFormat.binary32 (by decide)
    (by intro s; cases s <;> decide) _ hu h
  rw [← toModel_castToFloat32] at f v
  exact ⟨(isFinite_ofFloat32_iff _).mp f, v⟩

/-- Whenever `x as f32` is finite, for a finite `x` of any size, its value is that of `x` rounded to
binary32. -/
theorem castToFloat32_real_of_finite (x : Float) (hx : x.isFinite = true)
    (hf : (Float.castToFloat32 x).isFinite = true) :
    real_f32 (Float.castToFloat32 x) = Model.roundAt FloatFormat.binary32 (real_f64 x) := by
  have hu : x.toModel.unpack.isFinite = true := by
    simpa only [Float.isFinite, Float.Model.isFinite] using hx
  by_cases h : |real_f64 x| ≤ maxFinite_f32
  · exact (castToFloat32_real x hx h).2
  have hf' := (isFinite_ofFloat32_iff _).mpr hf
  change Model.isFinite (toModel (ofFloat32 (Float.castToFloat32 x) : Binary32)) = true at hf'
  change Model.toReal (toModel (ofFloat32 (Float.castToFloat32 x) : Binary32)) = _
  rw [real_f64_eq_unpack] at h ⊢
  rw [toModel_castToFloat32] at hf' ⊢
  cases hc : x.toModel.unpack with
  | notANumber => simp [hc, Float.Model.UnpackedFloat.isFinite] at hu
  | infinity _ => simp [hc, Float.Model.UnpackedFloat.isFinite] at hu
  | zero s =>
    refine absurd ?_ h
    rw [hc, Model.unpackedToReal_zero, abs_zero, maxFinite_f32_eq]
    positivity
  | finite s m e hm =>
    have hv : (⟨Model.modelSignBit s, m, e⟩ : Numerics.Dyadic).toReal =
        Model.unpackedToReal (.finite s m e hm) := by
      rw [Model.unpackedToReal_finite]
      cases s <;>
        simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand, Model.modelSignBit,
          Flocq.bpow_binaryRadix]
    rw [hc, ofModel_roundToFormat FloatFormat.binary32 (by decide)] at hf'
    rw [ofModel_roundToFormat FloatFormat.binary32 (by decide), ← hv]
    exact Model.toReal_roundDyadic_eq_roundAt FloatFormat.binary32 (by decide) _ hf'

/-- `x as f32` of a zero is a zero. -/
theorem castToFloat32_zero (x : Float) (hx : x.isFinite = true) (h : real_f64 x = 0) :
    (Float.castToFloat32 x).isFinite = true ∧ real_f32 (Float.castToFloat32 x) = 0 := by
  obtain ⟨f, v⟩ := castToFloat32_real x hx (by
    rw [h, abs_zero, maxFinite_f32_eq]; positivity)
  exact ⟨f, by rw [v, h]; exact Model.roundAt_zero _⟩

end conjure_dsp_lib

end
