module

public import ConjureDSPLib.Biquad.MatchedF64

/-!
# The magnitude-matched biquads in f32: what the translated Rust does

About the `CoeffsF32::matched_*` functions (`src/biquad/matched.rs`), as Aeneas translated them:
they compute in binary64, round the finished coefficients and keep `a1` and `a2` in the stable
range. `Float32.castToFloat` and
`Float.castToFloat32` are Aeneas's models of Rust's `as f64` and `as f32`. This file proves:

1. `matched.keep_stable_f32_eq`, `matched.round_f32_eq`: the private helpers never fail and return
   exactly their formulas (`matchedRound_f32`).
2. `CoeffsF32.matched_low_pass_eq`, `CoeffsF32.matched_high_pass_eq`,
   `CoeffsF32.matched_band_pass_eq`, `CoeffsF32.matched_peak_eq`,
   `CoeffsF32.matched_low_pass_simple_eq`, `CoeffsF32.matched_high_pass_simple_eq`,
   `CoeffsF32.matched_band_pass_simple_eq`: each design function never fails and returns the
   binary64 formula of `Biquad/MatchedF64.lean` at the converted arguments, each coefficient
   rounded to binary32 and `a1` and `a2` then kept in the stable range (`matchedRound_f32`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.biquad

/-- The `a2` that `keep_stable_f32` returns: in `[0, 1 - 2^(-24)]`, or NaN. -/
def matchedKeepA2_f32 (a2 : Float32) : Float32 :=
  if a2 ≥ 1 then 1 - 0.5 * core.f32.F32.EPSILON else if a2 < 0 then 0 else a2

/-- The `a1` that `keep_stable_f32` returns, for `a2` as returned: in `[-l, l]`, or NaN, for the
limit `l = 1 + a2 - 2^(-23)`. -/
def matchedKeepA1_f32 (a1 a2 : Float32) : Float32 :=
  if a1 < -(1 + a2 - core.f32.F32.EPSILON) then -(1 + a2 - core.f32.F32.EPSILON)
  else if a1 > 1 + a2 - core.f32.F32.EPSILON then 1 + a2 - core.f32.F32.EPSILON else a1

/-- Each coefficient converted to binary32 (`as f32`), and then `a1` and `a2` kept in the stable
range. -/
def matchedRound_f32 (c : CoeffsF64) : CoeffsF32 where
  b0 := Float.castToFloat32 c.b0
  b1 := Float.castToFloat32 c.b1
  b2 := Float.castToFloat32 c.b2
  a1 := matchedKeepA1_f32 (Float.castToFloat32 c.a1) (matchedKeepA2_f32 (Float.castToFloat32 c.a2))
  a2 := matchedKeepA2_f32 (Float.castToFloat32 c.a2)

/-- `keep_stable_f32` never fails and returns the kept `a1` and `a2`. -/
theorem matched.keep_stable_f32_eq (a1 a2 : Float32) :
    matched.keep_stable_f32 a1 a2 =
      ok (matchedKeepA1_f32 a1 (matchedKeepA2_f32 a2), matchedKeepA2_f32 a2) := by
  have h : (if a2 ≥ Float32.ofBits 1065353216 then
      ok (Float32.sub (Float32.ofBits 1065353216)
        (Float32.mul (Float32.ofBits 1056964608) core.f32.F32.EPSILON))
      else if a2 < Float32.ofBits 0 then ok (Float32.ofBits 0) else ok a2 : Result Float32) =
      ok (matchedKeepA2_f32 a2) := by
    split
    · next h => exact congrArg ok (ite_eq_left h).symm
    · next h =>
      split
      · next h' => exact congrArg ok ((ite_eq_right h).trans (ite_eq_left h')).symm
      · next h' => exact congrArg ok ((ite_eq_right h).trans (ite_eq_right h')).symm
  rw [matched.keep_stable_f32, h]
  generalize matchedKeepA2_f32 a2 = b
  simp only [bind_ok]
  split
  · next h => exact congrArg (fun x => ok (x, b)) (ite_eq_left h).symm
  · next h =>
    split
    · next h' => exact congrArg (fun x => ok (x, b)) ((ite_eq_right h).trans (ite_eq_left h')).symm
    · next h' => exact congrArg (fun x => ok (x, b)) ((ite_eq_right h).trans (ite_eq_right h')).symm

/-- `round_f32` never fails and returns `matchedRound_f32 c`. -/
theorem matched.round_f32_eq (c : CoeffsF64) : matched.round_f32 c = ok (matchedRound_f32 c) := by
  simp only [matched.round_f32, matched.keep_stable_f32_eq, lift, bind_ok, matchedRound_f32]
  rfl

/-- Low-pass: never fails, and returns `matchedLowPass_f64` of the arguments
converted to binary64, after `matchedRound_f32`. -/
theorem CoeffsF32.matched_low_pass_eq (freq_hz sample_rate_hz q : Float32) :
    matched.CoeffsF32.matched_low_pass freq_hz sample_rate_hz q =
      ok (matchedRound_f32 (matchedLowPass_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q))) := by
  simp only [matched.CoeffsF32.matched_low_pass, CoeffsF64.matched_low_pass_eq,
    lift, bind_ok, matched.round_f32_eq]

/-- High-pass: never fails, and returns `matchedHighPass_f64` of the arguments
converted to binary64, after `matchedRound_f32`. -/
theorem CoeffsF32.matched_high_pass_eq (freq_hz sample_rate_hz q : Float32) :
    matched.CoeffsF32.matched_high_pass freq_hz sample_rate_hz q =
      ok (matchedRound_f32 (matchedHighPass_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q))) := by
  simp only [matched.CoeffsF32.matched_high_pass, CoeffsF64.matched_high_pass_eq,
    lift, bind_ok, matched.round_f32_eq]

/-- Band-pass: never fails, and returns `matchedBandPass_f64` of the arguments
converted to binary64, after `matchedRound_f32`. -/
theorem CoeffsF32.matched_band_pass_eq (freq_hz sample_rate_hz q : Float32) :
    matched.CoeffsF32.matched_band_pass freq_hz sample_rate_hz q =
      ok (matchedRound_f32 (matchedBandPass_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q))) := by
  simp only [matched.CoeffsF32.matched_band_pass, CoeffsF64.matched_band_pass_eq,
    lift, bind_ok, matched.round_f32_eq]

/-- Peaking EQ: never fails, and returns `matchedPeak_f64` of the arguments
converted to binary64, after `matchedRound_f32`. -/
theorem CoeffsF32.matched_peak_eq (freq_hz sample_rate_hz q gain_db : Float32) :
    matched.CoeffsF32.matched_peak freq_hz sample_rate_hz q gain_db =
      ok (matchedRound_f32 (matchedPeak_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q) (Float32.castToFloat gain_db))) := by
  simp only [matched.CoeffsF32.matched_peak, CoeffsF64.matched_peak_eq,
    lift, bind_ok, matched.round_f32_eq]

/-- Simpler low-pass: never fails, and returns `matchedLowPassSimple_f64` of the arguments
converted to binary64, after `matchedRound_f32`. -/
theorem CoeffsF32.matched_low_pass_simple_eq (freq_hz sample_rate_hz q : Float32) :
    matched.CoeffsF32.matched_low_pass_simple freq_hz sample_rate_hz q =
      ok (matchedRound_f32 (matchedLowPassSimple_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q))) := by
  simp only [matched.CoeffsF32.matched_low_pass_simple, CoeffsF64.matched_low_pass_simple_eq,
    lift, bind_ok, matched.round_f32_eq]

/-- Simpler high-pass: never fails, and returns `matchedHighPassSimple_f64` of the arguments
converted to binary64, after `matchedRound_f32`. -/
theorem CoeffsF32.matched_high_pass_simple_eq (freq_hz sample_rate_hz q : Float32) :
    matched.CoeffsF32.matched_high_pass_simple freq_hz sample_rate_hz q =
      ok (matchedRound_f32 (matchedHighPassSimple_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q))) := by
  simp only [matched.CoeffsF32.matched_high_pass_simple, CoeffsF64.matched_high_pass_simple_eq,
    lift, bind_ok, matched.round_f32_eq]

/-- Simpler band-pass: never fails, and returns `matchedBandPassSimple_f64` of the arguments
converted to binary64, after `matchedRound_f32`. -/
theorem CoeffsF32.matched_band_pass_simple_eq (freq_hz sample_rate_hz q : Float32) :
    matched.CoeffsF32.matched_band_pass_simple freq_hz sample_rate_hz q =
      ok (matchedRound_f32 (matchedBandPassSimple_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q))) := by
  simp only [matched.CoeffsF32.matched_band_pass_simple, CoeffsF64.matched_band_pass_simple_eq,
    lift, bind_ok, matched.round_f32_eq]

end conjure_dsp_lib.biquad

end
