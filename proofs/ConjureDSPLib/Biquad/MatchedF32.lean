module

public import ConjureDSPLib.Biquad.MatchedF64

/-!
# The magnitude-matched biquads in f32: what the translated Rust does

About the `CoeffsF32::matched_*` functions (`src/biquad/matched.rs`), as Aeneas translated them:
they compute in binary64 and round the finished coefficients. `Float32.castToFloat` and
`Float.castToFloat32` are Aeneas's models of Rust's `as f64` and `as f32`. This file proves:

1. `matched.round_f32_eq`: the private helper never fails and returns `matchedRound_f32`.
2. `CoeffsF32.matched_low_pass_eq`, `CoeffsF32.matched_high_pass_eq`,
   `CoeffsF32.matched_band_pass_eq`, `CoeffsF32.matched_peak_eq`,
   `CoeffsF32.matched_low_pass_simple_eq`, `CoeffsF32.matched_high_pass_simple_eq`,
   `CoeffsF32.matched_band_pass_simple_eq`: each design function never fails and returns the
   binary64 formula of `Biquad/MatchedF64.lean` at the converted arguments, each coefficient
   rounded to binary32.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.biquad

/-- Each coefficient converted to binary32 (`as f32`). -/
def matchedRound_f32 (c : CoeffsF64) : CoeffsF32 where
  b0 := Float.castToFloat32 c.b0
  b1 := Float.castToFloat32 c.b1
  b2 := Float.castToFloat32 c.b2
  a1 := Float.castToFloat32 c.a1
  a2 := Float.castToFloat32 c.a2

/-- `round_f32` never fails and returns `matchedRound_f32 c`. -/
theorem matched.round_f32_eq (c : CoeffsF64) : matched.round_f32 c = ok (matchedRound_f32 c) := by
  simp only [matched.round_f32, lift, bind_ok, matchedRound_f32]

/-- Low-pass: never fails, and returns `matchedLowPass_f64` of the arguments
converted to binary64, each coefficient rounded to binary32. -/
theorem CoeffsF32.matched_low_pass_eq (freq_hz sample_rate_hz q : Float32) :
    matched.CoeffsF32.matched_low_pass freq_hz sample_rate_hz q =
      ok (matchedRound_f32 (matchedLowPass_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q))) := by
  simp only [matched.CoeffsF32.matched_low_pass, CoeffsF64.matched_low_pass_eq,
    lift, bind_ok, matched.round_f32_eq]

/-- High-pass: never fails, and returns `matchedHighPass_f64` of the arguments
converted to binary64, each coefficient rounded to binary32. -/
theorem CoeffsF32.matched_high_pass_eq (freq_hz sample_rate_hz q : Float32) :
    matched.CoeffsF32.matched_high_pass freq_hz sample_rate_hz q =
      ok (matchedRound_f32 (matchedHighPass_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q))) := by
  simp only [matched.CoeffsF32.matched_high_pass, CoeffsF64.matched_high_pass_eq,
    lift, bind_ok, matched.round_f32_eq]

/-- Band-pass: never fails, and returns `matchedBandPass_f64` of the arguments
converted to binary64, each coefficient rounded to binary32. -/
theorem CoeffsF32.matched_band_pass_eq (freq_hz sample_rate_hz q : Float32) :
    matched.CoeffsF32.matched_band_pass freq_hz sample_rate_hz q =
      ok (matchedRound_f32 (matchedBandPass_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q))) := by
  simp only [matched.CoeffsF32.matched_band_pass, CoeffsF64.matched_band_pass_eq,
    lift, bind_ok, matched.round_f32_eq]

/-- Peaking EQ: never fails, and returns `matchedPeak_f64` of the arguments
converted to binary64, each coefficient rounded to binary32. -/
theorem CoeffsF32.matched_peak_eq (freq_hz sample_rate_hz q gain_db : Float32) :
    matched.CoeffsF32.matched_peak freq_hz sample_rate_hz q gain_db =
      ok (matchedRound_f32 (matchedPeak_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q) (Float32.castToFloat gain_db))) := by
  simp only [matched.CoeffsF32.matched_peak, CoeffsF64.matched_peak_eq,
    lift, bind_ok, matched.round_f32_eq]

/-- Simpler low-pass: never fails, and returns `matchedLowPassSimple_f64` of the arguments
converted to binary64, each coefficient rounded to binary32. -/
theorem CoeffsF32.matched_low_pass_simple_eq (freq_hz sample_rate_hz q : Float32) :
    matched.CoeffsF32.matched_low_pass_simple freq_hz sample_rate_hz q =
      ok (matchedRound_f32 (matchedLowPassSimple_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q))) := by
  simp only [matched.CoeffsF32.matched_low_pass_simple, CoeffsF64.matched_low_pass_simple_eq,
    lift, bind_ok, matched.round_f32_eq]

/-- Simpler high-pass: never fails, and returns `matchedHighPassSimple_f64` of the arguments
converted to binary64, each coefficient rounded to binary32. -/
theorem CoeffsF32.matched_high_pass_simple_eq (freq_hz sample_rate_hz q : Float32) :
    matched.CoeffsF32.matched_high_pass_simple freq_hz sample_rate_hz q =
      ok (matchedRound_f32 (matchedHighPassSimple_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q))) := by
  simp only [matched.CoeffsF32.matched_high_pass_simple, CoeffsF64.matched_high_pass_simple_eq,
    lift, bind_ok, matched.round_f32_eq]

/-- Simpler band-pass: never fails, and returns `matchedBandPassSimple_f64` of the arguments
converted to binary64, each coefficient rounded to binary32. -/
theorem CoeffsF32.matched_band_pass_simple_eq (freq_hz sample_rate_hz q : Float32) :
    matched.CoeffsF32.matched_band_pass_simple freq_hz sample_rate_hz q =
      ok (matchedRound_f32 (matchedBandPassSimple_f64
        (Float32.castToFloat freq_hz) (Float32.castToFloat sample_rate_hz)
        (Float32.castToFloat q))) := by
  simp only [matched.CoeffsF32.matched_band_pass_simple, CoeffsF64.matched_band_pass_simple_eq,
    lift, bind_ok, matched.round_f32_eq]

end conjure_dsp_lib.biquad

end
