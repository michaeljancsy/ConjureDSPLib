module

public import ConjureDSPLib.Code.Funs

/-!
# The magnitude-matched biquads in f64: what the translated Rust does

About the `CoeffsF64::matched_*` functions (`src/biquad/matched.rs`), as Aeneas translated them,
with each operation in Lean's `Float` (IEEE binary64). libm's `exp`, `expm1`, `sin`, `sqrt` and
`pow` are the unknown functions `libm.expModel_f64` and so on (`Code/FunsExternal.lean`). The
definitions below are the formulas, in the Rust code's order and grouping: Vicanek's, rearranged
to limit cancellation. This file proves:

1. `matched.poles_eq`, `matched.phis_eq`, `matched.real_part_eq`, `matched.power_eq`,
   `matched.band_squares_eq`, `matched.nyquist_root_eq`: each private helper never fails and
   returns exactly its formula.
2. `CoeffsF64.matched_low_pass_eq`, `CoeffsF64.matched_high_pass_eq`,
   `CoeffsF64.matched_band_pass_eq`, `CoeffsF64.matched_peak_eq`,
   `CoeffsF64.matched_low_pass_simple_eq`, `CoeffsF64.matched_high_pass_simple_eq`,
   `CoeffsF64.matched_band_pass_simple_eq`: each design function never fails and returns exactly
   its formula (`matchedLowPass_f64` and so on). `Biquad/MatchedExact.lean` proves that the same
   expressions on real numbers are Vicanek's (`matchedLowPassCode_real_eq` and so on), and what
   those do.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.biquad

/-! ## The formulas in binary64 -/

/-- `w0 = 2 * PI * freq_hz / sample_rate_hz`, left to right. -/
def matchedW0_f64 (freq_hz sample_rate_hz : Float) : Float :=
  2 * core.f64.consts.PI * freq_hz / sample_rate_hz

/-- `e = exp(-zeta * w0)`. -/
def matchedE_f64 (w0 zeta : Float) : Float := libm.expModel_f64 (-zeta * w0)

/-- `a2 = exp(-2 * zeta * w0)`. -/
def matchedA2_f64 (w0 zeta : Float) : Float := libm.expModel_f64 (-2 * zeta * w0)

/-- `d = -expm1(-2 * zeta * w0)`, for `1 - a2`. -/
def matchedD_f64 (w0 zeta : Float) : Float := -libm.expm1Model_f64 (-2 * zeta * w0)

/-- `s0`, for `1 + a1 + a2`: `m * m + 4 * e * (u * u)` with `m = expm1(-zeta * w0)` and
`u = sin(0.5 * (sqrt(1 - zeta * zeta) * w0))` if `zeta ≤ 1`, and
`expm1(-w0 / rho) * expm1(-rho * w0)` with `rho = zeta + sqrt(zeta * zeta - 1)` if not. -/
def matchedS0_f64 (w0 zeta : Float) : Float :=
  if zeta ≤ 1 then
    let m := libm.expm1Model_f64 (-zeta * w0)
    let u := libm.sinModel_f64 (0.5 * (libm.sqrtModel_f64 (1 - zeta * zeta) * w0))
    m * m + 4 * matchedE_f64 w0 zeta * (u * u)
  else
    let rho := zeta + libm.sqrtModel_f64 (zeta * zeta - 1)
    libm.expm1Model_f64 (-w0 / rho) * libm.expm1Model_f64 (-rho * w0)

/-- `a1 = s0 - (1 + a2)`. -/
def matchedA1_f64 (w0 zeta : Float) : Float := matchedS0_f64 w0 zeta - (1 + matchedA2_f64 w0 zeta)

/-- `s = sin(0.5 * w0)`. -/
def matchedSin_f64 (w0 : Float) : Float := libm.sinModel_f64 (0.5 * w0)

/-- `phi1 = s * s`. -/
def matchedPhi1_f64 (w0 : Float) : Float := matchedSin_f64 w0 * matchedSin_f64 w0

/-- `phi0 = 1 - phi1`. -/
def matchedPhi0_f64 (w0 : Float) : Float := 1 - matchedPhi1_f64 w0

/-- `r = s0 - 2 * (1 + a2) * phi1`. -/
def matchedR_f64 (w0 zeta : Float) : Float :=
  matchedS0_f64 w0 zeta - 2 * (1 + matchedA2_f64 w0 zeta) * matchedPhi1_f64 w0

/-- `P = r * r + 4 * (d * d) * (phi0 * phi1)`. -/
def matchedPower_f64 (w0 zeta : Float) : Float :=
  matchedR_f64 w0 zeta * matchedR_f64 w0 zeta +
    4 * (matchedD_f64 w0 zeta * matchedD_f64 w0 zeta) * (matchedPhi0_f64 w0 * matchedPhi1_f64 w0)

/-- `h = s0 / (2 * phi1)`. -/
def matchedH_f64 (w0 zeta : Float) : Float := matchedS0_f64 w0 zeta / (2 * matchedPhi1_f64 w0)

/-- The band-pass's `B2 = (h - 2 * e) * (h + 2 * e)`. -/
def matchedBeta2_f64 (w0 zeta : Float) : Float :=
  (matchedH_f64 w0 zeta - 2 * matchedE_f64 w0 zeta) *
    (matchedH_f64 w0 zeta + 2 * matchedE_f64 w0 zeta)

/-- The band-pass's `B1 = P / phi1 - 4 * phi0 * B2`. -/
def matchedBeta1_f64 (w0 zeta : Float) : Float :=
  matchedPower_f64 w0 zeta / matchedPhi1_f64 w0 -
    4 * matchedPhi0_f64 w0 * matchedBeta2_f64 w0 zeta

/-- `D = sqrt((1 - f0 * f0) * (1 - f0 * f0) + f0 * f0 / (q * q))`. -/
def matchedNyquistRoot_f64 (f0 q : Float) : Float :=
  libm.sqrtModel_f64 ((1 - f0 * f0) * (1 - f0 * f0) + f0 * f0 / (q * q))

/-- The formula of `matched_low_pass`. -/
def matchedLowPass_f64 (freq_hz sample_rate_hz q : Float) : CoeffsF64 :=
  let w0 := matchedW0_f64 freq_hz sample_rate_hz
  let zeta := 1 / (2 * q)
  let s0 := matchedS0_f64 w0 zeta
  let a1 := matchedA1_f64 w0 zeta
  let a2 := matchedA2_f64 w0 zeta
  let r := matchedR_f64 w0 zeta
  let t := 2 * q * matchedD_f64 w0 zeta * matchedSin_f64 w0
  let B1 := (matchedPhi0_f64 w0 * ((t - s0) * (t + s0)) + q * r * (q * r)) / matchedPhi1_f64 w0
  let b0 := 0.5 * ((1 + a1 + a2) + libm.sqrtModel_f64 B1)
  { b0 := b0, b1 := (1 + a1 + a2) - b0, b2 := 0, a1 := a1, a2 := a2 }

/-- The formula of `matched_high_pass`. -/
def matchedHighPass_f64 (freq_hz sample_rate_hz q : Float) : CoeffsF64 :=
  let w0 := matchedW0_f64 freq_hz sample_rate_hz
  let zeta := 1 / (2 * q)
  let b0 := q * libm.sqrtModel_f64 (matchedPower_f64 w0 zeta) / (4 * matchedPhi1_f64 w0)
  { b0 := b0, b1 := -2 * b0, b2 := b0, a1 := matchedA1_f64 w0 zeta, a2 := matchedA2_f64 w0 zeta }

/-- The formula of `matched_band_pass`. -/
def matchedBandPass_f64 (freq_hz sample_rate_hz q : Float) : CoeffsF64 :=
  let w0 := matchedW0_f64 freq_hz sample_rate_hz
  let zeta := 1 / (2 * q)
  let b1 := -0.5 * libm.sqrtModel_f64 (matchedBeta1_f64 w0 zeta)
  let b0 := 0.5 * (libm.sqrtModel_f64 (matchedBeta2_f64 w0 zeta + b1 * b1) - b1)
  { b0 := b0, b1 := b1, b2 := -b0 - b1, a1 := matchedA1_f64 w0 zeta,
    a2 := matchedA2_f64 w0 zeta }

/-- The formula of `matched_peak`. -/
def matchedPeak_f64 (freq_hz sample_rate_hz q gain_db : Float) : CoeffsF64 :=
  let G := libm.powModel_f64 10 (gain_db / 20)
  let zeta := 1 / (2 * libm.sqrtModel_f64 G * q)
  let w0 := matchedW0_f64 freq_hz sample_rate_hz
  let s0 := matchedS0_f64 w0 zeta
  let phi0 := matchedPhi0_f64 w0
  let phi1 := matchedPhi1_f64 w0
  let h := matchedH_f64 w0 zeta
  let c1 := G * G * matchedBeta1_f64 w0 zeta
  let c2 := G * G * matchedBeta2_f64 w0 zeta
  let r1 := libm.sqrtModel_f64 (c1 + s0 * s0 + 4 * (phi0 - phi1) * (h * h))
  let w := 0.5 * (s0 + r1)
  let v := 0.5 * ((c1 - 4 * phi1 * (h * h) * (2 - phi1)) / (r1 + 2 * h)) + phi1 * h
  let b0 := 0.5 * (w + libm.sqrtModel_f64 (v * (w + h) + c2))
  { b0 := b0,
    b1 := 0.5 * (s0 - r1),
    b2 := -(c2 - h * h) / (4 * b0),
    a1 := matchedA1_f64 w0 zeta, a2 := matchedA2_f64 w0 zeta }

/-- The formula of `matched_low_pass_simple`. -/
def matchedLowPassSimple_f64 (freq_hz sample_rate_hz q : Float) : CoeffsF64 :=
  let w0 := matchedW0_f64 freq_hz sample_rate_hz
  let a1 := matchedA1_f64 w0 (1 / (2 * q))
  let a2 := matchedA2_f64 w0 (1 / (2 * q))
  let f0 := w0 / core.f64.consts.PI
  let r0 := 1 + a1 + a2
  let r1 := (1 - a1 + a2) * (f0 * f0) / matchedNyquistRoot_f64 f0 q
  let b0 := 0.5 * (r0 + r1)
  { b0 := b0, b1 := r0 - b0, b2 := 0, a1 := a1, a2 := a2 }

/-- The formula of `matched_high_pass_simple`. -/
def matchedHighPassSimple_f64 (freq_hz sample_rate_hz q : Float) : CoeffsF64 :=
  let w0 := matchedW0_f64 freq_hz sample_rate_hz
  let a1 := matchedA1_f64 w0 (1 / (2 * q))
  let a2 := matchedA2_f64 w0 (1 / (2 * q))
  let f0 := w0 / core.f64.consts.PI
  let b0 := 0.25 * ((1 - a1 + a2) / matchedNyquistRoot_f64 f0 q)
  { b0 := b0, b1 := -2 * b0, b2 := b0, a1 := a1, a2 := a2 }

/-- The formula of `matched_band_pass_simple`. -/
def matchedBandPassSimple_f64 (freq_hz sample_rate_hz q : Float) : CoeffsF64 :=
  let w0 := matchedW0_f64 freq_hz sample_rate_hz
  let a1 := matchedA1_f64 w0 (1 / (2 * q))
  let a2 := matchedA2_f64 w0 (1 / (2 * q))
  let f0 := w0 / core.f64.consts.PI
  let r0 := (1 + a1 + a2) / (core.f64.consts.PI * f0 * q)
  let r1 := (1 - a1 + a2) * (f0 / q) / matchedNyquistRoot_f64 f0 q
  let b1 := -0.5 * r1
  let b0 := 0.5 * (r0 - b1)
  { b0 := b0, b1 := b1, b2 := -b0 - b1, a1 := a1, a2 := a2 }

/-! ## The translated code -/

/-- `poles` never fails and returns `a1`, `a2`, `s0`, `e` and `d`. -/
theorem matched.poles_eq (w0 zeta : Float) :
    matched.poles w0 zeta =
      ok (matchedA1_f64 w0 zeta, matchedA2_f64 w0 zeta, matchedS0_f64 w0 zeta,
        matchedE_f64 w0 zeta, matchedD_f64 w0 zeta) := by
  have h1 : Float.ofBits 4607182418800017408 = 1 := rfl
  by_cases h : zeta ≤ 1 <;>
    simp only [matched.poles, libm.math.exp.exp, libm.math.expm1.expm1, libm.math.sqrt.sqrt,
      libm.math.sin.sin, bind_ok, matchedA1_f64, matchedS0_f64, h1, h, ite_true, ite_false] <;>
    rfl

/-- `phis` never fails and returns `phi0`, `phi1` and `s`. -/
theorem matched.phis_eq (w0 : Float) :
    matched.phis w0 = ok (matchedPhi0_f64 w0, matchedPhi1_f64 w0, matchedSin_f64 w0) := by
  simp only [matched.phis, libm.math.sin.sin, bind_ok]
  rfl

/-- `real_part` never fails and returns `s0 - 2 * (1 + a2) * phi1`. -/
theorem matched.real_part_eq (s0 a2 phi1 : Float) :
    matched.real_part s0 a2 phi1 = ok (s0 - 2 * (1 + a2) * phi1) := rfl

/-- `power` never fails and returns `r * r + 4 * (d * d) * (phi0 * phi1)`. -/
theorem matched.power_eq (r d phi0 phi1 : Float) :
    matched.power r d phi0 phi1 = ok (r * r + 4 * (d * d) * (phi0 * phi1)) := rfl

/-- `band_squares` never fails and returns `p / phi1 - 4 * phi0 * B2` and
`B2 = (h - 2 * e) * (h + 2 * e)`. -/
theorem matched.band_squares_eq (h e p phi0 phi1 : Float) :
    matched.band_squares h e p phi0 phi1 =
      ok (p / phi1 - 4 * phi0 * ((h - 2 * e) * (h + 2 * e)), (h - 2 * e) * (h + 2 * e)) := rfl

/-- `nyquist_root` never fails and returns `matchedNyquistRoot_f64 f0 q`. -/
theorem matched.nyquist_root_eq (f0 q : Float) :
    matched.nyquist_root f0 q = ok (matchedNyquistRoot_f64 f0 q) := rfl

/-- Matched low-pass: never fails, and returns exactly `matchedLowPass_f64`, each
operation in binary64. -/
theorem CoeffsF64.matched_low_pass_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_low_pass freq_hz sample_rate_hz q =
      ok (matchedLowPass_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_low_pass, matched.poles_eq, matched.phis_eq,
    matched.real_part_eq, libm.math.sqrt.sqrt, bind_ok]
  rfl

/-- Matched high-pass: never fails, and returns exactly `matchedHighPass_f64`, each
operation in binary64. -/
theorem CoeffsF64.matched_high_pass_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_high_pass freq_hz sample_rate_hz q =
      ok (matchedHighPass_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_high_pass, matched.poles_eq, matched.phis_eq,
    matched.real_part_eq, matched.power_eq, libm.math.sqrt.sqrt, bind_ok]
  rfl

/-- Matched band-pass: never fails, and returns exactly `matchedBandPass_f64`, each
operation in binary64. -/
theorem CoeffsF64.matched_band_pass_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_band_pass freq_hz sample_rate_hz q =
      ok (matchedBandPass_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_band_pass, matched.poles_eq, matched.phis_eq,
    matched.real_part_eq, matched.power_eq, matched.band_squares_eq, libm.math.sqrt.sqrt, bind_ok]
  rfl

/-- Matched peaking EQ: never fails, and returns exactly `matchedPeak_f64`, each
operation in binary64. -/
theorem CoeffsF64.matched_peak_eq (freq_hz sample_rate_hz q gain_db : Float) :
    matched.CoeffsF64.matched_peak freq_hz sample_rate_hz q gain_db =
      ok (matchedPeak_f64 freq_hz sample_rate_hz q gain_db) := by
  simp only [matched.CoeffsF64.matched_peak, matched.poles_eq, matched.phis_eq,
    matched.real_part_eq, matched.power_eq, matched.band_squares_eq, libm.math.sqrt.sqrt,
    libm.math.pow.pow, bind_ok]
  rfl

/-- Simpler low-pass: never fails, and returns exactly `matchedLowPassSimple_f64`, each
operation in binary64. -/
theorem CoeffsF64.matched_low_pass_simple_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_low_pass_simple freq_hz sample_rate_hz q =
      ok (matchedLowPassSimple_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_low_pass_simple, matched.poles_eq, matched.nyquist_root_eq,
    bind_ok]
  rfl

/-- Simpler high-pass: never fails, and returns exactly `matchedHighPassSimple_f64`, each
operation in binary64. -/
theorem CoeffsF64.matched_high_pass_simple_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_high_pass_simple freq_hz sample_rate_hz q =
      ok (matchedHighPassSimple_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_high_pass_simple, matched.poles_eq, matched.nyquist_root_eq,
    bind_ok]
  rfl

/-- Simpler band-pass: never fails, and returns exactly `matchedBandPassSimple_f64`, each
operation in binary64. -/
theorem CoeffsF64.matched_band_pass_simple_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_band_pass_simple freq_hz sample_rate_hz q =
      ok (matchedBandPassSimple_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_band_pass_simple, matched.poles_eq, matched.nyquist_root_eq,
    bind_ok]
  rfl

end conjure_dsp_lib.biquad

end
