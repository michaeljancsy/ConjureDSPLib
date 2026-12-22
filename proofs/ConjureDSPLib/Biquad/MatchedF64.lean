module

public import ConjureDSPLib.Code.Funs

/-!
# The magnitude-matched biquads in f64: what the translated Rust does

About the `CoeffsF64::matched_*` functions (`src/biquad/matched.rs`), as Aeneas translated them,
with each operation in Lean's `Float` (IEEE binary64). libm's `exp`, `cos`, `cosh`, `sin`, `sqrt`
and `pow` are the unknown functions `libm.expModel_f64` and so on (`Code/FunsExternal.lean`). The
definitions below are the formulas, in the Rust code's order and grouping. This file proves:

1. `matched.poles_eq`, `matched.phis_eq`, `matched.squares_eq`, `matched.power_eq`,
   `matched.power_slope_eq`, `matched.numerator_eq`, `matched.nyquist_root_eq`: each private
   helper never fails and returns exactly its formula.
2. `CoeffsF64.matched_low_pass_eq`, `CoeffsF64.matched_high_pass_eq`,
   `CoeffsF64.matched_band_pass_eq`, `CoeffsF64.matched_peak_eq`,
   `CoeffsF64.matched_low_pass_simple_eq`, `CoeffsF64.matched_high_pass_simple_eq`,
   `CoeffsF64.matched_band_pass_simple_eq`: each design function never fails and returns exactly
   its formula (`matchedLowPass_f64` and so on). The exact formulas' properties are in
   `Biquad/MatchedExact.lean`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.biquad

/-! ## The formulas in binary64 -/

/-- `w0 = 2 * PI * freq_hz / sample_rate_hz`, left to right. -/
def matchedW0_f64 (freq_hz sample_rate_hz : Float) : Float :=
  2 * core.f64.consts.PI * freq_hz / sample_rate_hz

/-- `a1` of eq. (12) for the damping ratio `zeta`: `(-2 * exp(-zeta * w0)) * c`, with
`c = cos(sqrt(1 - zeta * zeta) * w0)` if `zeta ≤ 1` and `cosh(sqrt(zeta * zeta - 1) * w0)` if
not. -/
def matchedA1_f64 (w0 zeta : Float) : Float :=
  -2 * libm.expModel_f64 (-zeta * w0) *
    if zeta ≤ 1 then libm.cosModel_f64 (libm.sqrtModel_f64 (1 - zeta * zeta) * w0)
    else libm.coshModel_f64 (libm.sqrtModel_f64 (zeta * zeta - 1) * w0)

/-- `a2 = exp(-2 * zeta * w0)`. -/
def matchedA2_f64 (w0 zeta : Float) : Float := libm.expModel_f64 (-2 * zeta * w0)

/-- `phi1 = s * s` with `s = sin(0.5 * w0)`. -/
def matchedPhi1_f64 (w0 : Float) : Float :=
  libm.sinModel_f64 (0.5 * w0) * libm.sinModel_f64 (0.5 * w0)

/-- `phi0 = 1 - phi1`. -/
def matchedPhi0_f64 (w0 : Float) : Float := 1 - matchedPhi1_f64 w0

/-- `phi2 = 4 * phi0 * phi1`. -/
def matchedPhi2_f64 (w0 : Float) : Float := 4 * matchedPhi0_f64 w0 * matchedPhi1_f64 w0

/-- `A0 = (1 + a1 + a2) * (1 + a1 + a2)`. -/
def matchedSq0_f64 (a1 a2 : Float) : Float := (1 + a1 + a2) * (1 + a1 + a2)

/-- `A1 = (1 - a1 + a2) * (1 - a1 + a2)`. -/
def matchedSq1_f64 (a1 a2 : Float) : Float := (1 - a1 + a2) * (1 - a1 + a2)

/-- `P = A0 * phi0 + A1 * phi1 + A2 * phi2` with `A2 = -4 * a2`. -/
def matchedPower_f64 (a1 a2 w0 : Float) : Float :=
  matchedSq0_f64 a1 a2 * matchedPhi0_f64 w0 + matchedSq1_f64 a1 a2 * matchedPhi1_f64 w0 +
    -4 * a2 * matchedPhi2_f64 w0

/-- `-A0 + A1 + 4 * (phi0 - phi1) * A2` with `A2 = -4 * a2`. -/
def matchedSlope_f64 (a1 a2 w0 : Float) : Float :=
  -matchedSq0_f64 a1 a2 + matchedSq1_f64 a1 a2 +
    4 * (matchedPhi0_f64 w0 - matchedPhi1_f64 w0) * (-4 * a2)

/-- `D = sqrt((1 - f0 * f0) * (1 - f0 * f0) + f0 * f0 / (q * q))`. -/
def matchedNyquistRoot_f64 (f0 q : Float) : Float :=
  libm.sqrtModel_f64 ((1 - f0 * f0) * (1 - f0 * f0) + f0 * f0 / (q * q))

/-- The formula of `matched_low_pass`. -/
def matchedLowPass_f64 (freq_hz sample_rate_hz q : Float) : CoeffsF64 :=
  let w0 := matchedW0_f64 freq_hz sample_rate_hz
  let a1 := matchedA1_f64 w0 (1 / (2 * q))
  let a2 := matchedA2_f64 w0 (1 / (2 * q))
  let R1 := matchedPower_f64 a1 a2 w0 * (q * q)
  let B1 := (R1 - matchedSq0_f64 a1 a2 * matchedPhi0_f64 w0) / matchedPhi1_f64 w0
  let b0 := 0.5 * ((1 + a1 + a2) + libm.sqrtModel_f64 B1)
  { b0 := b0, b1 := (1 + a1 + a2) - b0, b2 := 0, a1 := a1, a2 := a2 }

/-- The formula of `matched_high_pass`. -/
def matchedHighPass_f64 (freq_hz sample_rate_hz q : Float) : CoeffsF64 :=
  let w0 := matchedW0_f64 freq_hz sample_rate_hz
  let a1 := matchedA1_f64 w0 (1 / (2 * q))
  let a2 := matchedA2_f64 w0 (1 / (2 * q))
  let b0 := q * libm.sqrtModel_f64 (matchedPower_f64 a1 a2 w0) / (4 * matchedPhi1_f64 w0)
  { b0 := b0, b1 := -2 * b0, b2 := b0, a1 := a1, a2 := a2 }

/-- The formula of `matched_band_pass`. -/
def matchedBandPass_f64 (freq_hz sample_rate_hz q : Float) : CoeffsF64 :=
  let w0 := matchedW0_f64 freq_hz sample_rate_hz
  let a1 := matchedA1_f64 w0 (1 / (2 * q))
  let a2 := matchedA2_f64 w0 (1 / (2 * q))
  let phi0 := matchedPhi0_f64 w0
  let phi1 := matchedPhi1_f64 w0
  let R2 := matchedSlope_f64 a1 a2 w0
  let B2 := (matchedPower_f64 a1 a2 w0 - R2 * phi1) / (4 * (phi1 * phi1))
  let B1 := R2 + 4 * (phi1 - phi0) * B2
  let b1 := -0.5 * libm.sqrtModel_f64 B1
  let b0 := 0.5 * (libm.sqrtModel_f64 (B2 + b1 * b1) - b1)
  { b0 := b0, b1 := b1, b2 := -b0 - b1, a1 := a1, a2 := a2 }

/-- The formula of `matched_peak`. -/
def matchedPeak_f64 (freq_hz sample_rate_hz q gain_db : Float) : CoeffsF64 :=
  let G := libm.powModel_f64 10 (gain_db / 20)
  let zeta := 1 / (2 * libm.sqrtModel_f64 G * q)
  let w0 := matchedW0_f64 freq_hz sample_rate_hz
  let a1 := matchedA1_f64 w0 zeta
  let a2 := matchedA2_f64 w0 zeta
  let phi0 := matchedPhi0_f64 w0
  let phi1 := matchedPhi1_f64 w0
  let A0 := matchedSq0_f64 a1 a2
  let R1 := matchedPower_f64 a1 a2 w0 * (G * G)
  let R2 := matchedSlope_f64 a1 a2 w0 * (G * G)
  let B2 := (R1 - R2 * phi1 - A0) / (4 * (phi1 * phi1))
  let B1 := R2 + A0 + 4 * (phi1 - phi0) * B2
  let W := 0.5 * (libm.sqrtModel_f64 A0 + libm.sqrtModel_f64 B1)
  let b0 := 0.5 * (W + libm.sqrtModel_f64 (W * W + B2))
  { b0 := b0,
    b1 := 0.5 * (libm.sqrtModel_f64 A0 - libm.sqrtModel_f64 B1),
    b2 := -B2 / (4 * b0),
    a1 := a1, a2 := a2 }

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

/-- The Rust code's constants, written as Aeneas writes them, are the numbers they look like. -/
theorem matched.constants_f64 :
    Float.ofBits 0 = 0 ∧ Float.ofBits 4607182418800017408 = 1 ∧
      Float.ofBits 4611686018427387904 = 2 ∧ Float.ofBits 13835058055282163712 = -2 ∧
      Float.ofBits 4616189618054758400 = 4 ∧ Float.ofBits 13839561654909534208 = -4 ∧
      Float.ofBits 4602678819172646912 = 0.5 ∧ Float.ofBits 13826050856027422720 = -0.5 ∧
      Float.ofBits 4598175219545276416 = 0.25 ∧ Float.ofBits 4621819117588971520 = 10 ∧
      Float.ofBits 4626322717216342016 = 20 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `poles` never fails and returns `a1` and `a2` of eq. (12). -/
theorem matched.poles_eq (w0 zeta : Float) :
    matched.poles w0 zeta = ok (matchedA1_f64 w0 zeta, matchedA2_f64 w0 zeta) := by
  simp only [matched.poles, libm.math.exp.exp, libm.math.sqrt.sqrt, libm.math.cos.cos,
    libm.math.cosh.cosh, bind_ok, matchedA1_f64, matchedA2_f64]
  split <;> rfl

/-- `phis` never fails and returns `phi0`, `phi1` and `phi2`. -/
theorem matched.phis_eq (w0 : Float) :
    matched.phis w0 = ok (matchedPhi0_f64 w0, matchedPhi1_f64 w0, matchedPhi2_f64 w0) := by
  simp only [matched.phis, libm.math.sin.sin, bind_ok]
  rfl

/-- `squares` never fails and returns `A0`, `A1` and `A2 = -4 * a2`. -/
theorem matched.squares_eq (a1 a2 : Float) :
    matched.squares a1 a2 = ok (matchedSq0_f64 a1 a2, matchedSq1_f64 a1 a2, -4 * a2) := rfl

/-- `power` never fails and returns `x0 * p0 + x1 * p1 + x2 * p2`. -/
theorem matched.power_eq (x0 x1 x2 p0 p1 p2 : Float) :
    matched.power (x0, x1, x2) (p0, p1, p2) = ok (x0 * p0 + x1 * p1 + x2 * p2) := rfl

/-- `power_slope` never fails and returns `-x0 + x1 + 4 * (p0 - p1) * x2`. -/
theorem matched.power_slope_eq (x0 x1 x2 p0 p1 p2 : Float) :
    matched.power_slope (x0, x1, x2) (p0, p1, p2) = ok (-x0 + x1 + 4 * (p0 - p1) * x2) := rfl

/-- `numerator` never fails and returns eq. (29)'s `b0`, `b1` and `b2`. -/
theorem matched.numerator_eq (B0 B1 B2 : Float) :
    matched.numerator B0 B1 B2 =
      let W := 0.5 * (libm.sqrtModel_f64 B0 + libm.sqrtModel_f64 B1)
      let b0 := 0.5 * (W + libm.sqrtModel_f64 (W * W + B2))
      ok (b0, 0.5 * (libm.sqrtModel_f64 B0 - libm.sqrtModel_f64 B1), -B2 / (4 * b0)) := by
  simp only [matched.numerator, libm.math.sqrt.sqrt, bind_ok]
  rfl

/-- `nyquist_root` never fails and returns `matchedNyquistRoot_f64 f0 q`. -/
theorem matched.nyquist_root_eq (f0 q : Float) :
    matched.nyquist_root f0 q = ok (matchedNyquistRoot_f64 f0 q) := rfl

/-- Matched low-pass: never fails, and returns exactly `matchedLowPass_f64`, each operation in
binary64. -/
theorem CoeffsF64.matched_low_pass_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_low_pass freq_hz sample_rate_hz q =
      ok (matchedLowPass_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_low_pass, matched.poles_eq, matched.phis_eq,
    matched.squares_eq, matched.power_eq, matched.power_slope_eq, matched.numerator_eq,
    matched.nyquist_root_eq, libm.math.sqrt.sqrt, libm.math.pow.pow, bind_ok]
  rfl

/-- Matched high-pass: never fails, and returns exactly `matchedHighPass_f64`, each operation in
binary64. -/
theorem CoeffsF64.matched_high_pass_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_high_pass freq_hz sample_rate_hz q =
      ok (matchedHighPass_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_high_pass, matched.poles_eq, matched.phis_eq,
    matched.squares_eq, matched.power_eq, matched.power_slope_eq, matched.numerator_eq,
    matched.nyquist_root_eq, libm.math.sqrt.sqrt, libm.math.pow.pow, bind_ok]
  rfl

/-- Matched band-pass: never fails, and returns exactly `matchedBandPass_f64`, each operation in
binary64. -/
theorem CoeffsF64.matched_band_pass_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_band_pass freq_hz sample_rate_hz q =
      ok (matchedBandPass_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_band_pass, matched.poles_eq, matched.phis_eq,
    matched.squares_eq, matched.power_eq, matched.power_slope_eq, matched.numerator_eq,
    matched.nyquist_root_eq, libm.math.sqrt.sqrt, libm.math.pow.pow, bind_ok]
  rfl

/-- Matched peaking EQ: never fails, and returns exactly `matchedPeak_f64`, each operation in
binary64. -/
theorem CoeffsF64.matched_peak_eq (freq_hz sample_rate_hz q gain_db : Float) :
    matched.CoeffsF64.matched_peak freq_hz sample_rate_hz q gain_db =
      ok (matchedPeak_f64 freq_hz sample_rate_hz q gain_db) := by
  simp only [matched.CoeffsF64.matched_peak, matched.poles_eq, matched.phis_eq,
    matched.squares_eq, matched.power_eq, matched.power_slope_eq, matched.numerator_eq,
    matched.nyquist_root_eq, libm.math.sqrt.sqrt, libm.math.pow.pow, bind_ok]
  rfl

/-- Simpler low-pass: never fails, and returns exactly `matchedLowPassSimple_f64`, each operation in
binary64. -/
theorem CoeffsF64.matched_low_pass_simple_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_low_pass_simple freq_hz sample_rate_hz q =
      ok (matchedLowPassSimple_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_low_pass_simple, matched.poles_eq, matched.phis_eq,
    matched.squares_eq, matched.power_eq, matched.power_slope_eq, matched.numerator_eq,
    matched.nyquist_root_eq, libm.math.sqrt.sqrt, libm.math.pow.pow, bind_ok]
  rfl

/-- Simpler high-pass: never fails, and returns exactly `matchedHighPassSimple_f64`, each operation in
binary64. -/
theorem CoeffsF64.matched_high_pass_simple_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_high_pass_simple freq_hz sample_rate_hz q =
      ok (matchedHighPassSimple_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_high_pass_simple, matched.poles_eq, matched.phis_eq,
    matched.squares_eq, matched.power_eq, matched.power_slope_eq, matched.numerator_eq,
    matched.nyquist_root_eq, libm.math.sqrt.sqrt, libm.math.pow.pow, bind_ok]
  rfl

/-- Simpler band-pass: never fails, and returns exactly `matchedBandPassSimple_f64`, each operation in
binary64. -/
theorem CoeffsF64.matched_band_pass_simple_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_band_pass_simple freq_hz sample_rate_hz q =
      ok (matchedBandPassSimple_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_band_pass_simple, matched.poles_eq, matched.phis_eq,
    matched.squares_eq, matched.power_eq, matched.power_slope_eq, matched.numerator_eq,
    matched.nyquist_root_eq, libm.math.sqrt.sqrt, libm.math.pow.pow, bind_ok]
  rfl

end conjure_dsp_lib.biquad

end
