module

public import ConjureDSPLib.Code.Funs

/-!
# The magnitude-matched biquads in f64: what the translated Rust does

About the `CoeffsF64::matched_*` functions (`src/biquad/matched.rs`), as Aeneas translated them,
with each operation in Lean's `Float` (IEEE binary64). libm's `exp`, `expm1`, `sin`, `cos`,
`sqrt` and `pow` are the unknown functions `libm.expModel_f64` and so on (`Code/FunsExternal.lean`). The
definitions below are the formulas, in the Rust code's order and grouping: Vicanek's, rearranged
to limit cancellation. This file proves:

1. `matched.keep_stable_eq`, `matched.poles_eq`, `matched.phis_eq`, `matched.excess_eq`,
   `matched.one_minus_e_squared_eq`, `matched.real_part_eq`, `matched.band_squares_eq`,
   `matched.low_pass_square_eq`, `matched.nyquist_root_eq`: each private helper never fails and
   returns exactly its formula, for the arguments the designs give it.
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

/-- The `a2` that `keep_stable` returns: in `[0, 1 - 2^(-53)]`, or NaN. -/
def matchedKeepA2_f64 (a2 : Float) : Float :=
  if a2 ≥ 1 then 1 - 0.5 * core.f64.F64.EPSILON else if a2 < 0 then 0 else a2

/-- The `a1` that `keep_stable` returns, for `a2` as returned: in `[-l, l]`, or NaN, for the limit
`l = 1 + a2 - 2^(-52)`. -/
def matchedKeepA1_f64 (a1 a2 : Float) : Float :=
  if a1 < -(1 + a2 - core.f64.F64.EPSILON) then -(1 + a2 - core.f64.F64.EPSILON)
  else if a1 > 1 + a2 - core.f64.F64.EPSILON then 1 + a2 - core.f64.F64.EPSILON else a1

/-- `a2`: `exp(-2 * zeta * w0)`, kept in the stable range. -/
def matchedA2_f64 (w0 zeta : Float) : Float :=
  matchedKeepA2_f64 (libm.expModel_f64 (-2 * zeta * w0))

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

/-- `a1`: `s0 - (1 + exp(-2 * zeta * w0))`, kept in the stable range. -/
def matchedA1_f64 (w0 zeta : Float) : Float :=
  matchedKeepA1_f64 (matchedS0_f64 w0 zeta - (1 + libm.expModel_f64 (-2 * zeta * w0)))
    (matchedA2_f64 w0 zeta)

/-- `s = sin(0.5 * w0)`. -/
def matchedSin_f64 (w0 : Float) : Float := libm.sinModel_f64 (0.5 * w0)

/-- `phi1 = s * s`. -/
def matchedPhi1_f64 (w0 : Float) : Float := matchedSin_f64 w0 * matchedSin_f64 w0

/-- `phi0 = c * c`, with `c = cos(0.5 * w0)`. -/
def matchedPhi0_f64 (w0 : Float) : Float :=
  libm.cosModel_f64 (0.5 * w0) * libm.cosModel_f64 (0.5 * w0)

/-- `m = expm1(-zeta * w0) * expm1(-zeta * w0)`. -/
def matchedM_f64 (w0 zeta : Float) : Float :=
  libm.expm1Model_f64 (-zeta * w0) * libm.expm1Model_f64 (-zeta * w0)

/-- `D`: `m - 4 * e * (sin(0.5 * (k * w0)) * sin(0.5 * (zeta * zeta / k * w0)))` with
`k = 1 + sqrt(1 - zeta * zeta)` if `zeta ≤ 1`, and `s0 - 4 * e * phi1` if not. -/
def matchedExcess_f64 (w0 zeta : Float) : Float :=
  if zeta ≤ 1 then
    let k := 1 + libm.sqrtModel_f64 (1 - zeta * zeta)
    matchedM_f64 w0 zeta - 4 * matchedE_f64 w0 zeta *
      (libm.sinModel_f64 (0.5 * (k * w0)) * libm.sinModel_f64 (0.5 * (zeta * zeta / k * w0)))
  else matchedS0_f64 w0 zeta - 4 * matchedE_f64 w0 zeta * matchedPhi1_f64 w0

/-- `r = D - 2 * m * phi1`. -/
def matchedR_f64 (w0 zeta : Float) : Float :=
  matchedExcess_f64 w0 zeta - 2 * matchedM_f64 w0 zeta * matchedPhi1_f64 w0

/-- `P = r * r + 4 * (d * d) * (phi0 * phi1)`. -/
def matchedPower_f64 (w0 zeta : Float) : Float :=
  matchedR_f64 w0 zeta * matchedR_f64 w0 zeta +
    4 * (matchedD_f64 w0 zeta * matchedD_f64 w0 zeta) * (matchedPhi0_f64 w0 * matchedPhi1_f64 w0)

/-- `delta = D / (2 * phi1)`, kept in `[0, m]`. -/
def matchedDelta_f64 (w0 zeta : Float) : Float :=
  let delta := matchedExcess_f64 w0 zeta / (2 * matchedPhi1_f64 w0)
  if delta < 0 then 0 else if delta > matchedM_f64 w0 zeta then matchedM_f64 w0 zeta else delta

/-- The band-pass's `B1 = 4 * g * (phi0 * (m + delta + 4 * e) + phi1 * g)`, with
`g = m - delta`. -/
def matchedBeta1_f64 (w0 zeta : Float) : Float :=
  let delta := matchedDelta_f64 w0 zeta
  let g := matchedM_f64 w0 zeta - delta
  4 * g * (matchedPhi0_f64 w0 * (matchedM_f64 w0 zeta + delta + 4 * matchedE_f64 w0 zeta) +
    matchedPhi1_f64 w0 * g)

/-- The band-pass's `B2 = delta * (delta + 4 * e)`. -/
def matchedBeta2_f64 (w0 zeta : Float) : Float :=
  matchedDelta_f64 w0 zeta * (matchedDelta_f64 w0 zeta + 4 * matchedE_f64 w0 zeta)

/-- The low-pass's `B1 = (phi0 * ((t - s0) * (t + s0)) + q * r * (q * r)) / phi1`, with
`t = 2 * q * d * s`, kept at 0 or above. -/
def matchedLowPassSquare_f64 (w0 zeta q : Float) : Float :=
  let s0 := matchedS0_f64 w0 zeta
  let r := matchedR_f64 w0 zeta
  let t := 2 * q * matchedD_f64 w0 zeta * matchedSin_f64 w0
  let B1 := (matchedPhi0_f64 w0 * ((t - s0) * (t + s0)) + q * r * (q * r)) / matchedPhi1_f64 w0
  if B1 < 0 then 0 else B1

/-- `D = sqrt((1 - f0 * f0) * (1 - f0 * f0) + f0 * f0 / (q * q))`. -/
def matchedNyquistRoot_f64 (f0 q : Float) : Float :=
  libm.sqrtModel_f64 ((1 - f0 * f0) * (1 - f0 * f0) + f0 * f0 / (q * q))

/-- The formula of `matched_low_pass`. -/
def matchedLowPass_f64 (freq_hz sample_rate_hz q : Float) : CoeffsF64 :=
  let w0 := matchedW0_f64 freq_hz sample_rate_hz
  let zeta := 1 / (2 * q)
  let a1 := matchedA1_f64 w0 zeta
  let a2 := matchedA2_f64 w0 zeta
  let b0 := 0.5 * ((1 + a1 + a2) + libm.sqrtModel_f64 (matchedLowPassSquare_f64 w0 zeta q))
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
  let h := s0 / (2 * matchedPhi1_f64 w0)
  let k := 2 * matchedPhi0_f64 w0 * h
  let c1 := G * G * matchedBeta1_f64 w0 zeta
  let c2 := G * G * matchedBeta2_f64 w0 zeta
  let r1 := libm.sqrtModel_f64 (c1 + k * k)
  let w := 0.5 * (s0 + r1)
  let v := 0.5 * (c1 / (r1 + k))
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

/-- A call that returns `a`, followed by `f`, is `f a`. -/
private theorem bind_eq {α β : Type} {x : Result α} {a : α} {f : α → Result β} {y : Result β}
    (hx : x = ok a) (hf : f a = y) : (do let v ← x; f v) = y := by
  rw [hx, bind_ok]; exact hf

/-- A test between two results is the result of the test. -/
private theorem ite_ok {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if c then ok a else ok b : Result α) = ok (if c then a else b) := by
  split <;> rfl

/-- `ite_ok` for three results. -/
private theorem ite_ok₃ {α : Type} (c d : Prop) [Decidable c] [Decidable d] (x y z : α) :
    (if c then ok x else if d then ok y else ok z : Result α) =
      ok (if c then x else if d then y else z) := by
  split
  · rfl
  · split <;> rfl

/-- `ite_ok₃` for pairs with the same second component. -/
private theorem ite_ok_pair {α β : Type} (c d : Prop) [Decidable c] [Decidable d] (x y z : α)
    (w : β) : (if c then ok (x, w) else if d then ok (y, w) else ok (z, w) : Result (α × β)) =
      ok (if c then x else if d then y else z, w) := by
  split
  · rfl
  · split <;> rfl

/-- `keep_stable` never fails and returns the kept `a1` and `a2`. -/
theorem matched.keep_stable_eq (a1 a2 : Float) :
    matched.keep_stable a1 a2 =
      ok (matchedKeepA1_f64 a1 (matchedKeepA2_f64 a2), matchedKeepA2_f64 a2) :=
  bind_eq (a := matchedKeepA2_f64 a2) (ite_ok₃ _ _ _ _ _) (ite_ok_pair _ _ _ _ _ _)

/-- `poles` never fails and returns `a1`, `a2`, `s0`, `e` and `d`. -/
theorem matched.poles_eq (w0 zeta : Float) :
    matched.poles w0 zeta =
      ok (matchedA1_f64 w0 zeta, matchedA2_f64 w0 zeta, matchedS0_f64 w0 zeta,
        matchedE_f64 w0 zeta, matchedD_f64 w0 zeta) := by
  have h1 : Float.ofBits 4607182418800017408 = 1 := rfl
  by_cases h : zeta ≤ 1 <;>
    simp only [matched.poles, libm.math.exp.exp, libm.math.expm1.expm1, libm.math.sqrt.sqrt,
      libm.math.sin.sin, matched.keep_stable_eq, bind_ok, matchedA1_f64, matchedA2_f64,
      matchedS0_f64, h1, h, ite_true, ite_false] <;>
    rfl

/-- `phis` never fails and returns `phi0`, `phi1` and `s`. -/
theorem matched.phis_eq (w0 : Float) :
    matched.phis w0 = ok (matchedPhi0_f64 w0, matchedPhi1_f64 w0, matchedSin_f64 w0) := by
  simp only [matched.phis, libm.math.sin.sin, libm.math.cos.cos, bind_ok]
  rfl

/-- `excess` never fails and returns, with its arguments `s0`, `e`, `m` and `phi1`, `D`. -/
theorem matched.excess_eq (w0 zeta : Float) :
    matched.excess w0 zeta (matchedS0_f64 w0 zeta) (matchedE_f64 w0 zeta) (matchedM_f64 w0 zeta)
        (matchedPhi1_f64 w0) = ok (matchedExcess_f64 w0 zeta) := by
  simp only [matched.excess, libm.math.sin.sin, libm.math.sqrt.sqrt, bind_ok]
  exact ite_ok _ _ _

/-- `one_minus_e_squared` never fails and returns `matchedM_f64 w0 zeta`. -/
theorem matched.one_minus_e_squared_eq (w0 zeta : Float) :
    matched.one_minus_e_squared w0 zeta = ok (matchedM_f64 w0 zeta) := by
  simp only [matched.one_minus_e_squared, libm.math.expm1.expm1, bind_ok]
  rfl

/-- `real_part` never fails and returns `dd - 2 * m * phi1`. -/
theorem matched.real_part_eq (dd m phi1 : Float) :
    matched.real_part dd m phi1 = ok (dd - 2 * m * phi1) := rfl

/-- `band_squares` never fails and returns the band-pass's `B1` and `B2`. -/
theorem matched.band_squares_eq (w0 zeta : Float) :
    matched.band_squares (matchedExcess_f64 w0 zeta) (matchedE_f64 w0 zeta) (matchedM_f64 w0 zeta)
        (matchedPhi0_f64 w0) (matchedPhi1_f64 w0) =
      ok (matchedBeta1_f64 w0 zeta, matchedBeta2_f64 w0 zeta) :=
  bind_eq (a := matchedDelta_f64 w0 zeta) (ite_ok₃ _ _ _ _ _) rfl

/-- `low_pass_square` never fails and returns the low-pass's `B1`. -/
theorem matched.low_pass_square_eq (w0 zeta q : Float) :
    matched.low_pass_square q (2 * q * matchedD_f64 w0 zeta * matchedSin_f64 w0)
        (matchedS0_f64 w0 zeta) (matchedR_f64 w0 zeta) (matchedPhi0_f64 w0) (matchedPhi1_f64 w0) =
      ok (matchedLowPassSquare_f64 w0 zeta q) :=
  ite_ok _ _ _

/-- `nyquist_root` never fails and returns `matchedNyquistRoot_f64 f0 q`. -/
theorem matched.nyquist_root_eq (f0 q : Float) :
    matched.nyquist_root f0 q = ok (matchedNyquistRoot_f64 f0 q) := rfl

/-- Matched low-pass: never fails, and returns exactly `matchedLowPass_f64`, each
operation in binary64. -/
theorem CoeffsF64.matched_low_pass_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_low_pass freq_hz sample_rate_hz q =
      ok (matchedLowPass_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_low_pass, matched.poles_eq, matched.phis_eq,
    matched.one_minus_e_squared_eq, matched.real_part_eq, libm.math.sqrt.sqrt, bind_ok]
  refine bind_eq (matched.excess_eq _ _) ?_
  refine bind_eq (matched.low_pass_square_eq _ _ _) ?_
  rfl

/-- Matched high-pass: never fails, and returns exactly `matchedHighPass_f64`, each
operation in binary64. -/
theorem CoeffsF64.matched_high_pass_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_high_pass freq_hz sample_rate_hz q =
      ok (matchedHighPass_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_high_pass, matched.poles_eq, matched.phis_eq,
    matched.one_minus_e_squared_eq, matched.real_part_eq, libm.math.sqrt.sqrt, bind_ok]
  refine bind_eq (matched.excess_eq _ _) ?_
  rfl

/-- Matched band-pass: never fails, and returns exactly `matchedBandPass_f64`, each
operation in binary64. -/
theorem CoeffsF64.matched_band_pass_eq (freq_hz sample_rate_hz q : Float) :
    matched.CoeffsF64.matched_band_pass freq_hz sample_rate_hz q =
      ok (matchedBandPass_f64 freq_hz sample_rate_hz q) := by
  simp only [matched.CoeffsF64.matched_band_pass, matched.poles_eq, matched.phis_eq,
    matched.one_minus_e_squared_eq, libm.math.sqrt.sqrt, bind_ok]
  refine bind_eq (matched.excess_eq _ _) ?_
  refine bind_eq (matched.band_squares_eq _ _) ?_
  rfl

/-- Matched peaking EQ: never fails, and returns exactly `matchedPeak_f64`, each
operation in binary64. -/
theorem CoeffsF64.matched_peak_eq (freq_hz sample_rate_hz q gain_db : Float) :
    matched.CoeffsF64.matched_peak freq_hz sample_rate_hz q gain_db =
      ok (matchedPeak_f64 freq_hz sample_rate_hz q gain_db) := by
  simp only [matched.CoeffsF64.matched_peak, matched.poles_eq, matched.phis_eq,
    matched.one_minus_e_squared_eq, libm.math.sqrt.sqrt, libm.math.pow.pow, bind_ok]
  refine bind_eq (matched.excess_eq _ _) ?_
  refine bind_eq (matched.band_squares_eq _ _) ?_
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
