module

public import ConjureDSPLib.Code.Funs

/-!
# The bilinear transform in f64: what the translated Rust does

About `CoeffsF64::bilinear` and `CoeffsF64::bilinear1` from `src/biquad.rs`, as Aeneas translated
them, each operation in Lean's `Float` (IEEE binary64). libm's `tan` is the unknown function
`libm.tanModel_f64` (`Code/FunsExternal.lean`). This file proves:

1. `CoeffsF64.bilinear_eq`: the second-order transform never fails and returns exactly the
   coefficients of its formula, in the Rust code's order and grouping.
2. `CoeffsF64.bilinear1_eq`: the same for the first-order transform.

Nothing about the frequency response of the computed coefficients is proved; the exact formulas'
properties are in `Biquad/BilinearExact.lean`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.biquad

/-- Second-order bilinear transform: never fails, and returns exactly these coefficients, each
operation in binary64 in this order:
`k = libm.tanModel_f64 (core.f64.consts.PI * freq_hz / sample_rate_hz)`, `k2 = k * k`,
`a0 = (d2 + d1 * k) + d0 * k2`, `b0 = ((n2 + n1 * k) + n0 * k2) / a0`,
`b1 = (2 * (n0 * k2 - n2)) / a0`, `b2 = ((n2 - n1 * k) + n0 * k2) / a0`,
`a1 = (2 * (d0 * k2 - d2)) / a0`, `a2 = ((d2 - d1 * k) + d0 * k2) / a0`, with `n2` … `d0` the
fields of `s`. `libm.tanModel_f64` is an unknown function (`Code/FunsExternal.lean`). -/
theorem CoeffsF64.bilinear_eq (s : analog.SectionF64) (freq_hz sample_rate_hz : Float) :
    CoeffsF64.bilinear s freq_hz sample_rate_hz =
      let k := libm.tanModel_f64 (core.f64.consts.PI * freq_hz / sample_rate_hz)
      let k2 := k * k
      let a0 := (s.d2 + s.d1 * k) + s.d0 * k2
      ok { b0 := ((s.n2 + s.n1 * k) + s.n0 * k2) / a0,
           b1 := (2 * (s.n0 * k2 - s.n2)) / a0,
           b2 := ((s.n2 - s.n1 * k) + s.n0 * k2) / a0,
           a1 := (2 * (s.d0 * k2 - s.d2)) / a0,
           a2 := ((s.d2 - s.d1 * k) + s.d0 * k2) / a0 } := by
  simp only [CoeffsF64.bilinear, libm.math.tan.tan, bind_ok]
  rfl

/-- First-order bilinear transform: never fails, and returns exactly these coefficients, each
operation in binary64 in this order:
`k = libm.tanModel_f64 (core.f64.consts.PI * freq_hz / sample_rate_hz)`, `a0 = d1 + d0 * k`,
`b0 = (n1 + n0 * k) / a0`, `b1 = (n0 * k - n1) / a0`, `a1 = (d0 * k - d1) / a0`, and
`b2 = a2 = 0` (`+0`). It reads only `n1`, `n0`, `d1` and `d0` of `s`. -/
theorem CoeffsF64.bilinear1_eq (s : analog.SectionF64) (freq_hz sample_rate_hz : Float) :
    CoeffsF64.bilinear1 s freq_hz sample_rate_hz =
      let k := libm.tanModel_f64 (core.f64.consts.PI * freq_hz / sample_rate_hz)
      let a0 := s.d1 + s.d0 * k
      ok { b0 := (s.n1 + s.n0 * k) / a0,
           b1 := (s.n0 * k - s.n1) / a0,
           b2 := 0,
           a1 := (s.d0 * k - s.d1) / a0,
           a2 := 0 } := by
  simp only [CoeffsF64.bilinear1, libm.math.tan.tan, bind_ok]
  rfl

end conjure_dsp_lib.biquad

end
