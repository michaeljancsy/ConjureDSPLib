module

public import ConjureDSPLib.Code.Funs

/-!
# The Audio EQ Cookbook's biquads in f32: what the translated Rust does

About `CoeffsF32::band_pass` (`src/biquad/cookbook.rs`), as Aeneas translated it, with each
operation in Lean's `Float32` (IEEE binary32). libm's `sinf` and `cosf` are the unknown functions
`libm.sinModel_f32` and `libm.cosModel_f32` (`Code/FunsExternal.lean`). This file proves:

1. `CoeffsF32.band_pass_eq`: it never fails and returns exactly the coefficients of its formula,
   in the Rust code's order and grouping. The exact formula's properties are in
   `Biquad/CookbookExact.lean`.
2. `CoeffsF32.band_pass_num`: for all arguments, `b1 = 0` and `b2 = -b0`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.biquad

/-- Band-pass with constant 0 dB peak gain: never fails, and returns exactly these coefficients,
each operation in binary32 in this order:
`w0 = 2 * core.f32.consts.PI * center_hz / sample_rate_hz` (left to right),
`alpha = libm.sinModel_f32 w0 / (2 * q)`, `a0 = 1 + alpha`, `b0 = alpha / a0`, `b1 = 0` (`+0`),
`b2 = -b0`, `a1 = (-2 * libm.cosModel_f32 w0) / a0`, `a2 = (1 - alpha) / a0`.
`libm.sinModel_f32` and `libm.cosModel_f32` are unknown functions (`Code/FunsExternal.lean`). -/
theorem CoeffsF32.band_pass_eq (center_hz sample_rate_hz q : Float32) :
    cookbook.CoeffsF32.band_pass center_hz sample_rate_hz q =
      let w0 := 2 * core.f32.consts.PI * center_hz / sample_rate_hz
      let alpha := libm.sinModel_f32 w0 / (2 * q)
      let a0 := 1 + alpha
      let b0 := alpha / a0
      ok { b0 := b0,
           b1 := 0,
           b2 := -b0,
           a1 := (-2 * libm.cosModel_f32 w0) / a0,
           a2 := (1 - alpha) / a0 } := by
  simp only [cookbook.CoeffsF32.band_pass, libm.math.sinf.sinf, libm.math.cosf.cosf, bind_ok]
  rfl

/-- **The numerator is `b0·(1 - z⁻²)`**: for all arguments, the returned coefficients have
`b1 = 0` (`+0`) and `b2 = -b0`, as Lean floats. -/
theorem CoeffsF32.band_pass_num (center_hz sample_rate_hz q : Float32) (c : CoeffsF32)
    (h : cookbook.CoeffsF32.band_pass center_hz sample_rate_hz q = ok c) :
    c.b1 = 0 ∧ c.b2 = -c.b0 := by
  rw [CoeffsF32.band_pass_eq] at h
  obtain rfl := Result.ok_injective h
  exact ⟨rfl, rfl⟩

end conjure_dsp_lib.biquad

end
