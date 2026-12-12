module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Complex.BridgeF32

/-!
# The Audio EQ Cookbook's analog sections in f32: what the translated Rust does

About the functions of `src/analog/cookbook.rs` in `f32`, as Aeneas translated them, each
operation in Lean's `Float32` (IEEE binary32), with `k = 1 / q`,
`a = libm.powModel_f32 10 (gain_db / 40)` and `ks = libm.sqrtModel_f32 a / q`. libm's `pow`
and `sqrt` are the unknown functions `libm.powModel_f32` and `libm.sqrtModel_f32`
(`Code/FunsExternal.lean`). This file proves:

1. `low_pass_f32_eq`, `high_pass_f32_eq`, `band_pass_skirt_f32_eq`, `band_pass_peak_f32_eq`,
   `notch_f32_eq`, `all_pass_f32_eq`, `peaking_f32_eq`, `low_shelf_f32_eq`, `high_shelf_f32_eq`,
   `q_from_shelf_slope_f32_eq`: each function never fails and returns exactly its section (or
   `Q`), in the Rust code's order and grouping.
2. `all_pass_f32_num_eq_den`: for every `q`, the all-pass section has `n1 = -d1`, `n2 = d2` and
   `n0 = d0`, bit for bit.
3. `notch_f32_num`: for every `q`, the notch's numerator is exactly `(1, 0, 1)`.
4. `peaking_f32_num_eq_den`: when `pow` returns exactly 1 and `q` is finite with a nonzero value,
   the peaking section's numerator equals its denominator, bit for bit.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex

namespace conjure_dsp_lib.analog.cookbook

/-- Low-pass: never fails, and returns exactly `(0, 0, 1) / (1, 1 / q, 1)` in binary32. -/
theorem low_pass_f32_eq (q : Float32) :
    low_pass_f32 q = ok { n2 := 0, n1 := 0, n0 := 1, d2 := 1, d1 := 1 / q, d0 := 1 } := rfl

/-- High-pass: never fails, and returns exactly `(1, 0, 0) / (1, 1 / q, 1)` in binary32. -/
theorem high_pass_f32_eq (q : Float32) :
    high_pass_f32 q = ok { n2 := 1, n1 := 0, n0 := 0, d2 := 1, d1 := 1 / q, d0 := 1 } := rfl

/-- Band-pass with constant skirt gain: never fails, and returns exactly
`(0, 1, 0) / (1, 1 / q, 1)` in binary32. -/
theorem band_pass_skirt_f32_eq (q : Float32) :
    band_pass_skirt_f32 q =
      ok { n2 := 0, n1 := 1, n0 := 0, d2 := 1, d1 := 1 / q, d0 := 1 } := rfl

/-- Band-pass with constant 0 dB peak gain: never fails, and returns exactly
`(0, k, 0) / (1, k, 1)` with `k = 1 / q` in binary32. -/
theorem band_pass_peak_f32_eq (q : Float32) :
    band_pass_peak_f32 q =
      ok { n2 := 0, n1 := 1 / q, n0 := 0, d2 := 1, d1 := 1 / q, d0 := 1 } := rfl

/-- Notch: never fails, and returns exactly `(1, 0, 1) / (1, 1 / q, 1)` in binary32. -/
theorem notch_f32_eq (q : Float32) :
    notch_f32 q = ok { n2 := 1, n1 := 0, n0 := 1, d2 := 1, d1 := 1 / q, d0 := 1 } := rfl

/-- All-pass: never fails, and returns exactly `(1, -k, 1) / (1, k, 1)` with `k = 1 / q` in
binary32. -/
theorem all_pass_f32_eq (q : Float32) :
    all_pass_f32 q =
      ok { n2 := 1, n1 := -(1 / q), n0 := 1, d2 := 1, d1 := 1 / q, d0 := 1 } := rfl

/-- Peaking EQ: never fails, and returns exactly `(1, a / q, 1) / (1, 1 / (a * q), 1)` with
`a = libm.powModel_f32 10 (gain_db / 40)`, each operation in binary32. -/
theorem peaking_f32_eq (q gain_db : Float32) :
    peaking_f32 q gain_db =
      let a := libm.powModel_f32 10 (gain_db / 40)
      ok { n2 := 1, n1 := a / q, n0 := 1, d2 := 1, d1 := 1 / (a * q), d0 := 1 } := by
  simp only [peaking_f32, libm.math.powf.powf, bind_ok]
  rfl

/-- Low shelf: never fails, and returns exactly `(a, a * ks, a * a) / (a, ks, 1)` with
`a = libm.powModel_f32 10 (gain_db / 40)` and `ks = libm.sqrtModel_f32 a / q`, each operation
in binary32. -/
theorem low_shelf_f32_eq (q gain_db : Float32) :
    low_shelf_f32 q gain_db =
      let a := libm.powModel_f32 10 (gain_db / 40)
      let ks := libm.sqrtModel_f32 a / q
      ok { n2 := a, n1 := a * ks, n0 := a * a, d2 := a, d1 := ks, d0 := 1 } := by
  simp only [low_shelf_f32, libm.math.powf.powf, libm.math.sqrt.sqrtf, bind_ok]
  rfl

/-- High shelf: never fails, and returns exactly `(a * a, a * ks, a) / (1, ks, a)` with
`a = libm.powModel_f32 10 (gain_db / 40)` and `ks = libm.sqrtModel_f32 a / q`, each operation
in binary32. -/
theorem high_shelf_f32_eq (q gain_db : Float32) :
    high_shelf_f32 q gain_db =
      let a := libm.powModel_f32 10 (gain_db / 40)
      let ks := libm.sqrtModel_f32 a / q
      ok { n2 := a * a, n1 := a * ks, n0 := a, d2 := 1, d1 := ks, d0 := a } := by
  simp only [high_shelf_f32, libm.math.powf.powf, libm.math.sqrt.sqrtf, bind_ok]
  rfl

/-- `Q` from the shelf slope: never fails, and returns exactly
`1 / libm.sqrtModel_f32 ((a + 1 / a) * (1 / slope - 1) + 2)` with
`a = libm.powModel_f32 10 (gain_db / 40)`, each operation in binary32. -/
theorem q_from_shelf_slope_f32_eq (gain_db slope : Float32) :
    q_from_shelf_slope_f32 gain_db slope =
      let a := libm.powModel_f32 10 (gain_db / 40)
      ok (1 / libm.sqrtModel_f32 ((a + 1 / a) * (1 / slope - 1) + 2)) := by
  simp only [q_from_shelf_slope_f32, libm.math.powf.powf, libm.math.sqrt.sqrtf, bind_ok]
  rfl

/-- **The all-pass numerator mirrors its denominator**: for every `q`, the returned section has
`n1 = -d1`, `n2 = d2` and `n0 = d0`, bit for bit. -/
theorem all_pass_f32_num_eq_den (q : Float32) (s : SectionF32) (h : all_pass_f32 q = ok s) :
    s.n1 = -s.d1 ∧ s.n2 = s.d2 ∧ s.n0 = s.d0 := by
  rw [all_pass_f32_eq] at h
  obtain rfl := Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

/-- **The notch's numerator is exactly `(1, 0, 1)`**, for every `q` (`0` is `+0`). -/
theorem notch_f32_num (q : Float32) (s : SectionF32) (h : notch_f32 q = ok s) :
    s.n2 = 1 ∧ s.n1 = 0 ∧ s.n0 = 1 := by
  rw [notch_f32_eq] at h
  obtain rfl := Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

/-- `1 * q` is `q`, bit for bit, for a finite `q` of nonzero value. -/
theorem one_mul_f32 (q : Float32) (hq : q.isFinite = true) (hq0 : real_f32 q ≠ 0) :
    1 * q = q := by
  have h1 : (1 : Float32) = one_f32 := rfl
  rw [h1, mul_comm_f32]
  obtain ⟨-, hr⟩ := mul_one_exact_f32 q hq
  exact mid_side.eq_of_real_f32_eq _ _ hr (hr ▸ hq0)

/-- **At 0 dB, the peaking numerator equals its denominator**: when `pow` returns exactly 1 for
`gain_db` (`libm.powModel_f32 10 (gain_db / 40) = 1`, as an exact `pow` does for
`gain_db = 0`) and `q` is finite with a nonzero value, the returned section has `n2 = d2`,
`n1 = d1` and `n0 = d0`, bit for bit. -/
theorem peaking_f32_num_eq_den (q gain_db : Float32) (hq : q.isFinite = true)
    (hq0 : real_f32 q ≠ 0) (ha : libm.powModel_f32 10 (gain_db / 40) = 1) (s : SectionF32)
    (h : peaking_f32 q gain_db = ok s) :
    s.n2 = s.d2 ∧ s.n1 = s.d1 ∧ s.n0 = s.d0 := by
  rw [peaking_f32_eq] at h
  simp only [ha, one_mul_f32 q hq hq0] at h
  obtain rfl := Result.ok_injective h
  exact ⟨rfl, rfl, rfl⟩

end conjure_dsp_lib.analog.cookbook

end
