module

public import ConjureDSPLib.Analog.SpecF32
public import ConjureDSPLib.Analog.ExtremaF64

/-!
# Peaks and dips of an analog section in f32: what the translated Rust does

About `extrema_f32` from `src/analog/extrema.rs`, as Aeneas translated it. This file proves
`extrema_f32_spec`: it never fails, for any section, and returns exactly `extremaOf_f32`: the
extrema `extremaOf_f64` of the section with its coefficients converted to binary64 (exactly,
`castToFloat_real`), each `w` and `power` converted to binary32 (rounding to nearest,
`castToFloat32_real`); and `extrema_f32_of_not_finite`: with a NaN or infinite coefficient,
`count = 0`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.analog

/-- The section with its coefficients converted to binary64. -/
def widenSection (s : SectionF32) : SectionF64 :=
  { n2 := Float32.castToFloat s.n2, n1 := Float32.castToFloat s.n1,
    n0 := Float32.castToFloat s.n0, d2 := Float32.castToFloat s.d2,
    d1 := Float32.castToFloat s.d1, d0 := Float32.castToFloat s.d0 }

/-- An extremum with `w` and `power` converted to binary32. -/
def narrowExtremum (e : extrema.ExtremumF64) : extrema.ExtremumF32 :=
  { w := Float.castToFloat32 e.w, power := Float.castToFloat32 e.power, is_peak := e.is_peak }

/-- What `extrema_f32` returns: `extremaOf_f64` of the widened section, both entries narrowed. -/
def extremaOf_f32 (s : SectionF32) : extrema.ExtremaF32 :=
  let x := extremaOf_f64 (widenSection s)
  { count := x.count,
    e := Array.make 2#usize
      [narrowExtremum (x.e.val[0]'(by simp)), narrowExtremum (x.e.val[1]'(by simp))] }

/-- **`extrema_f32` never fails**, for any section, and returns exactly `extremaOf_f32`. -/
theorem extrema_f32_spec (s : SectionF32) : extrema.extrema_f32 s = ok (extremaOf_f32 s) := by
  unfold extrema.extrema_f32
  simp only [lift, bind_ok, extrema_f64_spec]
  have h0 : ∀ x : Array extrema.ExtremumF64 2#usize,
      Array.index_usize x 0#usize = ok (x.val[0]'(by simp)) := by
    intro x; simp [Array.index_usize]
  have h1 : ∀ x : Array extrema.ExtremumF64 2#usize,
      Array.index_usize x 1#usize = ok (x.val[1]'(by simp)) := by
    intro x; simp [Array.index_usize]
  simp only [h0, h1, extrema.round_f32, lift, bind_ok]
  rfl

/-- **No extremum from a NaN or an infinity**: when a coefficient is not finite, `count = 0`. -/
theorem extrema_f32_of_not_finite (s : SectionF32)
    (h : allFinite_f64 (widenSection s) = false) :
    ∃ r, extrema.extrema_f32 s = ok r ∧ r.count = 0#usize := by
  refine ⟨_, extrema_f32_spec s, ?_⟩
  simp only [extremaOf_f32, extremaOf_f64, h]; rfl

end conjure_dsp_lib.analog

end
