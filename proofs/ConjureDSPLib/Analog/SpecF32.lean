module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Complex.SpecF32
public import ConjureDSPLib.Complex.BridgeF32

/-!
# Analog sections in f32: what the translated Rust does

About `response_f32`, `power_f32`, `cascade_response_f32` and `cascade_power_f32` from
`src/analog.rs`, as Aeneas translated them. With `w2 = w * w`, `nr = n0 - n2 * w2`, `ni = n1 * w`,
`dr = d0 - d2 * w2` and `di = d1 * w`, each operation in Lean's `Float32`
(IEEE binary32), this file proves:

1. `response_f32_eq`: `response_f32` never fails and returns exactly `sectionResponse_f32`,
   `cdiv_f32 (nr, ni) (dr, di)` (the complex division of `Complex/SpecF32.lean`, which calls
   libm's `ilogb` and `scalbn`, modelled as unknown functions).
2. `power_f32_eq`: `power_f32` never fails and returns exactly `sectionPower_f32`,
   `(nr * nr + ni * ni) / (dr * dr + di * di)`.
3. `cascade_response_f32_spec`, `cascade_power_f32_spec`: the cascades never fail, for any slice,
   and return exactly the left-to-right products over the slice: `cascadeResponse_f32`, the
   `cmul_f32` product from `(1, 0)` (`complex.one_f32`, `complex.zero_f32`), and
   `cascadePower_f32`, the product from `1` (`complex.one_f32`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex

namespace conjure_dsp_lib.analog

/-- `|x2·(jw)² + x1·(jw) + x0|²` in binary32:
`(x0 - x2 * (w * w)) * (x0 - x2 * (w * w)) + (x1 * w) * (x1 * w)`. -/
def magSq_f32 (x2 x1 x0 w : Float32) : Float32 :=
  (x0 - x2 * (w * w)) * (x0 - x2 * (w * w)) + (x1 * w) * (x1 * w)

/-- One section's `H(jω)` in binary32: `cdiv_f32 (nr, ni) (dr, di)`. -/
def sectionResponse_f32 (s : SectionF32) (w : Float32) : ComplexF32 :=
  cdiv_f32 { re := s.n0 - s.n2 * (w * w), im := s.n1 * w }
    { re := s.d0 - s.d2 * (w * w), im := s.d1 * w }

/-- One section's `|H(jω)|²` in binary32: `(nr * nr + ni * ni) / (dr * dr + di * di)`. -/
def sectionPower_f32 (s : SectionF32) (w : Float32) : Float32 :=
  magSq_f32 s.n2 s.n1 s.n0 w / magSq_f32 s.d2 s.d1 s.d0 w

/-- A cascade's `H(jω)` in binary32: `cmul_f32` from `(1, 0)` by each section's response, left
to right over the list. -/
def cascadeResponse_f32 (l : List SectionF32) (w : Float32) : ComplexF32 :=
  l.foldl (fun h s => cmul_f32 h (sectionResponse_f32 s w)) { re := one_f32, im := zero_f32 }

/-- A cascade's `|H(jω)|²` in binary32: products from 1 by each section's power, left to right
over the list. -/
def cascadePower_f32 (l : List SectionF32) (w : Float32) : Float32 :=
  l.foldl (fun p s => p * sectionPower_f32 s w) one_f32

/-- The Rust `response_f32` is exactly `sectionResponse_f32`, and cannot fail (with libm's
`ilogb` and `scalbn` modelled as unknown functions that always return). -/
theorem response_f32_eq (s : SectionF32) (w : Float32) :
    response_f32 s w = ok (sectionResponse_f32 s w) := by
  unfold response_f32 sectionResponse_f32
  exact div_f32_eq _ _

/-- The Rust `power_f32` is exactly `sectionPower_f32`, and cannot fail. -/
theorem power_f32_eq (s : SectionF32) (w : Float32) :
    power_f32 s w = ok (sectionPower_f32 s w) := rfl

/-- The response loop, from position `i` with the running product `h`, never fails and returns
the product of `h` by the responses of the sections from `i` on. -/
theorem cascade_response_f32_loop_spec (sections : Slice SectionF32) (w : Float32)
    (h : ComplexF32) (i : Std.Usize) (hi : i.val ≤ sections.length) :
    cascade_response_f32_loop sections w h i ⦃ fun r =>
      r = (sections.val.drop i.val).foldl
        (fun h s => cmul_f32 h (sectionResponse_f32 s w)) h ⦄ := by
  unfold cascade_response_f32_loop
  apply loop.spec_decr_nat (fun x => sections.length - x.2.val)
    (fun x => x.2.val ≤ sections.length ∧
      (sections.val.drop x.2.val).foldl (fun h s => cmul_f32 h (sectionResponse_f32 s w)) x.1 =
        (sections.val.drop i.val).foldl (fun h s => cmul_f32 h (sectionResponse_f32 s w)) h)
  · rintro ⟨h', j⟩ ⟨hj, hinv⟩
    simp only at hj hinv
    simp only [cascade_response_f32_loop.body, response_f32_eq, mul_f32_eq]
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [← hinv, i2_post,
        List.drop_eq_getElem_cons (show j.val < sections.val.length by scalar_tac), List.foldl_cons]
      subst sf_post
      rfl
    · have hjn : j.val = sections.length := by scalar_tac
      rw [← hinv, hjn]
      simp
  · exact ⟨hi, rfl⟩

/-- **The cascade's response**: `cascade_response_f32` never fails, for any slice (an empty one
included), and returns exactly `cascadeResponse_f32` of the sections. -/
theorem cascade_response_f32_spec (sections : Slice SectionF32) (w : Float32) :
    cascade_response_f32 sections w ⦃ fun r => r = cascadeResponse_f32 sections.val w ⦄ := by
  unfold cascade_response_f32
  have h := cascade_response_f32_loop_spec sections w { re := one_f32, im := zero_f32 } 0#usize
    (by simp)
  simpa [cascadeResponse_f32, one_f32, zero_f32] using h

/-- The power loop, from position `i` with the running product `p`, never fails and returns
the product of `p` by the powers of the sections from `i` on. -/
theorem cascade_power_f32_loop_spec (sections : Slice SectionF32) (w : Float32)
    (p : Float32) (i : Std.Usize) (hi : i.val ≤ sections.length) :
    cascade_power_f32_loop sections w p i ⦃ fun r =>
      r = (sections.val.drop i.val).foldl (fun p s => p * sectionPower_f32 s w) p ⦄ := by
  unfold cascade_power_f32_loop
  apply loop.spec_decr_nat (fun x => sections.length - x.2.val)
    (fun x => x.2.val ≤ sections.length ∧
      (sections.val.drop x.2.val).foldl (fun p s => p * sectionPower_f32 s w) x.1 =
        (sections.val.drop i.val).foldl (fun p s => p * sectionPower_f32 s w) p)
  · rintro ⟨p', j⟩ ⟨hj, hinv⟩
    simp only at hj hinv
    simp only [cascade_power_f32_loop.body, power_f32_eq]
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [← hinv, i2_post,
        List.drop_eq_getElem_cons (show j.val < sections.val.length by scalar_tac), List.foldl_cons]
      subst sf_post
      rfl
    · have hjn : j.val = sections.length := by scalar_tac
      rw [← hinv, hjn]
      simp
  · exact ⟨hi, rfl⟩

/-- **The cascade's power**: `cascade_power_f32` never fails, for any slice (an empty one
included), and returns exactly `cascadePower_f32` of the sections. -/
theorem cascade_power_f32_spec (sections : Slice SectionF32) (w : Float32) :
    cascade_power_f32 sections w ⦃ fun r => r = cascadePower_f32 sections.val w ⦄ := by
  unfold cascade_power_f32
  have h := cascade_power_f32_loop_spec sections w one_f32 0#usize (by simp)
  simpa [cascadePower_f32, one_f32] using h

end conjure_dsp_lib.analog

end
