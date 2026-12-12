module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Complex.SpecF64
public import ConjureDSPLib.Complex.BridgeF64

/-!
# Analog sections in f64: what the translated Rust does

About `response_f64`, `power_f64`, `cascade_response_f64` and `cascade_power_f64` from
`src/analog.rs`, as Aeneas translated them. With `w2 = w * w`, `nr = n0 - n2 * w2`, `ni = n1 * w`,
`dr = d0 - d2 * w2` and `di = d1 * w`, each operation in Lean's `Float` (IEEE binary64), this file
proves:

1. `response_f64_eq`: `response_f64` never fails and returns exactly `sectionResponse_f64`,
   `cdiv_f64 (nr, ni) (dr, di)` (the complex division of `Complex/SpecF64.lean`, which calls
   libm's `ilogb` and `scalbn`, modelled as unknown functions).
2. `power_f64_eq`: `power_f64` never fails and returns exactly `sectionPower_f64`,
   `(nr * nr + ni * ni) / (dr * dr + di * di)`.
3. `cascade_response_f64_spec`, `cascade_power_f64_spec`: the cascades never fail, for any slice,
   and return exactly the left-to-right products over the slice: `cascadeResponse_f64`, the
   `cmul_f64` product from `(1, 0)` (`complex.one_f64`, `complex.zero_f64`), and
   `cascadePower_f64`, the product from `1` (`complex.one_f64`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex

namespace conjure_dsp_lib.analog

/-- `|x2·(jw)² + x1·(jw) + x0|²` in binary64:
`(x0 - x2 * (w * w)) * (x0 - x2 * (w * w)) + (x1 * w) * (x1 * w)`. -/
def magSq_f64 (x2 x1 x0 w : Float) : Float :=
  (x0 - x2 * (w * w)) * (x0 - x2 * (w * w)) + (x1 * w) * (x1 * w)

/-- One section's `H(jω)` in binary64: `cdiv_f64 (nr, ni) (dr, di)`. -/
def sectionResponse_f64 (s : SectionF64) (w : Float) : ComplexF64 :=
  cdiv_f64 { re := s.n0 - s.n2 * (w * w), im := s.n1 * w }
    { re := s.d0 - s.d2 * (w * w), im := s.d1 * w }

/-- One section's `|H(jω)|²` in binary64: `(nr * nr + ni * ni) / (dr * dr + di * di)`. -/
def sectionPower_f64 (s : SectionF64) (w : Float) : Float :=
  magSq_f64 s.n2 s.n1 s.n0 w / magSq_f64 s.d2 s.d1 s.d0 w

/-- A cascade's `H(jω)` in binary64: `cmul_f64` from `(1, 0)` by each section's response, left
to right over the list. -/
def cascadeResponse_f64 (l : List SectionF64) (w : Float) : ComplexF64 :=
  l.foldl (fun h s => cmul_f64 h (sectionResponse_f64 s w)) { re := one_f64, im := zero_f64 }

/-- A cascade's `|H(jω)|²` in binary64: products from 1 by each section's power, left to right
over the list. -/
def cascadePower_f64 (l : List SectionF64) (w : Float) : Float :=
  l.foldl (fun p s => p * sectionPower_f64 s w) one_f64

/-- The Rust `response_f64` is exactly `sectionResponse_f64`, and cannot fail (with libm's
`ilogb` and `scalbn` modelled as unknown functions that always return). -/
theorem response_f64_eq (s : SectionF64) (w : Float) :
    response_f64 s w = ok (sectionResponse_f64 s w) := by
  unfold response_f64 sectionResponse_f64
  exact div_f64_eq _ _

/-- The Rust `power_f64` is exactly `sectionPower_f64`, and cannot fail. -/
theorem power_f64_eq (s : SectionF64) (w : Float) :
    power_f64 s w = ok (sectionPower_f64 s w) := rfl

/-- The response loop, from position `i` with the running product `h`, never fails and returns
the product of `h` by the responses of the sections from `i` on. -/
theorem cascade_response_f64_loop_spec (sections : Slice SectionF64) (w : Float)
    (h : ComplexF64) (i : Std.Usize) (hi : i.val ≤ sections.length) :
    cascade_response_f64_loop sections w h i ⦃ fun r =>
      r = (sections.val.drop i.val).foldl
        (fun h s => cmul_f64 h (sectionResponse_f64 s w)) h ⦄ := by
  unfold cascade_response_f64_loop
  apply loop.spec_decr_nat (fun x => sections.length - x.2.val)
    (fun x => x.2.val ≤ sections.length ∧
      (sections.val.drop x.2.val).foldl (fun h s => cmul_f64 h (sectionResponse_f64 s w)) x.1 =
        (sections.val.drop i.val).foldl (fun h s => cmul_f64 h (sectionResponse_f64 s w)) h)
  · rintro ⟨h', j⟩ ⟨hj, hinv⟩
    simp only at hj hinv
    simp only [cascade_response_f64_loop.body, response_f64_eq, mul_f64_eq]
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

/-- **The cascade's response**: `cascade_response_f64` never fails, for any slice (an empty one
included), and returns exactly `cascadeResponse_f64` of the sections. -/
theorem cascade_response_f64_spec (sections : Slice SectionF64) (w : Float) :
    cascade_response_f64 sections w ⦃ fun r => r = cascadeResponse_f64 sections.val w ⦄ := by
  unfold cascade_response_f64
  have h := cascade_response_f64_loop_spec sections w { re := one_f64, im := zero_f64 } 0#usize
    (by simp)
  simpa [cascadeResponse_f64, one_f64, zero_f64] using h

/-- The power loop, from position `i` with the running product `p`, never fails and returns
the product of `p` by the powers of the sections from `i` on. -/
theorem cascade_power_f64_loop_spec (sections : Slice SectionF64) (w : Float)
    (p : Float) (i : Std.Usize) (hi : i.val ≤ sections.length) :
    cascade_power_f64_loop sections w p i ⦃ fun r =>
      r = (sections.val.drop i.val).foldl (fun p s => p * sectionPower_f64 s w) p ⦄ := by
  unfold cascade_power_f64_loop
  apply loop.spec_decr_nat (fun x => sections.length - x.2.val)
    (fun x => x.2.val ≤ sections.length ∧
      (sections.val.drop x.2.val).foldl (fun p s => p * sectionPower_f64 s w) x.1 =
        (sections.val.drop i.val).foldl (fun p s => p * sectionPower_f64 s w) p)
  · rintro ⟨p', j⟩ ⟨hj, hinv⟩
    simp only at hj hinv
    simp only [cascade_power_f64_loop.body, power_f64_eq]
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

/-- **The cascade's power**: `cascade_power_f64` never fails, for any slice (an empty one
included), and returns exactly `cascadePower_f64` of the sections. -/
theorem cascade_power_f64_spec (sections : Slice SectionF64) (w : Float) :
    cascade_power_f64 sections w ⦃ fun r => r = cascadePower_f64 sections.val w ⦄ := by
  unfold cascade_power_f64
  have h := cascade_power_f64_loop_spec sections w one_f64 0#usize (by simp)
  simpa [cascadePower_f64, one_f64] using h

end conjure_dsp_lib.analog

end
