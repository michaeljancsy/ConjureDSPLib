module

public import ConjureDSPLib.Complex.Exact

/-!
# Analog sections in exact arithmetic

A section `(n2·s² + n1·s + n0) / (d2·s² + d1·s + d0)` with real coefficients (`SectionReal`),
its transfer function `transfer_real` on Mathlib's complex numbers, and the formulas the code
computes, on real numbers: with `nr = n0 - n2·ω²`, `ni = n1·ω`, `dr = d0 - d2·ω²`, `di = d1·ω`,
`response_real` is `div_real nr ni dr di` and `power_real` is
`(nr·nr + ni·ni)/(dr·dr + di·di)`. This file proves:

1. `response_real_eq`: `response_real` is `H(s)` at `s = jω`, when `dr + j·di ≠ 0`.
2. `power_real_eq`: `power_real` is `Complex.normSq` of `response_real`, when `dr + j·di ≠ 0`.
3. `cascadePower_real_eq`: the cascade's power formula (products from 1, left to right over
   the list) is the product of the sections' `power_real`, for any list.
4. `cascadeResponse_real_eq`, `cascadePower_real_eq_normSq`: when no section's `dr + j·di` is
   zero, the cascade's response formula (`mul_real` from `(1, 0)`, left to right over the list)
   is the product of the sections' `H(jω)`, and its power formula is `Complex.normSq` of its
   response formula.
5. `power_real_zero_of_eq`: the power formula at `ω = 0` of a section whose constant terms are
   equal and nonzero is 1.
6. `re_neg_of_add_eq_zero`: a complex root of `z + P` with real `P > 0` has a negative real part.
7. `transfer_real_zero`: `H(0) = n0/d0`, for any section.

Here `j` is the imaginary unit (Mathlib's `Complex.I`).
-/

@[expose] public section

namespace conjure_dsp_lib.analog

open conjure_dsp_lib.complex

/-- A section with real coefficients: `(n2·s² + n1·s + n0) / (d2·s² + d1·s + d0)`. -/
structure SectionReal where
  /-- The numerator's coefficient of `s²`. -/
  n2 : ℝ
  /-- The numerator's coefficient of `s`. -/
  n1 : ℝ
  /-- The numerator's constant term. -/
  n0 : ℝ
  /-- The denominator's coefficient of `s²`. -/
  d2 : ℝ
  /-- The denominator's coefficient of `s`. -/
  d1 : ℝ
  /-- The denominator's constant term. -/
  d0 : ℝ

/-- The transfer function `H` at a complex `z`: `(n2·z² + n1·z + n0) / (d2·z² + d1·z + d0)`, on
Mathlib's complex numbers. -/
noncomputable def transfer_real (s : SectionReal) (z : ℂ) : ℂ :=
  (s.n2 * z ^ 2 + s.n1 * z + s.n0) / (s.d2 * z ^ 2 + s.d1 * z + s.d0)

/-- The denominator on the axis, `dr + j·di = (d0 - d2·ω²) + j·d1·ω`. -/
def denAt (s : SectionReal) (w : ℝ) : ℂ := ⟨s.d0 - s.d2 * (w * w), s.d1 * w⟩

/-- The formula of `response` on real numbers: `div_real nr ni dr di`. -/
noncomputable def response_real (s : SectionReal) (w : ℝ) : ℝ × ℝ :=
  div_real (s.n0 - s.n2 * (w * w)) (s.n1 * w) (s.d0 - s.d2 * (w * w)) (s.d1 * w)

/-- The formula of `power` on real numbers: `(nr·nr + ni·ni)/(dr·dr + di·di)`. -/
noncomputable def power_real (s : SectionReal) (w : ℝ) : ℝ :=
  ((s.n0 - s.n2 * (w * w)) * (s.n0 - s.n2 * (w * w)) + (s.n1 * w) * (s.n1 * w)) /
    ((s.d0 - s.d2 * (w * w)) * (s.d0 - s.d2 * (w * w)) + (s.d1 * w) * (s.d1 * w))

/-- A pair of real numbers as the complex number `p.1 + j·p.2`. -/
def toComplex (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

/-- The formula of a cascade's response on real numbers: `mul_real` from `(1, 0)` by each
section's `response_real`, left to right over the list. -/
noncomputable def cascadeResponse_real (l : List SectionReal) (w : ℝ) : ℝ × ℝ :=
  l.foldl (fun h s => mul_real h.1 h.2 (response_real s w).1 (response_real s w).2) (1, 0)

/-- The formula of a cascade's power on real numbers: products from 1 by each section's
`power_real`, left to right over the list. -/
noncomputable def cascadePower_real (l : List SectionReal) (w : ℝ) : ℝ :=
  l.foldl (fun p s => p * power_real s w) 1

/-- `H(s)` at `s = jω` has numerator `nr + j·ni` and denominator `dr + j·di`. -/
theorem transfer_real_axis (s : SectionReal) (w : ℝ) :
    transfer_real s (w * Complex.I) =
      (⟨s.n0 - s.n2 * (w * w), s.n1 * w⟩ : ℂ) / denAt s w := by
  unfold transfer_real denAt
  congr 1 <;> apply Complex.ext <;> simp [pow_two] <;> ring

/-- **The response formula is `H(jω)`**: `response_real s ω`, as a complex number, is
`H(s)` at `s = jω`, when `dr + j·di ≠ 0`. -/
theorem response_real_eq (s : SectionReal) (w : ℝ) (h : denAt s w ≠ 0) :
    toComplex (response_real s w) = transfer_real s (w * Complex.I) := by
  rw [transfer_real_axis]
  exact div_real_eq _ _ _ _ h

/-- **The power formula is `|H(jω)|²`**: `power_real s ω` is `Complex.normSq` of
`response_real s ω`, when `dr + j·di ≠ 0`. -/
theorem power_real_eq (s : SectionReal) (w : ℝ) (h : denAt s w ≠ 0) :
    power_real s w = Complex.normSq (toComplex (response_real s w)) := by
  rw [response_real_eq s w h, transfer_real_axis, Complex.normSq_div]
  unfold power_real denAt
  simp only [Complex.normSq_mk]

/-- The cascade's response from any starting value `h₀` is `h₀` times the product of the
sections' `H(jω)`. -/
theorem foldl_response (l : List SectionReal) (w : ℝ) (h₀ : ℝ × ℝ)
    (h : ∀ s ∈ l, denAt s w ≠ 0) :
    toComplex (l.foldl (fun h s => mul_real h.1 h.2 (response_real s w).1
      (response_real s w).2) h₀) =
      toComplex h₀ * (l.map (fun s => transfer_real s (w * Complex.I))).prod := by
  induction l generalizing h₀ with
  | nil => simp
  | cons s l ih =>
    rw [List.foldl_cons, ih _ (fun t ht => h t (List.mem_cons_of_mem _ ht)), List.map_cons,
      List.prod_cons, ← mul_assoc, ← response_real_eq s w (h s List.mem_cons_self)]
    congr 1
    exact mul_real_eq _ _ _ _

/-- **The cascade's response formula is the product of the sections' `H(jω)`**, when no
section's `dr + j·di` is zero. -/
theorem cascadeResponse_real_eq (l : List SectionReal) (w : ℝ) (h : ∀ s ∈ l, denAt s w ≠ 0) :
    toComplex (cascadeResponse_real l w) =
      (l.map (fun s => transfer_real s (w * Complex.I))).prod := by
  unfold cascadeResponse_real
  rw [foldl_response l w _ h]
  simp [toComplex, Complex.ext_iff]

/-- The cascade's power from any starting value `p₀` is `p₀` times the product of the sections'
`power_real`. -/
theorem foldl_power (l : List SectionReal) (w p₀ : ℝ) :
    l.foldl (fun p s => p * power_real s w) p₀ = p₀ * (l.map (fun s => power_real s w)).prod := by
  induction l generalizing p₀ with
  | nil => simp
  | cons s l ih => rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]

/-- **The cascade's power formula is the product of the sections' powers**, for every list. -/
theorem cascadePower_real_eq (l : List SectionReal) (w : ℝ) :
    cascadePower_real l w = (l.map (fun s => power_real s w)).prod := by
  unfold cascadePower_real
  rw [foldl_power, one_mul]

/-- **The cascade's power formula is the squared magnitude of its response formula**, when no
section's `dr + j·di` is zero. -/
theorem cascadePower_real_eq_normSq (l : List SectionReal) (w : ℝ)
    (h : ∀ s ∈ l, denAt s w ≠ 0) :
    cascadePower_real l w = Complex.normSq (toComplex (cascadeResponse_real l w)) := by
  rw [cascadePower_real_eq, cascadeResponse_real_eq l w h]
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_mul,
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht)),
      power_real_eq s w (h s List.mem_cons_self), response_real_eq s w (h s List.mem_cons_self)]

/-- The power at `ω = 0` of a section whose constant terms are equal and nonzero is 1. -/
theorem power_real_zero_of_eq (s : SectionReal) (h : s.n0 = s.d0) (hd : s.d0 ≠ 0) :
    power_real s 0 = 1 := by
  unfold power_real
  rw [h]
  simp [hd]

/-- A root of `z + P` with `P > 0` has a negative real part. -/
theorem re_neg_of_add_eq_zero {z : ℂ} {P : ℝ} (hP : 0 < P) (h : z + P = 0) : z.re < 0 := by
  have := congrArg Complex.re h
  simp at this
  linarith

/-- `H(0) = n0/d0` for any section. -/
theorem transfer_real_zero (s : SectionReal) : transfer_real s 0 = ((s.n0 / s.d0 : ℝ) : ℂ) := by
  simp [transfer_real]

end conjure_dsp_lib.analog

end
