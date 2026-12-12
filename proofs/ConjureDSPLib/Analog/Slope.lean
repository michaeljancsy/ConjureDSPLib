module

public import ConjureDSPLib.Analog.Exact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Constant-slope filters in exact arithmetic

The sections of `analog::fractional_slope_f64` on real numbers, with every operation exact and
`pow(r, x)` the real power `r^x`: with `t = r^(-α)`, `P_k = W·r^k` (`poleAt_real`) and
`Z_k = P_k·t` (`zeroAt_real`), section `i < n/2` is `pairSection_real α W r (2i)`,

  `(c·s² + c·(Z_k + Z_(k+1))·s + c·Z_k·Z_(k+1)) / (s² + (P_k + P_(k+1))·s + P_k·P_(k+1))`,

with `c = 1/(t·t)` and `k = 2i`, and, when `n` is odd, the last is
`singleSection_real α W r (n - 1)`, `(g·s + g·Z_k) / (s + P_k)` with `g = 1/t`
(`slopeSections_real`). This file proves, for `W > 0`
and `r > 0`:

1. `poleAt_real_pos`, `zeroAt_real_pos`: every `P_k` and `Z_k` is positive.
2. `slopeSections_real_dc`: every section's `H(0)` is 1, so the cascade's `H(0)` (the product)
   and its power at `ω = 0` are 1.
3. `pairSection_real_factor`, `singleSection_real_factor`: the denominator is
   `(s + P_k)(s + P_(k+1))` (or `s + P_k`) and the numerator `c·(s + Z_k)(s + Z_(k+1))` (or
   `g·(s + Z_k)`), for every complex `s`: the poles are `-P_k` and the zeros `-Z_k`, real and
   negative. `inv_slopeT_sq_real`, `inv_slopeT_real`: `c = r^(2α)` and `g = r^α`.
4. `slopeSection_real_stable`: every root of every section's denominator has a negative real part.
5. `slope_interleave_falling`, `slope_interleave_rising`: for `r > 1`, the poles and zeros
   interleave: `P_k < Z_k < P_(k+1)` when `-1 < α < 0`, and `P_k < Z_(k+1) < P_(k+1)` when
   `0 < α < 1`.

And, for both precisions' rounding facts:

6. `pos_of_rounded`: a rounding `y` of an `x ≥ 2η` (`|y - x| ≤ u·|x| + η`, `u ≤ 1/16`, `η > 0`)
   is positive.
-/

@[expose] public section

namespace conjure_dsp_lib.analog

/-- `t = r^(-α)` on real numbers (the real power, Mathlib's `Real.rpow`). -/
noncomputable def slopeT_real (α r : ℝ) : ℝ := r ^ (-α)

/-- The size of pole `k`, `P_k = W·r^k`. -/
def poleAt_real (W r : ℝ) (k : ℕ) : ℝ := W * r ^ k

/-- The size of zero `k`, `Z_k = P_k·t`. -/
noncomputable def zeroAt_real (α W r : ℝ) (k : ℕ) : ℝ := poleAt_real W r k * slopeT_real α r

/-- The second-order section of pairs `k` and `k + 1`, with `c = 1/(t·t)`:
`(c·s² + c·(Z_k + Z_(k+1))·s + c·(Z_k·Z_(k+1))) / (s² + (P_k + P_(k+1))·s + P_k·P_(k+1))`. -/
noncomputable def pairSection_real (α W r : ℝ) (k : ℕ) : SectionReal where
  n2 := 1 / (slopeT_real α r * slopeT_real α r)
  n1 := 1 / (slopeT_real α r * slopeT_real α r) * (zeroAt_real α W r k + zeroAt_real α W r (k + 1))
  n0 := 1 / (slopeT_real α r * slopeT_real α r) * (zeroAt_real α W r k * zeroAt_real α W r (k + 1))
  d2 := 1
  d1 := poleAt_real W r k + poleAt_real W r (k + 1)
  d0 := poleAt_real W r k * poleAt_real W r (k + 1)

/-- The first-order section of pair `k`, with `g = 1/t`: `(g·s + g·Z_k) / (s + P_k)`. -/
noncomputable def singleSection_real (α W r : ℝ) (k : ℕ) : SectionReal where
  n2 := 0
  n1 := 1 / slopeT_real α r
  n0 := 1 / slopeT_real α r * zeroAt_real α W r k
  d2 := 0
  d1 := 1
  d0 := poleAt_real W r k

/-- The sections for `n` pairs: pairs `2i` and `2i + 1` for `i < n / 2`, then pair `n - 1` alone
when `n` is odd. -/
noncomputable def slopeSections_real (α W r : ℝ) (n : ℕ) : List SectionReal :=
  (List.range (n / 2)).map (fun i => pairSection_real α W r (2 * i)) ++
    (if n % 2 = 1 then [singleSection_real α W r (n - 1)] else [])

/-- A section of `slopeSections_real` is a pair section or the single one. -/
theorem mem_slopeSections_real {α W r : ℝ} {n : ℕ} {s : SectionReal}
    (h : s ∈ slopeSections_real α W r n) :
    (∃ i, s = pairSection_real α W r (2 * i)) ∨ s = singleSection_real α W r (n - 1) := by
  unfold slopeSections_real at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨i, rfl⟩
  · split_ifs at h
    · exact Or.inr (List.mem_singleton.mp h)
    · simp at h

/-- `t = r^(-α)` is positive for `r > 0`. -/
theorem slopeT_real_pos (α : ℝ) {r : ℝ} (hr : 0 < r) : 0 < slopeT_real α r :=
  Real.rpow_pos_of_pos hr _

/-- **Pole sizes are positive**: `P_k > 0` for `W > 0` and `r > 0`. -/
theorem poleAt_real_pos {W r : ℝ} (hW : 0 < W) (hr : 0 < r) (k : ℕ) : 0 < poleAt_real W r k :=
  mul_pos hW (pow_pos hr k)

/-- **Zero sizes are positive**: `Z_k > 0` for `W > 0` and `r > 0`. -/
theorem zeroAt_real_pos (α : ℝ) {W r : ℝ} (hW : 0 < W) (hr : 0 < r) (k : ℕ) :
    0 < zeroAt_real α W r k :=
  mul_pos (poleAt_real_pos hW hr k) (slopeT_real_pos α hr)

/-- `c = 1/(t·t)` is `r^(2α)`, for `r > 0`. -/
theorem inv_slopeT_sq_real (α : ℝ) {r : ℝ} (hr : 0 < r) :
    1 / (slopeT_real α r * slopeT_real α r) = r ^ (2 * α) := by
  unfold slopeT_real
  rw [← Real.rpow_add hr, one_div, ← Real.rpow_neg hr.le]
  ring_nf

/-- `g = 1/t` is `r^α`, for `r > 0`. -/
theorem inv_slopeT_real (α : ℝ) {r : ℝ} (hr : 0 < r) : 1 / slopeT_real α r = r ^ α := by
  unfold slopeT_real
  rw [one_div, ← Real.rpow_neg hr.le, neg_neg]

/-- `H(0)` of a section whose constant terms are equal and nonzero is 1. -/
theorem transfer_real_zero_of_eq (s : SectionReal) (h : s.n0 = s.d0) (hd : s.d0 ≠ 0) :
    transfer_real s 0 = 1 := by
  unfold transfer_real
  rw [h]
  simp [hd]

/-- The power at `ω = 0` of a section whose constant terms are equal and nonzero is 1. -/
theorem power_real_zero_of_eq (s : SectionReal) (h : s.n0 = s.d0) (hd : s.d0 ≠ 0) :
    power_real s 0 = 1 := by
  unfold power_real
  rw [h]
  simp [hd]

/-- Every section's constant terms are equal and nonzero, for `W > 0` and `r > 0`. -/
theorem slopeSection_real_n0_eq {α W r : ℝ} (hW : 0 < W) (hr : 0 < r) {n : ℕ} {s : SectionReal}
    (h : s ∈ slopeSections_real α W r n) : s.n0 = s.d0 ∧ s.d0 ≠ 0 := by
  have ht := (slopeT_real_pos α hr).ne'
  rcases mem_slopeSections_real h with ⟨i, rfl⟩ | rfl
  · refine ⟨?_, (mul_pos (poleAt_real_pos hW hr _) (poleAt_real_pos hW hr _)).ne'⟩
    simp only [pairSection_real, zeroAt_real]
    field_simp
  · refine ⟨?_, (poleAt_real_pos hW hr _).ne'⟩
    simp only [singleSection_real, zeroAt_real]
    field_simp

/-- **Gain 1 at DC**: for `W > 0` and `r > 0`, every section's `H(0)` is 1, so the product of the
sections' `H(0)` (the cascade's) is 1, and the cascade's power formula at `ω = 0` is 1. -/
theorem slopeSections_real_dc (α : ℝ) {W r : ℝ} (hW : 0 < W) (hr : 0 < r) (n : ℕ) :
    (∀ s ∈ slopeSections_real α W r n, transfer_real s 0 = 1) ∧
    ((slopeSections_real α W r n).map (fun s => transfer_real s 0)).prod = 1 ∧
    cascadePower_real (slopeSections_real α W r n) 0 = 1 := by
  have h1 : ∀ s ∈ slopeSections_real α W r n, transfer_real s 0 = 1 := fun s hs =>
    transfer_real_zero_of_eq s (slopeSection_real_n0_eq hW hr hs).1
      (slopeSection_real_n0_eq hW hr hs).2
  refine ⟨h1, ?_, ?_⟩
  · apply List.prod_eq_one
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact h1 s hs
  · rw [cascadePower_real_eq]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact power_real_zero_of_eq s (slopeSection_real_n0_eq hW hr hs).1
      (slopeSection_real_n0_eq hW hr hs).2

/-- **Poles and zeros of a pair section**: for every complex `s`, the denominator is
`(s + P_k)(s + P_(k+1))` and the numerator `c·(s + Z_k)(s + Z_(k+1))`, `c = 1/(t·t)`. -/
theorem pairSection_real_factor (α W r : ℝ) (k : ℕ) (z : ℂ) :
    let s := pairSection_real α W r k
    (s.d2 : ℂ) * z ^ 2 + s.d1 * z + s.d0 = (z + poleAt_real W r k) * (z + poleAt_real W r (k + 1)) ∧
    (s.n2 : ℂ) * z ^ 2 + s.n1 * z + s.n0 =
      ((1 / (slopeT_real α r * slopeT_real α r) : ℝ) : ℂ) *
        ((z + zeroAt_real α W r k) * (z + zeroAt_real α W r (k + 1))) := by
  simp only [pairSection_real]
  constructor <;> push_cast <;> ring

/-- **Pole and zero of the first-order section**: for every complex `s`, the denominator is
`s + P_k` and the numerator `g·(s + Z_k)`, `g = 1/t`. -/
theorem singleSection_real_factor (α W r : ℝ) (k : ℕ) (z : ℂ) :
    let s := singleSection_real α W r k
    (s.d2 : ℂ) * z ^ 2 + s.d1 * z + s.d0 = z + poleAt_real W r k ∧
    (s.n2 : ℂ) * z ^ 2 + s.n1 * z + s.n0 =
      ((1 / slopeT_real α r : ℝ) : ℂ) * (z + zeroAt_real α W r k) := by
  simp only [singleSection_real]
  constructor <;> push_cast <;> ring

/-- A root of `z + P` with `P > 0` has a negative real part. -/
theorem re_neg_of_add_eq_zero {z : ℂ} {P : ℝ} (hP : 0 < P) (h : z + P = 0) : z.re < 0 := by
  have := congrArg Complex.re h
  simp at this
  linarith

/-- **Every section is stable**: for `W > 0` and `r > 0`, every complex root of every section's
denominator has a negative real part. -/
theorem slopeSection_real_stable (α : ℝ) {W r : ℝ} (hW : 0 < W) (hr : 0 < r) (n : ℕ) :
    ∀ s ∈ slopeSections_real α W r n, ∀ z : ℂ,
      (s.d2 : ℂ) * z ^ 2 + s.d1 * z + s.d0 = 0 → z.re < 0 := by
  intro s hs z hz
  rcases mem_slopeSections_real hs with ⟨i, rfl⟩ | rfl
  · rw [(pairSection_real_factor α W r (2 * i) z).1] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact re_neg_of_add_eq_zero (poleAt_real_pos hW hr _) h
    · exact re_neg_of_add_eq_zero (poleAt_real_pos hW hr _) h
  · rw [(singleSection_real_factor α W r (n - 1) z).1] at hz
    exact re_neg_of_add_eq_zero (poleAt_real_pos hW hr _) hz

/-- `P_(k+1) = P_k·r`. -/
theorem poleAt_real_succ (W r : ℝ) (k : ℕ) : poleAt_real W r (k + 1) = poleAt_real W r k * r := by
  unfold poleAt_real
  rw [pow_succ, mul_assoc]

/-- **Interleaving, falling slope**: for `W > 0`, `r > 1` and `-1 < α < 0`,
`P_k < Z_k < P_(k+1)`. -/
theorem slope_interleave_falling {α W r : ℝ} (hW : 0 < W) (hr : 1 < r) (hα0 : -1 < α)
    (hα1 : α < 0) (k : ℕ) :
    poleAt_real W r k < zeroAt_real α W r k ∧ zeroAt_real α W r k < poleAt_real W r (k + 1) := by
  have hP := poleAt_real_pos hW (show (0 : ℝ) < r by linarith) k
  have h1 : 1 < slopeT_real α r := Real.one_lt_rpow hr (by linarith)
  have h2 : slopeT_real α r < r := by
    have := Real.rpow_lt_rpow_of_exponent_lt hr (show -α < 1 by linarith)
    rwa [Real.rpow_one] at this
  unfold zeroAt_real
  rw [poleAt_real_succ]
  constructor
  · nlinarith
  · exact mul_lt_mul_of_pos_left h2 hP

/-- **Interleaving, rising slope**: for `W > 0`, `r > 1` and `0 < α < 1`,
`P_k < Z_(k+1) < P_(k+1)`. -/
theorem slope_interleave_rising {α W r : ℝ} (hW : 0 < W) (hr : 1 < r) (hα0 : 0 < α)
    (hα1 : α < 1) (k : ℕ) :
    poleAt_real W r k < zeroAt_real α W r (k + 1) ∧
      zeroAt_real α W r (k + 1) < poleAt_real W r (k + 1) := by
  have hr0 : 0 < r := by linarith
  have hP := poleAt_real_pos hW hr0 k
  have h1 : slopeT_real α r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith)
  have h2 : r⁻¹ < slopeT_real α r := by
    have := Real.rpow_lt_rpow_of_exponent_lt hr (show (-1 : ℝ) < -α by linarith)
    rwa [Real.rpow_neg_one] at this
  have h3 : 1 < r * slopeT_real α r := by
    have := mul_lt_mul_of_pos_left h2 hr0
    rwa [mul_inv_cancel₀ hr0.ne'] at this
  unfold zeroAt_real
  rw [poleAt_real_succ]
  constructor
  · nlinarith
  · have hPr : 0 < poleAt_real W r k * r := mul_pos hP hr0
    nlinarith

/-- **A rounding of a value of at least `2η` is positive**: if `|y - x| ≤ u·|x| + η` with
`u ≤ 1/16`, `η > 0` and `x ≥ 2η`, then `y > 0`. -/
theorem pos_of_rounded (u η x y : ℝ) (hu : u ≤ 1 / 16) (hη : 0 < η) (hx : 2 * η ≤ x)
    (h : |y - x| ≤ u * |x| + η) : 0 < y := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_pos hx0] at h
  have := (abs_le.mp h).1
  nlinarith

end conjure_dsp_lib.analog

end
