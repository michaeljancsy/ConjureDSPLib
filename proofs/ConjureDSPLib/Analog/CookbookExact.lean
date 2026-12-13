module

public import ConjureDSPLib.Analog.Exact

/-!
# The Audio EQ Cookbook's analog sections in exact arithmetic

The sections of `src/analog/cookbook.rs` with real coefficients (`SectionReal`), from a real `q`
and, for the peaking EQ and the shelves, a real `a` (the Cookbook's `A`): with `k = 1/q` and
`ks = √a/q`,

```text
lowPass_real       (0, 0, 1)          / (1, k, 1)
highPass_real      (1, 0, 0)          / (1, k, 1)
bandPassSkirt_real (0, 1, 0)          / (1, k, 1)
bandPassPeak_real  (0, k, 0)          / (1, k, 1)
notch_real         (1, 0, 1)          / (1, k, 1)
allPass_real       (1, -k, 1)         / (1, k, 1)
peaking_real       (1, a/q, 1)        / (1, 1/(a·q), 1)
lowShelf_real      (a, a·ks, a·a)     / (a, ks, 1)
highShelf_real     (a·a, a·ks, a)     / (1, ks, a)
```

Their transfer functions `H` are `transfer_real` (Mathlib's complex numbers); `j` is the
imaginary unit (`Complex.I`). This file proves:

1. `normSq_transfer_real_axis`: for any section and real `ω`, `|H(jω)|²` is
   `((n0 - n2·ω²)² + (n1·ω)²)/((d0 - d2·ω²)² + (d1·ω)²)`, and `normSq_transfer_real_at_j` its
   case `ω = 1`; `transfer_real_zero`: `H(0) = n0/d0`; `tendsto_transfer_real_atTop`: when
   `d2 ≠ 0`, `H(jω) → n2/d2` as `ω → ∞`. Helpers: `norm_eq_of_normSq_eq` (`|z| = q` from
   `|z|² = q²`, `q ≥ 0`) and `exists_sq_of_pos` (`a > 0` is `t²` with `t > 0`).
2. `peaking_real_normSq_at_j`, `peaking_real_at_zero`, `tendsto_peaking_real_atTop`: the
   peaking EQ has `|H(j)|² = a⁴` (for `a ≠ 0`, `q ≠ 0`), `H(0) = 1` and `H(jω) → 1`.
3. `lowShelf_real_at_zero`, `tendsto_lowShelf_real_atTop`, `lowShelf_real_normSq_at_j`: the low
   shelf has `H(0) = a²`, `H(jω) → 1` (for `a ≠ 0`) and `|H(j)|² = a²` (for `a > 0`, `q ≠ 0`);
   `highShelf_real_at_zero`, `tendsto_highShelf_real_atTop`, `highShelf_real_normSq_at_j`: the
   high shelf has `H(0) = 1` (for `a ≠ 0`), `H(jω) → a²` and `|H(j)|² = a²` (for `a > 0`,
   `q ≠ 0`).
4. `notch_real_at_j`: the notch has `H(j) = 0`, for every `q`; `allPass_real_norm`: the
   all-pass has `|H(jω)| = 1` for every real `ω`, when `q ≠ 0`.
5. `bandPassPeak_real_norm_at_j`: `|H(j)| = 1` when `q ≠ 0`; `bandPassSkirt_real_norm_at_j`,
   `lowPass_real_norm_at_j`, `highPass_real_norm_at_j`: `|H(j)| = q` when `q > 0`.
-/

@[expose] public section

namespace conjure_dsp_lib.analog.cookbook

open conjure_dsp_lib.analog Filter Topology

/-- The Cookbook's low-pass section, `(0, 0, 1) / (1, 1/q, 1)`. -/
noncomputable def lowPass_real (q : ℝ) : SectionReal := ⟨0, 0, 1, 1, 1 / q, 1⟩

/-- The Cookbook's high-pass section, `(1, 0, 0) / (1, 1/q, 1)`. -/
noncomputable def highPass_real (q : ℝ) : SectionReal := ⟨1, 0, 0, 1, 1 / q, 1⟩

/-- The Cookbook's band-pass section with constant skirt gain, `(0, 1, 0) / (1, 1/q, 1)`. -/
noncomputable def bandPassSkirt_real (q : ℝ) : SectionReal := ⟨0, 1, 0, 1, 1 / q, 1⟩

/-- The Cookbook's band-pass section with constant 0 dB peak gain,
`(0, 1/q, 0) / (1, 1/q, 1)`. -/
noncomputable def bandPassPeak_real (q : ℝ) : SectionReal := ⟨0, 1 / q, 0, 1, 1 / q, 1⟩

/-- The Cookbook's notch section, `(1, 0, 1) / (1, 1/q, 1)`. -/
noncomputable def notch_real (q : ℝ) : SectionReal := ⟨1, 0, 1, 1, 1 / q, 1⟩

/-- The Cookbook's all-pass section, `(1, -1/q, 1) / (1, 1/q, 1)`. -/
noncomputable def allPass_real (q : ℝ) : SectionReal := ⟨1, -(1 / q), 1, 1, 1 / q, 1⟩

/-- The Cookbook's peaking EQ section, `(1, a/q, 1) / (1, 1/(a·q), 1)`. -/
noncomputable def peaking_real (q a : ℝ) : SectionReal := ⟨1, a / q, 1, 1, 1 / (a * q), 1⟩

/-- The Cookbook's low-shelf section, `(a, a·(√a/q), a·a) / (a, √a/q, 1)`. -/
noncomputable def lowShelf_real (q a : ℝ) : SectionReal :=
  ⟨a, a * (Real.sqrt a / q), a * a, a, Real.sqrt a / q, 1⟩

/-- The Cookbook's high-shelf section, `(a·a, a·(√a/q), a) / (1, √a/q, a)`. -/
noncomputable def highShelf_real (q a : ℝ) : SectionReal :=
  ⟨a * a, a * (Real.sqrt a / q), a, 1, Real.sqrt a / q, a⟩

/-! ## Any section -/

/-- `|H(jω)|²` of any section: `((n0 - n2·ω²)² + (n1·ω)²)/((d0 - d2·ω²)² + (d1·ω)²)` (both
sides 0 when the denominator is 0). -/
theorem normSq_transfer_real_axis (s : SectionReal) (w : ℝ) :
    Complex.normSq (transfer_real s (w * Complex.I)) =
      ((s.n0 - s.n2 * w ^ 2) ^ 2 + (s.n1 * w) ^ 2) /
        ((s.d0 - s.d2 * w ^ 2) ^ 2 + (s.d1 * w) ^ 2) := by
  rw [transfer_real_axis, Complex.normSq_div]
  simp only [denAt, Complex.normSq_mk]
  ring

/-- `|H(j)|²` of any section: `((n0 - n2)² + n1²)/((d0 - d2)² + d1²)`. -/
theorem normSq_transfer_real_at_j (s : SectionReal) :
    Complex.normSq (transfer_real s Complex.I) =
      ((s.n0 - s.n2) ^ 2 + s.n1 ^ 2) / ((s.d0 - s.d2) ^ 2 + s.d1 ^ 2) := by
  have h := normSq_transfer_real_axis s 1
  simp only [Complex.ofReal_one, one_mul, one_pow, mul_one] at h
  exact h

/-- `H(0) = n0/d0` for any section. -/
theorem transfer_real_zero (s : SectionReal) : transfer_real s 0 = ((s.n0 / s.d0 : ℝ) : ℂ) := by
  simp [transfer_real]

/-- **The limit at high frequency**: when `d2 ≠ 0`, `H(jω) → n2/d2` as `ω → ∞`. -/
theorem tendsto_transfer_real_atTop (s : SectionReal) (h : s.d2 ≠ 0) :
    Tendsto (fun w : ℝ => transfer_real s (w * Complex.I)) atTop
      (𝓝 ((s.n2 / s.d2 : ℝ) : ℂ)) := by
  -- With `t = 1/ω`, `H(jω) = G(t)`, where `G` is continuous at 0 with `G(0) = n2/d2`.
  set G : ℝ → ℂ := fun t =>
    (-(s.n2 : ℂ) + s.n1 * Complex.I * t + s.n0 * (t : ℂ) ^ 2) /
      (-(s.d2 : ℂ) + s.d1 * Complex.I * t + s.d0 * (t : ℂ) ^ 2) with hG
  have hd : (-(s.d2 : ℂ) + s.d1 * Complex.I * ((0 : ℝ) : ℂ) + s.d0 * ((0 : ℝ) : ℂ) ^ 2) ≠ 0 := by
    simpa using h
  have hc : ContinuousAt G 0 := by
    rw [hG]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hd
  have h0 : G 0 = ((s.n2 / s.d2 : ℝ) : ℂ) := by
    simp only [hG, Complex.ofReal_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Complex.ofReal_div]
    rw [neg_div_neg_eq]
  have ht := (h0 ▸ hc.tendsto).comp tendsto_inv_atTop_zero
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
  have hc2 : ((w : ℂ)⁻¹) ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero hw')
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have en : -(s.n2 : ℂ) + s.n1 * Complex.I * ((w⁻¹ : ℝ) : ℂ) + s.n0 * ((w⁻¹ : ℝ) : ℂ) ^ 2 =
      (s.n2 * (w * Complex.I) ^ 2 + s.n1 * (w * Complex.I) + s.n0) * ((w : ℂ)⁻¹) ^ 2 := by
    push_cast
    field_simp
    linear_combination (-(s.n2 : ℂ) * w ^ 2) * hI
  have ed : -(s.d2 : ℂ) + s.d1 * Complex.I * ((w⁻¹ : ℝ) : ℂ) + s.d0 * ((w⁻¹ : ℝ) : ℂ) ^ 2 =
      (s.d2 * (w * Complex.I) ^ 2 + s.d1 * (w * Complex.I) + s.d0) * ((w : ℂ)⁻¹) ^ 2 := by
    push_cast
    field_simp
    linear_combination (-(s.d2 : ℂ) * w ^ 2) * hI
  simp only [Function.comp_apply, hG, transfer_real]
  rw [en, ed, mul_div_mul_right _ _ hc2]

/-- `|H(j)| = q` from `|H(j)|² = q²`, for `q ≥ 0`. -/
theorem norm_eq_of_normSq_eq (z : ℂ) (q : ℝ) (hq : 0 ≤ q) (h : Complex.normSq z = q ^ 2) :
    ‖z‖ = q := by
  rw [← Complex.sq_norm] at h
  exact (sq_eq_sq₀ (norm_nonneg _) hq).1 h

/-! ## The peaking EQ -/

/-- **The peaking EQ's level at the centre**: `|H(j)|² = a⁴`, for `a ≠ 0` and `q ≠ 0`. -/
theorem peaking_real_normSq_at_j (q a : ℝ) (hq : q ≠ 0) (ha : a ≠ 0) :
    Complex.normSq (transfer_real (peaking_real q a) Complex.I) = a ^ 4 := by
  rw [normSq_transfer_real_at_j]
  simp only [peaking_real, sub_self]
  field_simp
  ring

/-- The peaking EQ has `H(0) = 1`. -/
theorem peaking_real_at_zero (q a : ℝ) : transfer_real (peaking_real q a) 0 = 1 := by
  rw [transfer_real_zero]
  simp [peaking_real]

/-- The peaking EQ has `H(jω) → 1` as `ω → ∞`. -/
theorem tendsto_peaking_real_atTop (q a : ℝ) :
    Tendsto (fun w : ℝ => transfer_real (peaking_real q a) (w * Complex.I)) atTop (𝓝 1) := by
  have h := tendsto_transfer_real_atTop (peaking_real q a) (by simp [peaking_real])
  simpa [peaking_real] using h

/-! ## The shelves -/

/-- Writing `a > 0` as `t²` with `t = √a > 0`. -/
theorem exists_sq_of_pos (a : ℝ) (ha : 0 < a) : ∃ t : ℝ, 0 < t ∧ a = t ^ 2 :=
  ⟨Real.sqrt a, Real.sqrt_pos.2 ha, (Real.sq_sqrt ha.le).symm⟩

/-- The low shelf has `H(0) = a²`. -/
theorem lowShelf_real_at_zero (q a : ℝ) :
    transfer_real (lowShelf_real q a) 0 = ((a ^ 2 : ℝ) : ℂ) := by
  rw [transfer_real_zero]
  simp [lowShelf_real, pow_two]

/-- The low shelf has `H(jω) → 1` as `ω → ∞`, for `a ≠ 0`. -/
theorem tendsto_lowShelf_real_atTop (q a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun w : ℝ => transfer_real (lowShelf_real q a) (w * Complex.I)) atTop (𝓝 1) := by
  have h := tendsto_transfer_real_atTop (lowShelf_real q a) (by simpa [lowShelf_real] using ha)
  simpa [lowShelf_real, div_self ha] using h

/-- **The low shelf's level at the corner**: `|H(j)|² = a²`, for `a > 0` and `q ≠ 0`. -/
theorem lowShelf_real_normSq_at_j (q a : ℝ) (hq : q ≠ 0) (ha : 0 < a) :
    Complex.normSq (transfer_real (lowShelf_real q a) Complex.I) = a ^ 2 := by
  rw [normSq_transfer_real_at_j]
  obtain ⟨t, ht, rfl⟩ := exists_sq_of_pos a ha
  simp only [lowShelf_real, Real.sqrt_sq ht.le]
  have hden : (1 - t ^ 2) ^ 2 + (t / q) ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hden]
  field_simp
  ring

/-- The high shelf has `H(0) = 1`, for `a ≠ 0`. -/
theorem highShelf_real_at_zero (q a : ℝ) (ha : a ≠ 0) :
    transfer_real (highShelf_real q a) 0 = 1 := by
  rw [transfer_real_zero]
  simp [highShelf_real, div_self ha]

/-- The high shelf has `H(jω) → a²` as `ω → ∞`. -/
theorem tendsto_highShelf_real_atTop (q a : ℝ) :
    Tendsto (fun w : ℝ => transfer_real (highShelf_real q a) (w * Complex.I)) atTop
      (𝓝 ((a ^ 2 : ℝ) : ℂ)) := by
  have h := tendsto_transfer_real_atTop (highShelf_real q a) (by simp [highShelf_real])
  simpa [highShelf_real, pow_two] using h

/-- **The high shelf's level at the corner**: `|H(j)|² = a²`, for `a > 0` and `q ≠ 0`. -/
theorem highShelf_real_normSq_at_j (q a : ℝ) (hq : q ≠ 0) (ha : 0 < a) :
    Complex.normSq (transfer_real (highShelf_real q a) Complex.I) = a ^ 2 := by
  rw [normSq_transfer_real_at_j]
  obtain ⟨t, ht, rfl⟩ := exists_sq_of_pos a ha
  simp only [highShelf_real, Real.sqrt_sq ht.le]
  have hden : (t ^ 2 - 1) ^ 2 + (t / q) ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hden]
  field_simp
  ring

/-! ## Notch, all-pass, band-passes, low-pass and high-pass -/

/-- **The notch is zero at the centre**: `H(j) = 0`, for every `q`. -/
theorem notch_real_at_j (q : ℝ) : transfer_real (notch_real q) Complex.I = 0 := by
  simp [transfer_real, notch_real, Complex.I_sq]

/-- **The all-pass has level 1 at every frequency**: `|H(jω)| = 1` for every real `ω`, when
`q ≠ 0`. -/
theorem allPass_real_norm (q : ℝ) (hq : q ≠ 0) (w : ℝ) :
    ‖transfer_real (allPass_real q) (w * Complex.I)‖ = 1 := by
  apply norm_eq_of_normSq_eq _ _ zero_le_one
  rw [normSq_transfer_real_axis]
  simp only [allPass_real]
  have hden : (1 - 1 * w ^ 2) ^ 2 + (1 / q * w) ^ 2 ≠ 0 := by
    rcases eq_or_ne w 0 with rfl | hw
    · norm_num
    · positivity
  rw [div_eq_iff hden]
  ring

/-- The band-pass with constant 0 dB peak gain has `|H(j)| = 1`, when `q ≠ 0`. -/
theorem bandPassPeak_real_norm_at_j (q : ℝ) (hq : q ≠ 0) :
    ‖transfer_real (bandPassPeak_real q) Complex.I‖ = 1 := by
  apply norm_eq_of_normSq_eq _ _ zero_le_one
  rw [normSq_transfer_real_at_j]
  simp only [bandPassPeak_real]
  field_simp
  ring

/-- The band-pass with constant skirt gain has `|H(j)| = q`, when `q > 0`. -/
theorem bandPassSkirt_real_norm_at_j (q : ℝ) (hq : 0 < q) :
    ‖transfer_real (bandPassSkirt_real q) Complex.I‖ = q := by
  apply norm_eq_of_normSq_eq _ _ hq.le
  rw [normSq_transfer_real_at_j]
  simp only [bandPassSkirt_real]
  field_simp
  ring

/-- The low-pass has `|H(j)| = q`, when `q > 0`. -/
theorem lowPass_real_norm_at_j (q : ℝ) (hq : 0 < q) :
    ‖transfer_real (lowPass_real q) Complex.I‖ = q := by
  apply norm_eq_of_normSq_eq _ _ hq.le
  rw [normSq_transfer_real_at_j]
  simp only [lowPass_real]
  field_simp
  ring

/-- The high-pass has `|H(j)| = q`, when `q > 0`. -/
theorem highPass_real_norm_at_j (q : ℝ) (hq : 0 < q) :
    ‖transfer_real (highPass_real q) Complex.I‖ = q := by
  apply norm_eq_of_normSq_eq _ _ hq.le
  rw [normSq_transfer_real_at_j]
  simp only [highPass_real]
  field_simp
  ring

end conjure_dsp_lib.analog.cookbook

end
