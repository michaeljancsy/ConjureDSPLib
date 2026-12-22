module

public import ConjureDSPLib.Analog.Exact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Butterworth shelving filters in exact arithmetic

The sections of `analog::butterworth_low_shelf_f64` on real numbers, with every operation exact,
from the gain `g` and the order `M`: with `v = g^(1/M)` (`shelfV_real`, the real power) and
`c_i = sin((2i + 1)·π/(2M))` (`shelfSin_real`; `i` counts from 0), section `i < M/2` is
`shelfPair_real g M i`, `(s² + 2·c_i·v·s + v²)/(s² + 2·c_i·s + 1)`, and, when `M` is odd, the last
is `shelfSingle_real g M`, `(s + v)/(s + 1)` (`shelfSections_real`). This file proves:

1. `shelfV_real_eq`: `10^(G/(20·M))` is `shelfV_real g M` for `g = 10^(G/20)`; `shelfV_real_pow`:
   `v^M = g` for `g ≥ 0` and `M ≠ 0`.
2. `shelfSection_real_dc`: a pair section has `H(0) = v²` and the single one `H(0) = v`;
   `shelfSections_real_dc`: the product of the sections' `H(0)` is `g`, for `g ≥ 0` and `M ≠ 0`.
3. `shelfSections_real_tendsto`: the product of the sections' `H(s)` tends to 1 as `|s| → ∞`, for
   every `g` and `M`.
4. `shelfSin_real_pos`: `c_i > 0` for `i < M/2`; `shelfSection_real_stable`: every root of every
   section's denominator has a negative real part.
5. `shelfSections_real_power`: for `g ≥ 0`, `M ≠ 0` and every real `ω`, the squared magnitude of
   the product of the sections' `H(jω)`, and the cascade's power formula, are both
   `(ω^(2M) + g²)/(ω^(2M) + 1)`; `shelfSections_real_power_corner`: `(g² + 1)/2` at `ω = 1`. They
   rest on `butterworth_prod`, the identity
   `Π_{i < M/2} ((V² - ω²)² + (2·c_i·V·ω)²) · (V² + ω² if M is odd) = ω^(2M) + V^(2M)`,
   from the factorization of `X^M + Y^M` over the complex numbers (`pow_add_pow_eq_prod_exp`) with
   its factors taken in conjugate pairs (`prod_range_pairs`).

It uses `transfer_real_zero`, `re_neg_of_add_eq_zero`, `cascadePower_real_eq`,
`cascadeResponse_real_eq` and `cascadePower_real_eq_normSq` from `Analog/Exact.lean`.
-/

@[expose] public section

namespace conjure_dsp_lib.analog

open Filter Topology

/-- `v = g^(1/M)` (the real power, Mathlib's `Real.rpow`). -/
noncomputable def shelfV_real (g : ℝ) (M : ℕ) : ℝ := g ^ (1 / (M : ℝ))

/-- `c_i = sin((2i + 1)·π/(2M))`. -/
noncomputable def shelfSin_real (M i : ℕ) : ℝ := Real.sin ((2 * i + 1) * Real.pi / (2 * M))

/-- Second-order section `i`: `(s² + 2·c_i·v·s + v·v)/(s² + 2·c_i·s + 1)`. -/
noncomputable def shelfPair_real (g : ℝ) (M i : ℕ) : SectionReal where
  n2 := 1
  n1 := 2 * shelfSin_real M i * shelfV_real g M
  n0 := shelfV_real g M * shelfV_real g M
  d2 := 1
  d1 := 2 * shelfSin_real M i
  d0 := 1

/-- The first-order section: `(s + v)/(s + 1)`. -/
noncomputable def shelfSingle_real (g : ℝ) (M : ℕ) : SectionReal where
  n2 := 0
  n1 := 1
  n0 := shelfV_real g M
  d2 := 0
  d1 := 1
  d0 := 1

/-- The sections of order `M`: `shelfPair_real` for `i < M / 2`, then `shelfSingle_real` when `M`
is odd. -/
noncomputable def shelfSections_real (g : ℝ) (M : ℕ) : List SectionReal :=
  (List.range (M / 2)).map (shelfPair_real g M) ++
    (if M % 2 = 1 then [shelfSingle_real g M] else [])

/-- A section of `shelfSections_real` is a pair section with `i < M / 2`, or the single one. -/
theorem mem_shelfSections_real {g : ℝ} {M : ℕ} {s : SectionReal}
    (h : s ∈ shelfSections_real g M) :
    (∃ i < M / 2, s = shelfPair_real g M i) ∨ s = shelfSingle_real g M := by
  unfold shelfSections_real at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨i, List.mem_range.mp hi, rfl⟩
  · split_ifs at h
    · exact Or.inr (List.mem_singleton.mp h)
    · simp at h

/-- A product over `shelfSections_real`, as a product over `i < M / 2` and the last factor. -/
theorem prod_shelfSections_real {α : Type*} [CommMonoid α] (f : SectionReal → α) (g : ℝ) (M : ℕ) :
    ((shelfSections_real g M).map f).prod =
      (∏ i ∈ Finset.range (M / 2), f (shelfPair_real g M i)) *
        (if M % 2 = 1 then f (shelfSingle_real g M) else 1) := by
  unfold shelfSections_real
  rw [List.map_append, List.prod_append, List.map_map, Finset.prod_range]
  congr 1
  · rw [← List.prod_ofFn, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  · split_ifs <;> simp

/-! ## The gain -/

/-- **The code's exponent**: `10^(G/(20·M))` is `g^(1/M)` for `g = 10^(G/20)`. -/
theorem shelfV_real_eq (G : ℝ) (M : ℕ) :
    (10 : ℝ) ^ (G / (20 * M)) = shelfV_real ((10 : ℝ) ^ (G / 20)) M := by
  unfold shelfV_real
  rw [← Real.rpow_mul (by norm_num)]
  congr 1
  rw [div_mul_div_comm, mul_one]

/-- `v^M = g` for `g ≥ 0` and `M ≠ 0`. -/
theorem shelfV_real_pow {g : ℝ} (hg : 0 ≤ g) {M : ℕ} (hM : M ≠ 0) : shelfV_real g M ^ M = g := by
  unfold shelfV_real
  rw [one_div]
  exact Real.rpow_inv_natCast_pow hg hM

/-- **The gain is split evenly**: a pair section has `H(0) = v²` and the single one `H(0) = v`. -/
theorem shelfSection_real_dc (g : ℝ) (M i : ℕ) :
    transfer_real (shelfPair_real g M i) 0 = ((shelfV_real g M ^ 2 : ℝ) : ℂ) ∧
      transfer_real (shelfSingle_real g M) 0 = (shelfV_real g M : ℂ) := by
  constructor <;> rw [transfer_real_zero] <;> simp [shelfPair_real, shelfSingle_real, pow_two]

/-- **Gain `g` at DC**: for `g ≥ 0` and `M ≠ 0`, the product of the sections' `H(0)` is `g`. -/
theorem shelfSections_real_dc {g : ℝ} (hg : 0 ≤ g) {M : ℕ} (hM : M ≠ 0) :
    ((shelfSections_real g M).map (fun s => transfer_real s 0)).prod = (g : ℂ) := by
  rw [prod_shelfSections_real]
  simp only [(shelfSection_real_dc g M _).1, (shelfSection_real_dc g M 0).2, Finset.prod_const,
    Finset.card_range]
  rw [← Complex.ofReal_pow, ← pow_mul]
  nth_rw 3 [← shelfV_real_pow hg hM]
  rcases Nat.mod_two_eq_zero_or_one M with h | h
  · rw [ite_eq_right (by omega), mul_one, show 2 * (M / 2) = M by omega]
  · rw [ite_eq_left h, ← Complex.ofReal_mul, ← pow_succ, show 2 * (M / 2) + 1 = M by omega]

/-- **Gain 1 far above the corner**: the product of the sections' `H(s)` tends to 1 as `|s| → ∞`
(`Bornology.cobounded ℂ`), for every `g` and `M`. -/
theorem shelfSections_real_tendsto (g : ℝ) (M : ℕ) :
    Tendsto (fun z : ℂ => ((shelfSections_real g M).map (fun s => transfer_real s z)).prod)
      (Bornology.cobounded ℂ) (𝓝 1) := by
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded
  have hne : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := Bornology.eventually_ne_cobounded 0
  -- Dividing by the leading power of `z`, each section is a function of `1/z`, continuous at 0.
  have hpair : ∀ i, Tendsto (transfer_real (shelfPair_real g M i)) (Bornology.cobounded ℂ)
      (𝓝 1) := by
    intro i
    set s := shelfPair_real g M i
    have hG : Tendsto (fun t : ℂ => (1 + s.n1 * t + s.n0 * t ^ 2) / (1 + s.d1 * t + s.d0 * t ^ 2))
        (𝓝 0) (𝓝 1) := by
      have : ContinuousAt (fun t : ℂ =>
          (1 + s.n1 * t + s.n0 * t ^ 2) / (1 + s.d1 * t + s.d0 * t ^ 2)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
      simpa [ContinuousAt] using this
    refine (hG.comp hinv).congr' (hne.mono fun z hz => ?_)
    have e : ∀ b c : ℂ, 1 + b * z⁻¹ + c * z⁻¹ ^ 2 = (z ^ 2 + b * z + c) / z ^ 2 := by
      intro b c; field_simp
    simp only [Function.comp, e, transfer_real]
    rw [div_div_div_cancel_right₀ (pow_ne_zero 2 hz)]
    simp [s, shelfPair_real]
  have hsingle : Tendsto (transfer_real (shelfSingle_real g M)) (Bornology.cobounded ℂ)
      (𝓝 1) := by
    set v : ℂ := (shelfV_real g M : ℂ) with hv
    have hG : Tendsto (fun t : ℂ => (1 + v * t) / (1 + t)) (𝓝 0) (𝓝 1) := by
      have : ContinuousAt (fun t : ℂ => (1 + v * t) / (1 + t)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
      simpa [ContinuousAt] using this
    refine (hG.comp hinv).congr' (hne.mono fun z hz => ?_)
    have e : (1 + v * z⁻¹) / (1 + z⁻¹) = ((z + v) / z) / ((z + 1) / z) := by
      congr 1 <;> field_simp
    simp only [Function.comp, e]
    rw [div_div_div_cancel_right₀ hz]
    simp [transfer_real, shelfSingle_real, hv]
  simp only [prod_shelfSections_real]
  have h1 := tendsto_finsetProd (Finset.range (M / 2)) (fun i _ => hpair i)
  have h2 : Tendsto (fun z => if M % 2 = 1 then transfer_real (shelfSingle_real g M) z else 1)
      (Bornology.cobounded ℂ) (𝓝 1) := by
    split_ifs
    · exact hsingle
    · exact tendsto_const_nhds
  simpa using h1.mul h2

/-! ## Stability -/

/-- **The damping terms are positive**: `c_i > 0` for `i < M / 2`. -/
theorem shelfSin_real_pos {M i : ℕ} (hi : i < M / 2) : 0 < shelfSin_real M i := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h : (2 * i + 1 : ℝ) < 2 * M := by exact_mod_cast (show 2 * i + 1 < 2 * M by omega)
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

/-- A root of `z² + 2·c·z + 1` with real `c > 0` has a negative real part. -/
theorem re_neg_of_quadratic_eq_zero {z : ℂ} {c : ℝ} (hc : 0 < c)
    (h : z ^ 2 + ((2 * c : ℝ) : ℂ) * z + 1 = 0) : z.re < 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [pow_two] at hre him
  have him' : z.im * (z.re + c) = 0 := by linarith
  by_contra hn
  push Not at hn
  rcases mul_eq_zero.mp him' with h0 | h0
  · rw [h0] at hre
    nlinarith [mul_nonneg hc.le hn, mul_self_nonneg z.re]
  · linarith

/-- **Every section is stable**: every complex root of every section's denominator has a negative
real part, for every `g` and `M`. -/
theorem shelfSection_real_stable (g : ℝ) (M : ℕ) :
    ∀ s ∈ shelfSections_real g M, ∀ z : ℂ,
      (s.d2 : ℂ) * z ^ 2 + s.d1 * z + s.d0 = 0 → z.re < 0 := by
  intro s hs z hz
  rcases mem_shelfSections_real hs with ⟨i, hi, rfl⟩ | rfl
  · apply re_neg_of_quadratic_eq_zero (shelfSin_real_pos hi)
    simpa [shelfPair_real] using hz
  · apply re_neg_of_add_eq_zero one_pos
    simpa [shelfSingle_real] using hz

/-! ## The magnitude -/

/-- A product over `k < M`, taking `k` with `M - 1 - k`; the middle factor stays alone when `M` is
odd. -/
theorem prod_range_pairs {α : Type*} [CommMonoid α] (f : ℕ → α) (M : ℕ) :
    ∏ k ∈ Finset.range M, f k =
      (∏ k ∈ Finset.range (M / 2), f k * f (M - 1 - k)) *
        (if M % 2 = 1 then f (M / 2) else 1) := by
  set h := M / 2 with hh
  have hrefl : ∀ r, M = h + r + h →
      ∏ k ∈ Finset.range h, f (h + r + k) = ∏ k ∈ Finset.range h, f (M - 1 - k) := by
    intro r hr
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    congr 1
    omega
  rw [Finset.prod_mul_distrib]
  rcases Nat.mod_two_eq_zero_or_one M with hM | hM
  · have hr : M = h + 0 + h := by omega
    rw [ite_eq_right (by omega), mul_one, ← hrefl 0 hr]
    conv_lhs => rw [hr, Finset.prod_range_add]
    rfl
  · have hr : M = h + 1 + h := by omega
    rw [ite_eq_left hM, ← hrefl 1 hr]
    conv_lhs => rw [hr, Finset.prod_range_add, Finset.prod_range_succ]
    rw [mul_right_comm]

/-- `X^M + Y^M = Π_{k < M} (X - e^(jπ(2k + 1)/M)·Y)` for `M ≠ 0`, on the complex numbers. -/
theorem pow_add_pow_eq_prod_exp (X Y : ℂ) {M : ℕ} (hM : M ≠ 0) :
    X ^ M + Y ^ M = ∏ k ∈ Finset.range M,
      (X - Complex.exp (((2 * k + 1) * Real.pi / M : ℝ) * Complex.I) * Y) := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  have hα : (Complex.exp ((Real.pi / M : ℝ) * Complex.I) * Y) ^ M = -Y ^ M := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    have : (M : ℂ) * ((Real.pi / M : ℝ) * Complex.I) = Real.pi * Complex.I := by
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I, neg_one_mul]
  have h := congrArg (Polynomial.eval X)
    (X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp M hM) (Nat.pos_of_ne_zero hM) hα)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, sub_neg_eq_add] at h
  rw [h]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
  congr 3
  push_cast
  field_simp

/-- **The Butterworth identity**, scaled by `V`: for `M ≠ 0`,
`Π_{i < M/2} ((V² - ω²)² + (2·c_i·V·ω)²) · (V² + ω² if M is odd) = ω^(2M) + V^(2M)`. -/
theorem butterworth_prod (V w : ℝ) {M : ℕ} (hM : M ≠ 0) :
    (∏ i ∈ Finset.range (M / 2),
        ((V * V - w * w) ^ 2 + (2 * shelfSin_real M i * V * w) ^ 2)) *
      (if M % 2 = 1 then V * V + w * w else 1) = w ^ (2 * M) + V ^ (2 * M) := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  apply Complex.ofReal_injective
  have h := pow_add_pow_eq_prod_exp ((w ^ 2 : ℝ) : ℂ) ((V ^ 2 : ℝ) : ℂ) hM
  rw [prod_range_pairs] at h
  have hR : ((w ^ (2 * M) + V ^ (2 * M) : ℝ) : ℂ) =
      ((w ^ 2 : ℝ) : ℂ) ^ M + ((V ^ 2 : ℝ) : ℂ) ^ M := by
    push_cast; rw [pow_mul, pow_mul]
  rw [hR, h, Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    -- The angles of factors `i` and `M - 1 - i` add up to `2π`.
    set θ : ℝ := (2 * i + 1) * Real.pi / M with hθ
    have hθ' : (2 * ((M - 1 - i : ℕ) : ℝ) + 1) * Real.pi / M = 2 * Real.pi - θ := by
      have : ((M - 1 - i : ℕ) : ℝ) = M - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [this, hθ]; field_simp; ring
    have hc : (2 * shelfSin_real M i) ^ 2 = 2 - 2 * Real.cos θ := by
      have : θ = 2 * ((2 * i + 1) * Real.pi / (2 * M)) := by rw [hθ]; field_simp
      rw [this, Real.cos_two_mul, Real.cos_sq', shelfSin_real]
      ring
    rw [hθ', Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_pi_sub,
      Real.sin_two_pi_sub]
    have hs := Real.sin_sq_add_cos_sq θ
    have hreal : (V * V - w * w) ^ 2 + (2 * shelfSin_real M i * V * w) ^ 2 =
        w ^ 4 - 2 * Real.cos θ * V ^ 2 * w ^ 2 + V ^ 4 := by
      linear_combination V ^ 2 * w ^ 2 * hc
    rw [hreal]
    have hsC : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by exact_mod_cast hs
    push_cast at hsC ⊢
    linear_combination (-(V : ℂ) ^ 4) * hsC +
      (V : ℂ) ^ 4 * Complex.sin θ ^ 2 * Complex.I_sq
  · split_ifs with ho
    · have hπ : (2 * ((M / 2 : ℕ) : ℝ) + 1) * Real.pi / M = Real.pi := by
        have : 2 * ((M / 2 : ℕ) : ℝ) + 1 = M := by
          exact_mod_cast (show 2 * (M / 2) + 1 = M by omega)
        rw [this]; field_simp
      rw [hπ, Complex.exp_pi_mul_I]
      push_cast; ring
    · simp

/-- No section's denominator is zero on the axis. -/
theorem shelfSection_real_denAt_ne (g : ℝ) (M : ℕ) (w : ℝ) :
    ∀ s ∈ shelfSections_real g M, denAt s w ≠ 0 := by
  intro s hs h
  have hz := shelfSection_real_stable g M s hs (w * Complex.I) (by
    rw [← h]
    unfold denAt
    apply Complex.ext
    · simp [pow_two]; ring
    · simp [pow_two])
  simp at hz

/-- **The magnitude**: for `g ≥ 0`, `M ≠ 0` and every real `ω`, the squared magnitude of the
product of the sections' `H(jω)`, and the cascade's power formula, are both
`(ω^(2M) + g²)/(ω^(2M) + 1)` (Holters and Zölzer, 2006, §2.1). -/
theorem shelfSections_real_power {g : ℝ} (hg : 0 ≤ g) {M : ℕ} (hM : M ≠ 0) (w : ℝ) :
    Complex.normSq
        ((shelfSections_real g M).map (fun s => transfer_real s (w * Complex.I))).prod =
      (w ^ (2 * M) + g ^ 2) / (w ^ (2 * M) + 1) ∧
    cascadePower_real (shelfSections_real g M) w =
      (w ^ (2 * M) + g ^ 2) / (w ^ (2 * M) + 1) := by
  have hden := shelfSection_real_denAt_ne g M w
  have hP : cascadePower_real (shelfSections_real g M) w =
      (w ^ (2 * M) + g ^ 2) / (w ^ (2 * M) + 1) := by
    rw [cascadePower_real_eq, prod_shelfSections_real]
    have hN := butterworth_prod (shelfV_real g M) w hM
    have hD := butterworth_prod 1 w hM
    rw [mul_comm 2 M, pow_mul (shelfV_real g M), shelfV_real_pow hg hM, mul_comm M 2] at hN
    rw [one_pow] at hD
    rw [← hN, ← hD, mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [power_real, shelfPair_real]
      congr 1 <;> ring
    · split_ifs
      · simp only [power_real, shelfSingle_real]
        congr 1 <;> ring
      · simp
  refine ⟨?_, hP⟩
  rw [← cascadeResponse_real_eq _ _ hden, ← cascadePower_real_eq_normSq _ _ hden, hP]

/-- **The corner**: for `g ≥ 0` and `M ≠ 0`, the squared magnitude of the product of the sections'
`H(j)` is `(g² + 1)/2`. -/
theorem shelfSections_real_power_corner {g : ℝ} (hg : 0 ≤ g) {M : ℕ} (hM : M ≠ 0) :
    Complex.normSq ((shelfSections_real g M).map (fun s => transfer_real s Complex.I)).prod =
      (g ^ 2 + 1) / 2 := by
  have h := (shelfSections_real_power hg hM 1).1
  simp only [Complex.ofReal_one, one_mul, one_pow] at h
  rw [h]
  ring

end conjure_dsp_lib.analog

end
