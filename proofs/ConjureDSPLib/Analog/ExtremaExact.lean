module

public import ConjureDSPLib.Analog.CookbookExact
public import ConjureDSPLib.Complex.RootsExact
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Basic.Sign.Basic

/-!
# Peaks and dips of an analog section in exact arithmetic

For a section with real coefficients (`SectionReal`) and `u = ω²`, `|H(jω)|² = N(u)/D(u)` with
`N(u) = N2·u² + N1·u + N0` (`polyN`; `N2 = n2·n2`, `N1 = n1·n1 - 2·(n2·n0)`, `N0 = n0·n0`) and
`D(u)` the same from `d2`, `d1`, `d0` (`polyD`). The stationary polynomial is
`P(u) = p2·u² + p1·u + p0` (`statPoly`) with `p2 = N2·D1 - N1·D2` (`statP2_real`),
`p1 = 2·(N2·D0 - N0·D2)` (`statP1_real`) and `p0 = N1·D0 - N0·D1` (`statP0_real`), and
`P'(u) = 2·p2·u + p1`. This file proves:

1. `normSq_transfer_real_eq_poly`, `power_real_eq_poly`: for every section and real `ω`,
   `|H(jω)|²` (`Complex.normSq` of `transfer_real` at `s = jω`) and the formula of `power`
   (`power_real`) are both `N(ω·ω)/D(ω·ω)`.
2. `deriv_num_eq_statPoly`: `N'(u)·D(u) - N(u)·D'(u) = P(u)` for every `u` (the `u³` terms
   cancel).
3. `hasDerivAt_powerPoly`, `sign_deriv_powerPoly`: where `D(u) ≠ 0`, `N/D` has derivative
   `P(u)/D(u)²` at `u`, whose sign is that of `P(u)` (with `hasDerivAt_quad`, the derivative of
   a quadratic).
4. `statPoly_root_strictLocalMax`, `statPoly_root_strictLocalMin`: when `D(v) > 0` for every
   `v > 0`, a root `u > 0` of `P` with `P'(u) < 0` is a strict local maximum of
   `v ↦ |H(j√v)|²`, and one with `P'(u) > 0` a strict local minimum (from the general
   `strictLocalMax_of_deriv`; `statPoly_near_root`, the sign of `P` near such a root;
   `powerPoly_near_root`, the continuity and derivative of `N/D` there; and
   `normSq_transfer_real_sqrt`, `|H(j√v)|² = N(v)/D(v)` for `v ≥ 0`).
5. The roots the code computes, on real numbers (`extremaQ_real`, `quadRoot1_real`,
   `quadRoot2_real`): with `p2 ≠ 0` and `disc = p1·p1 - 4·(p2·p0) > 0`, `r = √disc` and
   `q = -(1/2)·(p1 + r)` if `p1 ≥ 0`, `-(1/2)·(p1 - r)` if not, `q` is the general quadratic's
   `complex.quadQ_real` for `b = p1` (`extremaQ_real_ofReal`; `discSqrt_sq`, `r² = p1² - 4·p2·p0`
   for `disc ≥ 0`), so, from `Complex/RootsExact.lean`, `q² + p1·q + p2·p0 = 0`
   (`extremaQ_real_sq`, for `disc ≥ 0`), `q ≠ 0` (`extremaQ_real_ne_zero`), and
   `q/p2` and `p0/q` are roots of `P` (`quadRoot1_real_isRoot`, for `disc ≥ 0`, and
   `quadRoot2_real_isRoot`); `P'(q/p2) < 0` exactly when `p1 ≥ 0`
   (`statDeriv_quadRoot1_neg_iff`), and `P'(p0/q) = -P'(q/p2)` (`statDeriv_quadRoot2_eq_neg`);
   with `p1 ≠ 0`, `-p0/p1` is the root of `p1·u + p0` (`linRoot_real_isRoot`).
6. The low-pass `(0, 0, 1)/(1, 1/q, 1)` (`cookbook.lowPass_real`): `P(u) = -2·(u - (1 - 1/(2q²)))`
   for every `u` (`lowPass_statPoly_eq`); for `q > 0`, its root `u₀ = 1 - 1/(2q²)` is positive
   exactly when `q > 1/√2` (`lowPass_root_pos_iff`); for `q > 1/√2`, `u₀ > 0`,
   `|H(j√u₀)|² = q²/(1 - 1/(4q²))` (`lowPass_peak_power`), and `u₀` is a strict local maximum
   of `v ↦ |H(j√v)|²` (`lowPass_peak_strictLocalMax`; `lowPass_q_facts`: `q > 1/√2` gives
   `q > 0` and `2q² > 1`).
7. The operations of the code on real numbers: `statCoefs_real_eq`, its formulas for `p2`, `p1` and
   `p0` are exactly the ones above; and the scaling of the section (`scaleSection_real`: frequency
   by `r`, numerator by `a`, denominator by `b`, none zero), `statPoly_scaled` (`P` becomes
   `a²b²r²·P(r²u)`, so its roots are divided by `r²`) and `power_real_scaled` (`|H|²` at `w` becomes
   `(a/b)²` times that of the section at `r·w`).
8. `allPass_statPoly_eq_zero`: for the all-pass `(1, -1/q, 1)/(1, 1/q, 1)`
   (`cookbook.allPass_real`), `P(u) = 0` for every `u` and `q`.

Here `j` is the imaginary unit (Mathlib's `Complex.I`).
-/

@[expose] public section

namespace conjure_dsp_lib.analog

open Filter Topology Set

/-- `N(u) = N2·u² + N1·u + N0`, with `N2 = n2·n2`, `N1 = n1·n1 - 2·(n2·n0)`, `N0 = n0·n0`. -/
noncomputable def polyN (s : SectionReal) (u : ℝ) : ℝ :=
  (s.n2 * s.n2) * u ^ 2 + (s.n1 * s.n1 - 2 * (s.n2 * s.n0)) * u + s.n0 * s.n0

/-- `D(u) = D2·u² + D1·u + D0`, with `D2 = d2·d2`, `D1 = d1·d1 - 2·(d2·d0)`, `D0 = d0·d0`. -/
noncomputable def polyD (s : SectionReal) (u : ℝ) : ℝ :=
  (s.d2 * s.d2) * u ^ 2 + (s.d1 * s.d1 - 2 * (s.d2 * s.d0)) * u + s.d0 * s.d0

/-- `p2 = N2·D1 - N1·D2`. -/
noncomputable def statP2_real (s : SectionReal) : ℝ :=
  (s.n2 * s.n2) * (s.d1 * s.d1 - 2 * (s.d2 * s.d0)) -
    (s.n1 * s.n1 - 2 * (s.n2 * s.n0)) * (s.d2 * s.d2)

/-- `p1 = 2·(N2·D0 - N0·D2)`. -/
noncomputable def statP1_real (s : SectionReal) : ℝ :=
  2 * ((s.n2 * s.n2) * (s.d0 * s.d0) - (s.n0 * s.n0) * (s.d2 * s.d2))

/-- `p0 = N1·D0 - N0·D1`. -/
noncomputable def statP0_real (s : SectionReal) : ℝ :=
  (s.n1 * s.n1 - 2 * (s.n2 * s.n0)) * (s.d0 * s.d0) -
    (s.n0 * s.n0) * (s.d1 * s.d1 - 2 * (s.d2 * s.d0))

/-- The stationary polynomial `P(u) = p2·u² + p1·u + p0`. -/
noncomputable def statPoly (s : SectionReal) (u : ℝ) : ℝ :=
  statP2_real s * u ^ 2 + statP1_real s * u + statP0_real s

/-! ## The squared magnitude as a ratio of polynomials in `u = ω²` -/

/-- **`|H(jω)|² = N(ω²)/D(ω²)`**, for every section with real coefficients and real `ω`. -/
theorem normSq_transfer_real_eq_poly (s : SectionReal) (w : ℝ) :
    Complex.normSq (transfer_real s (w * Complex.I)) = polyN s (w * w) / polyD s (w * w) := by
  rw [cookbook.normSq_transfer_real_axis]
  unfold polyN polyD
  congr 1 <;> ring

/-- The formula of `power` is `N(ω²)/D(ω²)`, for every section and real `ω`. -/
theorem power_real_eq_poly (s : SectionReal) (w : ℝ) :
    power_real s w = polyN s (w * w) / polyD s (w * w) := by
  unfold power_real polyN polyD
  congr 1 <;> ring

/-- **The `u³` terms cancel**: `N'(u)·D(u) - N(u)·D'(u) = P(u)` for every `u`, with
`N'(u) = 2·N2·u + N1` and `D'(u) = 2·D2·u + D1`. -/
theorem deriv_num_eq_statPoly (s : SectionReal) (u : ℝ) :
    (2 * (s.n2 * s.n2) * u + (s.n1 * s.n1 - 2 * (s.n2 * s.n0))) * polyD s u -
      polyN s u * (2 * (s.d2 * s.d2) * u + (s.d1 * s.d1 - 2 * (s.d2 * s.d0))) =
      statPoly s u := by
  unfold polyN polyD statPoly statP2_real statP1_real statP0_real
  ring

/-- The derivative of a quadratic `a·u² + b·u + c` is `2·a·u + b`. -/
theorem hasDerivAt_quad (a b c u : ℝ) :
    HasDerivAt (fun v => a * v ^ 2 + b * v + c) (2 * a * u + b) u := by
  have h := (((hasDerivAt_pow 2 u).const_mul a).add ((hasDerivAt_id u).const_mul b)).add_const c
  convert h using 1
  simp
  ring

/-- **The derivative of `N/D`**: where `D(u) ≠ 0`, `v ↦ N(v)/D(v)` has derivative
`P(u)/D(u)²` at `u`. -/
theorem hasDerivAt_powerPoly (s : SectionReal) (u : ℝ) (h : polyD s u ≠ 0) :
    HasDerivAt (fun v => polyN s v / polyD s v) (statPoly s u / polyD s u ^ 2) u := by
  have hN := hasDerivAt_quad (s.n2 * s.n2) (s.n1 * s.n1 - 2 * (s.n2 * s.n0)) (s.n0 * s.n0) u
  have hD := hasDerivAt_quad (s.d2 * s.d2) (s.d1 * s.d1 - 2 * (s.d2 * s.d0)) (s.d0 * s.d0) u
  have := hN.div hD h
  rw [← deriv_num_eq_statPoly]
  exact this

/-- **The sign of the derivative of `N/D` is the sign of `P`**, where `D(u) ≠ 0`. -/
theorem sign_deriv_powerPoly (s : SectionReal) (u : ℝ) (h : polyD s u ≠ 0) :
    SignType.sign (deriv (fun v => polyN s v / polyD s v) u) = SignType.sign (statPoly s u) := by
  have hD2 : 0 < polyD s u ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
  rw [(hasDerivAt_powerPoly s u h).deriv, div_eq_mul_inv, sign_mul, sign_pos (inv_pos.mpr hD2),
    mul_one]

/-! ## Strict local extrema -/

/-- A function continuous on `[u - δ, u + δ]`, with a positive derivative on `(u - δ, u)` and a
negative one on `(u, u + δ)`, has a strict local maximum at `u`. -/
theorem strictLocalMax_of_deriv {f : ℝ → ℝ} {u δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn f (Icc (u - δ) (u + δ)))
    (hpos : ∀ x ∈ Ioo (u - δ) u, 0 < deriv f x) (hneg : ∀ x ∈ Ioo u (u + δ), deriv f x < 0) :
    ∀ᶠ v in 𝓝[≠] u, f v < f u := by
  have hmono : StrictMonoOn f (Icc (u - δ) u) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hc.mono (Icc_subset_Icc le_rfl (by linarith)))
      (by rw [interior_Icc]; exact hpos)
  have hanti : StrictAntiOn f (Icc u (u + δ)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (hc.mono (Icc_subset_Icc (by linarith) le_rfl))
      (by rw [interior_Icc]; exact hneg)
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith : u - δ < u)
    (by linarith : u < u + δ)), self_mem_nhdsWithin] with v hv hne
  rcases lt_or_gt_of_ne (hne : v ≠ u) with hlt | hgt
  · exact hmono ⟨hv.1.le, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
  · exact hanti ⟨le_rfl, by linarith⟩ ⟨hgt.le, hv.2.le⟩ hgt

/-- Near a root `u > 0` of `P` with `P'(u) = c ≠ 0`: there is `δ > 0` such that every `x` within
`δ` of `u` is positive and `P(x) = (x - u)·(c + p2·(x - u))` with `c·(c + p2·(x - u)) > 0`. -/
theorem statPoly_near_root (s : SectionReal) {u : ℝ} (hu : 0 < u) (hP : statPoly s u = 0)
    (hc : 2 * statP2_real s * u + statP1_real s ≠ 0) :
    ∃ δ > 0, ∀ x, u - δ ≤ x → x ≤ u + δ → 0 < x ∧
      statPoly s x = (x - u) * ((2 * statP2_real s * u + statP1_real s) +
        statP2_real s * (x - u)) ∧
      0 < (2 * statP2_real s * u + statP1_real s) *
        ((2 * statP2_real s * u + statP1_real s) + statP2_real s * (x - u)) := by
  set c := 2 * statP2_real s * u + statP1_real s with hcdef
  have hcont : Continuous fun x : ℝ => c * (c + statP2_real s * (x - u)) := by fun_prop
  have h0 : 0 < (fun x : ℝ => c * (c + statP2_real s * (x - u))) u := by
    simp only [sub_self, mul_zero, add_zero]
    exact mul_self_pos.mpr hc
  have hev := (hcont.tendsto u).eventually (lt_mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hev.and (Ioi_mem_nhds hu))
  refine ⟨ε / 2, by positivity, fun x hx1 hx2 => ?_⟩
  have hd : dist x u < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨h1, h2⟩ := hball hd
  refine ⟨h2, ?_, h1⟩
  have : statPoly s x = statPoly s x - statPoly s u := by rw [hP, sub_zero]
  rw [this]
  unfold statPoly
  rw [hcdef]
  ring

/-- `|H(j√v)|² = N(v)/D(v)` for `v ≥ 0`. -/
theorem normSq_transfer_real_sqrt (s : SectionReal) {v : ℝ} (hv : 0 ≤ v) :
    Complex.normSq (transfer_real s (Real.sqrt v * Complex.I)) = polyN s v / polyD s v := by
  rw [normSq_transfer_real_eq_poly, Real.mul_self_sqrt hv]

/-- On the interval of `statPoly_near_root`, `N/D` is continuous and its derivative is
`P(x)/D(x)²`, when `D > 0` for every positive argument. -/
theorem powerPoly_near_root (s : SectionReal) (hD : ∀ v, 0 < v → 0 < polyD s v) {u δ : ℝ}
    (hpos : ∀ x, u - δ ≤ x → x ≤ u + δ → 0 < x) :
    ContinuousOn (fun v => polyN s v / polyD s v) (Icc (u - δ) (u + δ)) ∧
      ∀ x, u - δ ≤ x → x ≤ u + δ →
        deriv (fun v => polyN s v / polyD s v) x = statPoly s x / polyD s x ^ 2 := by
  refine ⟨fun x hx => ?_, fun x hx1 hx2 =>
    (hasDerivAt_powerPoly s x (hD x (hpos x hx1 hx2)).ne').deriv⟩
  exact ((hasDerivAt_powerPoly s x (hD x (hpos x hx.1 hx.2)).ne').continuousAt).continuousWithinAt

/-- **A peak**: when `D(v) > 0` for every `v > 0`, a root `u > 0` of `P` with
`P'(u) = 2·p2·u + p1 < 0` is a strict local maximum of `v ↦ |H(j√v)|²`. -/
theorem statPoly_root_strictLocalMax (s : SectionReal) (hD : ∀ v, 0 < v → 0 < polyD s v)
    {u : ℝ} (hu : 0 < u) (hP : statPoly s u = 0)
    (hP' : 2 * statP2_real s * u + statP1_real s < 0) :
    ∀ᶠ v in 𝓝[≠] u, Complex.normSq (transfer_real s (Real.sqrt v * Complex.I)) <
      Complex.normSq (transfer_real s (Real.sqrt u * Complex.I)) := by
  obtain ⟨δ, hδ, hnear⟩ := statPoly_near_root s hu hP hP'.ne
  obtain ⟨hcont, hderiv⟩ := powerPoly_near_root s hD (u := u) (δ := δ)
    (fun x h1 h2 => (hnear x h1 h2).1)
  have hmax := strictLocalMax_of_deriv hδ hcont
    (fun x hx => by
      obtain ⟨hx0, hPx, hsg⟩ := hnear x hx.1.le (by linarith [hx.2])
      rw [hderiv x hx.1.le (by linarith [hx.2])]
      have hf : statP2_real s * u * 2 + statP1_real s + statP2_real s * (x - u) < 0 := by
        nlinarith
      have : 0 < statPoly s x := by rw [hPx]; nlinarith [hx.2]
      exact div_pos this (pow_pos (hD x hx0) 2))
    (fun x hx => by
      obtain ⟨hx0, hPx, hsg⟩ := hnear x (by linarith [hx.1]) hx.2.le
      rw [hderiv x (by linarith [hx.1]) hx.2.le]
      have hf : statP2_real s * u * 2 + statP1_real s + statP2_real s * (x - u) < 0 := by
        nlinarith
      have : statPoly s x < 0 := by rw [hPx]; nlinarith [hx.1]
      exact div_neg_of_neg_of_pos this (pow_pos (hD x hx0) 2))
  filter_upwards [hmax, nhdsWithin_le_nhds (Ioi_mem_nhds hu)] with v hv hv0
  rw [normSq_transfer_real_sqrt s (le_of_lt hv0), normSq_transfer_real_sqrt s hu.le]
  exact hv

/-- **A dip**: when `D(v) > 0` for every `v > 0`, a root `u > 0` of `P` with
`P'(u) = 2·p2·u + p1 > 0` is a strict local minimum of `v ↦ |H(j√v)|²`. -/
theorem statPoly_root_strictLocalMin (s : SectionReal) (hD : ∀ v, 0 < v → 0 < polyD s v)
    {u : ℝ} (hu : 0 < u) (hP : statPoly s u = 0)
    (hP' : 0 < 2 * statP2_real s * u + statP1_real s) :
    ∀ᶠ v in 𝓝[≠] u, Complex.normSq (transfer_real s (Real.sqrt u * Complex.I)) <
      Complex.normSq (transfer_real s (Real.sqrt v * Complex.I)) := by
  obtain ⟨δ, hδ, hnear⟩ := statPoly_near_root s hu hP hP'.ne'
  obtain ⟨hcont, hderiv⟩ := powerPoly_near_root s hD (u := u) (δ := δ)
    (fun x h1 h2 => (hnear x h1 h2).1)
  have hmax := strictLocalMax_of_deriv (f := fun v => -(polyN s v / polyD s v)) hδ hcont.neg
    (fun x hx => by
      obtain ⟨hx0, hPx, hsg⟩ := hnear x hx.1.le (by linarith [hx.2])
      rw [deriv.fun_neg, hderiv x hx.1.le (by linarith [hx.2])]
      have hf : 0 < statP2_real s * u * 2 + statP1_real s + statP2_real s * (x - u) := by
        nlinarith
      have : statPoly s x < 0 := by rw [hPx]; nlinarith [hx.2]
      exact neg_pos.mpr (div_neg_of_neg_of_pos this (pow_pos (hD x hx0) 2)))
    (fun x hx => by
      obtain ⟨hx0, hPx, hsg⟩ := hnear x (by linarith [hx.1]) hx.2.le
      rw [deriv.fun_neg, hderiv x (by linarith [hx.1]) hx.2.le]
      have hf : 0 < statP2_real s * u * 2 + statP1_real s + statP2_real s * (x - u) := by
        nlinarith
      have : 0 < statPoly s x := by rw [hPx]; nlinarith [hx.1]
      exact neg_neg_of_pos (div_pos this (pow_pos (hD x hx0) 2)))
  filter_upwards [hmax, nhdsWithin_le_nhds (Ioi_mem_nhds hu)] with v hv hv0
  rw [normSq_transfer_real_sqrt s (le_of_lt hv0), normSq_transfer_real_sqrt s hu.le]
  exact neg_lt_neg_iff.mp hv

/-! ## The roots the code computes -/

/-- `q = -(1/2)·(p1 + √disc)` if `p1 ≥ 0`, `-(1/2)·(p1 - √disc)` if not, with
`disc = p1·p1 - 4·(p2·p0)`. -/
noncomputable def extremaQ_real (p2 p1 p0 : ℝ) : ℝ :=
  if 0 ≤ p1 then -(1 / 2) * (p1 + Real.sqrt (p1 * p1 - 4 * (p2 * p0)))
  else -(1 / 2) * (p1 - Real.sqrt (p1 * p1 - 4 * (p2 * p0)))

/-- The first root the code computes, `q/p2`. -/
noncomputable def quadRoot1_real (p2 p1 p0 : ℝ) : ℝ := extremaQ_real p2 p1 p0 / p2

/-- The second root the code computes, `p0/q`. -/
noncomputable def quadRoot2_real (p2 p1 p0 : ℝ) : ℝ := p0 / extremaQ_real p2 p1 p0

/-- **`q` is the general quadratic's `q`** (`complex.quadQ_real`) for `b = p1` and
`r = √disc`. -/
theorem extremaQ_real_ofReal (p2 p1 p0 : ℝ) :
    (extremaQ_real p2 p1 p0 : ℂ) =
      complex.quadQ_real p1 (Real.sqrt (p1 * p1 - 4 * (p2 * p0))) := by
  have hr := Real.sqrt_nonneg (p1 * p1 - 4 * (p2 * p0))
  unfold extremaQ_real complex.quadQ_real complex.quadT_real
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
  split_ifs with h1 h2 h2
  · push_cast; ring
  · exact absurd (mul_nonneg h1 hr) h2
  · have h0 : Real.sqrt (p1 * p1 - 4 * (p2 * p0)) = 0 := by
      push Not at h1; exact le_antisymm (by nlinarith) hr
    rw [h0]; push_cast; ring
  · push_cast; ring

/-- `(√disc)² = p1² - 4·p2·p0` as complex numbers, when `disc ≥ 0`. -/
theorem discSqrt_sq (p2 p1 p0 : ℝ) (hd : 0 ≤ p1 * p1 - 4 * (p2 * p0)) :
    ((Real.sqrt (p1 * p1 - 4 * (p2 * p0)) : ℝ) : ℂ) ^ 2 = (p1 : ℂ) ^ 2 - 4 * (p2 : ℂ) * p0 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hd]; push_cast; ring

/-- `q² + p1·q + p2·p0 = 0`, when `disc ≥ 0` (from `complex.quadQ_real_eq`). -/
theorem extremaQ_real_sq (p2 p1 p0 : ℝ) (hd : 0 ≤ p1 * p1 - 4 * (p2 * p0)) :
    extremaQ_real p2 p1 p0 ^ 2 + p1 * extremaQ_real p2 p1 p0 + p2 * p0 = 0 := by
  have h := complex.quadQ_real_eq p2 p1 p0 _ (discSqrt_sq p2 p1 p0 hd)
  rw [← extremaQ_real_ofReal] at h
  exact_mod_cast h

/-- `q ≠ 0`, when `p2 ≠ 0` and `disc > 0` (from `complex.quadQ_real_eq_zero`). -/
theorem extremaQ_real_ne_zero (p2 p1 p0 : ℝ) (h2 : p2 ≠ 0) (hd : 0 < p1 * p1 - 4 * (p2 * p0)) :
    extremaQ_real p2 p1 p0 ≠ 0 := by
  intro h0
  have hz := complex.quadQ_real_eq_zero p2 p1 p0 _ (by exact_mod_cast h2)
    (discSqrt_sq p2 p1 p0 hd.le) (by rw [← extremaQ_real_ofReal, h0, Complex.ofReal_zero])
  exact (Real.sqrt_pos.mpr hd).ne' (Complex.ofReal_eq_zero.mp hz.2.1)

/-- **`q/p2` is a root of `P`**, when `p2 ≠ 0` and `disc ≥ 0` (from `complex.quadX1_real_root`). -/
theorem quadRoot1_real_isRoot (p2 p1 p0 : ℝ) (h2 : p2 ≠ 0) (hd : 0 ≤ p1 * p1 - 4 * (p2 * p0)) :
    p2 * quadRoot1_real p2 p1 p0 ^ 2 + p1 * quadRoot1_real p2 p1 p0 + p0 = 0 := by
  have h := complex.quadX1_real_root p2 p1 p0 _ (by exact_mod_cast h2) (discSqrt_sq p2 p1 p0 hd)
  have hx : complex.quadX1_real p2 p1 (Real.sqrt (p1 * p1 - 4 * (p2 * p0))) =
      (quadRoot1_real p2 p1 p0 : ℂ) := by
    unfold complex.quadX1_real quadRoot1_real
    rw [← extremaQ_real_ofReal]; exact (Complex.ofReal_div _ _).symm
  rw [hx] at h
  exact_mod_cast h

/-- **`p0/q` is a root of `P`**, when `p2 ≠ 0` and `disc > 0` (from
`complex.quadX2_real_root`). -/
theorem quadRoot2_real_isRoot (p2 p1 p0 : ℝ) (h2 : p2 ≠ 0) (hd : 0 < p1 * p1 - 4 * (p2 * p0)) :
    p2 * quadRoot2_real p2 p1 p0 ^ 2 + p1 * quadRoot2_real p2 p1 p0 + p0 = 0 := by
  have h := complex.quadX2_real_root p2 p1 p0 _ (by exact_mod_cast h2)
    (discSqrt_sq p2 p1 p0 hd.le)
  have hq0 : (extremaQ_real p2 p1 p0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (extremaQ_real_ne_zero p2 p1 p0 h2 hd)
  have hx : complex.quadX2_real p1 p0 (Real.sqrt (p1 * p1 - 4 * (p2 * p0))) =
      (quadRoot2_real p2 p1 p0 : ℂ) := by
    unfold complex.quadX2_real quadRoot2_real
    rw [← extremaQ_real_ofReal, ite_eq_right hq0]; exact (Complex.ofReal_div _ _).symm
  rw [hx] at h
  exact_mod_cast h

/-- **The classification of `q/p2`**: `P'(q/p2) = 2·p2·(q/p2) + p1 < 0` exactly when `p1 ≥ 0`,
when `p2 ≠ 0` and `disc > 0`. -/
theorem statDeriv_quadRoot1_neg_iff (p2 p1 p0 : ℝ) (h2 : p2 ≠ 0)
    (hd : 0 < p1 * p1 - 4 * (p2 * p0)) :
    2 * p2 * quadRoot1_real p2 p1 p0 + p1 < 0 ↔ 0 ≤ p1 := by
  have hr := Real.sqrt_pos.mpr hd
  have : 2 * p2 * quadRoot1_real p2 p1 p0 + p1 = 2 * extremaQ_real p2 p1 p0 + p1 := by
    unfold quadRoot1_real; field_simp
  rw [this]
  unfold extremaQ_real
  split_ifs with h
  · simp only [h, iff_true]; linarith
  · simp only [h, iff_false, not_lt]; linarith

/-- **The classification of `p0/q`**: `P'(p0/q) = -P'(q/p2)`, when `p2 ≠ 0` and `disc > 0`. -/
theorem statDeriv_quadRoot2_eq_neg (p2 p1 p0 : ℝ) (h2 : p2 ≠ 0)
    (hd : 0 < p1 * p1 - 4 * (p2 * p0)) :
    2 * p2 * quadRoot2_real p2 p1 p0 + p1 = -(2 * p2 * quadRoot1_real p2 p1 p0 + p1) := by
  have hq := extremaQ_real_sq p2 p1 p0 hd.le
  have hq0 := extremaQ_real_ne_zero p2 p1 p0 h2 hd
  unfold quadRoot1_real quadRoot2_real
  field_simp
  linear_combination 2 * hq

/-- **The linear case**: with `p1 ≠ 0`, `-p0/p1` is the root of `p1·u + p0`. -/
theorem linRoot_real_isRoot (p1 p0 : ℝ) (h1 : p1 ≠ 0) : p1 * (-p0 / p1) + p0 = 0 := by
  field_simp
  ring

/-! ## The operations and the scaling of the code -/

/-- **The code's formulas are `p2`, `p1` and `p0`**: with `c = n0·d2 - n2·d0`, for every section. -/
theorem statCoefs_real_eq (s : SectionReal) :
    (s.n2 * s.d1 - s.n1 * s.d2) * (s.n2 * s.d1 + s.n1 * s.d2) +
        2 * ((s.n2 * s.d2) * (s.n0 * s.d2 - s.n2 * s.d0)) = statP2_real s ∧
      -2 * ((s.n0 * s.d2 - s.n2 * s.d0) * (s.n2 * s.d0 + s.n0 * s.d2)) = statP1_real s ∧
      (s.n1 * s.d0 - s.n0 * s.d1) * (s.n1 * s.d0 + s.n0 * s.d1) +
        2 * ((s.n0 * s.d0) * (s.n0 * s.d2 - s.n2 * s.d0)) = statP0_real s := by
  unfold statP2_real statP1_real statP0_real
  refine ⟨by ring, by ring, by ring⟩

/-- The section at `r` times the frequency, its numerator times `a` and its denominator times `b`:
`(a·r²·n2, a·r·n1, a·n0)/(b·r²·d2, b·r·d1, b·d0)`. -/
def scaleSection_real (r a b : ℝ) (s : SectionReal) : SectionReal :=
  { n2 := s.n2 * (r ^ 2 * a), n1 := s.n1 * (r * a), n0 := s.n0 * a,
    d2 := s.d2 * (r ^ 2 * b), d1 := s.d1 * (r * b), d0 := s.d0 * b }

/-- **The scaled section's `P`** is `(a·b·r)²·P(r²·u)`: for nonzero `a`, `b` and `r`, its roots are
those of `P` divided by `r²`. -/
theorem statPoly_scaled (s : SectionReal) (r a b u : ℝ) :
    statPoly (scaleSection_real r a b s) u = (a * b * r) ^ 2 * statPoly s (r ^ 2 * u) := by
  unfold statPoly statP2_real statP1_real statP0_real scaleSection_real
  ring

/-- **The scaled section's power** at `w` is `(a/b)²` times the section's at `r·w`, for every `r`,
`a` and `b` with `b ≠ 0`. -/
theorem power_real_scaled (s : SectionReal) (r a b w : ℝ) (hb : b ≠ 0) :
    power_real (scaleSection_real r a b s) w = (a / b) ^ 2 * power_real s (r * w) := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  unfold power_real scaleSection_real
  rw [div_pow, div_mul_div_comm, ← mul_div_mul_left _ _ (one_ne_zero (α := ℝ))]
  congr 1 <;> ring

/-! ## The low-pass -/

/-- **The low-pass's `P`**: for `(0, 0, 1)/(1, 1/q, 1)`, `P(u) = -2·(u - (1 - 1/(2q²)))` for every
`u` and every `q`. -/
theorem lowPass_statPoly_eq (q u : ℝ) :
    statPoly (cookbook.lowPass_real q) u = -2 * (u - (1 - 1 / (2 * q ^ 2))) := by
  unfold statPoly statP2_real statP1_real statP0_real cookbook.lowPass_real
  simp only
  by_cases hq : q = 0
  · subst hq; simp; ring
  · field_simp; ring

/-- From `q > 1/√2`: `q > 0` and `2q² > 1`. -/
theorem lowPass_q_facts {q : ℝ} (hq : 1 / Real.sqrt 2 < q) : 0 < q ∧ 1 < 2 * q ^ 2 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hq0 : 0 < q := lt_trans (by positivity) hq
  refine ⟨hq0, ?_⟩
  have h1 : 1 < Real.sqrt 2 * q := by
    rw [div_lt_iff₀ hs] at hq; linarith
  nlinarith

/-- **The low-pass's root is positive exactly when `q > 1/√2`**, for `q > 0`. -/
theorem lowPass_root_pos_iff {q : ℝ} (hq : 0 < q) :
    0 < 1 - 1 / (2 * q ^ 2) ↔ 1 / Real.sqrt 2 < q := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [sub_pos, div_lt_one (by positivity), div_lt_iff₀ hs]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- **The low-pass's peak power**: for `q > 1/√2`, `u₀ = 1 - 1/(2q²) > 0` and
`|H(j√u₀)|² = q²/(1 - 1/(4q²))`. -/
theorem lowPass_peak_power {q : ℝ} (hq : 1 / Real.sqrt 2 < q) :
    0 < 1 - 1 / (2 * q ^ 2) ∧
      Complex.normSq (transfer_real (cookbook.lowPass_real q)
        (Real.sqrt (1 - 1 / (2 * q ^ 2)) * Complex.I)) = q ^ 2 / (1 - 1 / (4 * q ^ 2)) := by
  obtain ⟨hq0, h2q⟩ := lowPass_q_facts hq
  have hu : 0 < 1 - 1 / (2 * q ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact h2q
  refine ⟨hu, ?_⟩
  rw [normSq_transfer_real_sqrt _ hu.le]
  have hq2 : q ^ 2 ≠ 0 := by positivity
  have h4 : 4 * q ^ 2 - 1 ≠ 0 := by nlinarith
  have hN : polyN (cookbook.lowPass_real q) (1 - 1 / (2 * q ^ 2)) = 1 := by
    unfold polyN cookbook.lowPass_real; ring
  have hDv : polyD (cookbook.lowPass_real q) (1 - 1 / (2 * q ^ 2)) =
      (4 * q ^ 2 - 1) / (4 * q ^ 4) := by
    unfold polyD cookbook.lowPass_real
    field_simp
    ring
  rw [hN, hDv]
  field_simp

/-- **The low-pass's peak**: for `q > 1/√2`, `u₀ = 1 - 1/(2q²)` is a strict local maximum of
`v ↦ |H(j√v)|²`. -/
theorem lowPass_peak_strictLocalMax {q : ℝ} (hq : 1 / Real.sqrt 2 < q) :
    ∀ᶠ v in 𝓝[≠] (1 - 1 / (2 * q ^ 2)),
      Complex.normSq (transfer_real (cookbook.lowPass_real q) (Real.sqrt v * Complex.I)) <
        Complex.normSq (transfer_real (cookbook.lowPass_real q)
          (Real.sqrt (1 - 1 / (2 * q ^ 2)) * Complex.I)) := by
  obtain ⟨hq0, _⟩ := lowPass_q_facts hq
  have hu := (lowPass_peak_power hq).1
  apply statPoly_root_strictLocalMax _ _ hu
  · rw [lowPass_statPoly_eq]; ring
  · simp only [statP2_real, statP1_real, cookbook.lowPass_real]; norm_num
  · intro v hv
    have : polyD (cookbook.lowPass_real q) v = (1 - v) ^ 2 + v * (1 / q) ^ 2 := by
      unfold polyD cookbook.lowPass_real; ring
    rw [this]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hv (by positivity))

/-! ## The all-pass -/

/-- **The all-pass's `P` is identically zero**: for `(1, -1/q, 1)/(1, 1/q, 1)`, `P(u) = 0` for
every `u` and every `q`. -/
theorem allPass_statPoly_eq_zero (q u : ℝ) : statPoly (cookbook.allPass_real q) u = 0 := by
  unfold statPoly statP2_real statP1_real statP0_real cookbook.allPass_real
  ring

end conjure_dsp_lib.analog

end
