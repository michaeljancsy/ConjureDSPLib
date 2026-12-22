module

public import ConjureDSPLib.Analog.TransformExact
public import ConjureDSPLib.Analog.CookbookExact
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Band edges and bandwidth on real numbers

The formulas of `src/analog/band.rs` with every operation exact, with Mathlib's `Real.sqrt`,
`Real.arsinh`, `Real.sinh`, `Real.log` and `Real.logb`. With `k = √(1 + h²) + h` and
`h = 1/(2q)` (`bandRatio_real q`) and the edges `(w1, w2) = (w0/k, w0·k)` (`bandEdges_real w0 q`),
this file proves:

1. `bandRatio_real_eq_exp`, `bandRatio_real_pos`, `one_lt_bandRatio_real`,
   `bandRatio_real_sub_inv`: `k = e^(arsinh(1/(2q)))` and `k > 0` for every `q`, `k > 1` for
   `q > 0`, and `k - 1/k = 1/q` for every `q`.
2. `bandEdges_real_lt`, `bandEdges_real_mul`, `bandEdges_real_sub`: `0 < w1 < w0 < w2` for
   `w0 > 0` and `q > 0`; `w1·w2 = w0²` and `w2 - w1 = w0/q` for every `w0` and `q`.
3. `bandEdges_real_octaves`, `octavesFromQ_real_cookbook`: `log2(w2/w1) = (2/ln 2)·arsinh(1/(2q))`
   (`octavesFromQ_real q`) for `w0 ≠ 0`, and `1/q = 2·sinh((ln 2/2)·octavesFromQ_real q)`.
4. `qFromOctaves_octavesFromQ_real`, `octavesFromQ_qFromOctaves_real`: the two conversions
   between `q` and octaves undo each other, for every real argument (Lean's division by zero gives
   zero, so at 0 this says nothing useful).
5. `qFromEdges_bandEdges_real`, `bandEdges_qFromEdges_real`: the center and `q` from the edges of
   `(w0, q)` are `(w0, q)`, for `w0 > 0` and `q > 0`; and the edges from the center and `q` of
   `(w1, w2)` are `(w1, w2)`, for `0 < w1 < w2`.
6. `bandEdges_real_proto`, `bpFirst_real_at_edges`, `bpSecond_real_at_edges`: for `w0 > 0` and
   `q > 0`, `q·(ω/w0 - w0/ω)` is `-1` at `w1` and `1` at `w2`; so the band-pass sections with
   center `w0` and quality factor `q` of a prototype section `H_in` give `H_in(-j)` at `w1` and
   `H_in(j)` at `w2`.
7. `cookbook.bandEdges_one_sq`, `cookbook.bandPassPeak_real_at_edges`,
   `cookbook.bandPassSkirt_real_at_edges`, `cookbook.notch_real_at_edges`,
   `cookbook.peaking_real_at_edges`, `cookbook.peaking_real_db_at_edges`: at either edge of
   `w0 = 1`, `q > 0`, each of the Cookbook's band-passes has half its `|H|²` at `ω = 1`, the notch
   has `|H|² = 1/2`, and the peaking EQ has `|H|² = a²` (for `a > 0`), half in decibels of its
   level at `ω = 1`.
8. `bandRatio_error`, `edge_low_error`, `edge_high_error`: the rounding-error argument shared by
   both precisions, with one rounding modeled as `|x̂ - x| ≤ u·|x| + η`, for `0 ≤ u ≤ 2^-20` and
   `η ≤ u²`: the computed `k` is within `5u·k` of `k`, and an edge computed from it within
   `7u·w + η` of the exact edge `w`.
-/

@[expose] public section

namespace conjure_dsp_lib.analog

/-! ## The formulas -/

/-- `k = √(1 + h·h) + h` with `h = 1/(2q)`, the ratio `ω₂/ω₀ = ω₀/ω₁`. -/
noncomputable def bandRatio_real (q : ℝ) : ℝ :=
  Real.sqrt (1 + 1 / (2 * q) * (1 / (2 * q))) + 1 / (2 * q)

/-- The edges `(w0/k, w0·k)` with `k = bandRatio_real q`. -/
noncomputable def bandEdges_real (w0 q : ℝ) : ℝ × ℝ :=
  (w0 / bandRatio_real q, w0 * bandRatio_real q)

/-- The center `w0 = √w1·√w2` and quality factor `w0/(w2 - w1)`. -/
noncomputable def qFromEdges_real (w1 w2 : ℝ) : ℝ × ℝ :=
  (Real.sqrt w1 * Real.sqrt w2, Real.sqrt w1 * Real.sqrt w2 / (w2 - w1))

/-- The bandwidth in octaves, `(2/ln 2)·arsinh(1/(2q))`. -/
noncomputable def octavesFromQ_real (q : ℝ) : ℝ :=
  2 / Real.log 2 * Real.arsinh (1 / (2 * q))

/-- The quality factor of a band `bw` octaves wide, `1/(2·sinh((ln 2/2)·bw))`. -/
noncomputable def qFromOctaves_real (bw : ℝ) : ℝ :=
  1 / (2 * Real.sinh (Real.log 2 / 2 * bw))

/-! ## The ratio `k` -/

/-- **`k = e^(arsinh(1/(2q)))`**, for every `q`. -/
theorem bandRatio_real_eq_exp (q : ℝ) :
    bandRatio_real q = Real.exp (Real.arsinh (1 / (2 * q))) := by
  rw [Real.exp_arsinh, bandRatio_real, pow_two, add_comm]

/-- `k > 0`, for every `q`. -/
theorem bandRatio_real_pos (q : ℝ) : 0 < bandRatio_real q := by
  rw [bandRatio_real_eq_exp]; exact Real.exp_pos _

/-- `k > 1` for `q > 0`. -/
theorem one_lt_bandRatio_real {q : ℝ} (hq : 0 < q) : 1 < bandRatio_real q := by
  rw [bandRatio_real_eq_exp, Real.one_lt_exp_iff, Real.arsinh_pos_iff]
  positivity

/-- `k - 1/k = 1/q`, for every `q`. -/
theorem bandRatio_real_sub_inv (q : ℝ) : bandRatio_real q - (bandRatio_real q)⁻¹ = 1 / q := by
  have h := Real.sinh_arsinh (1 / (2 * q))
  rw [Real.sinh_eq, Real.exp_neg, ← bandRatio_real_eq_exp] at h
  have e : 1 / q = 2 * (1 / (2 * q)) := by ring
  rw [e]; linarith

/-! ## The edges -/

/-- **The edges surround the center**: `0 < w1 < w0 < w2` for `w0 > 0` and `q > 0`. -/
theorem bandEdges_real_lt {w0 q : ℝ} (hw : 0 < w0) (hq : 0 < q) :
    0 < (bandEdges_real w0 q).1 ∧ (bandEdges_real w0 q).1 < w0 ∧ w0 < (bandEdges_real w0 q).2 := by
  have hk := one_lt_bandRatio_real hq
  exact ⟨div_pos hw (bandRatio_real_pos q), div_lt_self hw hk, lt_mul_of_one_lt_right hw hk⟩

/-- **The center is the geometric mean of the edges**: `w1·w2 = w0²`, for every `w0` and `q`. -/
theorem bandEdges_real_mul (w0 q : ℝ) :
    (bandEdges_real w0 q).1 * (bandEdges_real w0 q).2 = w0 ^ 2 := by
  have hk := (bandRatio_real_pos q).ne'
  simp only [bandEdges_real]
  field_simp

/-- **The edges differ by `w0/q`**, for every `w0` and `q`. -/
theorem bandEdges_real_sub (w0 q : ℝ) :
    (bandEdges_real w0 q).2 - (bandEdges_real w0 q).1 = w0 / q := by
  have h := bandRatio_real_sub_inv q
  simp only [bandEdges_real]
  rw [div_eq_mul_inv, ← mul_sub, h, mul_one_div]

/-! ## Octaves -/

/-- **The bandwidth in octaves**: `log2(w2/w1) = (2/ln 2)·arsinh(1/(2q))`, for `w0 ≠ 0` and
every `q`. -/
theorem bandEdges_real_octaves {w0 : ℝ} (hw : w0 ≠ 0) (q : ℝ) :
    Real.logb 2 ((bandEdges_real w0 q).2 / (bandEdges_real w0 q).1) = octavesFromQ_real q := by
  have hk := (bandRatio_real_pos q).ne'
  have e : (bandEdges_real w0 q).2 / (bandEdges_real w0 q).1 = bandRatio_real q ^ 2 := by
    simp only [bandEdges_real]
    field_simp
  rw [e, Real.logb, Real.log_pow, bandRatio_real_eq_exp, Real.log_exp, octavesFromQ_real]
  push_cast
  ring

/-- `(ln 2/2)·BW = arsinh(1/(2q))` for `BW = octavesFromQ_real q`. -/
theorem half_log_two_mul_octaves (q : ℝ) :
    Real.log 2 / 2 * octavesFromQ_real q = Real.arsinh (1 / (2 * q)) := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold octavesFromQ_real
  field_simp

/-- **The Cookbook's relation**: `1/q = 2·sinh((ln 2/2)·BW)` for `BW = octavesFromQ_real q`, for
every `q`. -/
theorem octavesFromQ_real_cookbook (q : ℝ) :
    1 / q = 2 * Real.sinh (Real.log 2 / 2 * octavesFromQ_real q) := by
  rw [half_log_two_mul_octaves, Real.sinh_arsinh]
  ring

/-- **Octaves and back**: `q` from the bandwidth in octaves of `q` is `q`. -/
theorem qFromOctaves_octavesFromQ_real (q : ℝ) :
    qFromOctaves_real (octavesFromQ_real q) = q := by
  rw [qFromOctaves_real, ← octavesFromQ_real_cookbook, one_div_one_div]

/-- **`q` and back**: the bandwidth in octaves of the `q` of `bw` octaves is `bw`. -/
theorem octavesFromQ_qFromOctaves_real (bw : ℝ) :
    octavesFromQ_real (qFromOctaves_real bw) = bw := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have e : 1 / (2 * qFromOctaves_real bw) = Real.sinh (Real.log 2 / 2 * bw) := by
    unfold qFromOctaves_real
    rw [mul_one_div, ← div_div, div_self (two_ne_zero), one_div_one_div]
  rw [octavesFromQ_real, e, Real.arsinh_sinh]
  field_simp

/-! ## From the edges -/

/-- `√w1·√w2 = w0` when `w1·w2 = w0²` with `w1 ≥ 0` and `w0 ≥ 0`. -/
theorem sqrt_mul_sqrt_of_mul_eq_sq {w1 w2 w0 : ℝ} (h1 : 0 ≤ w1) (h0 : 0 ≤ w0)
    (h : w1 * w2 = w0 ^ 2) : Real.sqrt w1 * Real.sqrt w2 = w0 := by
  rw [← Real.sqrt_mul h1, h, Real.sqrt_sq h0]

/-- **Edges and back**: for `w0 > 0` and `q > 0`, the center and quality factor of the edges of
`(w0, q)` are `(w0, q)`. -/
theorem qFromEdges_bandEdges_real {w0 q : ℝ} (hw : 0 < w0) (hq : 0 < q) :
    qFromEdges_real (bandEdges_real w0 q).1 (bandEdges_real w0 q).2 = (w0, q) := by
  have e := sqrt_mul_sqrt_of_mul_eq_sq (bandEdges_real_lt hw hq).1.le hw.le
    (bandEdges_real_mul w0 q)
  rw [qFromEdges_real, e, bandEdges_real_sub, div_div_cancel₀ hw.ne']

/-- **Center and `q` and back**: for `0 < w1 < w2`, the edges of the center and quality factor of
`(w1, w2)` are `(w1, w2)`. -/
theorem bandEdges_qFromEdges_real {w1 w2 : ℝ} (h1 : 0 < w1) (h2 : w1 < w2) :
    bandEdges_real (qFromEdges_real w1 w2).1 (qFromEdges_real w1 w2).2 = (w1, w2) := by
  have hw2 : 0 < w2 := h1.trans h2
  obtain ⟨a, ha, rfl⟩ : ∃ a : ℝ, 0 < a ∧ w1 = a ^ 2 :=
    ⟨Real.sqrt w1, Real.sqrt_pos.2 h1, (Real.sq_sqrt h1.le).symm⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 < b ∧ w2 = b ^ 2 :=
    ⟨Real.sqrt w2, Real.sqrt_pos.2 hw2, (Real.sq_sqrt hw2.le).symm⟩
  have hd : 0 < b ^ 2 - a ^ 2 := by linarith
  -- `h = (b² - a²)/(2ab)`, so `1 + h² = ((a² + b²)/(2ab))²` and `k = b/a`.
  have hk : bandRatio_real (a * b / (b ^ 2 - a ^ 2)) = b / a := by
    have hh : 1 / (2 * (a * b / (b ^ 2 - a ^ 2))) = (b ^ 2 - a ^ 2) / (2 * (a * b)) := by
      field_simp
    have hs : 1 + (b ^ 2 - a ^ 2) / (2 * (a * b)) * ((b ^ 2 - a ^ 2) / (2 * (a * b))) =
        ((a ^ 2 + b ^ 2) / (2 * (a * b))) ^ 2 := by
      field_simp
      ring
    rw [bandRatio_real, hh, hs, Real.sqrt_sq (by positivity)]
    field_simp
    ring
  simp only [qFromEdges_real, bandEdges_real, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, hk]
  refine Prod.ext ?_ ?_ <;> simp only <;> field_simp

/-! ## The band-pass transform at the edges -/

/-- **The band-pass substitution at the edges**: for `w0 > 0` and `q > 0`, `q·(ω/w0 - w0/ω)` is
`-1` at `ω = w1` and `1` at `ω = w2`. -/
theorem bandEdges_real_proto {w0 q : ℝ} (hw : 0 < w0) (hq : 0 < q) :
    q * ((bandEdges_real w0 q).1 / w0 - w0 / (bandEdges_real w0 q).1) = -1 ∧
      q * ((bandEdges_real w0 q).2 / w0 - w0 / (bandEdges_real w0 q).2) = 1 := by
  have hk := (bandRatio_real_pos q).ne'
  have h := bandRatio_real_sub_inv q
  have hqk : q * (bandRatio_real q - (bandRatio_real q)⁻¹) = 1 := by
    rw [h, mul_one_div_cancel hq.ne']
  have e1 : (bandEdges_real w0 q).1 / w0 - w0 / (bandEdges_real w0 q).1 =
      -(bandRatio_real q - (bandRatio_real q)⁻¹) := by
    simp only [bandEdges_real]
    field_simp
    ring
  have e2 : (bandEdges_real w0 q).2 / w0 - w0 / (bandEdges_real w0 q).2 =
      bandRatio_real q - (bandRatio_real q)⁻¹ := by
    simp only [bandEdges_real]
    field_simp
  rw [e1, e2, mul_neg, hqk]
  exact ⟨rfl, rfl⟩

/-- **The band-pass of a first-order section at the edges**: for `n2 = d2 = 0`, `w0 > 0` and
`q > 0`, it is `H_in(-j)` at `s = j·w1` and `H_in(j)` at `s = j·w2`. -/
theorem bpFirst_real_at_edges (s : SectionReal) (h : s.n2 = 0 ∧ s.d2 = 0) {w0 q : ℝ}
    (hw : 0 < w0) (hq : 0 < q) :
    transfer_real (bpFirst_real s w0 (w0 / q)) ((bandEdges_real w0 q).1 * Complex.I) =
        transfer_real s (-Complex.I) ∧
      transfer_real (bpFirst_real s w0 (w0 / q)) ((bandEdges_real w0 q).2 * Complex.I) =
        transfer_real s Complex.I := by
  obtain ⟨h1, h2, h3⟩ := bandEdges_real_lt hw hq
  obtain ⟨e1, e2⟩ := bandEdges_real_proto hw hq
  rw [bpFirst_real_axis s h h1.ne' hw.ne' hq.ne', bpFirst_real_axis s h (hw.trans h3).ne' hw.ne'
    hq.ne', e1, e2]
  simp

/-- **The band-pass of a second-order section at the edges**: for `d2 ≠ 0`, `w0 > 0`, `q > 0` and
exact roots (as in `bpSecond_real_axis`), the product of the two sections is `H_in(-j)` at
`s = j·w1` and `H_in(j)` at `s = j·w2`. -/
theorem bpSecond_real_at_edges (s : SectionReal) (hd2 : s.d2 ≠ 0) {w0 q : ℝ} (hw : 0 < w0)
    (hq : 0 < q) {den num : BpRoots} (hden : den.IsExact s.d2 s.d1 s.d0 (w0 / q) (w0 * w0))
    (hnum : s.n2 ≠ 0 → num.IsExact s.n2 s.n1 s.n0 (w0 / q) (w0 * w0)) :
    transfer_real (bpSecond_real s (w0 / q) (w0 * w0) den num).1
          ((bandEdges_real w0 q).1 * Complex.I) *
        transfer_real (bpSecond_real s (w0 / q) (w0 * w0) den num).2
          ((bandEdges_real w0 q).1 * Complex.I) = transfer_real s (-Complex.I) ∧
      transfer_real (bpSecond_real s (w0 / q) (w0 * w0) den num).1
          ((bandEdges_real w0 q).2 * Complex.I) *
        transfer_real (bpSecond_real s (w0 / q) (w0 * w0) den num).2
          ((bandEdges_real w0 q).2 * Complex.I) = transfer_real s Complex.I := by
  obtain ⟨h1, h2, h3⟩ := bandEdges_real_lt hw hq
  obtain ⟨e1, e2⟩ := bandEdges_real_proto hw hq
  rw [bpSecond_real_axis s hd2 h1.ne' hw.ne' hq.ne' hden hnum,
    bpSecond_real_axis s hd2 (hw.trans h3).ne' hw.ne' hq.ne' hden hnum, e1, e2]
  simp

/-! ## The Cookbook's sections at the edges -/

namespace cookbook

/-- At either edge `ω` of `w0 = 1`, `q > 0`: `ω > 0` and `(1 - ω²)² = ω²/q²`. -/
theorem bandEdges_one_sq {q w : ℝ} (hq : 0 < q)
    (hw : w = (bandEdges_real 1 q).1 ∨ w = (bandEdges_real 1 q).2) :
    0 < w ∧ (1 - w ^ 2) ^ 2 = w ^ 2 / q ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := bandEdges_real_lt one_pos hq
  obtain ⟨e1, e2⟩ := bandEdges_real_proto one_pos hq
  rcases hw with rfl | rfl
  · generalize (bandEdges_real 1 q).1 = w at *
    refine ⟨h1, ?_⟩
    have : q * (1 - w ^ 2) = w := by field_simp at e1; linarith
    rw [eq_div_iff (by positivity), ← mul_pow, mul_comm, this]
  · generalize (bandEdges_real 1 q).2 = w at *
    have h0 : 0 < w := one_pos.trans h3
    refine ⟨h0, ?_⟩
    have : q * (1 - w ^ 2) = -w := by field_simp at e2; linarith
    rw [eq_div_iff (by positivity), ← mul_pow, mul_comm, this, neg_sq]

/-- **The 0 dB band-pass has half its center power at the edges**: for `q > 0`,
`|H(jω)|² = |H(j)|²/2` at either edge of `w0 = 1`. -/
theorem bandPassPeak_real_at_edges {q w : ℝ} (hq : 0 < q)
    (hw : w = (bandEdges_real 1 q).1 ∨ w = (bandEdges_real 1 q).2) :
    Complex.normSq (transfer_real (bandPassPeak_real q) (w * Complex.I)) =
      Complex.normSq (transfer_real (bandPassPeak_real q) Complex.I) / 2 := by
  obtain ⟨h0, h⟩ := bandEdges_one_sq hq hw
  rw [normSq_transfer_real_axis, normSq_transfer_real_at_j]
  simp only [bandPassPeak_real]
  rw [one_mul, h]
  field_simp
  ring

/-- **The band-pass with constant skirt gain has half its center power at the edges**: for
`q > 0`, `|H(jω)|² = |H(j)|²/2` at either edge of `w0 = 1`. -/
theorem bandPassSkirt_real_at_edges {q w : ℝ} (hq : 0 < q)
    (hw : w = (bandEdges_real 1 q).1 ∨ w = (bandEdges_real 1 q).2) :
    Complex.normSq (transfer_real (bandPassSkirt_real q) (w * Complex.I)) =
      Complex.normSq (transfer_real (bandPassSkirt_real q) Complex.I) / 2 := by
  obtain ⟨h0, h⟩ := bandEdges_one_sq hq hw
  rw [normSq_transfer_real_axis, normSq_transfer_real_at_j]
  simp only [bandPassSkirt_real]
  rw [one_mul (w ^ 2), h]
  field_simp
  ring

/-- **The notch has power 1/2 at the edges**: for `q > 0`, `|H(jω)|² = 1/2` at either edge of
`w0 = 1`. -/
theorem notch_real_at_edges {q w : ℝ} (hq : 0 < q)
    (hw : w = (bandEdges_real 1 q).1 ∨ w = (bandEdges_real 1 q).2) :
    Complex.normSq (transfer_real (notch_real q) (w * Complex.I)) = 1 / 2 := by
  obtain ⟨h0, h⟩ := bandEdges_one_sq hq hw
  rw [normSq_transfer_real_axis]
  simp only [notch_real]
  rw [one_mul, h]
  field_simp
  ring

/-- **The peaking EQ has `|H|² = a²` at the edges**: for `q > 0` and `a > 0`, at either edge of
`w0 = 1`. -/
theorem peaking_real_at_edges {q a w : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hw : w = (bandEdges_real 1 q).1 ∨ w = (bandEdges_real 1 q).2) :
    Complex.normSq (transfer_real (peaking_real q a) (w * Complex.I)) = a ^ 2 := by
  obtain ⟨h0, h⟩ := bandEdges_one_sq hq hw
  rw [normSq_transfer_real_axis]
  simp only [peaking_real]
  rw [one_mul, h]
  field_simp
  ring

/-- **The peaking EQ's edges are its half-gain points in decibels**: for `q > 0` and `a > 0`,
`10·log10(|H|²)` at either edge of `w0 = 1` is half its value at `ω = 1`. -/
theorem peaking_real_db_at_edges {q a w : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hw : w = (bandEdges_real 1 q).1 ∨ w = (bandEdges_real 1 q).2) :
    10 * Real.logb 10 (Complex.normSq (transfer_real (peaking_real q a) (w * Complex.I))) =
      10 * Real.logb 10 (Complex.normSq (transfer_real (peaking_real q a) Complex.I)) / 2 := by
  rw [peaking_real_at_edges hq ha hw, peaking_real_normSq_at_j q a hq.ne' ha.ne',
    Real.logb_pow, Real.logb_pow]
  push_cast
  ring

end cookbook

/-! ## Rounding, shared by both precisions -/

/-- The square root halves a relative error: if `t ≥ 0` is within `4.3u·S²` of `S²`, `S > 0`, then
`√t` is within `2.3u·S` of `S`, for `0 ≤ u ≤ 10⁻⁶`. -/
theorem sqrt_error {u S t : ℝ} (hS : 0 < S) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1000000) (ht : 0 ≤ t)
    (h : |t - S * S| ≤ 4.3 * u * (S * S)) : |Real.sqrt t - S| ≤ 2.3 * u * S := by
  have hT0 := Real.sqrt_nonneg t
  have hTT := Real.mul_self_sqrt ht
  generalize Real.sqrt t = T at *
  have hSS := mul_pos hS hS
  have hTS : 0.95 * S ≤ T := by
    have h1 := (abs_le.mp h).1
    have h2 := mul_le_mul_of_nonneg_right hu1 hSS.le
    by_contra hc
    have h3 := mul_self_lt_mul_self hT0 (not_le.1 hc)
    nlinarith
  have e : |T - S| * (T + S) = |t - S * S| := by
    rw [← hTT, show T * T - S * S = (T - S) * (T + S) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ T + S)]
  have h1 : |T - S| * (1.95 * S) ≤ |T - S| * (T + S) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h2 : |T - S| * 1.95 ≤ 4.3 * u * S := by
    refine le_of_mul_le_mul_right ?_ hS
    linarith
  have h3 := mul_nonneg hu hS.le
  linarith

/-- One more rounding: if `x` is within `c·u·M` of `X`, `|X| ≤ M`, `0 ≤ c ≤ 10`, and `y` is `x`
rounded once with an underflow term `η ≤ 10⁻⁶·u·M`, then `y` is within `(c + 1.0001)·u·M` of `X`,
for `0 ≤ u ≤ 10⁻⁶`. -/
theorem round_step {u η c M X x y : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1000000) (hc : 0 ≤ c)
    (hc1 : c ≤ 10) (hX : |X| ≤ M) (hη : η ≤ 1 / 1000000 * (u * M)) (hx : |x - X| ≤ c * (u * M))
    (hy : |y - x| ≤ u * |x| + η) : |y - X| ≤ (c + 1.0001) * (u * M) := by
  have huM : 0 ≤ u * M := mul_nonneg hu ((abs_nonneg X).trans hX)
  have h1 : |x| ≤ M + c * (u * M) := by
    have := abs_sub_abs_le_abs_sub x X
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hu
  have h3 : u * (c * (u * M)) ≤ 1 / 1000000 * (10 * (u * M)) :=
    mul_le_mul hu1 (mul_le_mul_of_nonneg_right hc1 huM) (mul_nonneg hc huM) (by norm_num)
  have h4 := abs_sub_le y x X
  linarith

/-- **The computed `k`**: for `q > 0`, `0 ≤ u ≤ 2^-20` and `η ≤ u²`, if `h` is `1/(2q)`,
`p` is `h·h`, `t` is `1 + p`, `s` is `√t` and `k` is `s + h`, each rounded once, and `t ≥ 0`, then
`k` is within `5u·K` of `K = bandRatio_real q`. -/
theorem bandRatio_error {u η q h p t s k : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (hu1 : u ≤ 2 ^ (-20 : ℤ))
    (hη : η ≤ u ^ 2)
    (hh : |h - 1 / (2 * q)| ≤ u * |1 / (2 * q)| + η) (hp : |p - h * h| ≤ u * |h * h| + η)
    (ht : |t - (1 + p)| ≤ u * |1 + p| + η) (ht0 : 0 ≤ t)
    (hs : |s - Real.sqrt t| ≤ u * |Real.sqrt t| + η) (hk : |k - (s + h)| ≤ u * |s + h| + η) :
    |k - bandRatio_real q| ≤ 5 * u * bandRatio_real q := by
  have hu2 : u ≤ 1 / 1000000 := hu1.trans (by norm_num)
  have hηu : η ≤ 1 / 1000000 * u := by
    have := mul_le_mul_of_nonneg_right hu2 hu
    linarith [pow_two u]
  unfold bandRatio_real
  have hH0 : 0 < 1 / (2 * q) := by positivity
  generalize 1 / (2 * q) = H at *
  have hSS : Real.sqrt (1 + H * H) * Real.sqrt (1 + H * H) = 1 + H * H :=
    Real.mul_self_sqrt (by positivity)
  have hS1 : 1 ≤ Real.sqrt (1 + H * H) := Real.one_le_sqrt.2 (by nlinarith)
  generalize Real.sqrt (1 + H * H) = S at *
  have hS0 : 0 < S := by linarith
  have hHS : H ≤ S := by nlinarith
  have hSS1 : 1 ≤ S * S := by nlinarith
  have huS : u ≤ u * S := le_mul_of_one_le_right hu hS1
  have huSS : u ≤ u * (S * S) := le_mul_of_one_le_right hu hSS1
  have huHS : u * H ≤ u * S := mul_le_mul_of_nonneg_left hHS hu
  have huS1 : u * S ≤ 1 / 1000000 * S := mul_le_mul_of_nonneg_right hu2 hS0.le
  rw [abs_of_pos hH0] at hh
  -- `h` and `h·h`.
  have hhS : |h - H| ≤ 1.001 * (u * S) := by linarith
  have hhabs : |h + H| ≤ 2.001 * S := by
    have h1 := abs_le.mp hhS
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsq : |h * h - H * H| ≤ 2.1 * (u * (S * S)) := by
    rw [show h * h - H * H = (h - H) * (h + H) by ring, abs_mul]
    have h1 := mul_le_mul hhS hhabs (abs_nonneg _) (by positivity)
    have h2 : 0 ≤ u * (S * S) := by positivity
    linarith
  -- `p`, `1 + p` and `t`.
  have hHH : |H * H| ≤ S * S := by
    rw [abs_of_nonneg (mul_self_nonneg H)]; linarith
  have hpH := round_step hu hu2 (by norm_num) (by norm_num) hHH (by linarith) hsq hp
  have hp1 : |(1 + p) - S * S| ≤ (2.1 + 1.0001) * (u * (S * S)) := by
    rwa [show (1 + p) - S * S = p - H * H by rw [hSS]; ring]
  have htS := round_step hu hu2 (by norm_num) (by norm_num)
    (abs_of_nonneg (mul_self_nonneg S)).le (by linarith) hp1 ht
  -- The square root and `s`.
  have hTd := sqrt_error hS0 hu hu2 ht0 (htS.trans (by linarith))
  rw [mul_assoc] at hTd
  have hsS := round_step hu hu2 (by norm_num) (by norm_num) (abs_of_pos hS0).le (by linarith)
    hTd hs
  -- The last sum.
  have hsh : |(s + h) - (S + H)| ≤ 3.5 * (u * (S + H)) := by
    rw [show (s + h) - (S + H) = (s - S) + (h - H) by ring]
    have := abs_add_le (s - S) (h - H)
    have : 0 ≤ u * H := by positivity
    linarith
  have hkK := round_step hu hu2 (by norm_num) (by norm_num) (abs_of_pos (add_pos hS0 hH0)).le
    (by linarith [mul_nonneg hu hH0.le]) hsh hk
  have : 0 ≤ u * (S + H) := by positivity
  linarith

/-- **The computed upper edge**: if `k` is within `5u·K` of `K > 0`, `W ≥ 0`, `0 ≤ u ≤ 2^-20`, and
`x` is `W·k` rounded once, then `x` is within `7u·(W·K) + η` of `W·K`. -/
theorem edge_high_error {u η W K k x : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 2 ^ (-20 : ℤ)) (hW : 0 ≤ W)
    (hK : 0 < K) (hk : |k - K| ≤ 5 * u * K) (hx : |x - W * k| ≤ u * |W * k| + η) :
    |x - W * K| ≤ 7 * u * (W * K) + η := by
  have hu2 : u ≤ 1 / 1000000 := hu1.trans (by norm_num)
  have hd : |W * k - W * K| ≤ 5 * u * (W * K) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hW]
    nlinarith [mul_le_mul_of_nonneg_left hk hW]
  have hWK : 0 ≤ W * K := by positivity
  have ha : |W * k| ≤ (1 + 5 * u) * (W * K) := by
    have : W * k = W * K + (W * k - W * K) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hWK]
    linarith
  have h1 := abs_sub_le x (W * k) (W * K)
  have h2 := mul_le_mul_of_nonneg_left ha hu
  have h3 : u * (u * (W * K)) ≤ 1 / 1000000 * (u * (W * K)) :=
    mul_le_mul_of_nonneg_right hu2 (by positivity)
  nlinarith [mul_nonneg hu hWK]

/-- **The computed lower edge**: if `k` is within `5u·K` of `K > 0`, `W ≥ 0`, `0 ≤ u ≤ 2^-20`, and
`x` is `W/k` rounded once, then `x` is within `7u·(W/K) + η` of `W/K`. -/
theorem edge_low_error {u η W K k x : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 2 ^ (-20 : ℤ)) (hW : 0 ≤ W)
    (hK : 0 < K) (hk : |k - K| ≤ 5 * u * K) (hx : |x - W / k| ≤ u * |W / k| + η) :
    |x - W / K| ≤ 7 * u * (W / K) + η := by
  have hu2 : u ≤ 1 / 1000000 := hu1.trans (by norm_num)
  have hkl : (1 - 5 * u) * K ≤ k := by linarith [(abs_le.mp hk).1]
  have hk0 : 0 < k := lt_of_lt_of_le (mul_pos (by linarith) hK) hkl
  have hWK : 0 ≤ W / K := by positivity
  have hWk : 0 ≤ W / k := by positivity
  have hd : |W / k - W / K| ≤ 5.5 * u * (W / K) := by
    have e : W / k - W / K = W / K * ((K - k) / k) := by field_simp
    rw [e, abs_mul, abs_of_nonneg hWK, abs_div, abs_of_pos hk0, abs_sub_comm]
    have : |k - K| / k ≤ 5.5 * u := by
      rw [div_le_iff₀ hk0]
      have h1 := mul_le_mul_of_nonneg_left hkl hu
      nlinarith [mul_nonneg hu hK.le, mul_le_mul_of_nonneg_right hu2 (mul_nonneg hu hK.le)]
    nlinarith [mul_le_mul_of_nonneg_left this hWK]
  have ha : |W / k| ≤ (1 + 5.5 * u) * (W / K) := by
    have : W / k = W / K + (W / k - W / K) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hWK]
    linarith
  have h1 := abs_sub_le x (W / k) (W / K)
  have h2 := mul_le_mul_of_nonneg_left ha hu
  have h3 : u * (u * (W / K)) ≤ 1 / 1000000 * (u * (W / K)) :=
    mul_le_mul_of_nonneg_right hu2 (by positivity)
  nlinarith [mul_nonneg hu hWK]

end conjure_dsp_lib.analog

end
