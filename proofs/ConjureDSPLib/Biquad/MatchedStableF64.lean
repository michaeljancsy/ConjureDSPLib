module

public import ConjureDSPLib.Biquad.MatchedStable
public import ConjureDSPLib.Biquad.MatchedF64
public import ConjureDSPLib.OutputStage.BridgeF64
public import ConjureDSPLib.Special.AgmF64

/-!
# The magnitude-matched biquads in f64: the stored coefficients are stable

About the `CoeffsF64::matched_*` functions (`src/biquad/matched.rs`), with the values that rounding
leaves in the coefficients, whatever libm's functions return. This file proves:

1. `matched.keep_stable_stable`: for every `a1` and `a2`, infinities included, if neither result of
   the private helper `keep_stable` is NaN, both are finite, `0 ≤ a2 < 1` and `|a1| < 1 + a2`.
   Helpers: `matchedKeepA2_f64_mem`, `matched_clamp_f64_mem`, `matchedKeep_f64_mem`.
2. `CoeffsF64.matched_low_pass_stable`, `CoeffsF64.matched_high_pass_stable`,
   `CoeffsF64.matched_band_pass_stable`, `CoeffsF64.matched_peak_stable`,
   `CoeffsF64.matched_low_pass_simple_stable`, `CoeffsF64.matched_high_pass_simple_stable`,
   `CoeffsF64.matched_band_pass_simple_stable`: for all arguments, if the design's `a1` and `a2`
   are not NaN, they are finite, `|a2| < 1` and `|a1| < 1 + a2`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.complex (one_f64 zero_f64 one_isFinite_f64 zero_isFinite_f64 real_f64_one
  real_f64_zero unpack_one_f64 unpack_zero_f64)
open conjure_dsp_lib.special (lt_iff_real_f64 isFinite_eps_f64 real_eps_f64)
open conjure_dsp_lib.clip (le_iff_unpack_f64)
open conjure_dsp_lib.compressor (lt_iff_unpack_f64)
open conjure_dsp_lib.output_stage (float_cases_f64 le_iff_real_f64)

namespace conjure_dsp_lib.biquad

/-- The largest `a2` that `keep_stable` returns, `1.0 - 0.5 * f64::EPSILON`, is finite with value
`1 - 2^-53`. -/
theorem matched_top_f64 : (1 - 0.5 * core.f64.F64.EPSILON : Float).isFinite = true ∧
    real_f64 (1 - 0.5 * core.f64.F64.EPSILON) = 1 - 2 ^ (-53 : ℤ) := by
  refine ⟨by decide, ?_⟩
  rw [special.real_f64_of_unpack (m := 2 ^ 53 - 1) (e := -53) (h := by norm_num) rfl]
  norm_num

/-- Kept `a2`: finite with value in `[0, 1 - 2^-53]`, unless it is NaN. -/
theorem matchedKeepA2_f64_mem (a2 : Float) (hn : (matchedKeepA2_f64 a2).isNaN = false) :
    (matchedKeepA2_f64 a2).isFinite = true ∧ 0 ≤ real_f64 (matchedKeepA2_f64 a2) ∧
      real_f64 (matchedKeepA2_f64 a2) ≤ 1 - 2 ^ (-53 : ℤ) := by
  obtain ⟨tf, tr⟩ := matched_top_f64
  have hu : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  unfold matchedKeepA2_f64 at hn ⊢
  split_ifs at hn ⊢ with h1 h2
  · exact ⟨tf, by rw [tr]; linarith, tr.le⟩
  · exact ⟨zero_isFinite_f64, real_f64_zero.ge, by
      change real_f64 zero_f64 ≤ _; rw [real_f64_zero]; linarith⟩
  · change ¬ one_f64 ≤ a2 at h1
    change ¬ a2 < zero_f64 at h2
    have hf : a2.isFinite = true := by
      rcases float_cases_f64 a2 with h | h | h | h
      · exact h
      · rw [h] at hn; exact absurd hn (by decide)
      · exact absurd (by rw [le_iff_unpack_f64, h, unpack_one_f64]; rfl) h1
      · exact absurd (by rw [lt_iff_unpack_f64, h, unpack_zero_f64]; rfl) h2
    rw [le_iff_real_f64 _ _ one_isFinite_f64 hf, real_f64_one, not_le] at h1
    rw [lt_iff_real_f64 _ _ hf zero_isFinite_f64, real_f64_zero, not_lt] at h2
    exact ⟨hf, h2, special.le_of_lt_one_f64 a2 hf h1⟩

/-- A finite number is above `-∞` and below `+∞`. -/
theorem matched_lt_infinity_f64 (x y : Float) (hy : y.isFinite = true) :
    (x.toModel.unpack = .infinity .positive → y < x) ∧
      (x.toModel.unpack = .infinity .negative → x < y) := by
  have hy' := compressor.isFinite_unpack_f64 y hy
  constructor <;> intro h <;> rw [lt_iff_unpack_f64, h] <;> revert hy' <;>
    rcases y.toModel.unpack with s | _ | s | ⟨s, m, e, hm⟩ <;> try cases s
  all_goals first | (intro; rfl) | (intro hy'; exact absurd hy' (by decide))

/-- `x` kept in `[-c, c]`, for a finite `c ≥ 0`: finite with value in that range, unless it is
NaN. -/
theorem matched_clamp_f64_mem (x c : Float) (hc : c.isFinite = true)
    (hn : (if x < -c then -c else if x > c then c else x).isNaN = false)
    (h0 : 0 ≤ real_f64 c) :
    (if x < -c then -c else if x > c then c else x).isFinite = true ∧
      |real_f64 (if x < -c then -c else if x > c then c else x)| ≤ real_f64 c := by
  have hc' := isFinite_neg_f64 c hc
  split_ifs at hn ⊢ with h1 h2
  · exact ⟨hc', by rw [real_neg_f64 c hc, abs_neg, abs_of_nonneg h0]⟩
  · exact ⟨hc, (abs_of_nonneg h0).le⟩
  · have hf : x.isFinite = true := by
      rcases float_cases_f64 x with h | h | h | h
      · exact h
      · rw [h] at hn; exact absurd hn (by decide)
      · exact absurd ((matched_lt_infinity_f64 x c hc).1 h) h2
      · exact absurd ((matched_lt_infinity_f64 x (-c) hc').2 h) h1
    rw [lt_iff_real_f64 _ _ hf hc', real_neg_f64 c hc, not_lt] at h1
    rw [gt_iff_lt, lt_iff_real_f64 _ _ hc hf, not_lt] at h2
    exact ⟨hf, abs_le.mpr ⟨h1, h2⟩⟩

/-- **The kept coefficients are stable**: unless one of them is NaN, both are finite,
`0 ≤ a2 < 1` and `|a1| < 1 + a2`. -/
theorem matchedKeep_f64_mem (a1 a2 : Float) (h2 : (matchedKeepA2_f64 a2).isNaN = false)
    (h1 : (matchedKeepA1_f64 a1 (matchedKeepA2_f64 a2)).isNaN = false) :
    (matchedKeepA1_f64 a1 (matchedKeepA2_f64 a2)).isFinite = true ∧
      (matchedKeepA2_f64 a2).isFinite = true ∧ 0 ≤ real_f64 (matchedKeepA2_f64 a2) ∧
      real_f64 (matchedKeepA2_f64 a2) < 1 ∧
      |real_f64 (matchedKeepA1_f64 a1 (matchedKeepA2_f64 a2))| <
        1 + real_f64 (matchedKeepA2_f64 a2) := by
  obtain ⟨hf, hv0, hv1⟩ := matchedKeepA2_f64_mem a2 h2
  generalize matchedKeepA2_f64 a2 = b at *
  obtain ⟨p1, p2, p3, p4, p5⟩ := matched_limit_real FloatFormat.binary64 (real_f64 b) hv0 hv1
    (by decide)
  rw [show -(FloatFormat.binary64.fracWidth : ℤ) = -52 by decide] at p3 p4 p5
  have hM : (2 : ℝ) ≤ maxFinite_f64 := by
    have h := maxFinite_f64_ge
    have h' : (1 : ℝ) ≤ 2 ^ 1020 := one_le_pow₀ one_le_two
    generalize (2 : ℝ) ^ 1020 = t at h h'
    linarith
  have hu : (0 : ℝ) < 2 ^ (-53 : ℤ) := by positivity
  have hu' : (0 : ℝ) < 2 ^ (-52 : ℤ) := by positivity
  -- `1 + a2`
  have sf : (one_f64 + b).isFinite = true := isFinite_add_f64 _ _ one_isFinite_f64 hf (by
    rw [real_f64_one, abs_of_nonneg (by linarith)]; linarith)
  have sr := real_add_f64 _ _ one_isFinite_f64 hf sf
  rw [real_f64_one] at sr
  -- the limit `(1 + a2) - 2^-52`
  have lf : (one_f64 + b - core.f64.F64.EPSILON).isFinite = true :=
    isFinite_sub_f64 _ _ sf isFinite_eps_f64 (by
      rw [sr, real_eps_f64, abs_of_nonneg p4]; linarith)
  have lr := real_sub_f64 _ _ sf isFinite_eps_f64 lf
  rw [sr, real_eps_f64, p3] at lr
  obtain ⟨cf, cr⟩ := matched_clamp_f64_mem a1 _ lf h1 (by rw [lr]; exact p4)
  refine ⟨cf, hf, hv0, by linarith, lt_of_le_of_lt cr ?_⟩
  rw [lr]; exact p5

/-- `matchedKeep_f64_mem` for the function: for every `a1` and `a2`. -/
theorem matched.keep_stable_stable (a1 a2 b1 b2 : Float)
    (h : matched.keep_stable a1 a2 = ok (b1, b2)) (h1 : b1.isNaN = false)
    (h2 : b2.isNaN = false) :
    b1.isFinite = true ∧ b2.isFinite = true ∧ 0 ≤ real_f64 b2 ∧ real_f64 b2 < 1 ∧
      |real_f64 b1| < 1 + real_f64 b2 := by
  rw [matched.keep_stable_eq] at h
  rw [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact matchedKeep_f64_mem a1 a2 h2 h1

/-- The `a1` and `a2` of `poles` are finite and stable, unless one of them is NaN. -/
theorem matchedPoles_f64_stable (w0 zeta : Float) (h1 : (matchedA1_f64 w0 zeta).isNaN = false)
    (h2 : (matchedA2_f64 w0 zeta).isNaN = false) :
    (matchedA1_f64 w0 zeta).isFinite = true ∧ (matchedA2_f64 w0 zeta).isFinite = true ∧
      |real_f64 (matchedA2_f64 w0 zeta)| < 1 ∧
      |real_f64 (matchedA1_f64 w0 zeta)| < 1 + real_f64 (matchedA2_f64 w0 zeta) := by
  obtain ⟨f1, f2, v0, v1, v2⟩ := matchedKeep_f64_mem _ _ h2 h1
  exact ⟨f1, f2, abs_lt.mpr ⟨by change -1 < real_f64 (matchedKeepA2_f64 _); linarith, v1⟩, v2⟩

/-- **Stable low-pass.** For all arguments, if the stored `a1` and `a2` are not NaN, they are
finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF64.matched_low_pass_stable (freq_hz sample_rate_hz q : Float) (c : CoeffsF64)
    (h : matched.CoeffsF64.matched_low_pass freq_hz sample_rate_hz q = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f64 c.a2| < 1 ∧
      |real_f64 c.a1| < 1 + real_f64 c.a2 := by
  rw [CoeffsF64.matched_low_pass_eq, ok.injEq] at h
  subst h
  exact matchedPoles_f64_stable _ _ h1 h2

/-- **Stable high-pass.** For all arguments, if the stored `a1` and `a2` are not NaN, they are
finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF64.matched_high_pass_stable (freq_hz sample_rate_hz q : Float) (c : CoeffsF64)
    (h : matched.CoeffsF64.matched_high_pass freq_hz sample_rate_hz q = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f64 c.a2| < 1 ∧
      |real_f64 c.a1| < 1 + real_f64 c.a2 := by
  rw [CoeffsF64.matched_high_pass_eq, ok.injEq] at h
  subst h
  exact matchedPoles_f64_stable _ _ h1 h2

/-- **Stable band-pass.** For all arguments, if the stored `a1` and `a2` are not NaN, they are
finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF64.matched_band_pass_stable (freq_hz sample_rate_hz q : Float) (c : CoeffsF64)
    (h : matched.CoeffsF64.matched_band_pass freq_hz sample_rate_hz q = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f64 c.a2| < 1 ∧
      |real_f64 c.a1| < 1 + real_f64 c.a2 := by
  rw [CoeffsF64.matched_band_pass_eq, ok.injEq] at h
  subst h
  exact matchedPoles_f64_stable _ _ h1 h2

/-- **Stable peaking EQ.** For all arguments, if the stored `a1` and `a2` are not NaN, they are
finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF64.matched_peak_stable (freq_hz sample_rate_hz q gain_db : Float) (c : CoeffsF64)
    (h : matched.CoeffsF64.matched_peak freq_hz sample_rate_hz q gain_db = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f64 c.a2| < 1 ∧
      |real_f64 c.a1| < 1 + real_f64 c.a2 := by
  rw [CoeffsF64.matched_peak_eq, ok.injEq] at h
  subst h
  exact matchedPoles_f64_stable _ _ h1 h2

/-- **Stable simpler low-pass.** For all arguments, if the stored `a1` and `a2` are not NaN, they are
finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF64.matched_low_pass_simple_stable (freq_hz sample_rate_hz q : Float) (c : CoeffsF64)
    (h : matched.CoeffsF64.matched_low_pass_simple freq_hz sample_rate_hz q = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f64 c.a2| < 1 ∧
      |real_f64 c.a1| < 1 + real_f64 c.a2 := by
  rw [CoeffsF64.matched_low_pass_simple_eq, ok.injEq] at h
  subst h
  exact matchedPoles_f64_stable _ _ h1 h2

/-- **Stable simpler high-pass.** For all arguments, if the stored `a1` and `a2` are not NaN, they are
finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF64.matched_high_pass_simple_stable (freq_hz sample_rate_hz q : Float) (c : CoeffsF64)
    (h : matched.CoeffsF64.matched_high_pass_simple freq_hz sample_rate_hz q = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f64 c.a2| < 1 ∧
      |real_f64 c.a1| < 1 + real_f64 c.a2 := by
  rw [CoeffsF64.matched_high_pass_simple_eq, ok.injEq] at h
  subst h
  exact matchedPoles_f64_stable _ _ h1 h2

/-- **Stable simpler band-pass.** For all arguments, if the stored `a1` and `a2` are not NaN, they are
finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF64.matched_band_pass_simple_stable (freq_hz sample_rate_hz q : Float) (c : CoeffsF64)
    (h : matched.CoeffsF64.matched_band_pass_simple freq_hz sample_rate_hz q = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f64 c.a2| < 1 ∧
      |real_f64 c.a1| < 1 + real_f64 c.a2 := by
  rw [CoeffsF64.matched_band_pass_simple_eq, ok.injEq] at h
  subst h
  exact matchedPoles_f64_stable _ _ h1 h2

end conjure_dsp_lib.biquad

end
