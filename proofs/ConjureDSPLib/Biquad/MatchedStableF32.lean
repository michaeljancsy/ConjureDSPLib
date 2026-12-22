module

public import ConjureDSPLib.Biquad.MatchedStable
public import ConjureDSPLib.Biquad.MatchedF32
public import ConjureDSPLib.OutputStage.BridgeF32
public import ConjureDSPLib.Special.AgmF32

/-!
# The magnitude-matched biquads in f32: the stored coefficients are stable

About the `CoeffsF32::matched_*` functions (`src/biquad/matched.rs`), with the values that rounding
leaves in the coefficients, whatever libm's functions return. This file proves:

1. `matched.keep_stable_f32_stable`: for every `a1` and `a2`, infinities included, if neither result
   of the private helper `keep_stable_f32` is NaN, both are finite, `0 ≤ a2 < 1` and
   `|a1| < 1 + a2`.
   Helpers: `matchedKeepA2_f32_mem`, `matched_clamp_f32_mem`, `matchedKeep_f32_mem`.
2. `CoeffsF32.matched_low_pass_stable`, `CoeffsF32.matched_high_pass_stable`,
   `CoeffsF32.matched_band_pass_stable`, `CoeffsF32.matched_peak_stable`,
   `CoeffsF32.matched_low_pass_simple_stable`, `CoeffsF32.matched_high_pass_simple_stable`,
   `CoeffsF32.matched_band_pass_simple_stable`: for all arguments, if the design's `a1` and `a2`
   are not NaN, they are finite, `|a2| < 1` and `|a1| < 1 + a2`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.complex (one_f32 zero_f32 one_isFinite_f32 zero_isFinite_f32 real_f32_one
  real_f32_zero unpack_one_f32 unpack_zero_f32)
open conjure_dsp_lib.special (lt_iff_real_f32 isFinite_eps_f32 real_eps_f32)
open conjure_dsp_lib.clip (le_iff_unpack_f32)
open conjure_dsp_lib.compressor (lt_iff_unpack_f32)
open conjure_dsp_lib.output_stage (float_cases_f32 le_iff_real_f32)

namespace conjure_dsp_lib.biquad

/-- The largest `a2` that `keep_stable_f32` returns, `1.0 - 0.5 * f32::EPSILON`, is finite with
value `1 - 2^-24`. -/
theorem matched_top_f32 : (1 - 0.5 * core.f32.F32.EPSILON : Float32).isFinite = true ∧
    real_f32 (1 - 0.5 * core.f32.F32.EPSILON) = 1 - 2 ^ (-24 : ℤ) := by
  refine ⟨by decide, ?_⟩
  rw [special.real_f32_of_unpack (m := 2 ^ 24 - 1) (e := -24) (h := by norm_num) rfl]
  norm_num

/-- Kept `a2`: finite with value in `[0, 1 - 2^-24]`, unless it is NaN. -/
theorem matchedKeepA2_f32_mem (a2 : Float32) (hn : (matchedKeepA2_f32 a2).isNaN = false) :
    (matchedKeepA2_f32 a2).isFinite = true ∧ 0 ≤ real_f32 (matchedKeepA2_f32 a2) ∧
      real_f32 (matchedKeepA2_f32 a2) ≤ 1 - 2 ^ (-24 : ℤ) := by
  obtain ⟨tf, tr⟩ := matched_top_f32
  have hu : (2 : ℝ) ^ (-24 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two (by norm_num)
  unfold matchedKeepA2_f32 at hn ⊢
  split_ifs at hn ⊢ with h1 h2
  · exact ⟨tf, by rw [tr]; linarith, tr.le⟩
  · exact ⟨zero_isFinite_f32, real_f32_zero.ge, by
      change real_f32 zero_f32 ≤ _; rw [real_f32_zero]; linarith⟩
  · change ¬ one_f32 ≤ a2 at h1
    change ¬ a2 < zero_f32 at h2
    have hf : a2.isFinite = true := by
      rcases float_cases_f32 a2 with h | h | h | h
      · exact h
      · rw [h] at hn; exact absurd hn (by decide)
      · exact absurd (by rw [le_iff_unpack_f32, h, unpack_one_f32]; rfl) h1
      · exact absurd (by rw [lt_iff_unpack_f32, h, unpack_zero_f32]; rfl) h2
    rw [le_iff_real_f32 _ _ one_isFinite_f32 hf, real_f32_one, not_le] at h1
    rw [lt_iff_real_f32 _ _ hf zero_isFinite_f32, real_f32_zero, not_lt] at h2
    exact ⟨hf, h2, special.le_of_lt_one_f32 a2 hf h1⟩

/-- A finite number is above `-∞` and below `+∞`. -/
theorem matched_lt_infinity_f32 (x y : Float32) (hy : y.isFinite = true) :
    (x.toModel.unpack = .infinity .positive → y < x) ∧
      (x.toModel.unpack = .infinity .negative → x < y) := by
  have hy' := compressor.isFinite_unpack_f32 y hy
  constructor <;> intro h <;> rw [lt_iff_unpack_f32, h] <;> revert hy' <;>
    rcases y.toModel.unpack with s | _ | s | ⟨s, m, e, hm⟩ <;> try cases s
  all_goals first | (intro; rfl) | (intro hy'; exact absurd hy' (by decide))

/-- `x` kept in `[-c, c]`, for a finite `c ≥ 0`: finite with value in that range, unless it is
NaN. -/
theorem matched_clamp_f32_mem (x c : Float32) (hc : c.isFinite = true)
    (hn : (if x < -c then -c else if x > c then c else x).isNaN = false)
    (h0 : 0 ≤ real_f32 c) :
    (if x < -c then -c else if x > c then c else x).isFinite = true ∧
      |real_f32 (if x < -c then -c else if x > c then c else x)| ≤ real_f32 c := by
  have hc' := isFinite_neg_f32 c hc
  split_ifs at hn ⊢ with h1 h2
  · exact ⟨hc', by rw [real_neg_f32 c hc, abs_neg, abs_of_nonneg h0]⟩
  · exact ⟨hc, (abs_of_nonneg h0).le⟩
  · have hf : x.isFinite = true := by
      rcases float_cases_f32 x with h | h | h | h
      · exact h
      · rw [h] at hn; exact absurd hn (by decide)
      · exact absurd ((matched_lt_infinity_f32 x c hc).1 h) h2
      · exact absurd ((matched_lt_infinity_f32 x (-c) hc').2 h) h1
    rw [lt_iff_real_f32 _ _ hf hc', real_neg_f32 c hc, not_lt] at h1
    rw [gt_iff_lt, lt_iff_real_f32 _ _ hc hf, not_lt] at h2
    exact ⟨hf, abs_le.mpr ⟨h1, h2⟩⟩

/-- **The kept coefficients are stable**: unless one of them is NaN, both are finite,
`0 ≤ a2 < 1` and `|a1| < 1 + a2`. -/
theorem matchedKeep_f32_mem (a1 a2 : Float32) (h2 : (matchedKeepA2_f32 a2).isNaN = false)
    (h1 : (matchedKeepA1_f32 a1 (matchedKeepA2_f32 a2)).isNaN = false) :
    (matchedKeepA1_f32 a1 (matchedKeepA2_f32 a2)).isFinite = true ∧
      (matchedKeepA2_f32 a2).isFinite = true ∧ 0 ≤ real_f32 (matchedKeepA2_f32 a2) ∧
      real_f32 (matchedKeepA2_f32 a2) < 1 ∧
      |real_f32 (matchedKeepA1_f32 a1 (matchedKeepA2_f32 a2))| <
        1 + real_f32 (matchedKeepA2_f32 a2) := by
  obtain ⟨hf, hv0, hv1⟩ := matchedKeepA2_f32_mem a2 h2
  generalize matchedKeepA2_f32 a2 = b at *
  obtain ⟨p1, p2, p3, p4, p5⟩ := matched_limit_real FloatFormat.binary32 (real_f32 b) hv0 hv1
    (by decide)
  rw [show -(FloatFormat.binary32.fracWidth : ℤ) = -23 by decide] at p3 p4 p5
  have hM : (2 : ℝ) ≤ maxFinite_f32 := by
    have h := maxFinite_f32_ge
    have h' : (1 : ℝ) ≤ 2 ^ 124 := one_le_pow₀ one_le_two
    generalize (2 : ℝ) ^ 124 = t at h h'
    linarith
  have hu : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
  have hu' : (0 : ℝ) < 2 ^ (-23 : ℤ) := by positivity
  -- `1 + a2`
  have sf : (one_f32 + b).isFinite = true := isFinite_add_f32 _ _ one_isFinite_f32 hf (by
    rw [real_f32_one, abs_of_nonneg (by linarith)]; linarith)
  have sr := real_add_f32 _ _ one_isFinite_f32 hf sf
  rw [real_f32_one] at sr
  -- the limit `(1 + a2) - 2^-23`
  have lf : (one_f32 + b - core.f32.F32.EPSILON).isFinite = true :=
    isFinite_sub_f32 _ _ sf isFinite_eps_f32 (by
      rw [sr, real_eps_f32, abs_of_nonneg p4]; linarith)
  have lr := real_sub_f32 _ _ sf isFinite_eps_f32 lf
  rw [sr, real_eps_f32, p3] at lr
  obtain ⟨cf, cr⟩ := matched_clamp_f32_mem a1 _ lf h1 (by rw [lr]; exact p4)
  refine ⟨cf, hf, hv0, by linarith, lt_of_le_of_lt cr ?_⟩
  rw [lr]; exact p5

/-- `matchedKeep_f32_mem` for the function: for every `a1` and `a2`. -/
theorem matched.keep_stable_f32_stable (a1 a2 b1 b2 : Float32)
    (h : matched.keep_stable_f32 a1 a2 = ok (b1, b2)) (h1 : b1.isNaN = false)
    (h2 : b2.isNaN = false) :
    b1.isFinite = true ∧ b2.isFinite = true ∧ 0 ≤ real_f32 b2 ∧ real_f32 b2 < 1 ∧
      |real_f32 b1| < 1 + real_f32 b2 := by
  rw [matched.keep_stable_f32_eq] at h
  rw [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact matchedKeep_f32_mem a1 a2 h2 h1

/-- The `a1` and `a2` of `matchedRound_f32` are finite and stable, unless one of them is NaN. -/
theorem matchedRound_f32_stable (c : CoeffsF64) (h1 : (matchedRound_f32 c).a1.isNaN = false)
    (h2 : (matchedRound_f32 c).a2.isNaN = false) :
    (matchedRound_f32 c).a1.isFinite = true ∧ (matchedRound_f32 c).a2.isFinite = true ∧
      |real_f32 (matchedRound_f32 c).a2| < 1 ∧
      |real_f32 (matchedRound_f32 c).a1| < 1 + real_f32 (matchedRound_f32 c).a2 := by
  obtain ⟨f1, f2, v0, v1, v2⟩ := matchedKeep_f32_mem _ _ h2 h1
  exact ⟨f1, f2, abs_lt.mpr ⟨by change -1 < real_f32 (matchedKeepA2_f32 _); linarith, v1⟩, v2⟩

/-- **Stable low-pass.** For all arguments, if the stored `a1` and `a2` are not NaN, they are
finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF32.matched_low_pass_stable (freq_hz sample_rate_hz q : Float32) (c : CoeffsF32)
    (h : matched.CoeffsF32.matched_low_pass freq_hz sample_rate_hz q = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f32 c.a2| < 1 ∧
      |real_f32 c.a1| < 1 + real_f32 c.a2 := by
  rw [CoeffsF32.matched_low_pass_eq, ok.injEq] at h
  subst h
  exact matchedRound_f32_stable _ h1 h2

/-- **Stable high-pass.** For all arguments, if the stored `a1` and `a2` are not NaN, they are
finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF32.matched_high_pass_stable (freq_hz sample_rate_hz q : Float32) (c : CoeffsF32)
    (h : matched.CoeffsF32.matched_high_pass freq_hz sample_rate_hz q = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f32 c.a2| < 1 ∧
      |real_f32 c.a1| < 1 + real_f32 c.a2 := by
  rw [CoeffsF32.matched_high_pass_eq, ok.injEq] at h
  subst h
  exact matchedRound_f32_stable _ h1 h2

/-- **Stable band-pass.** For all arguments, if the stored `a1` and `a2` are not NaN, they are
finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF32.matched_band_pass_stable (freq_hz sample_rate_hz q : Float32) (c : CoeffsF32)
    (h : matched.CoeffsF32.matched_band_pass freq_hz sample_rate_hz q = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f32 c.a2| < 1 ∧
      |real_f32 c.a1| < 1 + real_f32 c.a2 := by
  rw [CoeffsF32.matched_band_pass_eq, ok.injEq] at h
  subst h
  exact matchedRound_f32_stable _ h1 h2

/-- **Stable peaking EQ.** For all arguments, if the stored `a1` and `a2` are not NaN, they are
finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF32.matched_peak_stable (freq_hz sample_rate_hz q gain_db : Float32) (c : CoeffsF32)
    (h : matched.CoeffsF32.matched_peak freq_hz sample_rate_hz q gain_db = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f32 c.a2| < 1 ∧
      |real_f32 c.a1| < 1 + real_f32 c.a2 := by
  rw [CoeffsF32.matched_peak_eq, ok.injEq] at h
  subst h
  exact matchedRound_f32_stable _ h1 h2

/-- **Stable simpler low-pass.** For all arguments, if the stored `a1` and `a2` are not NaN, they
are finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF32.matched_low_pass_simple_stable (freq_hz sample_rate_hz q : Float32)
    (c : CoeffsF32)
    (h : matched.CoeffsF32.matched_low_pass_simple freq_hz sample_rate_hz q = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f32 c.a2| < 1 ∧
      |real_f32 c.a1| < 1 + real_f32 c.a2 := by
  rw [CoeffsF32.matched_low_pass_simple_eq, ok.injEq] at h
  subst h
  exact matchedRound_f32_stable _ h1 h2

/-- **Stable simpler high-pass.** For all arguments, if the stored `a1` and `a2` are not NaN, they
are finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF32.matched_high_pass_simple_stable (freq_hz sample_rate_hz q : Float32)
    (c : CoeffsF32)
    (h : matched.CoeffsF32.matched_high_pass_simple freq_hz sample_rate_hz q = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f32 c.a2| < 1 ∧
      |real_f32 c.a1| < 1 + real_f32 c.a2 := by
  rw [CoeffsF32.matched_high_pass_simple_eq, ok.injEq] at h
  subst h
  exact matchedRound_f32_stable _ h1 h2

/-- **Stable simpler band-pass.** For all arguments, if the stored `a1` and `a2` are not NaN, they
are finite, `|a2| < 1` and `|a1| < 1 + a2`. -/
theorem CoeffsF32.matched_band_pass_simple_stable (freq_hz sample_rate_hz q : Float32)
    (c : CoeffsF32)
    (h : matched.CoeffsF32.matched_band_pass_simple freq_hz sample_rate_hz q = ok c)
    (h1 : c.a1.isNaN = false) (h2 : c.a2.isNaN = false) :
    c.a1.isFinite = true ∧ c.a2.isFinite = true ∧ |real_f32 c.a2| < 1 ∧
      |real_f32 c.a1| < 1 + real_f32 c.a2 := by
  rw [CoeffsF32.matched_band_pass_simple_eq, ok.injEq] at h
  subst h
  exact matchedRound_f32_stable _ h1 h2

end conjure_dsp_lib.biquad

end
