module

public import ConjureDSPLib.Limiter.OpsF32
public import ConjureDSPLib.Analog.BandF32

/-!
# The compressor in f32: the gain reduction is never below 0, and exactly 0 at the ratio 1

About `gainReduction_f32` (`SpecF32.lean`), the gain reduction in dB that the detector gets, for a
threshold `T`, a ratio `R`, a knee width `W ≥ 0` and an input level `x`, with `T`, `W` and `x`
finite and at most `2^40` in size. This file proves:

1. `slope_range_f32`: `1 - 1/R` is between 0 and 1 for a ratio that is `+∞` or at least 1, and
   `slope_f32_one`: 0 for the ratio 1.
2. `gainReduction_f32_nonneg`: **for such a ratio, the gain reduction is never NaN and never below
   0**.
3. `gainReduction_f32_ratio_one`: **with the ratio 1 it has the value 0**, in and above the knee
   too.
-/

@[expose] public section

namespace conjure_dsp_lib.compressor

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open complex (one_f32 zero_f32 two_f32 one_isFinite_f32 zero_isFinite_f32 two_isFinite_f32
  real_f32_one real_f32_zero real_two_f32)
open limiter (IsInf_f32 NonNeg_f32 mul_le_f32 one_sub_f32 div_nonNeg_f32 real_div_inf_f32)

/-- `1 - 1/R` is finite and between 0 and 1, for a ratio that is `+∞` or finite and at least 1. -/
theorem slope_range_f32 {R : Float32}
    (hR : IsInf_f32 R ∨ (R.isFinite = true ∧ 1 ≤ real_f32 R)) :
    (one_f32 - one_f32 / R).isFinite = true ∧ 0 ≤ real_f32 (one_f32 - one_f32 / R) ∧
      real_f32 (one_f32 - one_f32 / R) ≤ 1 := by
  have h : (one_f32 / R).isFinite = true ∧ 0 ≤ real_f32 (one_f32 / R) ∧
      real_f32 (one_f32 / R) ≤ 1 := by
    rcases hR with hR | ⟨hR, h1⟩
    · obtain ⟨h1, h2⟩ := real_div_inf_f32 one_isFinite_f32 hR
      exact ⟨h1, h2.ge, h2.trans_le zero_le_one⟩
    · have h0 : 0 < real_f32 R := by linarith
      have h2 : real_f32 one_f32 / real_f32 R ≤ 1 := by
        rw [real_f32_one]; exact (div_le_one h0).mpr h1
      have h3 : 0 ≤ real_f32 one_f32 / real_f32 R := by rw [real_f32_one]; positivity
      have hf : (one_f32 / R).isFinite = true := by
        apply isFinite_div_f32 _ _ one_isFinite_f32 hR h0.ne'
        rw [abs_of_nonneg h3]
        exact h2.trans (one_le_two.trans mid_side.two_le_maxFinite_f32)
      refine ⟨hf, ?_, ?_⟩
      · rw [real_div_f32 _ _ one_isFinite_f32 hR hf]; exact special.roundAt_nonneg_f32 h3
      · have := Model.roundAt_mono FloatFormat.binary32 h2
        rwa [Model.roundAt_one, ← real_div_f32 _ _ one_isFinite_f32 hR hf] at this
  obtain ⟨h1, h2, h3, -⟩ := one_sub_f32 h.1 h.2.1 h.2.2
  exact ⟨h1, h2, h3⟩

/-- `1 - 1/1` is `+0`. -/
theorem slope_f32_one : one_f32 - one_f32 / one_f32 = zero_f32 := by
  rw [complex.one_div_one_f32]; decide

/-- A rounded value whose exact value is at most `B ≥ 1` in size is finite and at most `4·B`, for
`B ≤ 2^100`. -/
private theorem small_f32 {v : Float32} {z B : ℝ} (hB1 : 1 ≤ B)
    (hf : |z| ≤ maxFinite_f32 → v.isFinite = true)
    (he : v.isFinite = true → |real_f32 v - z| ≤ unitRoundoff_f32 * |z| + underflowErr_f32)
    (hB : B ≤ 2 ^ (100 : ℤ)) (hz : |z| ≤ B) : v.isFinite = true ∧ |real_f32 v| ≤ 4 * B := by
  have hm : (2 : ℝ) ^ (100 : ℤ) ≤ maxFinite_f32 := by
    rw [maxFinite_f32_eq]
    exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (100 : ℤ) ≤ 104))
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have h := hf (hz.trans (hB.trans hm))
  exact ⟨h, by linarith [mid_side.abs_le_of_round_f32 _ _ (he h)]⟩

/-- The intermediate results: for `T`, `W` and `x` at most `2^40` in size, `d = x - T`, `2·d`, `2·W`
and `(d + W/2)²` are finite, `2·d` and `2·W` are exact, and the square is at least 0. -/
private theorem parts_f32 {T W x : Float32} (hT : T.isFinite = true) (hW : W.isFinite = true)
    (hx : x.isFinite = true) (hTb : |real_f32 T| ≤ 2 ^ (40 : ℤ))
    (hWb : |real_f32 W| ≤ 2 ^ (40 : ℤ)) (hxb : |real_f32 x| ≤ 2 ^ (40 : ℤ)) :
    (x - T).isFinite = true ∧ (two_f32 * (x - T)).isFinite = true ∧
      real_f32 (two_f32 * (x - T)) = 2 * real_f32 (x - T) ∧
      (two_f32 * W).isFinite = true ∧ real_f32 (two_f32 * W) = 2 * real_f32 W ∧
      ((x - T + W / two_f32) * (x - T + W / two_f32)).isFinite = true ∧
      0 ≤ real_f32 ((x - T + W / two_f32) * (x - T + W / two_f32)) := by
  obtain ⟨hd, hdb⟩ := small_f32 (B := 2 ^ (41 : ℤ)) (by norm_num)
    (isFinite_sub_f32 x T hx hT) (abs_real_sub_sub_le_f32 x T hx hT) (by norm_num)
    ((abs_sub _ _).trans ((add_le_add hxb hTb).trans (by norm_num)))
  have two : ∀ v : Float32, v.isFinite = true → |real_f32 v| ≤ 2 ^ (44 : ℤ) →
      (two_f32 * v).isFinite = true ∧ real_f32 (two_f32 * v) = 2 * real_f32 v := by
    intro v hv hb
    have hf := (small_f32 (B := 2 ^ (45 : ℤ)) (by norm_num) (isFinite_mul_f32 two_f32 v
      two_isFinite_f32 hv) (abs_real_mul_sub_le_f32 two_f32 v two_isFinite_f32 hv) (by norm_num)
      (by rw [abs_mul, real_two_f32, abs_two]; norm_num at hb ⊢; linarith)).1
    refine ⟨hf, ?_⟩
    rw [real_mul_f32 _ _ two_isFinite_f32 hv hf, real_two_f32]
    exact Model.roundAt_of_genericFormat _
      (mid_side.genericFormat_two_mul _ _ (mid_side.genericFormat_real_f32 v hv))
  obtain ⟨h2d, h2d'⟩ := two _ hd (hdb.trans (by norm_num))
  obtain ⟨h2W, h2W'⟩ := two W hW (hWb.trans (by norm_num))
  obtain ⟨hw, hwb⟩ := small_f32 (B := 2 ^ (40 : ℤ)) (by norm_num)
    (isFinite_div_f32 W two_f32 hW two_isFinite_f32 (by rw [real_two_f32]; norm_num))
    (abs_real_div_sub_le_f32 W two_f32 hW two_isFinite_f32) (by norm_num)
    (by rw [abs_div, real_two_f32, abs_two]; norm_num at hWb ⊢; linarith)
  obtain ⟨hs, hsb⟩ := small_f32 (B := 2 ^ (44 : ℤ)) (by norm_num)
    (isFinite_add_f32 _ _ hd hw) (abs_real_add_sub_le_f32 _ _ hd hw) (by norm_num)
    ((abs_add_le _ _).trans ((add_le_add hdb hwb).trans (by norm_num)))
  have hq := (small_f32 (B := 2 ^ (92 : ℤ)) (by norm_num) (isFinite_mul_f32 _ _ hs hs)
    (abs_real_mul_sub_le_f32 _ _ hs hs) (by norm_num) (by
      rw [abs_mul]
      refine (mul_le_mul hsb hsb (abs_nonneg _) (by norm_num)).trans (by norm_num))).1
  refine ⟨hd, h2d, h2d', h2W, h2W', hq, ?_⟩
  rw [real_mul_f32 _ _ hs hs hq]
  exact special.roundAt_nonneg_f32 (mul_self_nonneg _)

/-- **The gain reduction is never NaN and never below 0.** For a ratio that is `+∞` or finite and at
least 1, a knee width `W ≥ 0`, and `T`, `W` and `x` finite and at most `2^40` in size, it is `+∞` or
finite and at least 0. -/
theorem gainReduction_f32_nonneg {T R W x : Float32} (hT : T.isFinite = true)
    (hR : IsInf_f32 R ∨ (R.isFinite = true ∧ 1 ≤ real_f32 R)) (hW : W.isFinite = true)
    (hW0 : 0 ≤ real_f32 W) (hx : x.isFinite = true) (hTb : |real_f32 T| ≤ 2 ^ (40 : ℤ))
    (hWb : |real_f32 W| ≤ 2 ^ (40 : ℤ)) (hxb : |real_f32 x| ≤ 2 ^ (40 : ℤ)) :
    NonNeg_f32 (gainReduction_f32 T R W x) := by
  obtain ⟨hc, hc0, hc1⟩ := slope_range_f32 hR
  obtain ⟨hd, h2d, h2d', h2W, h2W', hq, hq0⟩ := parts_f32 hT hW hx hTb hWb hxb
  have h00 : NonNeg_f32 zero_f32 := Or.inr ⟨zero_isFinite_f32, real_f32_zero.ge⟩
  change NonNeg_f32 (if two_f32 * (x - T) < -W then zero_f32
    else if W < two_f32 * (x - T) then (one_f32 - one_f32 / R) * (x - T)
    else if zero_f32 < W then ((one_f32 - one_f32 / R) *
      ((x - T + W / two_f32) * (x - T + W / two_f32))) / (two_f32 * W) else zero_f32)
  split_ifs with h1 h2 h3
  · exact h00
  · have h := (special.lt_iff_real_f32 _ _ hW h2d).mp h2
    rw [h2d'] at h
    obtain ⟨g1, g2, -⟩ := mul_le_f32 hc hc0 hc1 hd (by linarith)
    exact Or.inr ⟨g1, g2⟩
  · have h := (special.lt_iff_real_f32 _ _ zero_isFinite_f32 hW).mp h3
    rw [real_f32_zero] at h
    obtain ⟨g1, g2, -⟩ := mul_le_f32 hc hc0 hc1 hq hq0
    exact div_nonNeg_f32 g1 g2 h2W (by rw [h2W']; linarith)
  · exact h00

/-- **With the ratio 1 there is no gain reduction**: its value is 0, in and above the knee too, for
`T`, `W` and `x` finite and at most `2^40` in size. -/
theorem gainReduction_f32_ratio_one {T W x : Float32} (hT : T.isFinite = true)
    (hW : W.isFinite = true) (hx : x.isFinite = true)
    (hTb : |real_f32 T| ≤ 2 ^ (40 : ℤ)) (hWb : |real_f32 W| ≤ 2 ^ (40 : ℤ))
    (hxb : |real_f32 x| ≤ 2 ^ (40 : ℤ)) :
    (gainReduction_f32 T 1 W x).isFinite = true ∧ real_f32 (gainReduction_f32 T 1 W x) = 0 := by
  obtain ⟨hd, h2d, h2d', h2W, h2W', hq, hq0⟩ := parts_f32 hT hW hx hTb hWb hxb
  have zero_mul' : ∀ v : Float32, v.isFinite = true →
      (zero_f32 * v).isFinite = true ∧ real_f32 (zero_f32 * v) = 0 := by
    intro v hv
    have hf := isFinite_mul_f32 zero_f32 v zero_isFinite_f32 hv (by
      rw [real_f32_zero, zero_mul, abs_zero]
      exact (abs_nonneg _).trans (abs_real_le_maxFinite_f32 v hv))
    exact ⟨hf, by rw [real_mul_f32 _ _ zero_isFinite_f32 hv hf, real_f32_zero, zero_mul,
      Model.roundAt_zero]⟩
  change (if two_f32 * (x - T) < -W then zero_f32
    else if W < two_f32 * (x - T) then (one_f32 - one_f32 / one_f32) * (x - T)
    else if zero_f32 < W then ((one_f32 - one_f32 / one_f32) *
      ((x - T + W / two_f32) * (x - T + W / two_f32))) / (two_f32 * W)
      else zero_f32).isFinite = true ∧ real_f32 (if two_f32 * (x - T) < -W then zero_f32
    else if W < two_f32 * (x - T) then (one_f32 - one_f32 / one_f32) * (x - T)
    else if zero_f32 < W then ((one_f32 - one_f32 / one_f32) *
      ((x - T + W / two_f32) * (x - T + W / two_f32))) / (two_f32 * W) else zero_f32) = 0
  rw [slope_f32_one]
  split_ifs with h1 h2 h3
  · exact ⟨zero_isFinite_f32, real_f32_zero⟩
  · exact zero_mul' _ hd
  · have h := (special.lt_iff_real_f32 _ _ zero_isFinite_f32 hW).mp h3
    rw [real_f32_zero] at h
    obtain ⟨g1, g2⟩ := zero_mul' _ hq
    have hW2 : real_f32 (two_f32 * W) ≠ 0 := by rw [h2W']; linarith
    have hf := isFinite_div_f32 _ _ g1 h2W hW2 (by
      rw [g2, zero_div, abs_zero]
      exact (abs_nonneg _).trans (abs_real_le_maxFinite_f32 W hW))
    exact ⟨hf, by rw [real_div_f32 _ _ g1 h2W hf, g2, zero_div, Model.roundAt_zero]⟩
  · exact ⟨zero_isFinite_f32, real_f32_zero⟩

end conjure_dsp_lib.compressor

end
