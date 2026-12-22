module

public import ConjureDSPLib.Convolution.SpecF32
public import ConjureDSPLib.FftReal.BridgeF32

/-!
# Partitioned convolution in f32: exact operations

1. `set_filter_f32_exact`: dividing a filter's spectra by `K` is exact, unless a value becomes
   smaller than the smallest normal number.
2. `fadeGain_f32_exact`: a crossfade's two weights are exactly `(i + 1) / B` and
   `1 - (i + 1) / B` for `B ≤ 2^24`.
3. `fadeGain_f32_last`: a crossfade's last position is exactly `1`, where `crossfade.linMix_f32_one`
   gives the new filter's output.
-/

@[expose] public section

open Aeneas Aeneas.Std
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.convolution

open conjure_dsp_lib.fft_real

/-- **Preparing the filter divides by `K` exactly, f32.** Under the conditions of
`set_filter_f32_eq`, if bin `k` of partition `p`'s transform (before the division) is finite with
the value `v`, and `v / K` is 0 or at least `2^-126` in size, then the stored value is finite and
exactly `v / K`. -/
theorem set_filter_f32_exact (h spectra time scratch trig : Slice Float32) (block : Std.Usize)
    (b P : ℕ) (hb : b ≤ 29) (hP : 0 < P) (hB : block.val = 2 ^ b)
    (hsp : spectra.length = P * (2 * 2 ^ b)) (hh : h.length ≤ P * 2 ^ b)
    (hti : time.length = 2 * 2 ^ b) (hsc : 2 * 2 ^ b ≤ scratch.length)
    (htr : trigLen (2 * 2 ^ b) ≤ trig.length) :
    set_filter_f32 h block spectra time scratch trig ⦃ _ spectra' _ _ =>
      ∀ p < P, ∀ k < 2 * 2 ^ b,
        let v := fwd_f32 trig b
          (partitionTime complex.zero_f32 (2 ^ b) (padded complex.zero_f32 h.val) p) k
        v.isFinite = true →
        (real_f32 v / (2 * 2 ^ b) = 0 ∨ (2 : ℝ) ^ (-126 : ℤ) ≤ |real_f32 v / (2 * 2 ^ b)|) →
        (partitionSpectrum (2 * 2 ^ b) (vals spectra'.val) p k).isFinite = true ∧
          real_f32 (partitionSpectrum (2 * 2 ^ b) (vals spectra'.val) p k) =
            real_f32 v / (2 * 2 ^ b) ⦄ := by
  obtain ⟨⟨d, sp, ti, sc⟩, hr, -, -, -, -, hv⟩ := delay.exists_ok_of_spec
    (set_filter_f32_eq h spectra time scratch trig block b P hb hP hB hsp hh hti hsc htr)
  rw [hr, WP.spec_ok]
  intro p hp k hk v hf hs
  rw [hv p hp k hk, filterSpectra]
  change (v * rescaleFactor_f32 (2 * 2 ^ b)).isFinite = true ∧
    real_f32 (v * rescaleFactor_f32 (2 * 2 ^ b)) = real_f32 v / (2 * 2 ^ b)
  clear_value v
  obtain ⟨hmf, hm⟩ := rescaleFactor_two_pow_f32 (b + 1) (by omega)
  rw [← pow_succ'] at hs ⊢
  rw [← pow_succ'] at ⊢
  have e2 : real_f32 v * real_f32 (rescaleFactor_f32 (2 ^ (b + 1))) =
      real_f32 v / 2 ^ (b + 1) := by
    rw [hm, zpow_neg, zpow_natCast]; rfl
  have hle : |real_f32 v * real_f32 (rescaleFactor_f32 (2 ^ (b + 1)))| ≤ maxFinite_f32 := by
    rw [e2, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ (b + 1) by positivity)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
      (abs_real_le_maxFinite_f32 v hf)
  have hrf := isFinite_mul_f32 v _ hf hmf hle
  refine ⟨hrf, ?_⟩
  rw [real_mul_f32 v _ hf hmf hrf, e2]
  exact Model.roundAt_of_genericFormat _
    (mid_side.genericFormat_div_two_pow _ _ _ (mid_side.genericFormat_real_f32 v hf)
      (by rw [mid_side.minSubnormalExponent_f32, mid_side.fracWidth_f32]; exact hs))

/-- **The crossfade's weights are exact, f32.** For `B = 2^b` samples with `b ≤ 24` and `i < B`,
the weight `(i + 1) / B` of the new filter and the weight `1 - (i + 1) / B` of the old one are both
computed without rounding. -/
theorem fadeGain_f32_exact (b i : ℕ) (hb : b ≤ 24) (hi : i < 2 ^ b) :
    ((fadeGain_f32 (2 ^ b) i).isFinite = true ∧
        real_f32 (fadeGain_f32 (2 ^ b) i) = (i + 1) / 2 ^ b) ∧
      (1 - fadeGain_f32 (2 ^ b) i).isFinite = true ∧
        real_f32 (1 - fadeGain_f32 (2 ^ b) i) = 1 - (i + 1) / 2 ^ b := by
  rw [← show complex.one_f32 = 1 from crossfade.ofBits_one_f32]
  have hBle : 2 ^ b ≤ 2 ^ 24 := Nat.pow_le_pow_right two_pos hb
  have hBpos : (0 : ℝ) < 2 ^ b := by positivity
  have hiR : ((i : ℝ) + 1) ≤ 2 ^ b := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  -- A whole number of at most `B`, over `B`, is on the grid.
  have grid : ∀ m : ℕ, m ≤ 2 ^ b → Model.roundAt FloatFormat.binary32 ((m : ℝ) / 2 ^ b) =
      (m : ℝ) / 2 ^ b := by
    intro m hm
    apply Model.roundAt_of_genericFormat
    have h := mid_side.genericFormat_int_mul_zpow FloatFormat.binary32 (m : ℤ) (-(b : ℤ))
      (by
        rw [mid_side.fracWidth_f32, abs_of_nonneg (Int.natCast_nonneg m)]
        exact_mod_cast (hm.trans hBle).trans (by norm_num))
      (by rw [mid_side.minSubnormalExponent_f32]; omega)
    rw [zpow_neg, zpow_natCast, Int.cast_natCast] at h
    exact h
  have small : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → |x| ≤ maxFinite_f32 := fun x h0 h1 => by
    rw [abs_of_nonneg h0]
    have := abs_real_le_maxFinite_f32 _ complex.one_isFinite_f32
    rw [complex.real_f32_one, abs_one] at this
    exact h1.trans this
  have hnf := gain.isFinite_castNat_f32 (i + 1) (by omega)
  have hdf := gain.isFinite_castNat_f32 (2 ^ b) (by omega)
  have hnr := gain.real_castNat_f32 (i + 1) (by omega)
  have hdr := gain.real_castNat_f32 (2 ^ b) (by omega)
  have hq : real_f32 (gain.castNat_f32 (i + 1)) / real_f32 (gain.castNat_f32 (2 ^ b)) =
      ((i + 1 : ℕ) : ℝ) / 2 ^ b := by rw [hnr, hdr]; push_cast; rfl
  have g0 : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / 2 ^ b := by positivity
  have g1 : ((i + 1 : ℕ) : ℝ) / 2 ^ b ≤ 1 := by
    rw [div_le_one hBpos]; push_cast; exact hiR
  have hgf : (fadeGain_f32 (2 ^ b) i).isFinite = true :=
    isFinite_div_f32 _ _ hnf hdf (by rw [hdr]; positivity) (by rw [hq]; exact small _ g0 g1)
  have hgr : real_f32 (fadeGain_f32 (2 ^ b) i) = ((i + 1 : ℕ) : ℝ) / 2 ^ b := by
    rw [fadeGain_f32, real_div_f32 _ _ hnf hdf hgf, hq, grid _ hi]
  have e : 1 - ((i + 1 : ℕ) : ℝ) / 2 ^ b = ((2 ^ b - (i + 1) : ℕ) : ℝ) / 2 ^ b := by
    rw [Nat.cast_sub hi, sub_div]
    push_cast
    rw [div_self hBpos.ne']
  have hsf : (complex.one_f32 - fadeGain_f32 (2 ^ b) i).isFinite = true :=
    isFinite_sub_f32 _ _ complex.one_isFinite_f32 hgf
      (by rw [complex.real_f32_one, hgr]; exact small _ (by linarith) (by linarith))
  refine ⟨⟨hgf, by rw [hgr]; push_cast; rfl⟩, hsf, ?_⟩
  rw [real_sub_f32 _ _ complex.one_isFinite_f32 hgf hsf, complex.real_f32_one, hgr, e,
    grid _ (Nat.sub_le _ _), ← e]
  push_cast
  rfl

/-- **The crossfade ends at position 1, f32.** For `B = 2^b` samples with `b ≤ 29`, the last
sample's position is exactly `1`, so by `crossfade.linMix_f32_one` its output is `y_new`, whatever
`y_old` is. -/
theorem fadeGain_f32_last (b : ℕ) (hb : b ≤ 29) : fadeGain_f32 (2 ^ b) (2 ^ b - 1) = 1 := by
  unfold fadeGain_f32
  interval_cases b <;> decide +kernel

end conjure_dsp_lib.convolution

end
