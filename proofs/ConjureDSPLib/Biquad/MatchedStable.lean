module

public import ConjureDSPLib.Clip.Basic

/-!
# The stable range of the magnitude-matched biquads: the argument on real numbers

`keep_stable` (`src/biquad/matched.rs`) keeps `a2` in `[0, 1 - 2^-p]`, `p` the precision, and then
`a1` in `[-l, l]`, where `l` is the rounded `1 + a2`, less `2^(1-p)`. This file proves:

1. `matched_limit_real`: `l` is computed exactly from the rounded `1 + a2`, and `0 ≤ l < 1 + a2`.

`Biquad/MatchedStableF64.lean` and `Biquad/MatchedStableF32.lean` apply it to the Rust functions.
-/

@[expose] public section

open FloatLib FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq

namespace conjure_dsp_lib.biquad

/-- **The limit is below `1 + v`.** For `0 ≤ v ≤ 1 - 2^-p`, `p = fracWidth + 1` the precision, let
`P` be the rounded `1 + v`. Then `P` is a multiple of `2^(1-p)`, so `P - 2^(1-p)` is on the grid
and rounding keeps it; and as `P` is within `2^-p` of `1 + v`, it is below `1 + v`. -/
theorem matched_limit_real (fmt : FloatFormat) (v : ℝ) (h0 : 0 ≤ v)
    (h1 : v ≤ 1 - 2 ^ (-((fmt.fracWidth : ℤ) + 1)))
    (he : fmt.minSubnormalExponent ≤ -(fmt.fracWidth : ℤ)) :
    1 ≤ Model.roundAt fmt (1 + v) ∧ Model.roundAt fmt (1 + v) ≤ 2 ∧
      Model.roundAt fmt (Model.roundAt fmt (1 + v) - 2 ^ (-(fmt.fracWidth : ℤ))) =
        Model.roundAt fmt (1 + v) - 2 ^ (-(fmt.fracWidth : ℤ)) ∧
      0 ≤ Model.roundAt fmt (1 + v) - 2 ^ (-(fmt.fracWidth : ℤ)) ∧
      Model.roundAt fmt (1 + v) - 2 ^ (-(fmt.fracWidth : ℤ)) < 1 + v := by
  have hu : (0 : ℝ) < 2 ^ (-((fmt.fracWidth : ℤ) + 1)) := by positivity
  have hd : (2 : ℝ) ^ (-(fmt.fracWidth : ℤ)) = 2 * 2 ^ (-((fmt.fracWidth : ℤ) + 1)) := by
    rw [show -(fmt.fracWidth : ℤ) = 1 + -((fmt.fracWidth : ℤ) + 1) by ring,
      zpow_add₀ (two_ne_zero' ℝ), zpow_one]
  have hd1 : (2 : ℝ) ^ (-(fmt.fracWidth : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ one_le_two (by omega)
  have r1 : Model.roundAt fmt 1 = 1 := by simp
  have r2 : Model.roundAt fmt 2 = 2 := by
    have := Model.roundAt_intCast_of_abs_le fmt (n := 2) (by
      have : (2 : ℝ) ^ 1 ≤ 2 ^ (fmt.fracWidth + 1) := pow_le_pow_right₀ one_le_two (by omega)
      simpa using this)
    simpa using this
  have hP1 : 1 ≤ Model.roundAt fmt (1 + v) := by
    have := Model.roundAt_mono fmt (show 1 ≤ 1 + v by linarith)
    rwa [r1] at this
  have hP2 : Model.roundAt fmt (1 + v) ≤ 2 := by
    have := Model.roundAt_mono fmt (show 1 + v ≤ 2 by linarith)
    rwa [r2] at this
  have herr := clip.abs_roundAt_sub_le_of_abs_le fmt (1 + v) 1 (by omega)
    (by rw [abs_of_nonneg (by linarith), zpow_one]; linarith)
  rw [show (1 : ℤ) - ((fmt.fracWidth : ℤ) + 1) = -(fmt.fracWidth : ℤ) by ring] at herr
  obtain ⟨m, q, hm, hmp, -⟩ := clip.exists_mantissa_of_genericFormat fmt _
    (Model.genericFormat_roundAt fmt (1 + v))
  generalize Model.roundAt fmt (1 + v) = P at *
  -- `P ≥ 1` and `|m| < 2^p`, so `q > -p`, and `P` is a multiple of `2^(1-p)`.
  have hq : -(fmt.fracWidth : ℤ) ≤ q := by
    by_contra h
    have h2 : (2 : ℝ) ^ q ≤ 2 ^ (-((fmt.fracWidth : ℤ) + 1)) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    have h3 : (m : ℝ) * 2 ^ q < 2 ^ (fmt.fracWidth + 1) * 2 ^ (-((fmt.fracWidth : ℤ) + 1)) :=
      mul_lt_mul (lt_of_le_of_lt (le_abs_self _) hmp) h2 (by positivity) (by positivity)
    rw [← zpow_natCast, ← zpow_add₀ (two_ne_zero' ℝ)] at h3
    norm_num at h3
    linarith
  obtain ⟨j, hj⟩ := Int.le.dest hq
  have hk : P - 2 ^ (-(fmt.fracWidth : ℤ)) =
      ((m * 2 ^ j - 1 : ℤ) : ℝ) * 2 ^ (-(fmt.fracWidth : ℤ)) := by
    rw [hm, ← hj, zpow_add₀ (two_ne_zero' ℝ), zpow_natCast]; push_cast; ring
  have hL0 : 0 ≤ P - 2 ^ (-(fmt.fracWidth : ℤ)) := by linarith
  refine ⟨hP1, hP2, ?_, hL0, by linarith [(abs_le.mp herr).2]⟩
  rw [hk]
  refine Model.roundAt_of_genericFormat fmt (mid_side.genericFormat_int_mul_zpow fmt _ _ ?_ he)
  have hd0 : (0 : ℝ) < 2 ^ (-(fmt.fracWidth : ℤ)) := by positivity
  have hp : (2 : ℝ) ^ (fmt.fracWidth + 1) * 2 ^ (-(fmt.fracWidth : ℤ)) = 2 := by
    rw [← zpow_natCast, ← zpow_add₀ (two_ne_zero' ℝ)]; norm_num
  have hb : |((m * 2 ^ j - 1 : ℤ) : ℝ)| ≤ 2 ^ (fmt.fracWidth + 1) := by
    rw [abs_of_nonneg (nonneg_of_mul_nonneg_left (hk ▸ hL0) hd0)]
    refine le_of_mul_le_mul_right ?_ hd0
    rw [hp, ← hk]; linarith
  exact_mod_cast hb

end conjure_dsp_lib.biquad

end
