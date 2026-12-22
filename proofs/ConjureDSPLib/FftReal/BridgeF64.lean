/-
Copyright (c) 2026 Michael Jancsy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ConjureDSPLib.FftReal.SpecF64
public import ConjureDSPLib.MidSide.BridgeF64

/-!
# Rescaling by a power of two is exact, in f64

`rescale_f64_exact`: for a slice of `n = 2^bits` elements with `bits ≤ 30`, `rescale_f64` turns
every finite element of value `X` into a finite one of value exactly `X / n`, when `X / n` is 0 or
at least `2^-1022` in size (the smallest normal number).
-/

@[expose] public section

open Aeneas Aeneas.Std
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.fft_real

/-- `1.0 / 2^bits` for `bits ≤ 30`: finite, with the value `2^-bits`. -/
theorem rescaleFactor_two_pow_f64 (bits : ℕ) (hbits : bits ≤ 30) :
    (rescaleFactor_f64 (2 ^ bits)).isFinite = true ∧
      real_f64 (rescaleFactor_f64 (2 ^ bits)) = 2 ^ (-(bits : ℤ)) := by
  have hall : ∀ b : ℕ, b < 31 → (rescaleFactor_f64 (2 ^ b)).isFinite = true ∧
      Model.toDyadic? (toModel (ofFloat (rescaleFactor_f64 (2 ^ b)) : Binary64)) =
        some ⟨false, 2 ^ 52, -52 - (b : ℤ)⟩ := by decide +kernel
  obtain ⟨hf, hd⟩ := hall bits (by omega)
  refine ⟨hf, ?_⟩
  unfold real_f64 toReal
  rw [Model.toReal_eq, hd]
  simp only [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), ← mul_assoc]
  norm_num

/-- Halving `x` repeatedly stays on the grid while the result is normal. -/
theorem genericFormat_div_two_pow_f64 (x : ℝ) (bits : ℕ)
    (hx : Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64) x)
    (hsize : x / 2 ^ bits = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |x / 2 ^ bits|) :
    Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64)
      (x / 2 ^ bits) := by
  induction bits with
  | zero => simpa using hx
  | succ b ih =>
    have e : x / 2 ^ (b + 1) = x / 2 ^ b / 2 := by rw [pow_succ, div_div]
    have e2 : |x / 2 ^ b / 2| = |x / 2 ^ b| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ (-1022 : ℤ) * 2 := by
      rw [← zpow_add_one₀ (by norm_num)]; norm_num
    have hs : x / 2 ^ b = 0 ∨ (2 : ℝ) ^ (-1021 : ℤ) ≤ |x / 2 ^ b| := by
      rw [e, e2] at hsize
      rcases hsize with h | h
      · left; linarith
      · right; rw [h2]; linarith
    have hp : (0 : ℝ) < 2 ^ (-1022 : ℤ) := zpow_pos (by norm_num) _
    rw [e]
    refine mid_side.genericFormat_half _ _ (ih (hs.imp_right fun h => ?_)) ?_
    · rw [h2] at h; linarith
    · rw [mid_side.minSubnormalExponent_f64, mid_side.fracWidth_f64]
      exact hs

/-- **Rescaling is exact, f64.** For a slice of `n = 2^bits` elements with `bits ≤ 30`,
`rescale_f64` turns element `k`, when it is finite with value `X` and `X / n` is 0 or at least
`2^-1022` in size, into a finite number of value exactly `X / n`. -/
theorem rescale_f64_exact (x : Slice Float) (bits : ℕ) (hbits : bits ≤ 30)
    (hn : x.length = 2 ^ bits) :
    rescale_f64 x ⦃ r => r.length = x.length ∧ ∀ k < x.length,
      (vals x.val k).isFinite = true →
      (real_f64 (vals x.val k) / 2 ^ bits = 0 ∨
        (2 : ℝ) ^ (-1022 : ℤ) ≤ |real_f64 (vals x.val k) / 2 ^ bits|) →
      (vals r.val k).isFinite = true ∧
        real_f64 (vals r.val k) = real_f64 (vals x.val k) / 2 ^ bits ⦄ := by
  obtain ⟨r, hr, hv⟩ := delay.exists_ok_of_spec (rescale_f64_eq x)
  rw [hr, WP.spec_ok]
  have hlen : r.length = x.length := by
    have := congrArg List.length hv
    simpa using this
  refine ⟨hlen, fun k hk hf hs => ?_⟩
  have hkr : k < r.val.length := by have := hlen; simp only [Slice.length] at this hk; omega
  have hkx : k < x.val.length := by simpa using hk
  have e : vals r.val k = vals x.val k * rescaleFactor_f64 (2 ^ bits) := by
    rw [vals_eq _ _ hkr, vals_eq _ _ hkx]
    simp only [hv, List.getElem_map, hn]
  rw [e]
  generalize vals x.val k = v at hf hs ⊢
  obtain ⟨hmf, hm⟩ := rescaleFactor_two_pow_f64 bits hbits
  have e2 : real_f64 v * real_f64 (rescaleFactor_f64 (2 ^ bits)) = real_f64 v / 2 ^ bits := by
    rw [hm, zpow_neg, zpow_natCast]; rfl
  have hb : |real_f64 v * real_f64 (rescaleFactor_f64 (2 ^ bits))| ≤ maxFinite_f64 := by
    rw [e2, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ bits by positivity)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
      (abs_real_le_maxFinite_f64 v hf)
  have hrf := isFinite_mul_f64 v _ hf hmf hb
  refine ⟨hrf, ?_⟩
  rw [real_mul_f64 v _ hf hmf hrf, e2]
  exact Model.roundAt_of_genericFormat _
    (genericFormat_div_two_pow_f64 _ _ (mid_side.genericFormat_real_f64 v hf) hs)

end conjure_dsp_lib.fft_real

end
