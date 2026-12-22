module

public import ConjureDSPLib.FftReal.SpecF32
public import ConjureDSPLib.MidSide.BridgeF32

/-!
# Rescaling by a power of two is exact, in f32

`rescale_f32_exact`: for a slice of `n = 2^bits` elements with `bits ≤ 30`, `rescale_f32` turns
every finite element of value `X` into a finite one of value exactly `X / n`, when `X / n` is 0 or
at least `2^-126` in size (the smallest normal number).
-/

@[expose] public section

open Aeneas Aeneas.Std
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.fft_real

/-- `1.0 / 2^bits` for `bits ≤ 30`: finite, with the value `2^-bits`. -/
theorem rescaleFactor_two_pow_f32 (bits : ℕ) (hbits : bits ≤ 30) :
    (rescaleFactor_f32 (2 ^ bits)).isFinite = true ∧
      real_f32 (rescaleFactor_f32 (2 ^ bits)) = 2 ^ (-(bits : ℤ)) := by
  have hall : ∀ b : ℕ, b < 31 → (rescaleFactor_f32 (2 ^ b)).isFinite = true ∧
      Model.toDyadic? (toModel (ofFloat32 (rescaleFactor_f32 (2 ^ b)) : Binary32)) =
        some ⟨false, 2 ^ 23, -23 - (b : ℤ)⟩ := by decide +kernel
  obtain ⟨hf, hd⟩ := hall bits (by omega)
  refine ⟨hf, ?_⟩
  unfold real_f32 toReal
  rw [Model.toReal_eq, hd]
  simp only [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num), ← mul_assoc]
  norm_num

/-- **Rescaling is exact, f32.** For a slice of `n = 2^bits` elements with `bits ≤ 30`,
`rescale_f32` turns element `k`, when it is finite with value `X` and `X / n` is 0 or at least
`2^-126` in size, into a finite number of value exactly `X / n`. -/
theorem rescale_f32_exact (x : Slice Float32) (bits : ℕ) (hbits : bits ≤ 30)
    (hn : x.length = 2 ^ bits) :
    rescale_f32 x ⦃ r => r.length = x.length ∧ ∀ k < x.length,
      (vals x.val k).isFinite = true →
      (real_f32 (vals x.val k) / 2 ^ bits = 0 ∨
        (2 : ℝ) ^ (-126 : ℤ) ≤ |real_f32 (vals x.val k) / 2 ^ bits|) →
      (vals r.val k).isFinite = true ∧
        real_f32 (vals r.val k) = real_f32 (vals x.val k) / 2 ^ bits ⦄ := by
  obtain ⟨r, hr, hv⟩ := delay.exists_ok_of_spec (rescale_f32_eq x)
  rw [hr, WP.spec_ok]
  have hlen : r.length = x.length := by
    have := congrArg List.length hv
    simpa using this
  refine ⟨hlen, fun k hk hf hs => ?_⟩
  have hkr : k < r.val.length := by have := hlen; simp only [Slice.length] at this hk; omega
  have hkx : k < x.val.length := by simpa using hk
  have e : vals r.val k = vals x.val k * rescaleFactor_f32 (2 ^ bits) := by
    rw [vals_eq _ _ hkr, vals_eq _ _ hkx]
    simp only [hv, List.getElem_map, hn]
  rw [e]
  generalize vals x.val k = v at hf hs ⊢
  obtain ⟨hmf, hm⟩ := rescaleFactor_two_pow_f32 bits hbits
  have e2 : real_f32 v * real_f32 (rescaleFactor_f32 (2 ^ bits)) = real_f32 v / 2 ^ bits := by
    rw [hm, zpow_neg, zpow_natCast]; rfl
  have hb : |real_f32 v * real_f32 (rescaleFactor_f32 (2 ^ bits))| ≤ maxFinite_f32 := by
    rw [e2, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ bits by positivity)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
      (abs_real_le_maxFinite_f32 v hf)
  have hrf := isFinite_mul_f32 v _ hf hmf hb
  refine ⟨hrf, ?_⟩
  rw [real_mul_f32 v _ hf hmf hrf, e2]
  exact Model.roundAt_of_genericFormat _
    (mid_side.genericFormat_div_two_pow _ _ _ (mid_side.genericFormat_real_f32 v hf)
      (by rw [mid_side.minSubnormalExponent_f32, mid_side.fracWidth_f32]; exact hs))

end conjure_dsp_lib.fft_real

end
