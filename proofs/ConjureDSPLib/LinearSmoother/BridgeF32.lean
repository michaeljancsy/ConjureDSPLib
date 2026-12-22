module

public import ConjureDSPLib.LinearSmoother.SpecF32
public import ConjureDSPLib.LinearSmoother.Basic
public import ConjureDSPLib.Gain.BridgeF32
public import ConjureDSPLib.Gain.Line

/-!
# The linear smoother in f32: distance from the exact straight line

`rampValue_f32_error`: with the starting value `S` and the target `T` finite and at most
`2^124` in size, and `1 ≤ n ≤ 2^24` steps, the value after `k < n` steps,
`rampValue_f32 start target n k = target - ((target - start) / n) * (n - k)` in binary32, is
finite and within `u·|T| + 5u·|T - S| + (2n + 4)·η` of the straight line `S + (T - S)·k/n`
(`u = 2⁻²⁴`, `η = 2⁻¹⁵⁰`). The real-number argument is the gain ramp's (`gain.ramp_error_real`),
run from the target backwards.

`rampValue_f32_unit`: the ramp from a value from 0 to 1 to exactly 0 or 1, over at most `2^24`
steps, is finite and never leaves the range from 0 to 1. `UnitFade_f32`: a smoother whose value is,
and stays, between 0 and 1; `unitFade_f32_of_rest`: one at rest at such a value is one.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.gain (castNat_f32 rampStep_f32)

namespace conjure_dsp_lib.linear_smoother

/-- **Close to the exact straight line.** When `start` and `target` are finite and at most
`2^124` in size, `1 ≤ n ≤ 2^24` and `k < n`: `rampValue_f32 start target n k` is finite, and its
real value is within `u·|T| + 5u·|T - S| + (2n + 4)·η` of `S + (T - S)·k/n`, where `S` and `T`
are the real values of `start` and `target`, `u = 2⁻²⁴` the unit roundoff and `η = 2⁻¹⁵⁰` the
underflow error. -/
theorem rampValue_f32_error (start target : Float32) (n k : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 24)
    (hk : k < n) (hS : start.isFinite = true) (hT : target.isFinite = true)
    (hSb : |real_f32 start| ≤ 2 ^ 124) (hTb : |real_f32 target| ≤ 2 ^ 124) :
    (rampValue_f32 start target n k).isFinite = true ∧
      |real_f32 (rampValue_f32 start target n k) -
          (real_f32 start + (real_f32 target - real_f32 start) * k / n)| ≤
        unitRoundoff_f32 * |real_f32 target| +
          5 * unitRoundoff_f32 * |real_f32 target - real_f32 start| +
          (2 * n + 4) * underflowErr_f32 := by
  obtain ⟨hDf, hsf, e1, e2⟩ := gain.rampStep_f32_facts start target n hn1 hn hS hT hSb hTb
  have hu0 : 0 ≤ unitRoundoff_f32 := by rw [unitRoundoff_f32_eq]; positivity
  have hu := unitRoundoff_f32_le
  have hη := underflowErr_f32_nonneg
  have hmax := maxFinite_f32_ge
  have hB1 : (1 : ℝ) ≤ 2 ^ 124 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 124 = B at hmax hB1 hSb hTb
  have hr : n - k ≤ 2 ^ 24 := by omega
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hNη : (n : ℝ) * underflowErr_f32 ≤ 1 := mul_underflowErr_f32_le n (by exact_mod_cast hn)
  have hrN : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have hη1 : underflowErr_f32 ≤ 1 := by
    have := le_mul_of_one_le_left hη hN1
    linarith
  have hDb : |real_f32 target - real_f32 start| ≤ 2 * B := by
    have := abs_sub (real_f32 target) (real_f32 start); linarith
  have hd := gain.abs_rounded_le _ _ _ _ hu e1
  have hcrf := gain.isFinite_castNat_f32 (n - k) (hr.trans (by norm_num))
  have hcrr := gain.real_castNat_f32 (n - k) hr
  have hq := gain.ramp_abs_si_le _ _ _ _ _ _ hu hη hN1 (Nat.cast_nonneg _) hrN e2
  -- The product.
  have hpf : (rampStep_f32 start target n * castNat_f32 (n - k)).isFinite = true :=
    isFinite_mul_f32 _ _ hsf hcrf (by rw [hcrr]; linarith)
  have e3 := abs_real_mul_sub_le_f32 _ _ hsf hcrf hpf
  rw [hcrr] at e3
  have hp := gain.abs_rounded_le _ _ _ _ hu e3
  -- The difference.
  have hvf : (rampValue_f32 start target n k).isFinite = true := by
    apply isFinite_sub_f32 _ _ hT hpf
    have := abs_sub (real_f32 target) (real_f32 (rampStep_f32 start target n * castNat_f32 (n - k)))
    linarith
  have e4 := abs_real_sub_sub_le_f32 _ _ hT hpf hvf
  refine ⟨hvf, ?_⟩
  -- The gain ramp's argument, with every quantity but the target negated.
  have h := gain.ramp_error_real unitRoundoff_f32 underflowErr_f32 (real_f32 target)
    (-(real_f32 target - real_f32 start)) (-real_f32 (target - start))
    (-real_f32 (rampStep_f32 start target n))
    (-real_f32 (rampStep_f32 start target n * castNat_f32 (n - k)))
    (real_f32 (rampValue_f32 start target n k)) n ((n - k : ℕ) : ℝ) hu0 hu hη hN1
    (Nat.cast_nonneg _) hrN
    (by rw [show -real_f32 (target - start) - -(real_f32 target - real_f32 start) =
          -(real_f32 (target - start) - (real_f32 target - real_f32 start)) by ring, abs_neg,
          abs_neg]; exact e1)
    (by rw [show -real_f32 (rampStep_f32 start target n) - -real_f32 (target - start) / n =
          -(real_f32 (rampStep_f32 start target n) - real_f32 (target - start) / n) by ring,
          abs_neg, neg_div, abs_neg]; exact e2)
    (by rw [show -real_f32 (rampStep_f32 start target n * castNat_f32 (n - k)) -
            -real_f32 (rampStep_f32 start target n) * ((n - k : ℕ) : ℝ) =
          -(real_f32 (rampStep_f32 start target n * castNat_f32 (n - k)) -
            real_f32 (rampStep_f32 start target n) * ((n - k : ℕ) : ℝ)) by ring, abs_neg,
          neg_mul, abs_neg]; exact e3)
    (by rw [← sub_eq_add_neg]; exact e4)
  rw [abs_neg] at h
  have hline : real_f32 target + -(real_f32 target - real_f32 start) * ((n - k : ℕ) : ℝ) / n =
      real_f32 start + (real_f32 target - real_f32 start) * k / n := by
    rw [Nat.cast_sub hk.le]
    field_simp
    ring
  rw [hline] at h
  exact h

/-! ## Ramps and smoothers that stay between 0 and 1 -/

/-- `f` is finite, with a value from 0 to 1. -/
def InUnit_f32 (f : Float32) : Prop := f.isFinite = true ∧ 0 ≤ real_f32 f ∧ real_f32 f ≤ 1

/-- **The ramp stays between 0 and 1.** From a finite `start` of value 0 to 1 to a finite
`target` of value 0 or 1 over `1 ≤ n ≤ 2^24` steps, the value after `1 ≤ k < n` steps is finite and
from 0 to 1. -/
theorem rampValue_f32_unit (start target : Float32) (n k : ℕ) (hn : n ≤ 2 ^ 24) (hk1 : 1 ≤ k)
    (hk : k < n) (hS : InUnit_f32 start) (hTf : target.isFinite = true)
    (hT : real_f32 target = 0 ∨ real_f32 target = 1) :
    InUnit_f32 (rampValue_f32 start target n k) := by
  obtain ⟨hSf, hS0, hS1⟩ := hS
  have hB1 : (1 : ℝ) ≤ 2 ^ 124 := one_le_pow₀ (by norm_num)
  have hTb : |real_f32 target| ≤ 1 := by
    rcases hT with h | h <;> rw [h] <;> norm_num
  have hSb : |real_f32 start| ≤ 1 := by rw [abs_of_nonneg hS0]; exact hS1
  have hmax := maxFinite_f32_ge
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hDf, hsf, -, e2⟩ := gain.rampStep_f32_facts start target n hn1 hn hSf hTf
    (hSb.trans hB1) (hTb.trans hB1)
  have hvf := (rampValue_f32_error start target n k hn1 hn hk hSf hTf
    (hSb.trans hB1) (hTb.trans hB1)).1
  generalize (2 : ℝ) ^ 124 = B at hB1 hmax
  have hr : n - k ≤ 2 ^ 24 := by omega
  have hcnf := gain.isFinite_castNat_f32 n (hn.trans (by norm_num))
  have hcrf := gain.isFinite_castNat_f32 (n - k) (hr.trans (by norm_num))
  have hNr : (n : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hMN : ((n - k : ℕ) : ℝ) + 1 ≤ n := by
    have : n - k + 1 ≤ n := by omega
    exact_mod_cast this
  -- The computed distance is at most 1 in size.
  have hD := real_sub_f32 _ _ hTf hSf hDf
  have hDb : |real_f32 (target - start)| ≤ 1 := by
    rw [hD]
    have h1 := Model.roundAt_one FloatFormat.binary32
    have hl := Model.roundAt_mono FloatFormat.binary32
      (show -1 ≤ real_f32 target - real_f32 start by
        rcases hT with h | h <;> rw [h] <;> linarith)
    have hu := Model.roundAt_mono FloatFormat.binary32
      (show real_f32 target - real_f32 start ≤ 1 by
        rcases hT with h | h <;> rw [h] <;> linarith)
    rw [show Model.roundAt FloatFormat.binary32 (-1) = -1 by simp] at hl
    rw [h1] at hu
    exact abs_le.mpr ⟨hl, hu⟩
  have hprod := ramp_abs_mul_le_one _ _ ((n - k : ℕ) : ℝ) n unitRoundoff_f32 underflowErr_f32 hDb
    (Nat.cast_nonneg _) hMN (by rw [unitRoundoff_f32_eq]; positivity) underflowErr_f32_nonneg
    (by
      rw [unitRoundoff_f32_eq]
      calc (2 : ℝ) ^ (-24 : ℤ) * n ≤ 2 ^ (-24 : ℤ) * 2 ^ 24 := by gcongr
        _ = 1 := by norm_num)
    (by
      rw [unitRoundoff_f32_eq, underflowErr_f32_eq]
      calc (2 : ℝ) ^ (-150 : ℤ) * n * n ≤ 2 ^ (-150 : ℤ) * 2 ^ 24 * 2 ^ 24 := by gcongr
        _ = 2 ^ (-102 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ 2 ^ (-24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    e2
  have hcr := gain.real_castNat_f32 (n - k) hr
  have hpf : (rampStep_f32 start target n * castNat_f32 (n - k)).isFinite = true :=
    isFinite_mul_f32 _ _ hsf hcrf (by rw [hcr]; linarith)
  have hs : real_f32 (rampStep_f32 start target n) =
      Model.roundAt FloatFormat.binary32 (Model.roundAt FloatFormat.binary32
        (real_f32 target - real_f32 start) / n) := by
    unfold rampStep_f32 at hsf ⊢
    rw [real_div_f32 _ _ hDf hcnf hsf, hD, gain.real_castNat_f32 n hn]
  have h := ramp_unit_real FloatFormat.binary32 _ _ _ ((n - k : ℕ) : ℝ) n hS0 hS1 hT hN0
    (Nat.cast_nonneg _) hs hprod
  refine ⟨hvf, ?_⟩
  unfold rampValue_f32 at hvf ⊢
  rw [real_sub_f32 _ _ hTf hpf hvf, real_mul_f32 _ _ hsf hcrf hpf, hcr]
  exact h

/-- The value is between 0 and 1, and stays there: so are `s.value` and its value after any
number of steps. -/
def UnitFade_f32 (s : StateF32) : Prop :=
  InUnit_f32 s.value ∧ ∀ k, 1 ≤ k → InUnit_f32 (valueAfter_f32 s k)

/-- A smoother at rest (`remaining = 0`) whose value is between 0 and 1 is a `UnitFade_f32`. -/
theorem unitFade_f32_of_rest (s : StateF32) (h0 : s.remaining.val = 0) (h : InUnit_f32 s.value) :
    UnitFade_f32 s :=
  ⟨h, fun k _ => by simpa [valueAfter_f32, h0] using h⟩

end conjure_dsp_lib.linear_smoother

end
