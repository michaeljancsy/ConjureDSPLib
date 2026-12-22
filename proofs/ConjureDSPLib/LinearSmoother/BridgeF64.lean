module

public import ConjureDSPLib.LinearSmoother.SpecF64
public import ConjureDSPLib.LinearSmoother.Basic
public import ConjureDSPLib.Gain.BridgeF64
public import ConjureDSPLib.Gain.Line

/-!
# The linear smoother in f64: distance from the exact straight line

`rampValue_f64_error`: with the starting value `S` and the target `T` finite and at most
`2^1020` in size, and `1 ≤ n ≤ 2^53` steps, the value after `k < n` steps,
`rampValue_f64 start target n k = target - ((target - start) / n) * (n - k)` in binary64, is
finite and within `u·|T| + 5u·|T - S| + (2n + 4)·η` of the straight line `S + (T - S)·k/n`
(`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`). The real-number argument is the gain ramp's (`gain.ramp_error_real`),
run from the target backwards.

`rampValue_f64_unit`: the ramp from a value from 0 to 1 to exactly 0 or 1, over at most `2^53`
steps, is finite and never leaves the range from 0 to 1. `UnitFade_f64`: a smoother whose value is,
and stays, between 0 and 1; `unitFade_f64_of_rest`: one at rest at such a value is one.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.gain (castNat_f64 rampStep_f64)

namespace conjure_dsp_lib.linear_smoother

/-- **Close to the exact straight line.** When `start` and `target` are finite and at most
`2^1020` in size, `1 ≤ n ≤ 2^53` and `k < n`: `rampValue_f64 start target n k` is finite, and its
real value is within `u·|T| + 5u·|T - S| + (2n + 4)·η` of `S + (T - S)·k/n`, where `S` and `T`
are the real values of `start` and `target`, `u = 2⁻⁵³` the unit roundoff and `η = 2⁻¹⁰⁷⁵` the
underflow error. -/
theorem rampValue_f64_error (start target : Float) (n k : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 53)
    (hk : k < n) (hS : start.isFinite = true) (hT : target.isFinite = true)
    (hSb : |real_f64 start| ≤ 2 ^ 1020) (hTb : |real_f64 target| ≤ 2 ^ 1020) :
    (rampValue_f64 start target n k).isFinite = true ∧
      |real_f64 (rampValue_f64 start target n k) -
          (real_f64 start + (real_f64 target - real_f64 start) * k / n)| ≤
        unitRoundoff_f64 * |real_f64 target| +
          5 * unitRoundoff_f64 * |real_f64 target - real_f64 start| +
          (2 * n + 4) * underflowErr_f64 := by
  obtain ⟨hDf, hsf, e1, e2⟩ := gain.rampStep_f64_facts start target n hn1 hn hS hT hSb hTb
  have hu0 : 0 ≤ unitRoundoff_f64 := by rw [unitRoundoff_f64_eq]; positivity
  have hu := unitRoundoff_f64_le
  have hη := underflowErr_f64_nonneg
  have hmax := maxFinite_f64_ge
  have hB1 : (1 : ℝ) ≤ 2 ^ 1020 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 1020 = B at hmax hB1 hSb hTb
  have hr : n - k ≤ 2 ^ 53 := by omega
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hNη : (n : ℝ) * underflowErr_f64 ≤ 1 := mul_underflowErr_f64_le n (by exact_mod_cast hn)
  have hrN : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have hη1 : underflowErr_f64 ≤ 1 := by
    have := le_mul_of_one_le_left hη hN1
    linarith
  have hDb : |real_f64 target - real_f64 start| ≤ 2 * B := by
    have := abs_sub (real_f64 target) (real_f64 start); linarith
  have hd := gain.abs_rounded_le _ _ _ _ hu e1
  have hcrf := gain.isFinite_castNat_f64 (n - k) (hr.trans (by norm_num))
  have hcrr := gain.real_castNat_f64 (n - k) hr
  have hq := gain.ramp_abs_si_le _ _ _ _ _ _ hu hη hN1 (Nat.cast_nonneg _) hrN e2
  -- The product.
  have hpf : (rampStep_f64 start target n * castNat_f64 (n - k)).isFinite = true :=
    isFinite_mul_f64 _ _ hsf hcrf (by rw [hcrr]; linarith)
  have e3 := abs_real_mul_sub_le_f64 _ _ hsf hcrf hpf
  rw [hcrr] at e3
  have hp := gain.abs_rounded_le _ _ _ _ hu e3
  -- The difference.
  have hvf : (rampValue_f64 start target n k).isFinite = true := by
    apply isFinite_sub_f64 _ _ hT hpf
    have := abs_sub (real_f64 target) (real_f64 (rampStep_f64 start target n * castNat_f64 (n - k)))
    linarith
  have e4 := abs_real_sub_sub_le_f64 _ _ hT hpf hvf
  refine ⟨hvf, ?_⟩
  -- The gain ramp's argument, with every quantity but the target negated.
  have h := gain.ramp_error_real unitRoundoff_f64 underflowErr_f64 (real_f64 target)
    (-(real_f64 target - real_f64 start)) (-real_f64 (target - start))
    (-real_f64 (rampStep_f64 start target n))
    (-real_f64 (rampStep_f64 start target n * castNat_f64 (n - k)))
    (real_f64 (rampValue_f64 start target n k)) n ((n - k : ℕ) : ℝ) hu0 hu hη hN1
    (Nat.cast_nonneg _) hrN
    (by rw [show -real_f64 (target - start) - -(real_f64 target - real_f64 start) =
          -(real_f64 (target - start) - (real_f64 target - real_f64 start)) by ring, abs_neg,
          abs_neg]; exact e1)
    (by rw [show -real_f64 (rampStep_f64 start target n) - -real_f64 (target - start) / n =
          -(real_f64 (rampStep_f64 start target n) - real_f64 (target - start) / n) by ring,
          abs_neg, neg_div, abs_neg]; exact e2)
    (by rw [show -real_f64 (rampStep_f64 start target n * castNat_f64 (n - k)) -
            -real_f64 (rampStep_f64 start target n) * ((n - k : ℕ) : ℝ) =
          -(real_f64 (rampStep_f64 start target n * castNat_f64 (n - k)) -
            real_f64 (rampStep_f64 start target n) * ((n - k : ℕ) : ℝ)) by ring, abs_neg,
          neg_mul, abs_neg]; exact e3)
    (by rw [← sub_eq_add_neg]; exact e4)
  rw [abs_neg] at h
  have hline : real_f64 target + -(real_f64 target - real_f64 start) * ((n - k : ℕ) : ℝ) / n =
      real_f64 start + (real_f64 target - real_f64 start) * k / n := by
    rw [Nat.cast_sub hk.le]
    field_simp
    ring
  rw [hline] at h
  exact h

/-! ## Ramps and smoothers that stay between 0 and 1 -/

/-- `f` is finite, with a value from 0 to 1. -/
def InUnit_f64 (f : Float) : Prop := f.isFinite = true ∧ 0 ≤ real_f64 f ∧ real_f64 f ≤ 1

/-- **The ramp stays between 0 and 1.** From a finite `start` of value 0 to 1 to a finite
`target` of value 0 or 1 over `1 ≤ n ≤ 2^53` steps, the value after `1 ≤ k < n` steps is finite and
from 0 to 1. -/
theorem rampValue_f64_unit (start target : Float) (n k : ℕ) (hn : n ≤ 2 ^ 53) (hk1 : 1 ≤ k)
    (hk : k < n) (hS : InUnit_f64 start) (hTf : target.isFinite = true)
    (hT : real_f64 target = 0 ∨ real_f64 target = 1) :
    InUnit_f64 (rampValue_f64 start target n k) := by
  obtain ⟨hSf, hS0, hS1⟩ := hS
  have hB1 : (1 : ℝ) ≤ 2 ^ 1020 := one_le_pow₀ (by norm_num)
  have hTb : |real_f64 target| ≤ 1 := by
    rcases hT with h | h <;> rw [h] <;> norm_num
  have hSb : |real_f64 start| ≤ 1 := by rw [abs_of_nonneg hS0]; exact hS1
  have hmax := maxFinite_f64_ge
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hDf, hsf, -, e2⟩ := gain.rampStep_f64_facts start target n hn1 hn hSf hTf
    (hSb.trans hB1) (hTb.trans hB1)
  have hvf := (rampValue_f64_error start target n k hn1 hn hk hSf hTf
    (hSb.trans hB1) (hTb.trans hB1)).1
  generalize (2 : ℝ) ^ 1020 = B at hB1 hmax
  have hr : n - k ≤ 2 ^ 53 := by omega
  have hcnf := gain.isFinite_castNat_f64 n (hn.trans (by norm_num))
  have hcrf := gain.isFinite_castNat_f64 (n - k) (hr.trans (by norm_num))
  have hNr : (n : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hn
  have hN0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hMN : ((n - k : ℕ) : ℝ) + 1 ≤ n := by
    have : n - k + 1 ≤ n := by omega
    exact_mod_cast this
  -- The computed distance is at most 1 in size.
  have hD := real_sub_f64 _ _ hTf hSf hDf
  have hDb : |real_f64 (target - start)| ≤ 1 := by
    rw [hD]
    have h1 := Model.roundAt_one FloatFormat.binary64
    have hl := Model.roundAt_mono FloatFormat.binary64
      (show -1 ≤ real_f64 target - real_f64 start by
        rcases hT with h | h <;> rw [h] <;> linarith)
    have hu := Model.roundAt_mono FloatFormat.binary64
      (show real_f64 target - real_f64 start ≤ 1 by
        rcases hT with h | h <;> rw [h] <;> linarith)
    rw [show Model.roundAt FloatFormat.binary64 (-1) = -1 by simp] at hl
    rw [h1] at hu
    exact abs_le.mpr ⟨hl, hu⟩
  have hprod := ramp_abs_mul_le_one _ _ ((n - k : ℕ) : ℝ) n unitRoundoff_f64 underflowErr_f64 hDb
    (Nat.cast_nonneg _) hMN (by rw [unitRoundoff_f64_eq]; positivity) underflowErr_f64_nonneg
    (by
      rw [unitRoundoff_f64_eq]
      calc (2 : ℝ) ^ (-53 : ℤ) * n ≤ 2 ^ (-53 : ℤ) * 2 ^ 53 := by gcongr
        _ = 1 := by norm_num)
    (by
      rw [unitRoundoff_f64_eq, underflowErr_f64_eq]
      calc (2 : ℝ) ^ (-1075 : ℤ) * n * n ≤ 2 ^ (-1075 : ℤ) * 2 ^ 53 * 2 ^ 53 := by gcongr
        _ = 2 ^ (-969 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; norm_num
        _ ≤ 2 ^ (-53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    e2
  have hcr := gain.real_castNat_f64 (n - k) hr
  have hpf : (rampStep_f64 start target n * castNat_f64 (n - k)).isFinite = true :=
    isFinite_mul_f64 _ _ hsf hcrf (by rw [hcr]; linarith)
  have hs : real_f64 (rampStep_f64 start target n) =
      Model.roundAt FloatFormat.binary64 (Model.roundAt FloatFormat.binary64
        (real_f64 target - real_f64 start) / n) := by
    unfold rampStep_f64 at hsf ⊢
    rw [real_div_f64 _ _ hDf hcnf hsf, hD, gain.real_castNat_f64 n hn]
  have h := ramp_unit_real FloatFormat.binary64 _ _ _ ((n - k : ℕ) : ℝ) n hS0 hS1 hT hN0
    (Nat.cast_nonneg _) hs hprod
  refine ⟨hvf, ?_⟩
  unfold rampValue_f64 at hvf ⊢
  rw [real_sub_f64 _ _ hTf hpf hvf, real_mul_f64 _ _ hsf hcrf hpf, hcr]
  exact h

/-- The value is between 0 and 1, and stays there: so are `s.value` and its value after any
number of steps. -/
def UnitFade_f64 (s : StateF64) : Prop :=
  InUnit_f64 s.value ∧ ∀ k, 1 ≤ k → InUnit_f64 (valueAfter_f64 s k)

/-- A smoother at rest (`remaining = 0`) whose value is between 0 and 1 is a `UnitFade_f64`. -/
theorem unitFade_f64_of_rest (s : StateF64) (h0 : s.remaining.val = 0) (h : InUnit_f64 s.value) :
    UnitFade_f64 s :=
  ⟨h, fun k _ => by simpa [valueAfter_f64, h0] using h⟩

end conjure_dsp_lib.linear_smoother

end
