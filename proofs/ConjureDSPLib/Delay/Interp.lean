module

public import ConjureDSPLib.Delay.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.LeftRight
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Order.Filter.Basic

/-!
# The interpolated delay read: index facts shared by both precisions

`tap_index_spec` and `wrap_index_spec` describe the index arithmetic of `read_interp_f64` and
`read_interp_f32`: the index of the sample `k` samples back from the write index, and moving an
index on by one with wrap-around. Neither mentions a float. `lagrange4_real_abs_le` is about the
interpolation formula in exact arithmetic.

For the read from delay 0 (`read_interp_with_input_f64` / `_f32`), `tapIn` names the sample at a
delay, with the input at delay 0, and in exact arithmetic: `lagrange4_real_zero` and
`lagrange4_real_one` (the formula at `t = 0` and `t = 1`), `interpFromZero_real` (the read as a
function of a real delay `D ≥ 0`, before the clamp at `L - 2`), `interpFromZero_real_natCast` (at a
whole-number delay it is the sample there) and `interpFromZero_real_continuousAt` (it is
continuous at every whole-number delay from 1 up). `toUSize_toNat_eq` describes Lean's conversion
of an unpacked float (of either precision) to `usize`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.delay

/-- The index of the sample `k` samples back from the write index `w`, as the code computes
it, is `(p + L - k) mod L`. -/
theorem tap_index_spec (len w k : Std.Usize) (L p : ℕ) (hlen : len.val = L) (hL : 0 < L)
    (hw : w.val = p % L) (hk : k.val ≤ L - 1) :
    (if k ≤ w then w - k else do let i ← len - k; w + i) ⦃ r =>
      r.val = (p + L - k.val) % L ∧ r.val < L ⦄ := by
  have he := read_index_eq L p k.val k.val w.val hL (by omega) hw
  have hwL : w.val < L := by rw [hw]; exact Nat.mod_lt _ hL
  have hmin : min k.val (L - 1) = k.val := by omega
  rw [hmin] at he
  split
  · rename_i h
    have h' : k.val ≤ w.val := by scalar_tac
    step*
  · rename_i h
    have h' : ¬ k.val ≤ w.val := by scalar_tac
    step*

/-- Moving an index on by one, back to 0 at `L`: from `(q mod L)` to `((q + 1) mod L)`. -/
theorem wrap_index_spec (len i : Std.Usize) (L q : ℕ) (hlen : len.val = L) (hL : 0 < L)
    (hi : i.val = q % L + 1) :
    (if i = len then ok 0#usize else ok i) ⦃ r => r.val = (q + 1) % L ∧ r.val < L ⦄ := by
  have hs := succ_mod_eq q L hL
  have hq := Nat.mod_lt q hL
  split
  · rename_i h
    have h' : q % L + 1 = L := by rw [← hi, h, hlen]
    simp only [WP.spec_ok, h', ite_true] at hs ⊢
    exact ⟨by rw [hs]; rfl, by simp; omega⟩
  · rename_i h
    have h' : q % L + 1 ≠ L := fun e => h (UScalar.eq_of_val_eq (by rw [hi, hlen, e]))
    simp only [WP.spec_ok, h', ite_false] at hs ⊢
    exact ⟨by rw [hs, hi], by omega⟩

/-- The four-point Lagrange formula of `read_interp_f64` / `read_interp_f32` in exact
arithmetic: the same weights and sums as the code, on real numbers. -/
noncomputable def lagrange4_real (t xm1 x0 x1 x2 : ℝ) : ℝ :=
  -(t * (t - 1) * (t - 2)) / 6 * xm1 + (t + 1) * (t - 1) * (t - 2) * (1 / 2) * x0 +
    -((t + 1) * t * (t - 2)) * (1 / 2) * x1 + (t + 1) * t * (t - 1) / 6 * x2

/-- **Size of the interpolated value, in exact arithmetic.** For `0 ≤ t ≤ 1` and four samples at
most `M` in size, the exact formula is at most `(1 + t - t²)·M ≤ (5/4)·M` in size: the sizes of
the four weights add up to `1 + t - t²`. -/
theorem lagrange4_real_abs_le (t xm1 x0 x1 x2 M : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hm1 : |xm1| ≤ M) (hx0 : |x0| ≤ M) (hx1 : |x1| ≤ M) (hx2 : |x2| ≤ M) :
    |lagrange4_real t xm1 x0 x1 x2| ≤ (1 + t - t ^ 2) * M ∧ (1 + t - t ^ 2) * M ≤ 5 / 4 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hm1
  have h1t : 0 ≤ 1 - t := by linarith
  have h2t : 0 ≤ 2 - t := by linarith
  have ht1 : 0 ≤ t + 1 := by linarith
  have a : 0 ≤ t * (1 - t) * (2 - t) / 6 := div_nonneg (mul_nonneg (mul_nonneg h0 h1t) h2t) (by norm_num)
  have b : 0 ≤ (t + 1) * (1 - t) * (2 - t) / 2 :=
    div_nonneg (mul_nonneg (mul_nonneg ht1 h1t) h2t) (by norm_num)
  have c : 0 ≤ (t + 1) * t * (2 - t) / 2 := div_nonneg (mul_nonneg (mul_nonneg ht1 h0) h2t) (by norm_num)
  have d : 0 ≤ (t + 1) * t * (1 - t) / 6 := div_nonneg (mul_nonneg (mul_nonneg ht1 h0) h1t) (by norm_num)
  have e : lagrange4_real t xm1 x0 x1 x2 =
      -(t * (1 - t) * (2 - t) / 6) * xm1 + (t + 1) * (1 - t) * (2 - t) / 2 * x0 +
        (t + 1) * t * (2 - t) / 2 * x1 + -((t + 1) * t * (1 - t) / 6) * x2 := by
    unfold lagrange4_real; ring
  rw [e]
  refine ⟨?_, ?_⟩
  · have k1 := abs_add_le (-(t * (1 - t) * (2 - t) / 6) * xm1 +
        (t + 1) * (1 - t) * (2 - t) / 2 * x0 + (t + 1) * t * (2 - t) / 2 * x1)
      (-((t + 1) * t * (1 - t) / 6) * x2)
    have k2 := abs_add_le (-(t * (1 - t) * (2 - t) / 6) * xm1 +
        (t + 1) * (1 - t) * (2 - t) / 2 * x0) ((t + 1) * t * (2 - t) / 2 * x1)
    have k3 := abs_add_le (-(t * (1 - t) * (2 - t) / 6) * xm1)
        ((t + 1) * (1 - t) * (2 - t) / 2 * x0)
    rw [abs_mul, abs_neg, abs_of_nonneg a] at k3
    rw [abs_mul, abs_of_nonneg b] at k3
    rw [abs_mul, abs_of_nonneg c] at k2
    rw [abs_mul, abs_neg, abs_of_nonneg d] at k1
    have m1 := mul_le_mul_of_nonneg_left hm1 a
    have m0 := mul_le_mul_of_nonneg_left hx0 b
    have m2 := mul_le_mul_of_nonneg_left hx1 c
    have m3 := mul_le_mul_of_nonneg_left hx2 d
    have hs : t * (1 - t) * (2 - t) / 6 * M + (t + 1) * (1 - t) * (2 - t) / 2 * M +
        (t + 1) * t * (2 - t) / 2 * M + (t + 1) * t * (1 - t) / 6 * M = (1 + t - t ^ 2) * M := by
      ring
    linarith
  · have : 1 + t - t ^ 2 ≤ 5 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    exact mul_le_mul_of_nonneg_right this hM

/-! ### The read from delay 0 -/

/-- The sample at delay `k` for the interpolated read from delay 0 (`read_interp_with_input_f64` /
`_f32`): `x`, the sample arriving now, at delay 0, and otherwise the buffer's element at
`(position + L - k) mod L` (`none` only for an empty buffer). -/
def tapIn {α : Type} (buffer : Slice α) (position : Std.Usize) (x : α) (k : ℕ) : Option α :=
  if k = 0 then some x else buffer.val[(position.val + buffer.length - k) % buffer.length]?

/-- The sample at delay 0 is the input. -/
theorem tapIn_zero {α : Type} (buffer : Slice α) (position : Std.Usize) (x : α) :
    tapIn buffer position x 0 = some x := by
  simp [tapIn]

/-- The sample at a delay `k ≠ 0` is the buffer's element at `(position + L - k) mod L`. -/
theorem tapIn_of_ne_zero {α : Type} (buffer : Slice α) (position : Std.Usize) (x : α) (k : ℕ)
    (hk : k ≠ 0) :
    tapIn buffer position x k = buffer.val[(position.val + buffer.length - k) % buffer.length]? := by
  simp [tapIn, hk]

/-- Lean's conversion of an unpacked float (of either precision) to `usize`, as a natural number:
its conversion to an integer, with infinities sent to 0 and the largest `usize`, capped. -/
theorem toUSize_toNat_eq (u : Float.Model.UnpackedFloat) :
    u.toUSize.toNat = min (u.toInt 0 (USize.size - 1)).toNat (USize.size - 1) := by
  unfold Float.Model.UnpackedFloat.toUSize
  show (BitVec.ofNatClamp System.Platform.numBits _).toNat = _
  rw [BitVec.toNat_ofNatClamp, USize.size_eq_two_pow]

/-- The exact formula at `t = 0` is the second sample. -/
theorem lagrange4_real_zero (xm1 x0 x1 x2 : ℝ) : lagrange4_real 0 xm1 x0 x1 x2 = x0 := by
  unfold lagrange4_real; ring

/-- The exact formula at `t = 1` is the third sample. -/
theorem lagrange4_real_one (xm1 x0 x1 x2 : ℝ) : lagrange4_real 1 xm1 x0 x1 x2 = x1 := by
  unfold lagrange4_real; ring

/-- The read from delay 0 in exact arithmetic, before the clamp at `L - 2`: with `s k` the sample at
delay `k` (`s 0` the input), `n = ⌊D⌋₊` and `t = D - n`, the exact formula over the samples at
delays `n - 1`, `n`, `n + 1` and `n + 2`, where `n - 1` is subtraction of natural numbers, so the
sample at delay 0 stands in for delay `-1` when `n = 0`. -/
noncomputable def interpFromZero_real (s : ℕ → ℝ) (D : ℝ) : ℝ :=
  lagrange4_real (D - ⌊D⌋₊) (s (⌊D⌋₊ - 1)) (s ⌊D⌋₊) (s (⌊D⌋₊ + 1)) (s (⌊D⌋₊ + 2))

/-- At a whole-number delay `k`, the exact read is the sample at delay `k`. -/
theorem interpFromZero_real_natCast (s : ℕ → ℝ) (k : ℕ) : interpFromZero_real s k = s k := by
  unfold interpFromZero_real
  rw [Nat.floor_natCast, sub_self, lagrange4_real_zero]

/-- **Continuity, in exact arithmetic.** For any samples, the exact read is a continuous function of
the delay at every whole-number delay `k ≥ 1` (so at 1 and at 2): from below it is the formula
with `n = k - 1` at `t → 1`, from above the formula with `n = k` at `t → 0`, and both give the
sample at delay `k`. -/
theorem interpFromZero_real_continuousAt (s : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ContinuousAt (interpFromZero_real s) k := by
  have hcont : ∀ j : ℕ, Continuous fun D : ℝ =>
      lagrange4_real (D - j) (s (j - 1)) (s j) (s (j + 1)) (s (j + 2)) := by
    intro j
    unfold lagrange4_real
    fun_prop
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · -- On `(k - 1, k]` it is the formula with `n = k - 1`.
    refine ((hcont (k - 1)).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · have hmem : Set.Ioc ((k : ℝ) - 1) k ∈ nhdsWithin (k : ℝ) (Set.Iic (k : ℝ)) :=
        Ioc_mem_nhdsLE (by linarith)
      filter_upwards [hmem] with D hD
      rcases eq_or_lt_of_le hD.2 with h | h
      · rw [h, interpFromZero_real_natCast, hk1, sub_sub_cancel, lagrange4_real_one,
          Nat.sub_add_cancel hk]
      · have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hD0 : 0 ≤ D := by linarith [hD.1]
        have hfl : ⌊D⌋₊ = k - 1 := by
          rw [Nat.floor_eq_iff hD0, hk1]
          exact ⟨hD.1.le, by linarith⟩
        show lagrange4_real _ _ _ _ _ = _
        rw [hfl]
    · rw [interpFromZero_real_natCast, hk1, sub_sub_cancel, lagrange4_real_one,
        Nat.sub_add_cancel hk]
  · -- On `[k, k + 1)` it is the formula with `n = k`.
    refine ((hcont k).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ ?_
    · have hmem : Set.Ico (k : ℝ) (k + 1) ∈ nhdsWithin (k : ℝ) (Set.Ici (k : ℝ)) :=
        Ico_mem_nhdsGE (by linarith)
      filter_upwards [hmem] with D hD
      have hfl : ⌊D⌋₊ = k := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hD.1)]
        exact ⟨hD.1, hD.2⟩
      show lagrange4_real _ _ _ _ _ = _
      rw [hfl]
    · rw [interpFromZero_real_natCast, sub_self, lagrange4_real_zero]

end conjure_dsp_lib.delay

end
