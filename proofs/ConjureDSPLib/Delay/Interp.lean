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
# The interpolated delay reads: facts shared by both precisions

`tap_index_spec` and `wrap_index_spec` describe the index arithmetic of `read_interp_f64` and
`read_interp_f32`: the index of the sample `k` samples back from the write index, and moving an
index on by one with wrap-around. Neither mentions a float. `lagrange4_real_abs_le` is about the
interpolation formula in exact arithmetic.

For the read from delay 0 (`read_interp_with_input_f64` / `_f32`), `tapIn` names the sample at a
delay, with the input at delay 0, and in exact arithmetic: `lagrange4_real_neg_one`,
`lagrange4_real_zero` and `lagrange4_real_one` (the formula at `t = -1`, 0 and 1),
`lagrange4_real_abs_le_of_nonpos` (its size for `-1 ≤ t ≤ 0`), `interpIn_real` (the read as a
function of a real delay `D ≥ 0`, before the clamp at `L - 2`), `interpIn_real_natCast` (at a
whole-number delay it is the sample there), `interpIn_real_cubic` (it reproduces cubics exactly)
and `interpIn_real_continuous` (it is continuous).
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

/-- The exact formula at `t = 0` is the second sample. -/
theorem lagrange4_real_zero (xm1 x0 x1 x2 : ℝ) : lagrange4_real 0 xm1 x0 x1 x2 = x0 := by
  unfold lagrange4_real; ring

/-- The exact formula at `t = 1` is the third sample. -/
theorem lagrange4_real_one (xm1 x0 x1 x2 : ℝ) : lagrange4_real 1 xm1 x0 x1 x2 = x1 := by
  unfold lagrange4_real; ring

/-- The exact formula at `t = -1` is the first sample. -/
theorem lagrange4_real_neg_one (xm1 x0 x1 x2 : ℝ) : lagrange4_real (-1) xm1 x0 x1 x2 = xm1 := by
  unfold lagrange4_real; ring

/-- **Size below a delay of 1, in exact arithmetic.** For `-1 ≤ t ≤ 0` and four samples at most `M`
in size, the exact formula is at most `(1 + (-t)·(1 + t)·(2 - t))·M ≤ 1.64·M` in size. -/
theorem lagrange4_real_abs_le_of_nonpos (t xm1 x0 x1 x2 M : ℝ) (h0 : -1 ≤ t) (h1 : t ≤ 0)
    (hm1 : |xm1| ≤ M) (hx0 : |x0| ≤ M) (hx1 : |x1| ≤ M) (hx2 : |x2| ≤ M) :
    |lagrange4_real t xm1 x0 x1 x2| ≤ (1 + -t * (1 + t) * (2 - t)) * M ∧
      (1 + -t * (1 + t) * (2 - t)) * M ≤ 1.64 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hm1
  obtain ⟨u, rfl⟩ : ∃ u, t = -u := ⟨-t, (neg_neg t).symm⟩
  have hu0 : 0 ≤ u := by linarith
  have hu1 : 0 ≤ 1 - u := by linarith
  have a : 0 ≤ u * (1 + u) * (2 + u) / 6 := by positivity
  have b : 0 ≤ (1 - u) * (1 + u) * (2 + u) / 2 := by positivity
  have c : 0 ≤ (1 - u) * u * (2 + u) / 2 := by positivity
  have d : 0 ≤ (1 - u) * u * (1 + u) / 6 := by positivity
  have e : lagrange4_real (-u) xm1 x0 x1 x2 =
      u * (1 + u) * (2 + u) / 6 * xm1 + (1 - u) * (1 + u) * (2 + u) / 2 * x0 -
        (1 - u) * u * (2 + u) / 2 * x1 + (1 - u) * u * (1 + u) / 6 * x2 := by
    unfold lagrange4_real; ring
  constructor
  · rw [e]
    rw [abs_le] at hm1 hx0 hx1 hx2 ⊢
    have l1 := mul_le_mul_of_nonneg_left hm1.1 a
    have l2 := mul_le_mul_of_nonneg_left hm1.2 a
    have l3 := mul_le_mul_of_nonneg_left hx0.1 b
    have l4 := mul_le_mul_of_nonneg_left hx0.2 b
    have l5 := mul_le_mul_of_nonneg_left hx1.1 c
    have l6 := mul_le_mul_of_nonneg_left hx1.2 c
    have l7 := mul_le_mul_of_nonneg_left hx2.1 d
    have l8 := mul_le_mul_of_nonneg_left hx2.2 d
    constructor <;> linarith
  · refine mul_le_mul_of_nonneg_right ?_ hM
    nlinarith [mul_nonneg hu0 (sq_nonneg (u - 0.55)), sq_nonneg (u - 0.548)]

/-- The read from delay 0 in exact arithmetic, before the clamp at `L - 2`: with `s k` the sample at
delay `k` (`s 0` the input), `n` the larger of `⌊D⌋₊` and 1, and `t = D - n`, the exact formula over
the samples at delays `n - 1`, `n`, `n + 1` and `n + 2`. -/
noncomputable def interpIn_real (s : ℕ → ℝ) (D : ℝ) : ℝ :=
  lagrange4_real (D - (max ⌊D⌋₊ 1 : ℕ)) (s (max ⌊D⌋₊ 1 - 1)) (s (max ⌊D⌋₊ 1))
    (s (max ⌊D⌋₊ 1 + 1)) (s (max ⌊D⌋₊ 1 + 2))

/-- The cubic through the samples at delays `j - 1`, `j`, `j + 1` and `j + 2`, at the delay `D`. -/
noncomputable def interpPiece_real (s : ℕ → ℝ) (j : ℕ) (D : ℝ) : ℝ :=
  lagrange4_real (D - j) (s (j - 1)) (s j) (s (j + 1)) (s (j + 2))

/-- Up to a delay of 2, the exact read is one cubic, through the samples at delays 0 to 3. -/
theorem interpIn_real_of_le_two (s : ℕ → ℝ) (D : ℝ) (h : D ≤ 2) :
    interpIn_real s D = interpPiece_real s 1 D := by
  rcases eq_or_lt_of_le h with rfl | h
  · unfold interpIn_real interpPiece_real
    rw [show ⌊(2 : ℝ)⌋₊ = 2 from Nat.floor_ofNat 2, show max 2 1 = 2 from rfl,
      show (2 : ℝ) - ((2 : ℕ) : ℝ) = 0 by norm_num, show (2 : ℝ) - ((1 : ℕ) : ℝ) = 1 by norm_num,
      lagrange4_real_zero, lagrange4_real_one]
  · have : ⌊D⌋₊ < 2 := (Nat.floor_lt' (by norm_num)).mpr (by exact_mod_cast h)
    unfold interpIn_real interpPiece_real
    rw [show max ⌊D⌋₊ 1 = 1 by omega]

/-- Between two neighboring whole-number delays `j` and `j + 1`, both included, `j ≥ 1`, the exact
read is one cubic. -/
theorem interpIn_real_of_mem (s : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j) (D : ℝ) (h1 : (j : ℝ) ≤ D)
    (h2 : D ≤ j + 1) : interpIn_real s D = interpPiece_real s j D := by
  unfold interpIn_real interpPiece_real
  rcases eq_or_lt_of_le h2 with rfl | h2
  · rw [show ⌊(j : ℝ) + 1⌋₊ = j + 1 by exact_mod_cast Nat.floor_natCast (R := ℝ) (j + 1),
      show max (j + 1) 1 = j + 1 by omega, Nat.cast_add_one, sub_self, add_sub_cancel_left,
      lagrange4_real_zero, lagrange4_real_one]
  · have : ⌊D⌋₊ = j := (Nat.floor_eq_iff ((Nat.cast_nonneg j).trans h1)).mpr ⟨h1, h2⟩
    rw [this, max_eq_left hj]

/-- At a whole-number delay `k`, the exact read is the sample at delay `k`. -/
theorem interpIn_real_natCast (s : ℕ → ℝ) (k : ℕ) : interpIn_real s k = s k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [interpIn_real_of_le_two s _ (by norm_num), interpPiece_real,
      show ((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = -1 by norm_num, lagrange4_real_neg_one]
  · rw [interpIn_real_of_mem s k hk _ le_rfl (by linarith), interpPiece_real, sub_self,
      lagrange4_real_zero]

/-- **Cubics are reproduced exactly**, in exact arithmetic: if the samples follow a polynomial of
degree at most 3 in the delay, the exact read at any delay is that polynomial there. -/
theorem interpIn_real_cubic (s : ℕ → ℝ) (c0 c1 c2 c3 : ℝ)
    (hs : ∀ k : ℕ, s k = c0 + c1 * k + c2 * k ^ 2 + c3 * k ^ 3) (D : ℝ) :
    interpIn_real s D = c0 + c1 * D + c2 * D ^ 2 + c3 * D ^ 3 := by
  unfold interpIn_real lagrange4_real
  have h1 : 1 ≤ max ⌊D⌋₊ 1 := le_max_right _ _
  generalize max ⌊D⌋₊ 1 = n at h1
  simp only [hs]
  push_cast [Nat.cast_sub h1]
  ring

/-- **Continuity, in exact arithmetic.** For any samples, the exact read is a continuous function of
the delay. -/
theorem interpIn_real_continuous (s : ℕ → ℝ) : Continuous (interpIn_real s) := by
  have hcont : ∀ j : ℕ, Continuous (interpPiece_real s j) := by
    intro j
    unfold interpPiece_real lagrange4_real
    fun_prop
  rw [continuous_iff_continuousAt]
  intro D
  rcases lt_or_ge D 2 with hD | hD
  · refine (hcont 1).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hD] with y hy
    exact interpIn_real_of_le_two s y (le_of_lt hy)
  · have h0 : 0 ≤ D := by linarith
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · -- On `(⌈D⌉ - 1, D]` it is one cubic.
      have hc1 := Nat.le_ceil D
      have hc2 := Nat.ceil_lt_add_one h0
      have hc3 : 2 ≤ ⌈D⌉₊ := by exact_mod_cast hD.trans hc1
      obtain ⟨j, hj⟩ : ∃ j, ⌈D⌉₊ = j + 1 := ⟨⌈D⌉₊ - 1, by omega⟩
      rw [hj] at hc1 hc2
      push_cast at hc1 hc2
      refine ((hcont j).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
        (interpIn_real_of_mem s j (by omega) D (by linarith) hc1)
      filter_upwards [Ioc_mem_nhdsLE (show (j : ℝ) < D by linarith)] with y hy
      exact interpIn_real_of_mem s j (by omega) y hy.1.le (hy.2.trans hc1)
    · -- On `[D, ⌊D⌋ + 1)` it is one cubic.
      have hf1 := Nat.floor_le h0
      have hf2 := Nat.lt_floor_add_one D
      have hf3 : 1 ≤ ⌊D⌋₊ := Nat.le_floor (by push_cast; linarith)
      refine ((hcont ⌊D⌋₊).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
        (interpIn_real_of_mem s _ hf3 D hf1 hf2.le)
      filter_upwards [Ico_mem_nhdsGE hf2] with y hy
      exact interpIn_real_of_mem s _ hf3 y (hf1.trans hy.1) hy.2.le

end conjure_dsp_lib.delay

end
