module

public import Aeneas
public import ConjureDSPLib.Biquad.Df1

/-!
# The smoothed state-variable filter: facts shared by both precisions

None of these mentions a float format, so `SpecF64.lean` and `SpecF32.lean` both use them, for the
unfused and the fused functions:

- `pred`: taking one off a `usize`, stopping at 0; `period`: the control period, with 0 read as 1;
- `countdownNext`, `countdownNext_iterate_eq_zero_iff`: when the countdown is 0;
- `blockLoop`, `blockLoop_spec`: the block loop of any per-sample function that never fails runs it
  over the samples in turn (`biquad.df1Run`);
- `df1RunVarying_const`: one set of coefficients per sample, all equal, is running with that set.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.biquad (df1Run df1RunVarying df1Run_set_step)

namespace conjure_dsp_lib.svf_smoothed

/-- `n - 1` as a `usize`, or 0 when `n = 0`. -/
def pred (n : Std.Usize) : Std.Usize :=
  Std.UScalar.ofNatCore (n.val - 1) (lt_of_le_of_lt (Nat.sub_le _ _) n.hBounds)

@[simp] theorem pred_val (n : Std.Usize) : (pred n).val = n.val - 1 :=
  Std.UScalar.ofNatCore_val_eq _

/-- The number of samples from one redesign to the next: `control_period`, with 0 read as 1. -/
def period (control_period : Std.Usize) : Std.Usize :=
  if control_period.val = 0 then 1#usize else control_period

theorem period_val (P : Std.Usize) : (period P).val = max P.val 1 := by
  unfold period
  split_ifs with h
  · simp [h]
  · omega

/-! ## The countdown -/

/-- The countdown after one more sample, for a control period `p`: reset to `p` if it was 0, then
one taken off. -/
def countdownNext (p c : ℕ) : ℕ := (if c = 0 then p else c) - 1

/-- While it does not pass 0, the countdown goes down by one a sample. -/
theorem countdownNext_iterate_of_le (p c n : ℕ) (hn : n ≤ c) :
    (countdownNext p)^[n] c = c - n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp only [countdownNext, show c - n ≠ 0 by omega, ite_false]
    omega

/-- From 0, the countdown is 0 again after `p` samples, and not before. -/
theorem countdownNext_iterate_zero (p n : ℕ) (h0 : n ≠ 0) (hn : n ≤ p) :
    (countdownNext p)^[n] 0 = p - n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [Function.iterate_succ_apply]
  have h1 : countdownNext p 0 = p - 1 := by simp [countdownNext]
  rw [h1, countdownNext_iterate_of_le _ _ _ (by omega)]
  omega

/-- **When the countdown is 0.** Starting at `c`, with a period `p ≥ 1`, the countdown is 0 after
`n` samples exactly when `n ≥ c` and `n - c` is a multiple of `p`. -/
theorem countdownNext_iterate_eq_zero_iff (p c n : ℕ) (hp : 1 ≤ p) :
    (countdownNext p)^[n] c = 0 ↔ c ≤ n ∧ p ∣ n - c := by
  induction n using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    rcases Nat.lt_or_ge n c with h | h
    · rw [countdownNext_iterate_of_le _ _ _ h.le]
      omega
    · -- Go to the first zero, after `c` samples, and then on by one period.
      have hsplit : (countdownNext p)^[n] c = (countdownNext p)^[n - c] 0 := by
        conv_lhs => rw [← Nat.sub_add_cancel h, Function.iterate_add_apply]
        rw [countdownNext_iterate_of_le _ _ _ le_rfl, Nat.sub_self]
      rw [hsplit]
      simp only [h, true_and]
      by_cases h0 : n - c = 0
      · simp [h0]
      · by_cases hm : n - c < p
        · rw [countdownNext_iterate_zero _ _ h0 hm.le]
          exact ⟨fun h => by omega, fun hd => by have := Nat.le_of_dvd (by omega) hd; omega⟩
        · have hstep : (countdownNext p)^[n - c] 0 = (countdownNext p)^[n - c - p] 0 := by
            conv_lhs => rw [← Nat.sub_add_cancel (not_lt.mp hm), Function.iterate_add_apply]
            rw [countdownNext_iterate_zero _ _ (by omega) le_rfl, Nat.sub_self]
          rw [hstep, ih (n - c - p) (by omega) 0]
          simp only [Nat.zero_le, true_and, Nat.sub_zero]
          rw [Nat.dvd_sub_self_right]
          exact or_iff_left_of_imp fun h => (Nat.le_antisymm h (not_lt.mp hm)) ▸ dvd_rfl

/-! ## The block loop, and coefficients that stay the same -/

/-- The block loop of the module's `process` functions, for any per-sample function `step`. -/
def blockLoop {S F : Type} (step : S → F → Result (F × S)) (s : S) (buf : Slice F) :
    Result (S × Slice F) :=
  loop (fun (s, b, i) => do
    let i1 := Slice.len b
    if i < i1
    then
      let x ← Slice.index_usize b i
      let (y, s1) ← step s x
      let b1 ← Slice.update b i y
      let i2 ← i + 1#usize
      ok (ControlFlow.cont (s1, b1, i2))
    else ok (ControlFlow.done (s, b))) (s, buf, 0#usize)

/-- The block loop of a per-sample function that always returns `next s x` never fails, and gives
the final state and outputs of running `next` over the samples in turn. -/
theorem blockLoop_spec {S F : Type} (step : S → F → Result (F × S))
    (next : S → F → F × S) (hstep : ∀ s x, step s x = ok (next s x)) (s : S) (buf : Slice F) :
    blockLoop step s buf ⦃ s' buf' =>
      s' = (df1Run next s buf.val).1 ∧ buf'.val = (df1Run next s buf.val).2 ⦄ := by
  unfold blockLoop
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.2.1.length ∧
      (df1Run next x.1 (x.2.1.val.drop x.2.2.val)).1 = (df1Run next s buf.val).1 ∧
      x.2.1.val.take x.2.2.val ++ (df1Run next x.1 (x.2.1.val.drop x.2.2.val)).2 =
        (df1Run next s buf.val).2)
  · rintro ⟨st, b, j⟩ ⟨hj, hst, hout⟩
    simp only at hj hst hout
    simp only [hstep]
    step*
    · subst x_post
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := df1Run_set_step next st b.val j.val hjl
      generalize hT : next st (↑b)[↑j] = T at h1 h2
      obtain ⟨y, s'⟩ := T
      step*
      subst b1_post
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Slice.set_length, i2_post]; omega
      · simp only [Slice.set_val_eq, i2_post]; exact h1.trans hst
      · simp only [Slice.set_val_eq, i2_post]; exact h2.trans hout
      · simp only [Slice.set_length, i2_post]; omega
    · have hjl : b.val.length ≤ j.val := by scalar_tac
      simp [List.drop_eq_nil_of_le hjl, List.take_of_length_le hjl] at hst hout
      exact ⟨hst, hout⟩
  · exact ⟨by simp, by simp, by simp⟩

/-- One set of coefficients per sample, all equal to `c`, is running with `c` throughout. -/
theorem df1RunVarying_const {C S F : Type} (flt : C → S → F → F × S) (c : C) (cs : List C)
    (s : S) (xs : List F) (hlen : cs.length = xs.length) (h : ∀ a ∈ cs, a = c) :
    df1RunVarying flt cs s xs = df1Run (flt c) s xs := by
  rw [biquad.df1Run_eq_varying, ← hlen, List.eq_replicate_of_mem h, List.length_replicate]

end conjure_dsp_lib.svf_smoothed

end
