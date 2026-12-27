module

public import ConjureDSPLib.Smoother.BlockF32
public import ConjureDSPLib.Smoother.FmaF64

/-!
# The fused smoother on f32 audio

About `process_fma_f32` and `process_coeff_fma_f32` from `src/smoother.rs` (the `std` feature), as
Aeneas translated them. They keep the state in `f64`, run the fused binary64 step
`c.fma (x - state) state`, and round each output once to binary32. This file proves for them what
`SpecF32.lean` and `BlockF32.lean` prove for the unfused functions, with the same bounds:

1. `process_fma_f32_spec`, `process_coeff_fma_f32_spec` and
   `process_fma_f32_eq_process_coeff_fma`: what they compute.
2. `process_fma_f32_block_error_of_inputs`, `process_fma_f32_settle_of_inputs` and their
   `process_coeff_fma_f32` versions. The table rows of `BlockF32.lean` are about the bound alone, so
   they hold for the fused functions too.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.smoother

/-- The loop of `process_fma_f32`, started at position `i`, leaves the first `i` samples alone and
smooths the rest. -/
theorem process_fma_f32_loop_spec (state : Float) (buf : Slice Float32) (c : Float) (i : Std.Usize)
    (hi : i.val ≤ buf.length) :
    process_fma_f32_loop state buf c i ⦃ fun r =>
      r.2.val = buf.val.take i.val ++ (filt_fma_f64 c state
        ((buf.val.drop i.val).map Float32.castToFloat)).2.map Float.castToFloat32 ∧
      r.1 = (filt_fma_f64 c state ((buf.val.drop i.val).map Float32.castToFloat)).1 ⦄ := by
  unfold process_fma_f32_loop
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.1.length = buf.length ∧ x.2.2.val ≤ x.2.1.length ∧
      x.2.1.val.take x.2.2.val ++ (filt_fma_f64 c x.1
          ((x.2.1.val.drop x.2.2.val).map Float32.castToFloat)).2.map Float.castToFloat32 =
        buf.val.take i.val ++ (filt_fma_f64 c state
          ((buf.val.drop i.val).map Float32.castToFloat)).2.map Float.castToFloat32 ∧
      (filt_fma_f64 c x.1 ((x.2.1.val.drop x.2.2.val).map Float32.castToFloat)).1 =
        (filt_fma_f64 c state ((buf.val.drop i.val).map Float32.castToFloat)).1)
  · rintro ⟨st, b, j⟩ ⟨hlen, hj, hout, hst⟩
    simp only at hlen hj hout hst
    simp only [process_fma_f32_loop.body, lift, bind_ok]
    step*
    · subst s_post fl_post
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := narrow_set_step (filt_fma_f64 c) (fun s x => c.fma (x - s) s)
        (fun _ _ _ => rfl) st b.val j.val hjl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · simp only [Slice.set_length, i2_post]; omega
      · simp only [Slice.set_val_eq, i2_post]; exact h1.trans hout
      · simp only [Slice.set_val_eq, i2_post]; exact h2.trans hst
      · simp only [Slice.set_length, i2_post]; omega
    · have hjl : j.val = b.length := by scalar_tac
      simp [hjl, filt_fma_f64] at hout hst
      exact ⟨by simpa using hout, by simpa using hst⟩
  · exact ⟨rfl, hi, rfl, rfl⟩

/-- The loop of `process_coeff_fma_f32`, started at position `i`, leaves the first `i` samples alone
and
smooths the rest. -/
theorem process_coeff_fma_f32_loop_spec (c state : Float) (buf : Slice Float32) (i : Std.Usize)
    (hi : i.val ≤ buf.length) :
    process_coeff_fma_f32_loop c state buf i ⦃ fun r =>
      r.2.val = buf.val.take i.val ++ (filt_fma_f64 c state
        ((buf.val.drop i.val).map Float32.castToFloat)).2.map Float.castToFloat32 ∧
      r.1 = (filt_fma_f64 c state ((buf.val.drop i.val).map Float32.castToFloat)).1 ⦄ := by
  unfold process_coeff_fma_f32_loop
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.1.length = buf.length ∧ x.2.2.val ≤ x.2.1.length ∧
      x.2.1.val.take x.2.2.val ++ (filt_fma_f64 c x.1
          ((x.2.1.val.drop x.2.2.val).map Float32.castToFloat)).2.map Float.castToFloat32 =
        buf.val.take i.val ++ (filt_fma_f64 c state
          ((buf.val.drop i.val).map Float32.castToFloat)).2.map Float.castToFloat32 ∧
      (filt_fma_f64 c x.1 ((x.2.1.val.drop x.2.2.val).map Float32.castToFloat)).1 =
        (filt_fma_f64 c state ((buf.val.drop i.val).map Float32.castToFloat)).1)
  · rintro ⟨st, b, j⟩ ⟨hlen, hj, hout, hst⟩
    simp only at hlen hj hout hst
    simp only [process_coeff_fma_f32_loop.body, lift, bind_ok]
    step*
    · subst s_post fl_post
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := narrow_set_step (filt_fma_f64 c) (fun s x => c.fma (x - s) s)
        (fun _ _ _ => rfl) st b.val j.val hjl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · simp only [Slice.set_length, i2_post]; omega
      · simp only [Slice.set_val_eq, i2_post]; exact h1.trans hout
      · simp only [Slice.set_val_eq, i2_post]; exact h2.trans hst
      · simp only [Slice.set_length, i2_post]; omega
    · have hjl : j.val = b.length := by scalar_tac
      simp [hjl, filt_fma_f64] at hout hst
      exact ⟨by simpa using hout, by simpa using hst⟩
  · exact ⟨rfl, hi, rfl, rfl⟩

/-- **`process_fma_f32`** never fails. With `c = 1 - a` computed once in binary64, the state it
leaves is that of
`filt_fma_f64 c` run over the samples converted to binary64, and its outputs are those of
`filt_fma_f64 c`, each rounded once to binary32. -/
theorem process_fma_f32_spec (a state : Float) (buf : Slice Float32) :
    process_fma_f32 a state buf ⦃ fun r =>
      r.2.val = (filt_fma_f64 (1 - a) state (buf.val.map Float32.castToFloat)).2.map
        Float.castToFloat32 ∧
      r.1 = (filt_fma_f64 (1 - a) state (buf.val.map Float32.castToFloat)).1 ⦄ := by
  have h := process_fma_f32_loop_spec state buf (1 - a) 0#usize (by simp)
  simp only [UScalar.ofNatCore_val_eq, List.take_zero, List.drop_zero, List.nil_append] at h
  exact h

/-- **`process_coeff_fma_f32`** never fails. With `c` as given, the state it leaves is that of
`filt_fma_f64 c` run over the samples converted to binary64, and its outputs are those of
`filt_fma_f64 c`, each rounded once to binary32. -/
theorem process_coeff_fma_f32_spec (c state : Float) (buf : Slice Float32) :
    process_coeff_fma_f32 c state buf ⦃ fun r =>
      r.2.val = (filt_fma_f64 c state (buf.val.map Float32.castToFloat)).2.map
        Float.castToFloat32 ∧
      r.1 = (filt_fma_f64 c state (buf.val.map Float32.castToFloat)).1 ⦄ := by
  have h := process_coeff_fma_f32_loop_spec c state buf 0#usize (by simp)
  simp only [UScalar.ofNatCore_val_eq, List.take_zero, List.drop_zero, List.nil_append] at h
  exact h

/-- `process_fma_f32 a` is `process_coeff_fma_f32` with the coefficient `1 - a` computed in
binary64: the
same result (outputs and final state), for every `a`, state and block. -/
theorem process_fma_f32_eq_process_coeff_fma (a state : Float) (buf : Slice Float32) :
    process_fma_f32 a state buf = process_coeff_fma_f32 (1 - a) state buf := by
  obtain ⟨⟨s1, b1⟩, e1, h1a, h1b⟩ := delay.exists_ok_of_spec (process_fma_f32_spec a state buf)
  obtain ⟨⟨s2, b2⟩, e2, h2a, h2b⟩ :=
    delay.exists_ok_of_spec (process_coeff_fma_f32_spec (1 - a) state buf)
  rw [e1, e2]
  have hs : s1 = s2 := h1b.trans h2b.symm
  have hb : b1 = b2 := (Slice.eq_iff _ _).mpr (h1a.trans h2a.symm)
  rw [hs, hb]

/-- Without overflow, the state `filt_fma_f64 c` leaves and every output it writes are finite. -/
theorem filt_fma_f64_finite (c : Float) : ∀ (xs : List Float) (s : Float), s.isFinite = true →
    NoOverflowFma_f64 c s xs →
      (filt_fma_f64 c s xs).1.isFinite = true ∧ ∀ y ∈ (filt_fma_f64 c s xs).2, y.isFinite = true :=
        by
  intro xs
  induction xs with
  | nil => intro s hs _; exact ⟨hs, by simp [filt_fma_f64]⟩
  | cons x xs ih =>
    intro s hs hno
    obtain ⟨-, -, hr, hrest⟩ := hno
    obtain ⟨h1, h2⟩ := ih _ hr hrest
    refine ⟨h1, ?_⟩
    intro y hy
    simp only [filt_fma_f64, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hr
    · exact h2 y hy

/-- The last output of `filt_fma_f64 c` is the state it leaves. -/
theorem filt_fma_f64_getLast? (c : Float) : ∀ (xs : List Float) (s : Float), xs ≠ [] →
    (filt_fma_f64 c s xs).2.getLast? = some (filt_fma_f64 c s xs).1 := by
  intro xs
  induction xs with
  | nil => intro s h; exact absurd rfl h
  | cons x xs ih =>
    intro s _
    cases xs with
    | nil => simp [filt_fma_f64]
    | cons x' xs' =>
      have h := ih (c.fma (x - s) s) (by simp)
      simp only [filt_fma_f64] at h ⊢
      rw [List.getLast?_cons_cons]
      exact h

/-- **Whole-block error of `process_coeff_fma_f32`.** Let `C` be the value of `c`, `A = 1 - C`, `S`
the value
of the starting state, `B = outBound A M S`, and `E = errBound A u₆₄ η₆₄ M S` with binary64's
rounding constants. If `c`, the starting state and every sample are finite, every sample is at most
`M` in size, `|A| + errGrowth A u₆₄ < 1`, and `B + E` is at most the largest finite binary32 value,
then `process_coeff_fma_f32` never fails, the state it leaves is finite and within `E` of the exact
smoother
`filt_real A`, and each output is finite and within `E + (u·(|e| + E) + η)` of the exact output `e`,
with `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. -/
theorem process_coeff_fma_f32_block_error_of_inputs (c state : Float) (buf : Slice Float32) (M : ℝ)
    (hc : c.isFinite = true) (hs : state.isFinite = true)
    (hin : ∀ x ∈ buf.val, x.isFinite = true ∧ |real_f32 x| ≤ M) (hM0 : 0 ≤ M)
    (hstab : |1 - real_f64 c| + errGrowth (1 - real_f64 c) unitRoundoff_f64 < 1)
    (hcap : outBound (1 - real_f64 c) M (real_f64 state) +
      errBound (1 - real_f64 c) unitRoundoff_f64 underflowErr_f64 M (real_f64 state) ≤
        maxFinite_f32) :
    let A := 1 - real_f64 c
    let E := errBound A unitRoundoff_f64 underflowErr_f64 M (real_f64 state)
    process_coeff_fma_f32 c state buf ⦃ fun r =>
      List.Forall₂ (fun y e => y.isFinite = true ∧
          |real_f32 y - e| ≤ E + (unitRoundoff_f32 * (|e| + E) + underflowErr_f32)) r.2.val
        (filt_real A (real_f64 state) (buf.val.map real_f32)).2 ∧
      r.1.isFinite = true ∧
      |real_f64 r.1 - (filt_real A (real_f64 state) (buf.val.map real_f32)).1| ≤ E ⦄ := by
  intro A E
  obtain ⟨hw, hin'⟩ := widen_inputs hin
  obtain ⟨hno, hspec⟩ := process_coeff_fma_f64_block_error_of_inputs c state (widenSlice buf) M hc
      hs
    (by rw [widenSlice_val]; exact hin') hM0
    hstab (sizeCondition_of_le_maxFinite_f32 _ M _ hM0 hstab hcap)
  obtain ⟨r, e, h1, h2⟩ := delay.exists_ok_of_spec hspec
  obtain ⟨r', e', h3, h4⟩ := delay.exists_ok_of_spec (process_coeff_fma_f64_spec c state (widenSlice
      buf))
  obtain rfl : r = r' := by rw [e] at e'; simpa using e'
  rw [h3] at h1
  rw [h4] at h2
  rw [widenSlice_val] at h1 h2 hno
  rw [hw] at h1 h2
  obtain ⟨f1, f2⟩ := filt_fma_f64_finite c _ state hs hno
  have hA : |A| < 1 := by
    have : 0 ≤ errGrowth A unitRoundoff_f64 := errGrowth_nonneg _ _ unitRoundoff_f64_nonneg
    linarith
  have hB := (filt_real_abs_le_outBound A M (real_f64 state) hA hM0 (buf.val.map real_f32) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hin y hy).2)).1
  apply WP.spec_mono (process_coeff_fma_f32_spec c state buf)
  rintro r ⟨hout, hst⟩
  rw [hout, hst]
  exact ⟨narrow_errors h1 f2 hB hcap, f1, h2⟩

/-- **Settling on a steady input, `process_coeff_fma_f32`.** With `C`, `A`, `S` and `E` as in
`process_coeff_fma_f32_block_error_of_inputs`, `X` the value of the input `x` and `n` the length of
the
block: if every sample in the buffer is `x`, `|X| ≤ M`, and that theorem's conditions hold, then the
state left is within `D = |A|^n·|S - X| + E` of `X`, and the last output is within
`D + (u·(|X| + D) + η)` of `X`, with `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. -/
theorem process_coeff_fma_f32_settle_of_inputs (c state : Float) (x : Float32) (buf : Slice Float32)
    (M : ℝ)
    (hc : c.isFinite = true) (hs : state.isFinite = true)
    (hx : x.isFinite = true) (hbuf : ∀ y ∈ buf.val, y = x) (hXM : |real_f32 x| ≤ M)
    (hstab : |1 - real_f64 c| + errGrowth (1 - real_f64 c) unitRoundoff_f64 < 1)
    (hcap : outBound (1 - real_f64 c) M (real_f64 state) +
      errBound (1 - real_f64 c) unitRoundoff_f64 underflowErr_f64 M (real_f64 state) ≤
        maxFinite_f32) :
    let A := 1 - real_f64 c
    let D := |A| ^ buf.val.length * |real_f64 state - real_f32 x| +
      errBound A unitRoundoff_f64 underflowErr_f64 M (real_f64 state)
    process_coeff_fma_f32 c state buf ⦃ fun r =>
      |real_f64 r.1 - real_f32 x| ≤ D ∧
      ∀ y ∈ r.2.val.getLast?, y.isFinite = true ∧
        |real_f32 y - real_f32 x| ≤
          D + (unitRoundoff_f32 * (|real_f32 x| + D) + underflowErr_f32) ⦄ := by
  intro A D
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hXM
  have hin : ∀ y ∈ buf.val, y.isFinite = true ∧ |real_f32 y| ≤ M := by
    intro y hy; rw [hbuf y hy]; exact ⟨hx, hXM⟩
  obtain ⟨hfx, hvx⟩ := castToFloat_real x hx
  obtain ⟨r, e, h2⟩ := delay.exists_ok_of_spec (process_coeff_fma_f64_settle_of_inputs c state
    (Float32.castToFloat x) (widenSlice buf) M hc hs hfx
    (by
      intro y hy
      rw [widenSlice_val] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      rw [hbuf z hz])
    (by rw [hvx]; exact hXM) hstab (sizeCondition_of_le_maxFinite_f32 _ M _ hM0 hstab hcap))
  obtain ⟨r', e', -, h4⟩ := delay.exists_ok_of_spec (process_coeff_fma_f64_spec c state (widenSlice
      buf))
  obtain rfl : r = r' := by rw [e] at e'; simpa using e'
  rw [h4, hvx] at h2
  rw [widenSlice_val, List.length_map] at h2
  obtain ⟨r3, e3, -, hf, hE⟩ := delay.exists_ok_of_spec
    (process_coeff_fma_f32_block_error_of_inputs c state buf M hc hs hin hM0 hstab hcap)
  obtain ⟨r4, e4, hout, hst⟩ := delay.exists_ok_of_spec (process_coeff_fma_f32_spec c state buf)
  obtain rfl : r3 = r4 := by rw [e3] at e4; simpa using e4
  rw [e3]
  simp only [WP.spec_ok]
  rw [← hst] at h2
  refine ⟨h2, ?_⟩
  intro y hy
  -- The last output is the state left, rounded once.
  have hne : buf.val.map Float32.castToFloat ≠ [] := by
    rintro h
    rw [hout, h] at hy
    simp [filt_fma_f64] at hy
  rw [hout, List.getLast?_map, filt_fma_f64_getLast? c _ state hne, ← hst] at hy
  obtain rfl : Float.castToFloat32 r3.1 = y := by simpa using hy
  -- The state left is at most the largest finite binary32 value.
  have hA : |A| < 1 := by
    have : 0 ≤ errGrowth A unitRoundoff_f64 := errGrowth_nonneg _ _ unitRoundoff_f64_nonneg
    linarith
  have hB := (filt_real_abs_le_outBound A M (real_f64 state) hA hM0 (buf.val.map real_f32) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hin y hy).2)).2
  have hsize : |real_f64 r3.1| ≤ maxFinite_f32 := by
    have h := abs_add_le (real_f64 r3.1 -
      (filt_real A (real_f64 state) (buf.val.map real_f32)).1)
      (filt_real A (real_f64 state) (buf.val.map real_f32)).1
    rw [sub_add_cancel] at h
    exact h.trans (by linarith)
  exact narrow_error_of_size _ _ _ hf h2 hsize

/-- `process_coeff_fma_f32_block_error_of_inputs` for `process_fma_f32`: `C` is the value of `1 - a`
as computed in
binary64, for a finite `a` at most 1 in size. -/
theorem process_fma_f32_block_error_of_inputs (a state : Float) (buf : Slice Float32) (M : ℝ)
    (ha : a.isFinite = true) (ha1 : |real_f64 a| ≤ 1) (hs : state.isFinite = true)
    (hin : ∀ x ∈ buf.val, x.isFinite = true ∧ |real_f32 x| ≤ M) (hM0 : 0 ≤ M)
    (hstab : |1 - real_f64 (1 - a)| + errGrowth (1 - real_f64 (1 - a)) unitRoundoff_f64 < 1)
    (hcap : outBound (1 - real_f64 (1 - a)) M (real_f64 state) +
      errBound (1 - real_f64 (1 - a)) unitRoundoff_f64 underflowErr_f64 M (real_f64 state) ≤
        maxFinite_f32) :
    let A := 1 - real_f64 (1 - a)
    let E := errBound A unitRoundoff_f64 underflowErr_f64 M (real_f64 state)
    process_fma_f32 a state buf ⦃ fun r =>
      List.Forall₂ (fun y e => y.isFinite = true ∧
          |real_f32 y - e| ≤ E + (unitRoundoff_f32 * (|e| + E) + underflowErr_f32)) r.2.val
        (filt_real A (real_f64 state) (buf.val.map real_f32)).2 ∧
      r.1.isFinite = true ∧
      |real_f64 r.1 - (filt_real A (real_f64 state) (buf.val.map real_f32)).1| ≤ E ⦄ := by
  rw [process_fma_f32_eq_process_coeff_fma]
  exact process_coeff_fma_f32_block_error_of_inputs (1 - a) state buf M
    (isFinite_one_sub_f64_of_abs_le_one a ha ha1) hs hin hM0 hstab hcap

/-- `process_coeff_fma_f32_settle_of_inputs` for `process_fma_f32`: `C` is the value of `1 - a` as
computed in
binary64, for a finite `a` at most 1 in size. -/
theorem process_fma_f32_settle_of_inputs (a state : Float) (x : Float32) (buf : Slice Float32) (M :
    ℝ)
    (ha : a.isFinite = true) (ha1 : |real_f64 a| ≤ 1) (hs : state.isFinite = true)
    (hx : x.isFinite = true) (hbuf : ∀ y ∈ buf.val, y = x) (hXM : |real_f32 x| ≤ M)
    (hstab : |1 - real_f64 (1 - a)| + errGrowth (1 - real_f64 (1 - a)) unitRoundoff_f64 < 1)
    (hcap : outBound (1 - real_f64 (1 - a)) M (real_f64 state) +
      errBound (1 - real_f64 (1 - a)) unitRoundoff_f64 underflowErr_f64 M (real_f64 state) ≤
        maxFinite_f32) :
    let A := 1 - real_f64 (1 - a)
    let D := |A| ^ buf.val.length * |real_f64 state - real_f32 x| +
      errBound A unitRoundoff_f64 underflowErr_f64 M (real_f64 state)
    process_fma_f32 a state buf ⦃ fun r =>
      |real_f64 r.1 - real_f32 x| ≤ D ∧
      ∀ y ∈ r.2.val.getLast?, y.isFinite = true ∧
        |real_f32 y - real_f32 x| ≤
          D + (unitRoundoff_f32 * (|real_f32 x| + D) + underflowErr_f32) ⦄ := by
  rw [process_fma_f32_eq_process_coeff_fma]
  exact process_coeff_fma_f32_settle_of_inputs (1 - a) state x buf M
    (isFinite_one_sub_f64_of_abs_le_one a ha ha1) hs hx hbuf hXM hstab hcap

end conjure_dsp_lib.smoother

end
