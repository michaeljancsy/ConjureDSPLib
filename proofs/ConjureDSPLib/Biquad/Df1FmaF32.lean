module

public import ConjureDSPLib.Biquad.Df1BlockF32
public import ConjureDSPLib.Biquad.Fma
public import ConjureDSPLib.FmaFacts

/-!
# The fused direct form I biquad in f32

About `step_df1_fma_f32`, `process_df1_fma_f32`, `process_df1_cascade_fma_f32` and
`process_df1_varying_fma_f32` from `src/biquad.rs` (the `std` feature), as Aeneas translated them.
Rust's `b.mul_add(x, z)` becomes Lean's `b.fma x z`: `b·x + z` rounded once. This file proves, for
the fused functions, the theorems that `Df1SpecF32.lean` and `Df1BlockF32.lean` prove for the
unfused ones, with `_fma` in the names:

1. The step is exactly `df1_fma_f32`; the block functions are exactly `df1Run`, `df1RunCascade` and
   `df1RunVarying` of it; none ever fails. The state is the signal, every output is the fused
   formula applied to the actual previous inputs and outputs, blocks join, and a cascade is its
   sections in turn.
2. `process_df1_fma_f32_block_error` and `process_df1_fma_f32_block_error_of_inputs`: the
   whole-block bounds of the unfused function, with the same constants (`df1ErrBound_f32`,
   `df1StepValueBound_f32`) and conditions, except that no overflow is about the fused step's own
   five results (`Df1NoOverflowFma_f32`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.biquad

/-- The output of one fused direct form I step in binary32, from the input `x`, the previous two
inputs `x1`, `x2` and the previous two outputs `y1`, `y2`, in the Rust code's order. -/
def df1Out_fma_f32 (c : CoeffsF32) (x x1 x2 y1 y2 : Float32) : Float32 :=
  (-c.a2).fma y2 ((-c.a1).fma y1 (c.b2.fma x2 (c.b1.fma x1 (c.b0 * x))))

/-- One fused direct form I step in binary32: the output and the new state. -/
def df1_fma_f32 (c : CoeffsF32) (s : Df1StateF32) (x : Float32) : Float32 × Df1StateF32 :=
  let y := df1Out_fma_f32 c x s.x1 s.x2 s.y1 s.y2
  (y, { x1 := x, x2 := s.x1, y1 := y, y2 := s.y1 })

/-- One fused Rust step is exactly `df1_fma_f32`, and cannot fail. -/
theorem step_df1_fma_f32_eq (c : CoeffsF32) (s : Df1StateF32) (x : Float32) :
    step_df1_fma_f32 c s x = ok (df1_fma_f32 c s x) := by
  simp only [step_df1_fma_f32, lift, bind_ok]
  rfl

/-- **The state is the signal.** Whatever the coefficients, one fused Rust step never fails and
leaves the state `x1 = x`, `x2 =` the old `x1`, `y1 =` the output, `y2 =` the old `y1`. -/
theorem step_df1_fma_f32_state (c : CoeffsF32) (s : Df1StateF32) (x : Float32) :
    step_df1_fma_f32 c s x ⦃ y s' => s' = { x1 := x, x2 := s.x1, y1 := y, y2 := s.y1 } ⦄ := by
  simp [step_df1_fma_f32_eq, df1_fma_f32]

/-- The loop, started at position `i`, leaves the first `i` samples alone and filters the rest. -/
theorem process_df1_fma_f32_loop_spec (c : CoeffsF32) (state : Df1StateF32) (buf : Slice Float32)
    (i : Std.Usize) (hi : i.val ≤ buf.length) :
    process_df1_fma_f32_loop c state buf i ⦃ state' buf' =>
      state' = (df1Run (df1_fma_f32 c) state (buf.val.drop i.val)).1 ∧
      buf'.val = buf.val.take i.val ++ (df1Run (df1_fma_f32 c) state (buf.val.drop i.val)).2 ⦄ := by
  unfold process_df1_fma_f32_loop
  -- Invariant on the loop state `(s, b, j)`: finishing the job from here (keep `b`'s first `j`
  -- samples, filter the rest from state `s`) gives the same answer as from the start.
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.2.1.length ∧
      (df1Run (df1_fma_f32 c) x.1 (x.2.1.val.drop x.2.2.val)).1 =
        (df1Run (df1_fma_f32 c) state (buf.val.drop i.val)).1 ∧
      x.2.1.val.take x.2.2.val ++ (df1Run (df1_fma_f32 c) x.1 (x.2.1.val.drop x.2.2.val)).2 =
        buf.val.take i.val ++ (df1Run (df1_fma_f32 c) state (buf.val.drop i.val)).2)
  · rintro ⟨st, b, j⟩ ⟨hj, hst, hout⟩
    simp only at hj hst hout
    simp only [process_df1_fma_f32_loop.body, step_df1_fma_f32_eq]
    step*
    · subst fl_post
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := df1Run_set_step (df1_fma_f32 c) st b.val j.val hjl
      generalize hT : df1_fma_f32 c st (↑b)[↑j] = T at h1 h2
      obtain ⟨y, s'⟩ := T
      step*
      subst s_post
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Slice.set_length, i2_post]; omega
      · simp only [Slice.set_val_eq, i2_post]; exact h1.trans hst
      · simp only [Slice.set_val_eq, i2_post]; exact h2.trans hout
      · simp only [Slice.set_length, i2_post]; omega
    · have hjl : j.val = b.val.length := by scalar_tac
      simp [hjl] at hst hout
      exact ⟨hst, hout⟩
  · exact ⟨hi, rfl, rfl⟩

/-- The fused Rust block function never fails, and its final state and output samples are exactly
those of `df1Run`: `df1_fma_f32` applied to each sample in turn. -/
theorem process_df1_fma_f32_spec (c : CoeffsF32) (state : Df1StateF32) (buf : Slice Float32) :
    process_df1_fma_f32 c state buf ⦃ state' buf' =>
      state' = (df1Run (df1_fma_f32 c) state buf.val).1 ∧
      buf'.val = (df1Run (df1_fma_f32 c) state buf.val).2 ⦄ := by
  simpa using process_df1_fma_f32_loop_spec c state buf 0#usize (by simp)

/-- The per-sample-coefficients loop, started at position `i`, leaves the first `i` samples alone
and filters the rest with the coefficients from `i` on. -/
theorem process_df1_varying_fma_f32_loop_spec (c : Slice CoeffsF32) (state : Df1StateF32)
    (buf : Slice Float32) (i : Std.Usize) (hi : i.val ≤ buf.length) :
    process_df1_varying_fma_f32_loop c state buf i ⦃ state' buf' =>
      state' = (df1RunVarying df1_fma_f32 (c.val.drop i.val) state (buf.val.drop i.val)).1 ∧
      buf'.val = buf.val.take i.val ++
        (df1RunVarying df1_fma_f32 (c.val.drop i.val) state (buf.val.drop i.val)).2 ⦄ := by
  unfold process_df1_varying_fma_f32_loop
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.2.1.length ∧
      (df1RunVarying df1_fma_f32 (c.val.drop x.2.2.val) x.1 (x.2.1.val.drop x.2.2.val)).1 =
        (df1RunVarying df1_fma_f32 (c.val.drop i.val) state (buf.val.drop i.val)).1 ∧
      x.2.1.val.take x.2.2.val ++
          (df1RunVarying df1_fma_f32 (c.val.drop x.2.2.val) x.1 (x.2.1.val.drop x.2.2.val)).2 =
        buf.val.take i.val ++
          (df1RunVarying df1_fma_f32 (c.val.drop i.val) state (buf.val.drop i.val)).2)
  · rintro ⟨st, b, j⟩ ⟨hj, hst, hout⟩
    simp only at hj hst hout
    simp only [process_df1_varying_fma_f32_loop.body, step_df1_fma_f32_eq]
    step*
    · subst cf_post fl_post
      have hjc : j.val < c.length := by scalar_tac
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := df1RunVarying_set_step df1_fma_f32 c.val st b.val j.val hjc hjl
      generalize hT : df1_fma_f32 (↑c)[↑j] st (↑b)[↑j] = T at h1 h2
      obtain ⟨y, s'⟩ := T
      step*
      subst s_post
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Slice.set_length, i3_post]; omega
      · simp only [Slice.set_val_eq, i3_post]; exact h1.trans hst
      · simp only [Slice.set_val_eq, i3_post]; exact h2.trans hout
      · simp only [Slice.set_length, i3_post]; omega
    · -- No samples left.
      have hjl : b.val.length ≤ j.val := by scalar_tac
      simp [List.drop_eq_nil_of_le hjl, List.take_of_length_le hjl] at hst hout
      exact ⟨hst, hout⟩
    · -- No coefficients left.
      have hjc : c.val.length ≤ j.val := by scalar_tac
      simp [List.drop_eq_nil_of_le hjc, df1RunVarying] at hst hout
      exact ⟨hst, hout⟩
  · exact ⟨hi, rfl, rfl⟩

/-- The fused Rust function with one set of coefficients per sample never fails, and its final state
and output samples are exactly those of `df1RunVarying`: `df1_fma_f32` with `c[i]` applied to sample
`i`, for `i < min(c.len(), buf.len())`; the samples after those are unchanged and do not enter the
state. -/
theorem process_df1_varying_fma_f32_spec (c : Slice CoeffsF32) (state : Df1StateF32)
    (buf : Slice Float32) :
    process_df1_varying_fma_f32 c state buf ⦃ state' buf' =>
      state' = (df1RunVarying df1_fma_f32 c.val state buf.val).1 ∧
      buf'.val = (df1RunVarying df1_fma_f32 c.val state buf.val).2 ⦄ := by
  simpa using process_df1_varying_fma_f32_loop_spec c state buf 0#usize (by simp)

/-- The cascade loop, started at section `k`, leaves the first `k` states alone and runs the
sections from `k` on. -/
theorem process_df1_cascade_fma_f32_loop_spec (c : Slice CoeffsF32) (states : Slice Df1StateF32)
    (buf : Slice Float32) (k : Std.Usize) (hk : k.val ≤ states.length) :
    process_df1_cascade_fma_f32_loop c states buf k ⦃ states' buf' =>
      states'.val = states.val.take k.val ++
        (df1RunCascade df1_fma_f32 (c.val.drop k.val) (states.val.drop k.val) buf.val).1 ∧
      buf'.val =
        (df1RunCascade df1_fma_f32 (c.val.drop k.val) (states.val.drop k.val) buf.val).2 ⦄ := by
  unfold process_df1_cascade_fma_f32_loop
  apply loop.spec_decr_nat (fun x => x.1.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.1.length ∧
      x.1.val.take x.2.2.val ++
          (df1RunCascade df1_fma_f32 (c.val.drop x.2.2.val) (x.1.val.drop x.2.2.val) x.2.1.val).1 =
        states.val.take k.val ++
          (df1RunCascade df1_fma_f32 (c.val.drop k.val) (states.val.drop k.val) buf.val).1 ∧
      (df1RunCascade df1_fma_f32 (c.val.drop x.2.2.val) (x.1.val.drop x.2.2.val) x.2.1.val).2 =
        (df1RunCascade df1_fma_f32 (c.val.drop k.val) (states.val.drop k.val) buf.val).2)
  · rintro ⟨ss, b, j⟩ ⟨hj, hst, hout⟩
    simp only at hj hst hout
    simp only [process_df1_cascade_fma_f32_loop.body]
    step*
    · subst cf_post dsf_post index_mut_back_post
      have hjc : j.val < c.length := by scalar_tac
      have hjl : j.val < ss.length := by scalar_tac
      step with process_df1_fma_f32_spec as ⟨s', b', hs', hb'⟩
      obtain ⟨h1, h2⟩ := df1RunCascade_set_step df1_fma_f32 c.val ss.val b.val j.val hjc hjl
      rw [← hs', ← hb'] at h1 h2
      step as ⟨k1, k1_post⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Slice.set_length, k1_post]; omega
      · simp only [Slice.set_val_eq, k1_post]; exact h1.trans hst
      · simp only [Slice.set_val_eq, k1_post]; exact h2.trans hout
      · simp only [Slice.set_length, k1_post]; omega
    · -- No states left.
      have hjl : ss.val.length ≤ j.val := by scalar_tac
      simp [List.drop_eq_nil_of_le hjl, List.take_of_length_le hjl] at hst hout
      exact ⟨hst, hout⟩
    · -- No coefficients left.
      have hjc : c.val.length ≤ j.val := by scalar_tac
      simp [List.drop_eq_nil_of_le hjc, df1RunCascade] at hst hout
      exact ⟨hst, hout⟩
  · exact ⟨hk, rfl, rfl⟩

/-- **The fused Rust cascade** never fails, and its final states and output samples are exactly
those of `df1RunCascade`: each section, with its own coefficients and state, runs over the whole
output of the section before, for `min(c.len(), states.len())` sections; extra states are unchanged.
-/
theorem process_df1_cascade_fma_f32_spec (c : Slice CoeffsF32) (states : Slice Df1StateF32)
    (buf : Slice Float32) :
    process_df1_cascade_fma_f32 c states buf ⦃ states' buf' =>
      states'.val = (df1RunCascade df1_fma_f32 c.val states.val buf.val).1 ∧
      buf'.val = (df1RunCascade df1_fma_f32 c.val states.val buf.val).2 ⦄ := by
  simpa using process_df1_cascade_fma_f32_loop_spec c states buf 0#usize (by simp)

/-! ## The state is the signal -/

/-- **Per-sample coefficients give the time-varying difference equation.**
`process_df1_varying_fma_f32` never fails. Let `X` be the inputs and `Y` the outputs, each with the
starting state's two past samples in front (`withPast`, so sample `i` of the block is entry `i +
2`), and `n = min(c.len(), buf.len())`. Then:
- for every `i < n`, `Y[i+2]` is exactly the step's formula `df1Out_fma_f32` with the coefficients
`c[i]` applied to `X[i+2], X[i+1], X[i], Y[i+1], Y[i]`: the actual previous inputs and outputs;
- the final state is `X[n+1], X[n], Y[n+1], Y[n]`: the last two inputs and outputs;
- the samples from `n` on are unchanged. -/
theorem process_df1_varying_fma_f32_signal (c : Slice CoeffsF32) (state : Df1StateF32)
    (buf : Slice Float32) :
    process_df1_varying_fma_f32 c state buf ⦃ state' buf' =>
      let X := withPast state.x2 state.x1 buf.val
      let Y := withPast state.y2 state.y1 buf'.val
      let n := min c.val.length buf.val.length
      ∃ hY : Y.length = X.length,
        (∀ i (hc : i < c.val.length) (hx : i + 2 < X.length),
          Y[i + 2] = df1Out_fma_f32 c.val[i] X[i + 2] X[i + 1] X[i] Y[i + 1] Y[i]) ∧
        (∃ hn : n + 1 < X.length,
          state' = { x1 := X[n + 1], x2 := X[n], y1 := Y[n + 1], y2 := Y[n] }) ∧
        buf'.val.drop n = buf.val.drop n ⦄ := by
  apply WP.spec_mono (process_df1_varying_fma_f32_spec c state buf)
  rintro ⟨state', buf'⟩ ⟨hst, hbuf⟩
  obtain ⟨hY, hi, hn, h1, h2, h3, h4⟩ := df1RunVarying_signal df1_fma_f32 df1Out_fma_f32
    Df1StateF32.x1 Df1StateF32.x2 Df1StateF32.y1 Df1StateF32.y2 (fun _ _ _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) c.val state buf.val
  simp only [WP.uncurry'_pair]
  simp only [← hbuf, ← hst] at hY hi hn h1 h2 h3 h4
  refine ⟨hY, hi, ⟨hn, ?_⟩, ?_⟩
  · rw [← h1, ← h2, ← h3, ← h4]
  · have hd := df1RunVarying_drop df1_fma_f32 c.val state buf.val
    rw [← hbuf] at hd
    rcases le_total c.val.length buf.val.length with h | h
    · rwa [min_eq_left h]
    · have hl : buf'.val.length = buf.val.length := by simpa using hY
      rw [min_eq_right h, List.drop_length, ← hl, List.drop_length]

/-- **Fixed coefficients give the difference equation.** `process_df1_fma_f32` never fails. With `X`
and `Y` the inputs and outputs, each with the starting state's two past samples in front
(`withPast`, so sample `i` of the block is entry `i + 2`): every `Y[i+2]` is exactly the step's
formula `df1Out_fma_f32` applied to `X[i+2], X[i+1], X[i], Y[i+1], Y[i]`, and with `n` the block's
length the final state is `X[n+1], X[n], Y[n+1], Y[n]`. -/
theorem process_df1_fma_f32_signal (c : CoeffsF32) (state : Df1StateF32) (buf : Slice Float32) :
    process_df1_fma_f32 c state buf ⦃ state' buf' =>
      let X := withPast state.x2 state.x1 buf.val
      let Y := withPast state.y2 state.y1 buf'.val
      let n := buf.val.length
      ∃ hY : Y.length = X.length,
        (∀ i (hx : i + 2 < X.length),
          Y[i + 2] = df1Out_fma_f32 c X[i + 2] X[i + 1] X[i] Y[i + 1] Y[i]) ∧
        ∃ hn : n + 1 < X.length,
          state' = { x1 := X[n + 1], x2 := X[n], y1 := Y[n + 1], y2 := Y[n] } ⦄ := by
  apply WP.spec_mono (process_df1_fma_f32_spec c state buf)
  rintro ⟨state', buf'⟩ ⟨hst, hbuf⟩
  rw [df1Run_eq_varying] at hst hbuf
  obtain ⟨hY, hi, hn, h1, h2, h3, h4⟩ := df1RunVarying_signal df1_fma_f32 df1Out_fma_f32
    Df1StateF32.x1 Df1StateF32.x2 Df1StateF32.y1 Df1StateF32.y2 (fun _ _ _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) (List.replicate buf.val.length c) state buf.val
  simp only [WP.uncurry'_pair]
  simp only [← hbuf, ← hst, List.length_replicate, min_self, List.getElem_replicate]
    at hY hi hn h1 h2 h3 h4
  refine ⟨hY, fun i hx => hi i (by simpa using hx) hx, hn, ?_⟩
  rw [← h1, ← h2, ← h3, ← h4]

/-! ## Blocks join, and a cascade is its sections in turn -/

/-- **Two blocks join.** Let `buf` be `buf₁` followed by `buf₂`. `process_df1_fma_f32` on `buf₁`,
then on `buf₂` from the state it left, never fails, and gives the final state and the outputs
(joined) of one call on `buf`. -/
theorem process_df1_fma_f32_append (c : CoeffsF32) (state : Df1StateF32)
    (buf₁ buf₂ buf : Slice Float32)
    (h : buf.val = buf₁.val ++ buf₂.val) :
    process_df1_fma_f32 c state buf₁ ⦃ state₁ out₁ =>
      process_df1_fma_f32 c state₁ buf₂ ⦃ state₂ out₂ =>
        process_df1_fma_f32 c state buf ⦃ state' out =>
          state₂ = state' ∧ out₁.val ++ out₂.val = out.val ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (process_df1_fma_f32_spec c state buf₁)
  rintro ⟨s₁, o₁⟩ ⟨hs₁, ho₁⟩
  apply WP.spec_mono (process_df1_fma_f32_spec c s₁ buf₂)
  rintro ⟨s₂, o₂⟩ ⟨hs₂, ho₂⟩
  apply WP.spec_mono (process_df1_fma_f32_spec c state buf)
  rintro ⟨s, o⟩ ⟨hs, ho⟩
  rw [h, df1Run_append] at hs ho
  simp only [WP.uncurry'_pair]
  rw [hs₂, ho₁, ho₂, hs, ho, hs₁]
  exact ⟨rfl, rfl⟩

/-- **Two blocks join, with per-sample coefficients.** Let `buf` be `buf₁` followed by `buf₂` and
`c` be `c₁` followed by `c₂`, with as many coefficients in `c₁` as samples in `buf₁`.
`process_df1_varying_fma_f32` on `buf₁` with `c₁`, then on `buf₂` with `c₂` from the state it left,
never fails, and gives the final state and the outputs (joined) of one call on `buf` with `c`. -/
theorem process_df1_varying_fma_f32_append (c₁ c₂ c : Slice CoeffsF32) (state : Df1StateF32)
    (buf₁ buf₂ buf : Slice Float32) (h : buf.val = buf₁.val ++ buf₂.val)
    (hc : c.val = c₁.val ++ c₂.val) (hlen : c₁.length = buf₁.length) :
    process_df1_varying_fma_f32 c₁ state buf₁ ⦃ state₁ out₁ =>
      process_df1_varying_fma_f32 c₂ state₁ buf₂ ⦃ state₂ out₂ =>
        process_df1_varying_fma_f32 c state buf ⦃ state' out =>
          state₂ = state' ∧ out₁.val ++ out₂.val = out.val ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (process_df1_varying_fma_f32_spec c₁ state buf₁)
  rintro ⟨s₁, o₁⟩ ⟨hs₁, ho₁⟩
  apply WP.spec_mono (process_df1_varying_fma_f32_spec c₂ s₁ buf₂)
  rintro ⟨s₂, o₂⟩ ⟨hs₂, ho₂⟩
  apply WP.spec_mono (process_df1_varying_fma_f32_spec c state buf)
  rintro ⟨s, o⟩ ⟨hs, ho⟩
  rw [h, hc, df1RunVarying_append _ _ _ _ _ _ hlen] at hs ho
  simp only [WP.uncurry'_pair]
  rw [hs₂, ho₁, ho₂, hs, ho, hs₁]
  exact ⟨rfl, rfl⟩

/-- **Two blocks join, through a cascade.** Let `buf` be `buf₁` followed by `buf₂`.
`process_df1_cascade_fma_f32` on `buf₁`, then on `buf₂` from the states it left, never fails, and
gives the final states and the outputs (joined) of one call on `buf`. -/
theorem process_df1_cascade_fma_f32_append (c : Slice CoeffsF32) (states : Slice Df1StateF32)
    (buf₁ buf₂ buf : Slice Float32) (h : buf.val = buf₁.val ++ buf₂.val) :
    process_df1_cascade_fma_f32 c states buf₁ ⦃ states₁ out₁ =>
      process_df1_cascade_fma_f32 c states₁ buf₂ ⦃ states₂ out₂ =>
        process_df1_cascade_fma_f32 c states buf ⦃ states' out =>
          states₂ = states' ∧ out₁.val ++ out₂.val = out.val ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (process_df1_cascade_fma_f32_spec c states buf₁)
  rintro ⟨s₁, o₁⟩ ⟨hs₁, ho₁⟩
  apply WP.spec_mono (process_df1_cascade_fma_f32_spec c s₁ buf₂)
  rintro ⟨s₂, o₂⟩ ⟨hs₂, ho₂⟩
  apply WP.spec_mono (process_df1_cascade_fma_f32_spec c states buf)
  rintro ⟨s, o⟩ ⟨hs, ho⟩
  rw [h, df1RunCascade_append] at hs ho
  simp only [WP.uncurry'_pair]
  rw [hs₁] at hs₂ ho₂
  exact ⟨(Slice.eq_iff _ _).mpr (hs₂.trans hs.symm), by rw [ho₁, ho₂, ho]⟩

/-- **A cascade is its sections one after another.** Let `c` be `c₁` followed by `c₂` and `states`
be `states₁` followed by `states₂`, with as many states in `states₁` as coefficients in `c₁`.
`process_df1_cascade_fma_f32` with `c₁` and `states₁`, then with `c₂` and `states₂` over its output,
never fails, and gives the final states (joined) and the outputs of one call with `c` and
`states`. -/
theorem process_df1_cascade_fma_f32_append_sections (c₁ c₂ c : Slice CoeffsF32)
    (states₁ states₂ states : Slice Df1StateF32) (buf : Slice Float32)
    (hc : c.val = c₁.val ++ c₂.val) (hs : states.val = states₁.val ++ states₂.val)
    (hlen : c₁.length = states₁.length) :
    process_df1_cascade_fma_f32 c₁ states₁ buf ⦃ states₁' mid =>
      process_df1_cascade_fma_f32 c₂ states₂ mid ⦃ states₂' out₂ =>
        process_df1_cascade_fma_f32 c states buf ⦃ states' out =>
          states₁'.val ++ states₂'.val = states'.val ∧ out₂ = out ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (process_df1_cascade_fma_f32_spec c₁ states₁ buf)
  rintro ⟨s₁, o₁⟩ ⟨hs₁, ho₁⟩
  apply WP.spec_mono (process_df1_cascade_fma_f32_spec c₂ states₂ o₁)
  rintro ⟨s₂, o₂⟩ ⟨hs₂, ho₂⟩
  apply WP.spec_mono (process_df1_cascade_fma_f32_spec c states buf)
  rintro ⟨s, o⟩ ⟨hs', ho⟩
  rw [hc, hs, df1RunCascade_append_sections _ _ _ _ _ _ hlen] at hs' ho
  simp only [WP.uncurry'_pair]
  rw [ho₁] at hs₂ ho₂
  exact ⟨by rw [hs₁, hs₂, hs'], (Slice.eq_iff _ _).mpr (ho₂.trans ho.symm)⟩

/-! ## Whole-block error -/

/-- One step of `df1_fma_f32` from state `s` on input `x` does not overflow: `x` and the step's five
rounded results are finite. -/
def Df1StepFiniteFma_f32 (c : CoeffsF32) (s : Df1StateF32) (x : Float32) : Prop :=
  x.isFinite = true ∧ (c.b0 * x).isFinite = true ∧ (c.b1.fma s.x1 (c.b0 * x)).isFinite = true ∧
    (c.b2.fma s.x2 (c.b1.fma s.x1 (c.b0 * x))).isFinite = true ∧
    ((-c.a1).fma s.y1 (c.b2.fma s.x2 (c.b1.fma s.x1 (c.b0 * x)))).isFinite = true ∧
    (df1Out_fma_f32 c x s.x1 s.x2 s.y1 s.y2).isFinite = true

/-- No fused step overflows: running the fused filter from state `s` over the inputs, every step is
`Df1StepFiniteFma_f32`. -/
def Df1NoOverflowFma_f32 (c : CoeffsF32) : Df1StateF32 → List Float32 → Prop
  | _, [] => True
  | s, x :: xs => Df1StepFiniteFma_f32 c s x ∧ Df1NoOverflowFma_f32 c (df1_fma_f32 c s x).2 xs

/-- **One fused step's roundings in binary32.** If the coefficients and state are finite, the step
does not overflow, the input and both stored inputs are at most `M` in size and both stored outputs
at most `Yb`, then the output of `df1_fma_f32` is within `α + β·Yb` (`df1LocalErrBase_f32`,
`df1LocalErrSlope_f32`) of the exact step `df1Out_real` from the same state. -/
theorem df1_fma_f32_localErr (c : CoeffsF32) (s : Df1StateF32) (x : Float32) (Yb M : ℝ)
    (hc : CoeffsFinite_f32 c) (hs : Df1StateFinite_f32 s) (hstep : Df1StepFiniteFma_f32 c s x)
    (hX : |real_f32 x| ≤ M) (hX1 : |real_f32 s.x1| ≤ M) (hX2 : |real_f32 s.x2| ≤ M)
    (hY1 : |real_f32 s.y1| ≤ Yb) (hY2 : |real_f32 s.y2| ≤ Yb) :
    |real_f32 (df1_fma_f32 c s x).1 -
        df1Out_real (realCoeffs_f32 c) (realDf1State_f32 s) (real_f32 x)| ≤
      df1LocalErrBase_f32 c M + df1LocalErrSlope_f32 c * Yb := by
  obtain ⟨hb0, hb1, hb2, ha1, ha2⟩ := hc
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hs
  obtain ⟨hx, hp0, hs1, hs2, hs3, hy⟩ := hstep
  have hu := (Model.unitRoundoffAt_pos FloatFormat.binary32).le
  have hη := (Model.underflowErrorAt_pos FloatFormat.binary32).le
  have e1 := abs_real_fma_sub_le_f32 _ _ _ hb1 hx1 hp0 hs1
  have e2 := abs_real_fma_sub_le_f32 _ _ _ hb2 hx2 hs1 hs2
  rw [add_comm (real_f32 c.b1 * _)] at e1
  rw [add_comm (real_f32 c.b2 * _)] at e2
  -- The unfused bound, with the other four products taken as exact.
  exact df1_step_localErr (realCoeffs_f32 c) hu unitRoundoff_f32_le_small hη hX hX1 hX2 hY1 hY2
    (abs_real_mul_sub_le_f32 _ _ hb0 hx hp0) (exact_within hu hη) e1 (exact_within hu hη) e2
    (exact_within hu hη) (abs_real_neg_fma_sub_le_f32 _ _ _ ha1 hy1 hs2 hs3)
    (exact_within hu hη) (abs_real_neg_fma_sub_le_f32 _ _ _ ha2 hy2 hs3 hy)

/-- If the coefficients and starting state are finite and no step overflows, then for every `Yb`
and `M` the run of `df1_fma_f32` (as real values) satisfies `Df1WithinLocalErr` with `L = α + β·Yb`
(`df1LocalErrBase_f32 c M`, `df1LocalErrSlope_f32 c`). -/
theorem df1Run_fma_f32_withinLocalErr (c : CoeffsF32) (hc : CoeffsFinite_f32 c) (Yb M : ℝ) :
    ∀ (xs : List Float32) (s : Df1StateF32), Df1StateFinite_f32 s → Df1NoOverflowFma_f32 c s xs →
      Df1WithinLocalErr (realCoeffs_f32 c) Yb M
        (df1LocalErrBase_f32 c M + df1LocalErrSlope_f32 c * Yb)
        (realDf1State_f32 s) (xs.map real_f32) (realDf1State_f32 (df1Run (df1_fma_f32 c) s xs).1)
        ((df1Run (df1_fma_f32 c) s xs).2.map real_f32) := by
  intro xs
  induction xs with
  | nil => intro s _ _; simp [df1Run, Df1WithinLocalErr]
  | cons x xs ih =>
    intro s hs hno
    obtain ⟨hstep, hrest⟩ := hno
    have hs' : Df1StateFinite_f32 (df1_fma_f32 c s x).2 :=
      ⟨hstep.1, hs.1, hstep.2.2.2.2.2, hs.2.2.1⟩
    -- The next history, as real values: the input and output move in.
    have e : realDf1State_f32 (df1_fma_f32 c s x).2 = (real_f32 x, (realDf1State_f32 s).1,
        real_f32 (df1_fma_f32 c s x).1, (realDf1State_f32 s).2.2.1) := rfl
    have h := ih _ hs' hrest
    rw [e] at h
    simp only [df1Run, List.map_cons, Df1WithinLocalErr]
    exact ⟨fun hX h1 h2 h3 h4 => df1_fma_f32_localErr c s x Yb M hc hs hstep hX h1 h2 h3 h4, h⟩

/-- **Whole-block error of the fused Rust direct form I biquad `process_df1_fma_f32`.** Let `C` be a
`Contraction` for the real values of the stored coefficients (`realCoeffs_f32 c`), with `g =
df1ErrGain (realCoeffs_f32 c) C` and `β = df1LocalErrSlope_f32 c`. If the coefficients and the
starting state are finite, every input's and both stored inputs' real values are at most `M` in
size, no step overflows (`Df1NoOverflowFma_f32`), and `g·β < 1`, then `process_df1_fma_f32` never
fails, the buffer it returns has one sample per exact output, each sample's real value is within `E
= df1ErrBound_f32 c C M state` of the corresponding output of the textbook recurrence `df1_real`
(run on the real values of the inputs from the real values of `state`), the two inputs in the state
it leaves are exactly those of the exact final history `df1State_real`, and the two outputs in it
are within `E` of that history's. -/
theorem process_df1_fma_f32_block_error (c : CoeffsF32) (C : Contraction (realCoeffs_f32 c))
    (state : Df1StateF32) (buf : Slice Float32) (M : ℝ) (hc : CoeffsFinite_f32 c)
    (hs : Df1StateFinite_f32 state) (hno : Df1NoOverflowFma_f32 c state buf.val)
    (hx1 : |real_f32 state.x1| ≤ M) (hx2 : |real_f32 state.x2| ≤ M)
    (hM : ∀ x ∈ buf.val, |real_f32 x| ≤ M)
    (hsmall : df1ErrGain (realCoeffs_f32 c) C * df1LocalErrSlope_f32 c < 1) :
    let E := df1ErrBound_f32 c C M state
    let xs := buf.val.map real_f32
    let F := df1State_real (realCoeffs_f32 c) (realDf1State_f32 state) xs
    process_df1_fma_f32 c state buf ⦃ state' buf' =>
      List.Forall₂ (fun y e => |real_f32 y - e| ≤ E) buf'.val
          (df1_real (realCoeffs_f32 c) (realDf1State_f32 state) xs) ∧
        real_f32 state'.x1 = F.1 ∧ real_f32 state'.x2 = F.2.1 ∧
        |real_f32 state'.y1 - F.2.2.1| ≤ E ∧ |real_f32 state'.y2 - F.2.2.2| ≤ E ⦄ := by
  intro E xs F
  have hu := (Model.unitRoundoffAt_pos _ : 0 < unitRoundoff_f32).le
  have hη := (Model.underflowErrorAt_pos _ : 0 < underflowErr_f32).le
  have h := df1_block_error_real (realCoeffs_f32 c) C M _ _
    (df1LocalErrBase_nonneg _ hu hη ((abs_nonneg _).trans hx1)) (df1LocalErrSlope_nonneg _ hu)
    hsmall xs (realDf1State_f32 state) _ _ hx1 hx2 (by simpa [xs] using hM)
    (df1Run_fma_f32_withinLocalErr c hc _ M buf.val state hs hno)
  apply WP.spec_mono (process_df1_fma_f32_spec c state buf)
  rintro ⟨state', buf'⟩ ⟨hst, hbuf⟩
  simp only [WP.uncurry'_pair]
  rw [hbuf, hst]
  exact ⟨List.forall₂_map_left_iff.mp h.1, h.2⟩

/-- **One fused step does not overflow.** If the coefficients, state and input are finite, the input
and both stored inputs are at most `M` in size, both stored outputs at most `Yb`, and `V =
df1StepValueBound (realCoeffs_f32 c) η M Yb` (with binary32's `η`) is at most the largest finite
binary32 value, then none of the fused step's five operations overflows (`Df1StepFiniteFma_f32`). -/
theorem df1StepFiniteFma_f32 (c : CoeffsF32) (s : Df1StateF32) (x : Float32) (Yb M : ℝ)
    (hc : CoeffsFinite_f32 c) (hs : Df1StateFinite_f32 s) (hx : x.isFinite = true)
    (hX : |real_f32 x| ≤ M) (hX1 : |real_f32 s.x1| ≤ M) (hX2 : |real_f32 s.x2| ≤ M)
    (hY1 : |real_f32 s.y1| ≤ Yb) (hY2 : |real_f32 s.y2| ≤ Yb)
    (hcap : df1StepValueBound (realCoeffs_f32 c) underflowErr_f32 M Yb ≤ maxFinite_f32) :
    Df1StepFiniteFma_f32 c s x := by
  obtain ⟨hb0, hb1, hb2, ha1, ha2⟩ := hc
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hs
  have hu := (Model.unitRoundoffAt_pos FloatFormat.binary32).le
  have hη := (Model.underflowErrorAt_pos FloatFormat.binary32).le
  -- The unfused chain of bounds, with the other four products taken as exact.
  obtain ⟨⟨v0, -, -, -, -⟩, r⟩ := df1_step_values_le (realCoeffs_f32 c)
    (u := unitRoundoff_f32) (P0 := real_f32 (c.b0 * x)) (P1 := real_f32 c.b1 * real_f32 s.x1)
    (S1 := real_f32 (c.b1.fma s.x1 (c.b0 * x))) (P2 := real_f32 c.b2 * real_f32 s.x2)
    (S2 := real_f32 (c.b2.fma s.x2 (c.b1.fma s.x1 (c.b0 * x))))
    (Q1 := real_f32 c.a1 * real_f32 s.y1)
    (S3 := real_f32 ((-c.a1).fma s.y1 (c.b2.fma s.x2 (c.b1.fma s.x1 (c.b0 * x)))))
    (Q2 := real_f32 c.a2 * real_f32 s.y2)
    hu unitRoundoff_f32_le_small hη hX hX1 hX2 hY1 hY2
  have hp0 := isFinite_mul_f32 _ _ hb0 hx (v0.trans hcap)
  obtain ⟨w1, r⟩ := r (abs_real_mul_sub_le_f32 _ _ hb0 hx hp0) (exact_within hu hη)
  have hs1 := isFinite_fma_f32 _ _ _ hb1 hx1 hp0 (by rw [add_comm]; exact w1.trans hcap)
  have e1 := abs_real_fma_sub_le_f32 _ _ _ hb1 hx1 hp0 hs1
  rw [add_comm (real_f32 c.b1 * _)] at e1
  obtain ⟨w2, r⟩ := r e1 (exact_within hu hη)
  have hs2 := isFinite_fma_f32 _ _ _ hb2 hx2 hs1 (by rw [add_comm]; exact w2.trans hcap)
  have e2 := abs_real_fma_sub_le_f32 _ _ _ hb2 hx2 hs1 hs2
  rw [add_comm (real_f32 c.b2 * _)] at e2
  obtain ⟨w3, r⟩ := r e2 (exact_within hu hη)
  have hs3 := isFinite_neg_fma_f32 _ _ _ ha1 hy1 hs2 (w3.trans hcap)
  have w4 := r (abs_real_neg_fma_sub_le_f32 _ _ _ ha1 hy1 hs2 hs3) (exact_within hu hη)
  exact ⟨hx, hp0, hs1, hs2, hs3, isFinite_neg_fma_f32 _ _ _ ha2 hy2 hs3 (w4.trans hcap)⟩

/-- **No fused overflow, from the inputs alone.** Let `C` be a `Contraction` for the real values of
the stored coefficients, `g = df1ErrGain` and `β = df1LocalErrSlope_f32 c`. If the coefficients, the
starting state and every input are finite, every input's and both stored inputs' real values are at
most `M` in size, `g·β < 1`, and `df1StepValueBound_f32 c C M s` is at most the largest finite
binary32 value, then no step overflows (`Df1NoOverflowFma_f32`). -/
theorem df1NoOverflowFma_f32_of_inputs (c : CoeffsF32) (C : Contraction (realCoeffs_f32 c))
    (s : Df1StateF32) (xs : List Float32) (M : ℝ) (hc : CoeffsFinite_f32 c)
    (hs : Df1StateFinite_f32 s) (hx1 : |real_f32 s.x1| ≤ M) (hx2 : |real_f32 s.x2| ≤ M)
    (hin : ∀ x ∈ xs, x.isFinite = true ∧ |real_f32 x| ≤ M)
    (hsmall : df1ErrGain (realCoeffs_f32 c) C * df1LocalErrSlope_f32 c < 1)
    (hcap : df1StepValueBound_f32 c C M s ≤ maxFinite_f32) :
    Df1NoOverflowFma_f32 c s xs := by
  have hu := (Model.unitRoundoffAt_pos _ : 0 < unitRoundoff_f32).le
  have hη := (Model.underflowErrorAt_pos _ : 0 < underflowErr_f32).le
  obtain ⟨hR, hE, hY, hEL, -, hI⟩ := df1_block_constants (realCoeffs_f32 c) C M
    (df1LocalErrBase_f32 c M) (df1LocalErrSlope_f32 c) (realDf1State_f32 s)
    (df1LocalErrBase_nonneg _ hu hη ((abs_nonneg _).trans hx1))
    (df1LocalErrSlope_nonneg _ hu) hx1 hx2 hsmall
  generalize exactStateBound (realCoeffs_f32 c) C M
    (stateOfHistory (realCoeffs_f32 c) (realDf1State_f32 s)) = R at hR hY hI
  generalize C.K * ((|(realCoeffs_f32 c).a1| + |(realCoeffs_f32 c).a2|) *
    (df1LocalErrBase_f32 c M + df1LocalErrSlope_f32 c * df1ComputedBound_f32 c C M s)) /
    (1 - C.ρ) = Ê at hE hEL hI
  -- The induction, with the constants fixed: the invariant keeps every computed output within
  -- `Yb`, so the next step does not overflow.
  have main : ∀ (xs : List Float32) (t : Df1StateF32) (z₁ z₂ : ℝ), Df1StateFinite_f32 t →
      (∀ x ∈ xs, x.isFinite = true ∧ |real_f32 x| ≤ M) →
      Df1Invariant (realCoeffs_f32 c) C M
        (df1OutBound (realCoeffs_f32 c) C M (realDf1State_f32 s)) R (df1ErrBound_f32 c C M s) Ê
        (realDf1State_f32 t) z₁ z₂ →
      Df1NoOverflowFma_f32 c t xs := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _ _; trivial
    | cons x xs ih =>
      intro t z₁ z₂ ht hin I
      obtain ⟨hx, hX⟩ := hin x (by simp)
      have hstep := df1StepFiniteFma_f32 c t x _ M hc ht hx hX I.x1_le I.x2_le I.y_le.1 I.y_le.2
        hcap
      have hy := df1_fma_f32_localErr c t x _ M hc ht hstep hX I.x1_le I.x2_le I.y_le.1 I.y_le.2
      exact ⟨hstep, ih _ _ _ ⟨hstep.1, ht.1, hstep.2.2.2.2.2, ht.2.2.1⟩
        (fun z hz => hin z (List.mem_cons_of_mem _ hz))
        (df1_block_step _ C hR hE hY hEL I hX hy)⟩
  exact main xs s _ _ hs hin hI

/-- **Whole-block error of the fused Rust direct form I biquad `process_df1_fma_f32`, with
conditions on the inputs only.** Under the conditions of `df1NoOverflowFma_f32_of_inputs` (with
`state` as the starting state and the buffer as the inputs), no step overflows
(`Df1NoOverflowFma_f32`), and the conclusion of `process_df1_fma_f32_block_error` holds:
`process_df1_fma_f32` never fails, each sample it returns is within `E = df1ErrBound_f32 c C M
state` of the corresponding output of the textbook recurrence `df1_real` in exact arithmetic, the
two inputs in the state it leaves are exact, and the two outputs in it are within `E` of the exact
ones. -/
theorem process_df1_fma_f32_block_error_of_inputs (c : CoeffsF32)
    (C : Contraction (realCoeffs_f32 c)) (state : Df1StateF32) (buf : Slice Float32) (M : ℝ)
    (hc : CoeffsFinite_f32 c) (hs : Df1StateFinite_f32 state)
    (hx1 : |real_f32 state.x1| ≤ M) (hx2 : |real_f32 state.x2| ≤ M)
    (hin : ∀ x ∈ buf.val, x.isFinite = true ∧ |real_f32 x| ≤ M)
    (hsmall : df1ErrGain (realCoeffs_f32 c) C * df1LocalErrSlope_f32 c < 1)
    (hcap : df1StepValueBound_f32 c C M state ≤ maxFinite_f32) :
    let E := df1ErrBound_f32 c C M state
    let xs := buf.val.map real_f32
    let F := df1State_real (realCoeffs_f32 c) (realDf1State_f32 state) xs
    Df1NoOverflowFma_f32 c state buf.val ∧
      process_df1_fma_f32 c state buf ⦃ state' buf' =>
        List.Forall₂ (fun y e => |real_f32 y - e| ≤ E) buf'.val
            (df1_real (realCoeffs_f32 c) (realDf1State_f32 state) xs) ∧
          real_f32 state'.x1 = F.1 ∧ real_f32 state'.x2 = F.2.1 ∧
          |real_f32 state'.y1 - F.2.2.1| ≤ E ∧ |real_f32 state'.y2 - F.2.2.2| ≤ E ⦄ := by
  intro E xs F
  have hno := df1NoOverflowFma_f32_of_inputs c C state buf.val M hc hs hx1 hx2 hin hsmall hcap
  exact ⟨hno, process_df1_fma_f32_block_error c C state buf M hc hs hno hx1 hx2
    (fun x hx => (hin x hx).2) hsmall⟩

end conjure_dsp_lib.biquad

end
