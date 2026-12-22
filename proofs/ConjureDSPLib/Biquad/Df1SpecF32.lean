module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Biquad.Df1

/-!
# The direct form I biquad in f32: what the translated Rust does

About `step_df1_f32`, `process_df1_f32`, `process_df1_cascade_f32` and `process_df1_varying_f32`
from `src/biquad.rs`, as Aeneas translated them. This file proves:

1. `step_df1_f32_eq`: one Rust step is exactly `df1_f32` in Lean's `Float32` (IEEE binary32), and
   never fails; `step_df1_f32_state`: the new state is `(x, old x1, y, old y1)`, whatever the
   coefficients.
2. `process_df1_f32_spec`, `process_df1_cascade_f32_spec`, `process_df1_varying_f32_spec`: the
   Rust loops never fail and give exactly `df1Run`, `df1RunCascade` and `df1RunVarying` of that
   step (`Biquad/Df1.lean`).
3. `process_df1_varying_f32_signal`, `process_df1_f32_signal`: every output is the difference
   equation applied to the actual previous inputs and outputs, and the final state is the last two
   of each.
4. `process_df1_f32_append`, `process_df1_cascade_f32_append`, `process_df1_varying_f32_append`:
   two blocks in turn equal their concatenation; `process_df1_cascade_f32_append_sections`: a
   cascade is its first sections, then the others.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.biquad

/-- The output of one direct form I step in binary32, from the input `x`, the previous two inputs
`x1`, `x2` and the previous two outputs `y1`, `y2`, in the Rust code's order. -/
def df1Out_f32 (c : CoeffsF32) (x x1 x2 y1 y2 : Float32) : Float32 :=
  (((c.b0 * x + c.b1 * x1) + c.b2 * x2) - c.a1 * y1) - c.a2 * y2

/-- One direct form I step in binary32: the output and the new state. -/
def df1_f32 (c : CoeffsF32) (s : Df1StateF32) (x : Float32) : Float32 × Df1StateF32 :=
  let y := df1Out_f32 c x s.x1 s.x2 s.y1 s.y2
  (y, { x1 := x, x2 := s.x1, y1 := y, y2 := s.y1 })

/-- One Rust step is exactly `df1_f32`, and cannot fail. -/
theorem step_df1_f32_eq (c : CoeffsF32) (s : Df1StateF32) (x : Float32) :
    step_df1_f32 c s x = ok (df1_f32 c s x) := rfl

/-- **The state is the signal.** Whatever the coefficients, one Rust step never fails and leaves
the state `x1 = x`, `x2 =` the old `x1`, `y1 =` the output, `y2 =` the old `y1`. -/
theorem step_df1_f32_state (c : CoeffsF32) (s : Df1StateF32) (x : Float32) :
    step_df1_f32 c s x ⦃ y s' => s' = { x1 := x, x2 := s.x1, y1 := y, y2 := s.y1 } ⦄ := by
  simp [step_df1_f32_eq, df1_f32]

/-- The loop, started at position `i`, leaves the first `i` samples alone and filters the rest. -/
theorem process_df1_f32_loop_spec (c : CoeffsF32) (state : Df1StateF32) (buf : Slice Float32)
    (i : Std.Usize) (hi : i.val ≤ buf.length) :
    process_df1_f32_loop c state buf i ⦃ state' buf' =>
      state' = (df1Run (df1_f32 c) state (buf.val.drop i.val)).1 ∧
      buf'.val = buf.val.take i.val ++ (df1Run (df1_f32 c) state (buf.val.drop i.val)).2 ⦄ := by
  unfold process_df1_f32_loop
  -- Invariant on the loop state `(s, b, j)`: finishing the job from here (keep `b`'s first `j`
  -- samples, filter the rest from state `s`) gives the same answer as from the start.
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.2.1.length ∧
      (df1Run (df1_f32 c) x.1 (x.2.1.val.drop x.2.2.val)).1 =
        (df1Run (df1_f32 c) state (buf.val.drop i.val)).1 ∧
      x.2.1.val.take x.2.2.val ++ (df1Run (df1_f32 c) x.1 (x.2.1.val.drop x.2.2.val)).2 =
        buf.val.take i.val ++ (df1Run (df1_f32 c) state (buf.val.drop i.val)).2)
  · rintro ⟨st, b, j⟩ ⟨hj, hst, hout⟩
    simp only at hj hst hout
    simp only [process_df1_f32_loop.body, step_df1_f32_eq]
    step*
    · subst fl_post
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := df1Run_set_step (df1_f32 c) st b.val j.val hjl
      generalize hT : df1_f32 c st (↑b)[↑j] = T at h1 h2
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

/-- The Rust block function never fails, and its final state and output samples are exactly those
of `df1Run`: `df1_f32` applied to each sample in turn. -/
theorem process_df1_f32_spec (c : CoeffsF32) (state : Df1StateF32) (buf : Slice Float32) :
    process_df1_f32 c state buf ⦃ state' buf' =>
      state' = (df1Run (df1_f32 c) state buf.val).1 ∧
      buf'.val = (df1Run (df1_f32 c) state buf.val).2 ⦄ := by
  simpa using process_df1_f32_loop_spec c state buf 0#usize (by simp)

/-- The per-sample-coefficients loop, started at position `i`, leaves the first `i` samples alone
and filters the rest with the coefficients from `i` on. -/
theorem process_df1_varying_f32_loop_spec (c : Slice CoeffsF32) (state : Df1StateF32)
    (buf : Slice Float32) (i : Std.Usize) (hi : i.val ≤ buf.length) :
    process_df1_varying_f32_loop c state buf i ⦃ state' buf' =>
      state' = (df1RunVarying df1_f32 (c.val.drop i.val) state (buf.val.drop i.val)).1 ∧
      buf'.val = buf.val.take i.val ++
        (df1RunVarying df1_f32 (c.val.drop i.val) state (buf.val.drop i.val)).2 ⦄ := by
  unfold process_df1_varying_f32_loop
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.2.1.length ∧
      (df1RunVarying df1_f32 (c.val.drop x.2.2.val) x.1 (x.2.1.val.drop x.2.2.val)).1 =
        (df1RunVarying df1_f32 (c.val.drop i.val) state (buf.val.drop i.val)).1 ∧
      x.2.1.val.take x.2.2.val ++
          (df1RunVarying df1_f32 (c.val.drop x.2.2.val) x.1 (x.2.1.val.drop x.2.2.val)).2 =
        buf.val.take i.val ++
          (df1RunVarying df1_f32 (c.val.drop i.val) state (buf.val.drop i.val)).2)
  · rintro ⟨st, b, j⟩ ⟨hj, hst, hout⟩
    simp only at hj hst hout
    simp only [process_df1_varying_f32_loop.body, step_df1_f32_eq]
    step*
    · subst cf_post fl_post
      have hjc : j.val < c.length := by scalar_tac
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := df1RunVarying_set_step df1_f32 c.val st b.val j.val hjc hjl
      generalize hT : df1_f32 (↑c)[↑j] st (↑b)[↑j] = T at h1 h2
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

/-- The Rust function with one set of coefficients per sample never fails, and its final state and
output samples are exactly those of `df1RunVarying`: `df1_f32` with `c[i]` applied to sample `i`,
for `i < min(c.len(), buf.len())`; the samples after those are unchanged and do not enter the
state. -/
theorem process_df1_varying_f32_spec (c : Slice CoeffsF32) (state : Df1StateF32)
    (buf : Slice Float32) :
    process_df1_varying_f32 c state buf ⦃ state' buf' =>
      state' = (df1RunVarying df1_f32 c.val state buf.val).1 ∧
      buf'.val = (df1RunVarying df1_f32 c.val state buf.val).2 ⦄ := by
  simpa using process_df1_varying_f32_loop_spec c state buf 0#usize (by simp)

/-- The cascade loop, started at section `k`, leaves the first `k` states alone and runs the
sections from `k` on. -/
theorem process_df1_cascade_f32_loop_spec (c : Slice CoeffsF32) (states : Slice Df1StateF32)
    (buf : Slice Float32) (k : Std.Usize) (hk : k.val ≤ states.length) :
    process_df1_cascade_f32_loop c states buf k ⦃ states' buf' =>
      states'.val = states.val.take k.val ++
        (df1RunCascade df1_f32 (c.val.drop k.val) (states.val.drop k.val) buf.val).1 ∧
      buf'.val =
        (df1RunCascade df1_f32 (c.val.drop k.val) (states.val.drop k.val) buf.val).2 ⦄ := by
  unfold process_df1_cascade_f32_loop
  apply loop.spec_decr_nat (fun x => x.1.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.1.length ∧
      x.1.val.take x.2.2.val ++
          (df1RunCascade df1_f32 (c.val.drop x.2.2.val) (x.1.val.drop x.2.2.val) x.2.1.val).1 =
        states.val.take k.val ++
          (df1RunCascade df1_f32 (c.val.drop k.val) (states.val.drop k.val) buf.val).1 ∧
      (df1RunCascade df1_f32 (c.val.drop x.2.2.val) (x.1.val.drop x.2.2.val) x.2.1.val).2 =
        (df1RunCascade df1_f32 (c.val.drop k.val) (states.val.drop k.val) buf.val).2)
  · rintro ⟨ss, b, j⟩ ⟨hj, hst, hout⟩
    simp only at hj hst hout
    simp only [process_df1_cascade_f32_loop.body]
    step*
    · subst cf_post dsf_post index_mut_back_post
      have hjc : j.val < c.length := by scalar_tac
      have hjl : j.val < ss.length := by scalar_tac
      step with process_df1_f32_spec as ⟨s', b', hs', hb'⟩
      obtain ⟨h1, h2⟩ := df1RunCascade_set_step df1_f32 c.val ss.val b.val j.val hjc hjl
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

/-- **The Rust cascade** never fails, and its final states and output samples are exactly those of
`df1RunCascade`: each section, with its own coefficients and state, runs over the whole output of
the section before, for `min(c.len(), states.len())` sections; extra states are unchanged. -/
theorem process_df1_cascade_f32_spec (c : Slice CoeffsF32) (states : Slice Df1StateF32)
    (buf : Slice Float32) :
    process_df1_cascade_f32 c states buf ⦃ states' buf' =>
      states'.val = (df1RunCascade df1_f32 c.val states.val buf.val).1 ∧
      buf'.val = (df1RunCascade df1_f32 c.val states.val buf.val).2 ⦄ := by
  simpa using process_df1_cascade_f32_loop_spec c states buf 0#usize (by simp)

/-! ## The state is the signal -/

/-- **Per-sample coefficients give the time-varying difference equation.** `process_df1_varying_f32`
never fails. Let `X` be the inputs and `Y` the outputs, each with the starting state's two past
samples in front (`withPast`, so sample `i` of the block is entry `i + 2`), and `n = min(c.len(),
buf.len())`. Then:
- for every `i < n`, `Y[i+2]` is exactly the step's formula `df1Out_f32` with the coefficients
`c[i]` applied to `X[i+2], X[i+1], X[i], Y[i+1], Y[i]`: the actual previous inputs and outputs;
- the final state is `X[n+1], X[n], Y[n+1], Y[n]`: the last two inputs and outputs;
- the samples from `n` on are unchanged. -/
theorem process_df1_varying_f32_signal (c : Slice CoeffsF32) (state : Df1StateF32)
    (buf : Slice Float32) :
    process_df1_varying_f32 c state buf ⦃ state' buf' =>
      let X := withPast state.x2 state.x1 buf.val
      let Y := withPast state.y2 state.y1 buf'.val
      let n := min c.val.length buf.val.length
      ∃ hY : Y.length = X.length,
        (∀ i (hc : i < c.val.length) (hx : i + 2 < X.length),
          Y[i + 2] = df1Out_f32 c.val[i] X[i + 2] X[i + 1] X[i] Y[i + 1] Y[i]) ∧
        (∃ hn : n + 1 < X.length,
          state' = { x1 := X[n + 1], x2 := X[n], y1 := Y[n + 1], y2 := Y[n] }) ∧
        buf'.val.drop n = buf.val.drop n ⦄ := by
  apply WP.spec_mono (process_df1_varying_f32_spec c state buf)
  rintro ⟨state', buf'⟩ ⟨hst, hbuf⟩
  obtain ⟨hY, hi, hn, h1, h2, h3, h4⟩ := df1RunVarying_signal df1_f32 df1Out_f32
    Df1StateF32.x1 Df1StateF32.x2 Df1StateF32.y1 Df1StateF32.y2 (fun _ _ _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) c.val state buf.val
  simp only [WP.uncurry'_pair]
  simp only [← hbuf, ← hst] at hY hi hn h1 h2 h3 h4
  refine ⟨hY, hi, ⟨hn, ?_⟩, ?_⟩
  · rw [← h1, ← h2, ← h3, ← h4]
  · have hd := df1RunVarying_drop df1_f32 c.val state buf.val
    rw [← hbuf] at hd
    rcases le_total c.val.length buf.val.length with h | h
    · rwa [min_eq_left h]
    · have hl : buf'.val.length = buf.val.length := by simpa using hY
      rw [min_eq_right h, List.drop_length, ← hl, List.drop_length]

/-- **Fixed coefficients give the difference equation.** `process_df1_f32` never fails. With `X` and
`Y` the inputs and outputs, each with the starting state's two past samples in front (`withPast`,
so sample `i` of the block is entry `i + 2`): every `Y[i+2]` is exactly the step's formula
`df1Out_f32` applied to `X[i+2], X[i+1], X[i], Y[i+1], Y[i]`, and with `n` the block's length the
final state is `X[n+1], X[n], Y[n+1], Y[n]`. -/
theorem process_df1_f32_signal (c : CoeffsF32) (state : Df1StateF32) (buf : Slice Float32) :
    process_df1_f32 c state buf ⦃ state' buf' =>
      let X := withPast state.x2 state.x1 buf.val
      let Y := withPast state.y2 state.y1 buf'.val
      let n := buf.val.length
      ∃ hY : Y.length = X.length,
        (∀ i (hx : i + 2 < X.length),
          Y[i + 2] = df1Out_f32 c X[i + 2] X[i + 1] X[i] Y[i + 1] Y[i]) ∧
        ∃ hn : n + 1 < X.length,
          state' = { x1 := X[n + 1], x2 := X[n], y1 := Y[n + 1], y2 := Y[n] } ⦄ := by
  apply WP.spec_mono (process_df1_f32_spec c state buf)
  rintro ⟨state', buf'⟩ ⟨hst, hbuf⟩
  rw [df1Run_eq_varying] at hst hbuf
  obtain ⟨hY, hi, hn, h1, h2, h3, h4⟩ := df1RunVarying_signal df1_f32 df1Out_f32
    Df1StateF32.x1 Df1StateF32.x2 Df1StateF32.y1 Df1StateF32.y2 (fun _ _ _ => rfl)
    (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩) (List.replicate buf.val.length c) state buf.val
  simp only [WP.uncurry'_pair]
  simp only [← hbuf, ← hst, List.length_replicate, min_self, List.getElem_replicate]
    at hY hi hn h1 h2 h3 h4
  refine ⟨hY, fun i hx => hi i (by simpa using hx) hx, hn, ?_⟩
  rw [← h1, ← h2, ← h3, ← h4]

/-! ## Blocks join, and a cascade is its sections in turn -/

/-- **Two blocks join.** Let `buf` be `buf₁` followed by `buf₂`. `process_df1_f32` on `buf₁`, then
on `buf₂` from the state it left, never fails, and gives the final state and the outputs (joined) of
one call on `buf`. -/
theorem process_df1_f32_append (c : CoeffsF32) (state : Df1StateF32) (buf₁ buf₂ buf : Slice Float32)
    (h : buf.val = buf₁.val ++ buf₂.val) :
    process_df1_f32 c state buf₁ ⦃ state₁ out₁ =>
      process_df1_f32 c state₁ buf₂ ⦃ state₂ out₂ =>
        process_df1_f32 c state buf ⦃ state' out =>
          state₂ = state' ∧ out₁.val ++ out₂.val = out.val ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (process_df1_f32_spec c state buf₁)
  rintro ⟨s₁, o₁⟩ ⟨hs₁, ho₁⟩
  apply WP.spec_mono (process_df1_f32_spec c s₁ buf₂)
  rintro ⟨s₂, o₂⟩ ⟨hs₂, ho₂⟩
  apply WP.spec_mono (process_df1_f32_spec c state buf)
  rintro ⟨s, o⟩ ⟨hs, ho⟩
  rw [h, df1Run_append] at hs ho
  simp only [WP.uncurry'_pair]
  rw [hs₂, ho₁, ho₂, hs, ho, hs₁]
  exact ⟨rfl, rfl⟩

/-- **Two blocks join, with per-sample coefficients.** Let `buf` be `buf₁` followed by `buf₂` and
`c` be `c₁` followed by `c₂`, with as many coefficients in `c₁` as samples in `buf₁`.
`process_df1_varying_f32` on `buf₁` with `c₁`, then on `buf₂` with `c₂` from the state it left,
never fails, and gives the final state and the outputs (joined) of one call on `buf` with `c`. -/
theorem process_df1_varying_f32_append (c₁ c₂ c : Slice CoeffsF32) (state : Df1StateF32)
    (buf₁ buf₂ buf : Slice Float32) (h : buf.val = buf₁.val ++ buf₂.val)
    (hc : c.val = c₁.val ++ c₂.val) (hlen : c₁.length = buf₁.length) :
    process_df1_varying_f32 c₁ state buf₁ ⦃ state₁ out₁ =>
      process_df1_varying_f32 c₂ state₁ buf₂ ⦃ state₂ out₂ =>
        process_df1_varying_f32 c state buf ⦃ state' out =>
          state₂ = state' ∧ out₁.val ++ out₂.val = out.val ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (process_df1_varying_f32_spec c₁ state buf₁)
  rintro ⟨s₁, o₁⟩ ⟨hs₁, ho₁⟩
  apply WP.spec_mono (process_df1_varying_f32_spec c₂ s₁ buf₂)
  rintro ⟨s₂, o₂⟩ ⟨hs₂, ho₂⟩
  apply WP.spec_mono (process_df1_varying_f32_spec c state buf)
  rintro ⟨s, o⟩ ⟨hs, ho⟩
  rw [h, hc, df1RunVarying_append _ _ _ _ _ _ hlen] at hs ho
  simp only [WP.uncurry'_pair]
  rw [hs₂, ho₁, ho₂, hs, ho, hs₁]
  exact ⟨rfl, rfl⟩

/-- **Two blocks join, through a cascade.** Let `buf` be `buf₁` followed by `buf₂`.
`process_df1_cascade_f32` on `buf₁`, then on `buf₂` from the states it left, never fails, and gives
the final states and the outputs (joined) of one call on `buf`. -/
theorem process_df1_cascade_f32_append (c : Slice CoeffsF32) (states : Slice Df1StateF32)
    (buf₁ buf₂ buf : Slice Float32) (h : buf.val = buf₁.val ++ buf₂.val) :
    process_df1_cascade_f32 c states buf₁ ⦃ states₁ out₁ =>
      process_df1_cascade_f32 c states₁ buf₂ ⦃ states₂ out₂ =>
        process_df1_cascade_f32 c states buf ⦃ states' out =>
          states₂ = states' ∧ out₁.val ++ out₂.val = out.val ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (process_df1_cascade_f32_spec c states buf₁)
  rintro ⟨s₁, o₁⟩ ⟨hs₁, ho₁⟩
  apply WP.spec_mono (process_df1_cascade_f32_spec c s₁ buf₂)
  rintro ⟨s₂, o₂⟩ ⟨hs₂, ho₂⟩
  apply WP.spec_mono (process_df1_cascade_f32_spec c states buf)
  rintro ⟨s, o⟩ ⟨hs, ho⟩
  rw [h, df1RunCascade_append] at hs ho
  simp only [WP.uncurry'_pair]
  rw [hs₁] at hs₂ ho₂
  exact ⟨(Slice.eq_iff _ _).mpr (hs₂.trans hs.symm), by rw [ho₁, ho₂, ho]⟩

/-- **A cascade is its sections one after another.** Let `c` be `c₁` followed by `c₂` and `states`
be `states₁` followed by `states₂`, with as many states in `states₁` as coefficients in `c₁`.
`process_df1_cascade_f32` with `c₁` and `states₁`, then with `c₂` and `states₂` over its output,
never fails, and gives the final states (joined) and the outputs of one call with `c` and
`states`. -/
theorem process_df1_cascade_f32_append_sections (c₁ c₂ c : Slice CoeffsF32)
    (states₁ states₂ states : Slice Df1StateF32) (buf : Slice Float32)
    (hc : c.val = c₁.val ++ c₂.val) (hs : states.val = states₁.val ++ states₂.val)
    (hlen : c₁.length = states₁.length) :
    process_df1_cascade_f32 c₁ states₁ buf ⦃ states₁' mid =>
      process_df1_cascade_f32 c₂ states₂ mid ⦃ states₂' out₂ =>
        process_df1_cascade_f32 c states buf ⦃ states' out =>
          states₁'.val ++ states₂'.val = states'.val ∧ out₂ = out ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (process_df1_cascade_f32_spec c₁ states₁ buf)
  rintro ⟨s₁, o₁⟩ ⟨hs₁, ho₁⟩
  apply WP.spec_mono (process_df1_cascade_f32_spec c₂ states₂ o₁)
  rintro ⟨s₂, o₂⟩ ⟨hs₂, ho₂⟩
  apply WP.spec_mono (process_df1_cascade_f32_spec c states buf)
  rintro ⟨s, o⟩ ⟨hs', ho⟩
  rw [hc, hs, df1RunCascade_append_sections _ _ _ _ _ _ hlen] at hs' ho
  simp only [WP.uncurry'_pair]
  rw [ho₁] at hs₂ ho₂
  exact ⟨by rw [hs₁, hs₂, hs'], (Slice.eq_iff _ _).mpr (ho₂.trans ho.symm)⟩

end conjure_dsp_lib.biquad

end
