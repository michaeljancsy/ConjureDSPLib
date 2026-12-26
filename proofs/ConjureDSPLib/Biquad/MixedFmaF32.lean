module

public import ConjureDSPLib.Biquad.Mixed
public import ConjureDSPLib.Biquad.FmaF64
public import ConjureDSPLib.Biquad.Df1FmaF64

/-!
# The biquads on f32 audio with f64 inside, with fused multiply-adds

About `step_mixed_fma_f32`, `process_mixed_fma_f32`, `step_df1_mixed_fma_f32`,
`process_df1_mixed_fma_f32`, `process_df1_cascade_mixed_fma_f32` and
`process_df1_varying_mixed_fma_f32` from `src/biquad.rs`, as Aeneas translated them. The theorems
are those of `Biquad/MixedF32.lean` with the fused binary64 steps. This file proves:

1. `step_mixed_fma_f32_eq`, `step_df1_mixed_fma_f32_eq`: one step converts the sample to
   binary64, runs the binary64 step `tdf2_fma_f64` or `df1_fma_f64`, and rounds the output to
   binary32.
2. `process_mixed_fma_f32_spec`, `process_df1_mixed_fma_f32_spec`,
   `process_df1_cascade_mixed_fma_f32_spec`, `process_df1_varying_mixed_fma_f32_spec`: the block
   functions never fail, and return the states and the outputs of the binary64 filter run over the
   converted samples, each output rounded once to binary32. In the cascade that is once after the
   last section, not between sections.
3. `process_mixed_fma_f32_block_error_of_inputs`, `process_df1_mixed_fma_f32_block_error_of_inputs`:
   with `Δ` the whole-block error bound of the binary64 filter, each output is finite and within
   `Δ + (u·(|e| + Δ) + η)` of the exact output `e`, for a block of any length, `u = 2⁻²⁴` and
   `η = 2⁻¹⁵⁰`. The conditions are on the coefficients, the starting state and the size of the
   inputs. The distance is from the exact filter with the stored coefficients.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.biquad

/-! ## What the Rust does -/

/-- **One transposed-form step** is `tdf2_fma_f64` on the converted sample with the output rounded
to binary32, and cannot fail. -/
theorem step_mixed_fma_f32_eq (c : CoeffsF64) (s : StateF64) (x : Float32) :
    step_mixed_fma_f32 c s x = ok (mixedStep (tdf2_fma_f64 c) s x) := by
  simp only [step_mixed_fma_f32, step_fma_f64_eq, lift, bind_ok]
  rfl

/-- **One direct form I step** is `df1_fma_f64` on the converted sample with the output rounded to
binary32, and cannot fail. -/
theorem step_df1_mixed_fma_f32_eq (c : CoeffsF64) (s : Df1StateF64) (x : Float32) :
    step_df1_mixed_fma_f32 c s x = ok (mixedStep (df1_fma_f64 c) s x) := by
  simp only [step_df1_mixed_fma_f32, step_df1_fma_f64_eq, lift, bind_ok]
  rfl

/-- `filt_fma_f64` is `df1Run` with the step `tdf2_fma_f64`. -/
theorem filt_fma_f64_eq_run (c : CoeffsF64) (s : StateF64) (xs : List Float) :
    filt_fma_f64 c s xs = df1Run (tdf2_fma_f64 c) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [filt_fma_f64, df1Run, ih]

/-- The transposed-form loop, started at position `i`, leaves the first `i` samples alone and
filters the rest. -/
theorem process_mixed_fma_f32_loop_spec (c : CoeffsF64) (state : StateF64) (buf : Slice Float32)
    (i : Std.Usize) (hi : i.val ≤ buf.length) :
    process_mixed_fma_f32_loop c state buf i ⦃ state' buf' =>
      state' = (df1Run (mixedStep (tdf2_fma_f64 c)) state (buf.val.drop i.val)).1 ∧
      buf'.val = buf.val.take i.val ++
        (df1Run (mixedStep (tdf2_fma_f64 c)) state (buf.val.drop i.val)).2 ⦄ := by
  unfold process_mixed_fma_f32_loop
  have heq := step_mixed_fma_f32_eq c
  generalize mixedStep (tdf2_fma_f64 c) = step at heq ⊢
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.2.1.length ∧
      (df1Run step x.1 (x.2.1.val.drop x.2.2.val)).1 =
        (df1Run step state (buf.val.drop i.val)).1 ∧
      x.2.1.val.take x.2.2.val ++ (df1Run step x.1 (x.2.1.val.drop x.2.2.val)).2 =
        buf.val.take i.val ++ (df1Run step state (buf.val.drop i.val)).2)
  · rintro ⟨st, b, j⟩ ⟨hj, hst, hout⟩
    simp only at hj hst hout
    simp only [process_mixed_fma_f32_loop.body, heq]
    step*
    · subst fl_post
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := df1Run_set_step step st b.val j.val hjl
      generalize hT : step st (↑b)[↑j] = T at h1 h2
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

/-- The direct form I loop, started at position `i`, leaves the first `i` samples alone and
filters the rest. -/
theorem process_df1_mixed_fma_f32_loop_spec (c : CoeffsF64) (state : Df1StateF64)
    (buf : Slice Float32) (i : Std.Usize) (hi : i.val ≤ buf.length) :
    process_df1_mixed_fma_f32_loop c state buf i ⦃ state' buf' =>
      state' = (df1Run (mixedStep (df1_fma_f64 c)) state (buf.val.drop i.val)).1 ∧
      buf'.val = buf.val.take i.val ++
        (df1Run (mixedStep (df1_fma_f64 c)) state (buf.val.drop i.val)).2 ⦄ := by
  unfold process_df1_mixed_fma_f32_loop
  have heq := step_df1_mixed_fma_f32_eq c
  generalize mixedStep (df1_fma_f64 c) = step at heq ⊢
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.2.1.length ∧
      (df1Run step x.1 (x.2.1.val.drop x.2.2.val)).1 =
        (df1Run step state (buf.val.drop i.val)).1 ∧
      x.2.1.val.take x.2.2.val ++ (df1Run step x.1 (x.2.1.val.drop x.2.2.val)).2 =
        buf.val.take i.val ++ (df1Run step state (buf.val.drop i.val)).2)
  · rintro ⟨st, b, j⟩ ⟨hj, hst, hout⟩
    simp only at hj hst hout
    simp only [process_df1_mixed_fma_f32_loop.body, heq]
    step*
    · subst fl_post
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := df1Run_set_step step st b.val j.val hjl
      generalize hT : step st (↑b)[↑j] = T at h1 h2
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

/-- **The Rust transposed-form block function** never fails, and returns the final state of
`filt_fma_f64` over the converted samples, and its outputs, each rounded to binary32. -/
theorem process_mixed_fma_f32_spec (c : CoeffsF64) (state : StateF64) (buf : Slice Float32) :
    process_mixed_fma_f32 c state buf ⦃ state' buf' =>
      state' = (filt_fma_f64 c state (buf.val.map Float32.castToFloat)).1 ∧
      buf'.val = (filt_fma_f64 c state (buf.val.map Float32.castToFloat)).2.map
        Float.castToFloat32 ⦄ := by
  simpa [df1Run_mixedStep, filt_fma_f64_eq_run] using
    process_mixed_fma_f32_loop_spec c state buf 0#usize (by simp)

/-- **The Rust direct form I block function** never fails, and returns the final state of
`df1_fma_f64` applied to each converted sample in turn, and its outputs, each rounded to
binary32. -/
theorem process_df1_mixed_fma_f32_spec (c : CoeffsF64) (state : Df1StateF64) (buf : Slice Float32) :
    process_df1_mixed_fma_f32 c state buf ⦃ state' buf' =>
      state' = (df1Run (df1_fma_f64 c) state (buf.val.map Float32.castToFloat)).1 ∧
      buf'.val = (df1Run (df1_fma_f64 c) state (buf.val.map Float32.castToFloat)).2.map
        Float.castToFloat32 ⦄ := by
  simpa [df1Run_mixedStep] using process_df1_mixed_fma_f32_loop_spec c state buf 0#usize (by simp)

/-- The loop over the sections, started at section `k` with the sample `y`, leaves the first `k`
states alone and takes the sample through the sections from `k` on. -/
theorem step_df1_cascade_fma_f64_loop_spec (c : Slice CoeffsF64) (states : Slice Df1StateF64)
    (y : Float) (k : Std.Usize) (hk : k.val ≤ states.length) :
    step_df1_cascade_fma_f64_loop c states y k ⦃ y' states' =>
      y' = (cascadeStep df1_fma_f64 (c.val.drop k.val) (states.val.drop k.val) y).1 ∧
      states'.val = states.val.take k.val ++
        (cascadeStep df1_fma_f64 (c.val.drop k.val) (states.val.drop k.val) y).2 ⦄ := by
  unfold step_df1_cascade_fma_f64_loop
  apply loop.spec_decr_nat (fun x => x.1.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.1.length ∧
      (cascadeStep df1_fma_f64 (c.val.drop x.2.2.val) (x.1.val.drop x.2.2.val) x.2.1).1 =
        (cascadeStep df1_fma_f64 (c.val.drop k.val) (states.val.drop k.val) y).1 ∧
      x.1.val.take x.2.2.val ++
          (cascadeStep df1_fma_f64 (c.val.drop x.2.2.val) (x.1.val.drop x.2.2.val) x.2.1).2 =
        states.val.take k.val ++
          (cascadeStep df1_fma_f64 (c.val.drop k.val) (states.val.drop k.val) y).2)
  · rintro ⟨ss, z, j⟩ ⟨hj, hout, hst⟩
    simp only at hj hst hout
    simp only [step_df1_cascade_fma_f64_loop.body, step_df1_fma_f64_eq]
    step*
    · subst cf_post dsf_post index_mut_back_post
      have hjc : j.val < c.length := by scalar_tac
      have hjl : j.val < ss.length := by scalar_tac
      obtain ⟨h1, h2⟩ := cascadeStep_set_step df1_fma_f64 c.val ss.val z j.val hjc hjl
      generalize hT : df1_fma_f64 (↑c)[↑j] (↑ss)[↑j] z = T at h1 h2
      obtain ⟨y1, s'⟩ := T
      step as ⟨k1, k1_post⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Slice.set_length, k1_post]; omega
      · simp only [Slice.set_val_eq, k1_post]; exact h1.trans hout
      · simp only [Slice.set_val_eq, k1_post]; exact h2.trans hst
      · simp only [Slice.set_length, k1_post]; omega
    · -- No states left.
      have hjl : ss.val.length ≤ j.val := by scalar_tac
      simp [List.drop_eq_nil_of_le hjl, List.take_of_length_le hjl] at hst hout
      exact ⟨hout, hst⟩
    · -- No coefficients left.
      have hjc : c.val.length ≤ j.val := by scalar_tac
      simp [List.drop_eq_nil_of_le hjc, cascadeStep] at hst hout
      exact ⟨hout, hst⟩
  · exact ⟨hk, rfl, rfl⟩

/-- One sample through the Rust cascade: `cascadeStep` with the step `df1_fma_f64`, never
failing. -/
theorem step_df1_cascade_fma_f64_spec (c : Slice CoeffsF64) (states : Slice Df1StateF64)
    (y : Float) :
    step_df1_cascade_fma_f64 c states y ⦃ y' states' =>
      y' = (cascadeStep df1_fma_f64 c.val states.val y).1 ∧
      states'.val = (cascadeStep df1_fma_f64 c.val states.val y).2 ⦄ := by
  simpa using step_df1_cascade_fma_f64_loop_spec c states y 0#usize (by simp)

/-- The loop over the samples, started at position `i`, leaves the first `i` samples alone and takes
each of the others through the sections. -/
theorem process_df1_cascade_mixed_fma_f32_loop_spec (c : Slice CoeffsF64)
    (states : Slice Df1StateF64) (buf : Slice Float32) (i : Std.Usize) (hi : i.val ≤ buf.length) :
    process_df1_cascade_mixed_fma_f32_loop c states buf i ⦃ states' buf' =>
      states'.val =
        (df1Run (mixedStep (cascadeStep df1_fma_f64 c.val)) states.val (buf.val.drop i.val)).1 ∧
      buf'.val = buf.val.take i.val ++
        (df1Run (mixedStep (cascadeStep df1_fma_f64 c.val)) states.val
          (buf.val.drop i.val)).2 ⦄ := by
  unfold process_df1_cascade_mixed_fma_f32_loop
  generalize hstep : mixedStep (cascadeStep df1_fma_f64 c.val) = step
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.2.1.length ∧
      (df1Run step x.1.val (x.2.1.val.drop x.2.2.val)).1 =
        (df1Run step states.val (buf.val.drop i.val)).1 ∧
      x.2.1.val.take x.2.2.val ++ (df1Run step x.1.val (x.2.1.val.drop x.2.2.val)).2 =
        buf.val.take i.val ++ (df1Run step states.val (buf.val.drop i.val)).2)
  · rintro ⟨ss, b, j⟩ ⟨hj, hst, hout⟩
    simp only at hj hst hout
    simp only [process_df1_cascade_mixed_fma_f32_loop.body, lift, bind_ok]
    split
    · have hjl : j.val < b.length := by scalar_tac
      step as ⟨x, hx⟩
      step with step_df1_cascade_fma_f64_spec as ⟨y, ss', hy, hss⟩
      step as ⟨b', hb'⟩
      step as ⟨j', hj'⟩
      obtain ⟨h1, h2⟩ := df1Run_set_step step ss.val b.val j.val hjl
      have e1 : (step ss.val b.val[j.val]).1 = Float.castToFloat32 y := by
        rw [← hstep, hy, hx]; rfl
      have e2 : (step ss.val b.val[j.val]).2 = ss'.val := by
        rw [← hstep, hss, hx]; rfl
      rw [e1, e2] at h1 h2
      subst hb'
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Slice.set_length, hj']; omega
      · simp only [Slice.set_val_eq, hj']; exact h1.trans hst
      · simp only [Slice.set_val_eq, hj']; exact h2.trans hout
      · simp only [Slice.set_length, hj']; omega
    · have hjl : j.val = b.val.length := by scalar_tac
      simp [hjl] at hst hout
      simp [hst, hout]
  · exact ⟨hi, rfl, rfl⟩

/-- **The Rust cascade** never fails, and returns the final states and outputs of `df1RunCascade`
with the step `df1_fma_f64` over the converted samples, each output of the last section rounded to
binary32. It runs `min(c.len(), states.len())` sections; extra states are unchanged. With no
sections each sample is converted to binary64 and back. -/
theorem process_df1_cascade_mixed_fma_f32_spec (c : Slice CoeffsF64) (states : Slice Df1StateF64)
    (buf : Slice Float32) :
    process_df1_cascade_mixed_fma_f32 c states buf ⦃ states' buf' =>
      states'.val =
        (df1RunCascade df1_fma_f64 c.val states.val (buf.val.map Float32.castToFloat)).1 ∧
      buf'.val = (df1RunCascade df1_fma_f64 c.val states.val
        (buf.val.map Float32.castToFloat)).2.map Float.castToFloat32 ⦄ := by
  simpa [df1Run_mixedStep, df1Run_cascadeStep] using
    process_df1_cascade_mixed_fma_f32_loop_spec c states buf 0#usize (by simp)

/-- The per-sample-coefficients loop, started at position `i`, leaves the first `i` samples alone
and filters the rest with the coefficients from `i` on. -/
theorem process_df1_varying_mixed_fma_f32_loop_spec (c : Slice CoeffsF64) (state : Df1StateF64)
    (buf : Slice Float32) (i : Std.Usize) (hi : i.val ≤ buf.length) :
    process_df1_varying_mixed_fma_f32_loop c state buf i ⦃ state' buf' =>
      state' = (df1RunVarying (fun c => mixedStep (df1_fma_f64 c)) (c.val.drop i.val) state
        (buf.val.drop i.val)).1 ∧
      buf'.val = buf.val.take i.val ++ (df1RunVarying (fun c => mixedStep (df1_fma_f64 c))
        (c.val.drop i.val) state (buf.val.drop i.val)).2 ⦄ := by
  unfold process_df1_varying_mixed_fma_f32_loop
  have heq : ∀ c s x, step_df1_mixed_fma_f32 c s x =
      ok ((fun c => mixedStep (df1_fma_f64 c)) c s x) := step_df1_mixed_fma_f32_eq
  generalize (fun c => mixedStep (df1_fma_f64 c)) = step at heq ⊢
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.2.val ≤ x.2.1.length ∧
      (df1RunVarying step (c.val.drop x.2.2.val) x.1 (x.2.1.val.drop x.2.2.val)).1 =
        (df1RunVarying step (c.val.drop i.val) state (buf.val.drop i.val)).1 ∧
      x.2.1.val.take x.2.2.val ++
          (df1RunVarying step (c.val.drop x.2.2.val) x.1 (x.2.1.val.drop x.2.2.val)).2 =
        buf.val.take i.val ++
          (df1RunVarying step (c.val.drop i.val) state (buf.val.drop i.val)).2)
  · rintro ⟨st, b, j⟩ ⟨hj, hst, hout⟩
    simp only at hj hst hout
    simp only [process_df1_varying_mixed_fma_f32_loop.body, heq]
    step*
    · subst cf_post fl_post
      have hjc : j.val < c.length := by scalar_tac
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := df1RunVarying_set_step step c.val st b.val j.val hjc hjl
      generalize hT : step (↑c)[↑j] st (↑b)[↑j] = T at h1 h2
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

/-- **The Rust direct form I function with coefficients per sample** never fails, and returns the
final state of `df1_fma_f64` with `c[i]` applied to the converted sample `i`, for
`i < min(c.len(), buf.len())`, and its outputs, each rounded to binary32. The samples after those
are unchanged and do not enter the state. -/
theorem process_df1_varying_mixed_fma_f32_spec (c : Slice CoeffsF64) (state : Df1StateF64)
    (buf : Slice Float32) :
    process_df1_varying_mixed_fma_f32 c state buf ⦃ state' buf' =>
      let r := df1RunVarying df1_fma_f64 c.val state
        ((buf.val.take c.val.length).map Float32.castToFloat)
      state' = r.1 ∧
        buf'.val = r.2.map Float.castToFloat32 ++ buf.val.drop c.val.length ⦄ := by
  simpa [df1RunVarying_mixedStep] using
    process_df1_varying_mixed_fma_f32_loop_spec c state buf 0#usize (by simp)

/-! ## Whole-block error -/

/-- When no step overflows, every output of `filt_fma_f64` is finite. -/
theorem filt_fma_f64_finite (c : CoeffsF64) (s : StateF64) (xs : List Float)
    (h : NoOverflowFma_f64 c s xs) : ∀ y ∈ (filt_fma_f64 c s xs).2, y.isFinite = true := by
  induction xs generalizing s with
  | nil => simp [filt_fma_f64]
  | cons x xs ih =>
    intro y hy
    simp only [filt_fma_f64, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h.1.2.1
    · exact ih _ h.2 y hy

/-- When no step overflows, every output of `df1_fma_f64` is finite. -/
theorem df1Run_fma_f64_finite (c : CoeffsF64) (s : Df1StateF64) (xs : List Float)
    (h : Df1NoOverflowFma_f64 c s xs) :
    ∀ y ∈ (df1Run (df1_fma_f64 c) s xs).2, y.isFinite = true := by
  induction xs generalizing s with
  | nil => simp [df1Run]
  | cons x xs ih =>
    intro y hy
    simp only [df1Run, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h.1.2.2.2.2.2
    · exact ih _ h.2 y hy

/-- **Whole-block error of the Rust biquad `process_mixed_fma_f32`, with conditions on the inputs
only.** Let `C` be a `Contraction` for the real values of the stored binary64 coefficients. If the
coefficients, `state` and every binary32 sample are finite, every sample is at most `M ≥ 0` in size,
`cInf·K·κ·β < 1 − ρ` and `stepValueBound_f64 c C M state` is at most the largest finite binary64
value (the conditions of `process_fma_f64_block_error_of_inputs`), and, with
`Δ = cInf·Ê + L` that theorem's error bound, `|b0|·M + cInf·R + Δ` is at most the largest finite
binary32 value, `R = exactStateBound`, then `process_mixed_fma_f32` never fails, every sample it
writes is finite and within `Δ + (u·(|e| + Δ) + η)` of the corresponding output `e` of the exact
filter `filt_real`, with binary32's `u` and `η`, and each value of the state it leaves is within
`cInf·Ê` of the exact final state's. -/
theorem process_mixed_fma_f32_block_error_of_inputs (c : CoeffsF64)
    (C : Contraction (realCoeffs_f64 c)) (state : StateF64) (buf : Slice Float32) (M : ℝ)
    (hc : CoeffsFinite_f64 c) (hs1 : state.s1.isFinite = true) (hs2 : state.s2.isFinite = true)
    (hin : ∀ x ∈ buf.val, x.isFinite = true ∧ |real_f32 x| ≤ M) (hM0 : 0 ≤ M)
    (hsmall : C.cInf * C.K * roundGain (realCoeffs_f64 c) * localErrSlope_f64 c < 1 - C.ρ)
    (hcap : stepValueBound_f64 c C M state ≤ maxFinite_f64)
    (hcap32 : |real_f64 c.b0| * M +
        C.cInf * exactStateBound (realCoeffs_f64 c) C M (realState_f64 state) +
        (C.cInf * stateErrBound_f64 c C M state + localErrBound_f64 c C M state) ≤
      maxFinite_f32) :
    let Ê := stateErrBound_f64 c C M state
    let Δ := C.cInf * Ê + localErrBound_f64 c C M state
    let F := filt_real (realCoeffs_f64 c) (realState_f64 state) (buf.val.map real_f32)
    process_mixed_fma_f32 c state buf ⦃ state' buf' =>
      List.Forall₂ (fun y e => y.isFinite = true ∧
          |real_f32 y - e| ≤ Δ + (unitRoundoff_f32 * (|e| + Δ) + underflowErr_f32))
        buf'.val F.2 ∧
      |real_f64 state'.s1 - F.1.1| ≤ C.cInf * Ê ∧ |real_f64 state'.s2 - F.1.2| ≤ C.cInf * Ê ⦄ := by
  intro Ê Δ F
  obtain ⟨hw, hin'⟩ := widen_inputs hin
  have hα := localErrBase_nonneg (realCoeffs_f64 c) (Model.unitRoundoffAt_pos _ :
    0 < unitRoundoff_f64).le (Model.underflowErrorAt_pos _ : 0 < underflowErr_f64).le hM0
  have hβ := localErrSlope_nonneg (realCoeffs_f64 c) (Model.unitRoundoffAt_pos _ :
    0 < unitRoundoff_f64).le
  obtain ⟨hR, hE, hS, hr, he⟩ := block_constants (realCoeffs_f64 c) C M _ _ (realState_f64 state)
    hM0 hα hβ hsmall
  have hno := noOverflowFma_f64_of_inputs c C hc _ M _ _ hR hE hS hcap _ state
    (realState_f64 state) hs1 hs2 hin' hr he
  have hM : ∀ x ∈ buf.val.map real_f32, |x| ≤ M := by simpa using fun x hx => (hin x hx).2
  have h := block_error_real (realCoeffs_f64 c) C M _ _ hM0 hα hβ hsmall (buf.val.map real_f32)
    (realState_f64 state) _ _ hM (hw ▸ filt_fma_f64_withinLocalErr c hc _ M _ state hs1 hs2 hno)
  apply WP.spec_mono (process_mixed_fma_f32_spec c state buf)
  rintro ⟨state', buf'⟩ ⟨hst, hbuf⟩
  simp only [WP.uncurry'_pair]
  rw [hbuf, hst]
  exact ⟨narrow_errors (List.forall₂_map_left_iff.mp h.1) (filt_fma_f64_finite c state _ hno)
    (filt_real_abs_le _ C M hM0 _ _ hM) hcap32, h.2⟩

/-- **Whole-block error of the Rust direct form I biquad `process_df1_mixed_fma_f32`, with
conditions on the inputs only.** Let `C` be a `Contraction` for the real values of the stored
binary64 coefficients, `g = df1ErrGain` and `β = df1LocalErrSlope_f64 c`. If the coefficients,
`state` and every binary32 sample are finite, every sample and both stored inputs are at most `M`
in size, `g·β < 1`, `df1StepValueBound_f64 c C M state` is at most the largest finite binary64
value, and `df1ComputedBound_f64 c C M state` is at most the largest finite binary32 value, then
`process_df1_mixed_fma_f32` never fails, every sample it writes is finite and within `E + (u·(|e|
+ E) + η)` of the corresponding output `e` of the exact recurrence `df1_real`, with `E =
df1ErrBound_f64 c C M state` and binary32's `u` and `η`, the two inputs in the state it leaves
are exact, and the two outputs in it are within `E` of the exact ones. -/
theorem process_df1_mixed_fma_f32_block_error_of_inputs (c : CoeffsF64)
    (C : Contraction (realCoeffs_f64 c)) (state : Df1StateF64) (buf : Slice Float32) (M : ℝ)
    (hc : CoeffsFinite_f64 c) (hs : Df1StateFinite_f64 state)
    (hx1 : |real_f64 state.x1| ≤ M) (hx2 : |real_f64 state.x2| ≤ M)
    (hin : ∀ x ∈ buf.val, x.isFinite = true ∧ |real_f32 x| ≤ M)
    (hsmall : df1ErrGain (realCoeffs_f64 c) C * df1LocalErrSlope_f64 c < 1)
    (hcap : df1StepValueBound_f64 c C M state ≤ maxFinite_f64)
    (hcap32 : df1ComputedBound_f64 c C M state ≤ maxFinite_f32) :
    let E := df1ErrBound_f64 c C M state
    let xs := buf.val.map real_f32
    let F := df1State_real (realCoeffs_f64 c) (realDf1State_f64 state) xs
    process_df1_mixed_fma_f32 c state buf ⦃ state' buf' =>
      List.Forall₂ (fun y e => y.isFinite = true ∧
          |real_f32 y - e| ≤ E + (unitRoundoff_f32 * (|e| + E) + underflowErr_f32))
        buf'.val (df1_real (realCoeffs_f64 c) (realDf1State_f64 state) xs) ∧
      real_f64 state'.x1 = F.1 ∧ real_f64 state'.x2 = F.2.1 ∧
      |real_f64 state'.y1 - F.2.2.1| ≤ E ∧ |real_f64 state'.y2 - F.2.2.2| ≤ E ⦄ := by
  intro E xs F
  obtain ⟨hw, hin'⟩ := widen_inputs hin
  have hu := (Model.unitRoundoffAt_pos _ : 0 < unitRoundoff_f64).le
  have hη := (Model.underflowErrorAt_pos _ : 0 < underflowErr_f64).le
  have hM : ∀ x ∈ xs, |x| ≤ M := by simpa [xs] using fun x hx => (hin x hx).2
  have hno := df1NoOverflowFma_f64_of_inputs c C state _ M hc hs hx1 hx2 hin' hsmall hcap
  have h := df1_block_error_real (realCoeffs_f64 c) C M _ _
    (df1LocalErrBase_nonneg _ hu hη ((abs_nonneg _).trans hx1)) (df1LocalErrSlope_nonneg _ hu)
    hsmall xs (realDf1State_f64 state) _ _ hx1 hx2 hM
    (hw ▸ df1Run_fma_f64_withinLocalErr c hc _ M _ state hs hno)
  apply WP.spec_mono (process_df1_mixed_fma_f32_spec c state buf)
  rintro ⟨state', buf'⟩ ⟨hst, hbuf⟩
  simp only [WP.uncurry'_pair]
  rw [hbuf, hst]
  exact ⟨narrow_errors (List.forall₂_map_left_iff.mp h.1) (df1Run_fma_f64_finite c state _ hno)
    (df1_real_abs_le _ C M ((abs_nonneg _).trans hx1) _ _ hM) hcap32, h.2⟩

end conjure_dsp_lib.biquad

end
