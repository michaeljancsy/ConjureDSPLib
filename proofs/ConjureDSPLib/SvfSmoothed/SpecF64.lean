module

public import ConjureDSPLib.LinearSmoother.SpecF64
public import ConjureDSPLib.Svf.SpecF64
public import ConjureDSPLib.Svf.FmaF64
public import ConjureDSPLib.SvfSmoothed.Basic

/-!
# The smoothed state-variable filter in f64: what the translated Rust does

About `step_f64`, `process_f64`, `step_fma_f64`, `process_fma_f64` and `ramp_steps_f64` from
`src/svf_smoothed.rs`, as Aeneas translated them. The step is written once, `smoothedStep_f64`, for
any filter step `flt`: `svf.svfStep_f64`, or `svf.svfStep_fma_f64` for the fused functions. This
file proves:

1. `step_f64_eq`, `process_f64_spec`: the Rust functions never fail and compute exactly
   `smoothedStep_f64`, for each sample in turn. `process_f64_append`: two blocks in turn equal one.
2. `process_f64_varying`: the outputs are those of the filter with the coefficients
   `coeffsAt_f64 fs P f n` at sample `n`, which do not depend on the input.
3. `redesignsAt_f64_iff`, `coeffsAt_f64_of_redesign`, `coeffsAt_f64_eq_of_not_redesign`: when those
   coefficients are recomputed, from which values, and that they stay the same in between.
4. `coeffsAt_f64_landed`: from the first redesign after every smoother has landed, they are those
   of the design at the targets.
5. `process_f64_eq_svf`, `process_f64_eq_svf_of_redesign`: between redesigns, the function is
   `svf.process_f64`.
6. `ramp_steps_f64_eq`, `ramp_steps_f64_le`, `ramp_steps_f64_nan`: the number of steps of a glide.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.biquad (df1Run df1RunVarying df1Run_append)
open conjure_dsp_lib.linear_smoother (nextValue_f64 valueAfter_f64 nextValue_eq_valueAfter_f64)

namespace conjure_dsp_lib.svf_smoothed

/-! ## One sample -/

/-- The state of a linear smoother after one step. -/
def nextSmoother_f64 (s : linear_smoother.StateF64) : linear_smoother.StateF64 :=
  { value := nextValue_f64 s, step := s.step, remaining := pred s.remaining, target := s.target }

/-- One step of a linear smoother, as an equation (from `linear_smoother.step_f64_spec`). -/
theorem smoother_step_f64_eq (s : linear_smoother.StateF64) :
    linear_smoother.step_f64 s = ok (nextValue_f64 s, nextSmoother_f64 s) := by
  obtain ⟨⟨y, s'⟩, h, hy, hv, hs, ht, hr⟩ :=
    delay.exists_ok_of_spec (linear_smoother.step_f64_spec s)
  rw [h]
  obtain ⟨v, st, r, t⟩ := s'
  simp only at hy hv hs ht hr
  have hr' : r = pred s.remaining := UScalar.eq_of_val_eq (by simpa using hr)
  subst hy hv hs ht hr'
  rfl

/-- The coefficients the Rust function `CoeffsF64::design` returns (it never fails:
`design_eq_designOf_f64`). -/
def designOf_f64 (shape : svf.Shape) (cutoff_hz sample_rate_hz q gain_db : Float) :
    svf.CoeffsF64 :=
  match (svf.CoeffsF64.design shape cutoff_hz sample_rate_hz q gain_db).match with
  | .ok c => c
  | _ => { g := 0, k := 0, d := 0, m_hp := 0, m_bp := 0, m_lp := 0 }

/-- `CoeffsF64::design` never fails, and returns `designOf_f64`. -/
theorem design_eq_designOf_f64 (shape : svf.Shape) (cutoff_hz sample_rate_hz q gain_db : Float) :
    svf.CoeffsF64.design shape cutoff_hz sample_rate_hz q gain_db =
      ok (designOf_f64 shape cutoff_hz sample_rate_hz q gain_db) := by
  unfold designOf_f64
  cases shape <;>
    simp only [svf.CoeffsF64.design, svf.CoeffsF64.low_pass_eq, svf.CoeffsF64.high_pass_eq,
      svf.CoeffsF64.band_pass_eq, svf.CoeffsF64.notch_eq, svf.CoeffsF64.all_pass_eq,
      svf.CoeffsF64.bell_eq, svf.CoeffsF64.low_shelf_eq, svf.CoeffsF64.high_shelf_eq,
      Result.match.ok]

/-- Everything one sample does before the filtering, at sample rate `fs` with control period `P`:
each smoother takes a step; if the countdown is 0, the coefficients are those of the design at the
three new values, and the countdown starts again from `period P`; and one is taken off it. -/
def controlNext_f64 (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) : SmoothedSvfF64 :=
  { shape := f.shape
    cutoff_hz := nextSmoother_f64 f.cutoff_hz
    q := nextSmoother_f64 f.q
    gain_db := nextSmoother_f64 f.gain_db
    coeffs := if f.countdown.val = 0 then
        designOf_f64 f.shape (nextValue_f64 f.cutoff_hz) fs (nextValue_f64 f.q)
          (nextValue_f64 f.gain_db)
      else f.coeffs
    filter := f.filter
    countdown := pred (if f.countdown.val = 0 then period P else f.countdown) }

/-- One sample, for a filter step `flt` (coefficients, state and input to output and new state):
`controlNext_f64`, then `flt` with the coefficients it leaves. Returns the output and the new
state. -/
def smoothedStep_f64 (flt : svf.CoeffsF64 → svf.StateF64 → Float → Float × svf.StateF64)
    (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (x : Float) : Float × SmoothedSvfF64 :=
  let f' := controlNext_f64 fs P f
  let r := flt f'.coeffs f'.filter x
  (r.1, { f' with filter := r.2 })

/-- The Rust code before the filtering is exactly `controlNext_f64`, and cannot fail. -/
theorem control_f64_eq (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize) :
    control_f64 f fs P = ok (controlNext_f64 fs P f) := by
  have hsub : ∀ c : Std.Usize, c.val ≠ 0 → (c - 1#usize : Result Std.Usize) = ok (pred c) := by
    intro c hc
    obtain ⟨z, hz, hz'⟩ := delay.exists_ok_of_spec
      (Std.Usize.sub_spec (x := c) (y := 1#usize) (by scalar_tac))
    rw [hz]
    exact congrArg ok (UScalar.eq_of_val_eq (by simp at hz' ⊢; omega))
  have hz : ∀ c : Std.Usize, (c = 0#usize) = (c.val = 0) := fun c =>
    propext ⟨fun h => by simp [h], fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
  unfold control_f64 controlNext_f64
  simp only [smoother_step_f64_eq, bind_ok, design_eq_designOf_f64, hz]
  by_cases h : f.countdown.val = 0
  · by_cases hP : P.val = 0
    · simp only [h, hP, ite_true, bind_ok, period]
      change Aeneas.Std.bind (1#usize - 1#usize) _ = _
      rw [hsub _ (by simp)]
      exact bind_ok _ _
    · simp only [h, hP, ite_true, ite_false, bind_ok, period]
      change Aeneas.Std.bind (P - 1#usize) _ = _
      rw [hsub _ hP]
      exact bind_ok _ _
  · simp only [h, ite_false, bind_ok]
    change Aeneas.Std.bind (f.countdown - 1#usize) _ = _
    rw [hsub _ h]
    exact bind_ok _ _

/-- **One sample.** The Rust step never fails, and is exactly `smoothedStep_f64` with the filter
step `svf.svfStep_f64`. -/
theorem step_f64_eq (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize) (x : Float) :
    step_f64 f fs P x = ok (smoothedStep_f64 svf.svfStep_f64 fs P f x) := by
  simp only [step_f64, control_f64_eq, svf.step_f64_eq, bind_ok]
  rfl

/-- **One sample, fused.** The Rust step never fails, and is exactly `smoothedStep_f64` with the
fused filter step `svf.svfStep_fma_f64`. -/
theorem step_fma_f64_eq (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize) (x : Float) :
    step_fma_f64 f fs P x = ok (smoothedStep_f64 svf.svfStep_fma_f64 fs P f x) := by
  simp only [step_fma_f64, control_f64_eq, svf.step_fma_f64_eq, bind_ok]
  rfl

/-! ## A block -/

/-- **A block.** The Rust function never fails, and its final state and outputs are exactly those
of `smoothedStep_f64` applied to each sample in turn (`biquad.df1Run`). -/
theorem process_f64_spec (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize) (buf : Slice Float) :
    process_f64 f fs P buf ⦃ f' buf' =>
      f' = (df1Run (smoothedStep_f64 svf.svfStep_f64 fs P) f buf.val).1 ∧
      buf'.val = (df1Run (smoothedStep_f64 svf.svfStep_f64 fs P) f buf.val).2 ⦄ :=
  blockLoop_spec (fun f x => step_f64 f fs P x) _ (fun f x => step_f64_eq f fs P x) f buf

/-- **A block, fused**: the same, with the fused filter step. -/
theorem process_fma_f64_spec (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize)
    (buf : Slice Float) :
    process_fma_f64 f fs P buf ⦃ f' buf' =>
      f' = (df1Run (smoothedStep_f64 svf.svfStep_fma_f64 fs P) f buf.val).1 ∧
      buf'.val = (df1Run (smoothedStep_f64 svf.svfStep_fma_f64 fs P) f buf.val).2 ⦄ :=
  blockLoop_spec (fun f x => step_fma_f64 f fs P x) _ (fun f x => step_fma_f64_eq f fs P x) f buf

/-- **Two blocks join.** Let `buf` be `buf₁` followed by `buf₂`. `process_f64` on `buf₁`, then on
`buf₂` from the state it left, never fails, and gives the final state and the outputs (joined) of
one call on `buf`, all with the same sample rate and control period. -/
theorem process_f64_append (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize)
    (buf₁ buf₂ buf : Slice Float) (h : buf.val = buf₁.val ++ buf₂.val) :
    process_f64 f fs P buf₁ ⦃ f₁ out₁ =>
      process_f64 f₁ fs P buf₂ ⦃ f₂ out₂ =>
        process_f64 f fs P buf ⦃ f' out =>
          f₂ = f' ∧ out₁.val ++ out₂.val = out.val ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (process_f64_spec f fs P buf₁)
  rintro ⟨s₁, o₁⟩ ⟨hs₁, ho₁⟩
  apply WP.spec_mono (process_f64_spec s₁ fs P buf₂)
  rintro ⟨s₂, o₂⟩ ⟨hs₂, ho₂⟩
  apply WP.spec_mono (process_f64_spec f fs P buf)
  rintro ⟨s, o⟩ ⟨hs, ho⟩
  rw [h, df1Run_append] at hs ho
  simp only [WP.uncurry'_pair]
  rw [hs₂, ho₁, ho₂, hs, ho, hs₁]
  exact ⟨rfl, rfl⟩

/-- **Two blocks join, fused**: the same for `process_fma_f64`. -/
theorem process_fma_f64_append (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize)
    (buf₁ buf₂ buf : Slice Float) (h : buf.val = buf₁.val ++ buf₂.val) :
    process_fma_f64 f fs P buf₁ ⦃ f₁ out₁ =>
      process_fma_f64 f₁ fs P buf₂ ⦃ f₂ out₂ =>
        process_fma_f64 f fs P buf ⦃ f' out =>
          f₂ = f' ∧ out₁.val ++ out₂.val = out.val ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (process_fma_f64_spec f fs P buf₁)
  rintro ⟨s₁, o₁⟩ ⟨hs₁, ho₁⟩
  apply WP.spec_mono (process_fma_f64_spec s₁ fs P buf₂)
  rintro ⟨s₂, o₂⟩ ⟨hs₂, ho₂⟩
  apply WP.spec_mono (process_fma_f64_spec f fs P buf)
  rintro ⟨s, o⟩ ⟨hs, ho⟩
  rw [h, df1Run_append] at hs ho
  simp only [WP.uncurry'_pair]
  rw [hs₂, ho₁, ho₂, hs, ho, hs₁]
  exact ⟨rfl, rfl⟩

/-! ## The coefficients at each sample -/

/-- Everything but the filter state, after `n` samples from `f`: it does not depend on the input
(`df1Run_smoothedStep_f64`). -/
def controlAt_f64 (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ) : SmoothedSvfF64 :=
  (controlNext_f64 fs P)^[n] f

/-- The coefficients that filter sample `n` (counted from 0) of a signal run from state `f`. -/
def coeffsAt_f64 (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ) : svf.CoeffsF64 :=
  (controlAt_f64 fs P f (n + 1)).coeffs

/-- Sample `n` (counted from 0) of a signal run from state `f` is a redesign: the countdown is 0
when it is reached. -/
def RedesignsAt_f64 (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ) : Prop :=
  (controlAt_f64 fs P f n).countdown.val = 0

/-- `controlNext_f64` neither reads nor changes the filter state. -/
theorem controlAt_f64_filter (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (s : svf.StateF64)
    (n : ℕ) :
    controlAt_f64 fs P { f with filter := s } n = { controlAt_f64 fs P f n with filter := s } := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [controlAt_f64, Function.iterate_succ_apply]
    exact ih (controlNext_f64 fs P f)

/-- Running `smoothedStep_f64` is running the filter step with one set of coefficients per sample,
`coeffsAt_f64`. -/
theorem df1Run_smoothedStep_f64
    (flt : svf.CoeffsF64 → svf.StateF64 → Float → Float × svf.StateF64) (fs : Float)
    (P : Std.Usize) (f : SmoothedSvfF64) (xs : List Float) :
    df1Run (smoothedStep_f64 flt fs P) f xs =
      let r := df1RunVarying flt ((List.range xs.length).map (coeffsAt_f64 fs P f)) f.filter xs
      ({ controlAt_f64 fs P f xs.length with filter := r.1 }, r.2) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    have hc : ∀ (s : svf.StateF64) (n : ℕ),
        coeffsAt_f64 fs P { controlNext_f64 fs P f with filter := s } n =
          coeffsAt_f64 fs P f (n + 1) := by
      intro s n
      simp only [coeffsAt_f64, controlAt_f64_filter]
      rfl
    simp only [df1Run, ih, smoothedStep_f64, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.map_map, df1RunVarying, controlAt_f64_filter]
    have hm : (List.range xs.length).map (coeffsAt_f64 fs P f ∘ Nat.succ) =
        (List.range xs.length).map (coeffsAt_f64 fs P
          { controlNext_f64 fs P f with
            filter := (flt (controlNext_f64 fs P f).coeffs (controlNext_f64 fs P f).filter x).2 })
        := List.map_congr_left fun n _ => (hc _ n).symm
    rw [hm]
    rfl

/-- **The coefficients used.** `process_f64` never fails; its outputs, and the filter state it
leaves, are those of running `svf.svfStep_f64` with the coefficients `coeffsAt_f64 fs P f n` at
sample `n` (`biquad.df1RunVarying`); and the rest of the state it leaves is that of
`controlAt_f64`, whatever the input. -/
theorem process_f64_varying (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize)
    (buf : Slice Float) :
    process_f64 f fs P buf ⦃ f' buf' =>
      let r := df1RunVarying svf.svfStep_f64
        ((List.range buf.length).map (coeffsAt_f64 fs P f)) f.filter buf.val
      f' = { controlAt_f64 fs P f buf.length with filter := r.1 } ∧ buf'.val = r.2 ⦄ := by
  apply WP.spec_mono (process_f64_spec f fs P buf)
  rintro ⟨f', buf'⟩ ⟨hf, hb⟩
  rw [df1Run_smoothedStep_f64] at hf hb
  exact ⟨hf, hb⟩

/-- **The coefficients used, fused**: the same for `process_fma_f64`, with `svf.svfStep_fma_f64`
and the same coefficients. -/
theorem process_fma_f64_varying (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize)
    (buf : Slice Float) :
    process_fma_f64 f fs P buf ⦃ f' buf' =>
      let r := df1RunVarying svf.svfStep_fma_f64
        ((List.range buf.length).map (coeffsAt_f64 fs P f)) f.filter buf.val
      f' = { controlAt_f64 fs P f buf.length with filter := r.1 } ∧ buf'.val = r.2 ⦄ := by
  apply WP.spec_mono (process_fma_f64_spec f fs P buf)
  rintro ⟨f', buf'⟩ ⟨hf, hb⟩
  rw [df1Run_smoothedStep_f64] at hf hb
  exact ⟨hf, hb⟩

/-! ## The redesign schedule -/

/-- The countdown runs by itself. -/
theorem controlAt_f64_countdown (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ) :
    (controlAt_f64 fs P f n).countdown.val =
      (countdownNext (period P).val)^[n] f.countdown.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [controlAt_f64, Function.iterate_succ_apply'] at ih ⊢
    rw [← ih]
    simp only [controlNext_f64, countdownNext, pred_val]
    split_ifs <;> rfl

/-- **When redesigns happen.** Sample `n` is a redesign exactly when `n` is at least the starting
countdown `c` and `n - c` is a multiple of the control period (with 0 read as 1). -/
theorem redesignsAt_f64_iff (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ) :
    RedesignsAt_f64 fs P f n ↔ f.countdown.val ≤ n ∧ max P.val 1 ∣ n - f.countdown.val := by
  unfold RedesignsAt_f64
  rw [controlAt_f64_countdown, period_val]
  exact countdownNext_iterate_eq_zero_iff _ _ _ (le_max_right _ _)

/-- The shape never changes. -/
theorem controlAt_f64_shape (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ) :
    (controlAt_f64 fs P f n).shape = f.shape := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← ih, controlAt_f64, Function.iterate_succ_apply']; rfl

/-- After `n` steps, a smoother's fields are those `linear_smoother.nextValue_eq_valueAfter_f64`
describes, so its next value is `valueAfter_f64 s (n + 1)`. -/
theorem nextValue_nextSmoother_iterate_f64 (s : linear_smoother.StateF64) (n : ℕ) :
    nextValue_f64 (nextSmoother_f64^[n] s) = valueAfter_f64 s (n + 1) := by
  suffices h : (nextSmoother_f64^[n] s).step = s.step ∧ (nextSmoother_f64^[n] s).target = s.target ∧
      (nextSmoother_f64^[n] s).remaining.val = s.remaining.val - n ∧
      (nextSmoother_f64^[n] s).value = if n = 0 then s.value else valueAfter_f64 s n from
    nextValue_eq_valueAfter_f64 s _ n h.1 h.2.1 h.2.2.1 h.2.2.2
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨h1, h2, ?_, ?_⟩
    · simp only [nextSmoother_f64, pred_val, h3]; omega
    · rw [ite_eq_right n.succ_ne_zero]
      exact nextValue_eq_valueAfter_f64 s _ n h1 h2 h3 h4

/-- Each smoother steps once a sample, whatever the others do. -/
theorem controlAt_f64_smoothers (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ) :
    (controlAt_f64 fs P f n).cutoff_hz = nextSmoother_f64^[n] f.cutoff_hz ∧
      (controlAt_f64 fs P f n).q = nextSmoother_f64^[n] f.q ∧
      (controlAt_f64 fs P f n).gain_db = nextSmoother_f64^[n] f.gain_db := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [controlAt_f64, Function.iterate_succ_apply'] at ih ⊢
    rw [← ih.1, ← ih.2.1, ← ih.2.2]
    exact ⟨rfl, rfl, rfl⟩

/-- **At a redesign** (sample `n`), the coefficients are those of the design at the smoothers'
values after `n + 1` steps. -/
theorem coeffsAt_f64_of_redesign (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ)
    (h : RedesignsAt_f64 fs P f n) :
    coeffsAt_f64 fs P f n =
      designOf_f64 f.shape (valueAfter_f64 f.cutoff_hz (n + 1)) fs (valueAfter_f64 f.q (n + 1))
        (valueAfter_f64 f.gain_db (n + 1)) := by
  obtain ⟨h1, h2, h3⟩ := controlAt_f64_smoothers fs P f n
  have hs := controlAt_f64_shape fs P f n
  unfold RedesignsAt_f64 at h
  have hstep : coeffsAt_f64 fs P f n = (controlNext_f64 fs P (controlAt_f64 fs P f n)).coeffs := by
    simp only [coeffsAt_f64, controlAt_f64, Function.iterate_succ_apply']
  rw [hstep]
  simp only [controlNext_f64, h, ite_true, h1, h2, h3, hs, nextValue_nextSmoother_iterate_f64]

/-- **Between redesigns the coefficients do not change.** At a sample that is not a redesign, they
are those of the sample before, or, at sample 0, the starting ones. -/
theorem coeffsAt_f64_eq_of_not_redesign (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ)
    (h : ¬ RedesignsAt_f64 fs P f n) :
    coeffsAt_f64 fs P f n = if n = 0 then f.coeffs else coeffsAt_f64 fs P f (n - 1) := by
  unfold RedesignsAt_f64 at h
  have hstep : coeffsAt_f64 fs P f n = (controlNext_f64 fs P (controlAt_f64 fs P f n)).coeffs := by
    simp only [coeffsAt_f64, controlAt_f64, Function.iterate_succ_apply']
  rw [hstep]
  simp only [controlNext_f64, h, ite_false]
  cases n with
  | zero => rfl
  | succ n => simp [coeffsAt_f64]

/-! ## Landing -/

/-- The smoother is on its target when no ramp is in progress. `set_target_f64` leaves such a
state (`set_target_f64_restsOnTarget`). -/
def RestsOnTarget_f64 (s : linear_smoother.StateF64) : Prop :=
  s.remaining.val = 0 → s.value = s.target

/-- `linear_smoother::set_target_f64` leaves a smoother that is on its target when no ramp is in
progress, and whose target is the one given. -/
theorem set_target_f64_restsOnTarget (s : linear_smoother.StateF64) (target : Float)
    (steps : Std.Usize) :
    linear_smoother.set_target_f64 s target steps ⦃ s' =>
      RestsOnTarget_f64 s' ∧ s'.target = target ⦄ := by
  apply WP.spec_mono (linear_smoother.set_target_f64_spec s target steps)
  rintro s' ⟨ht, h0, hn⟩
  refine ⟨fun hr => ?_, ht⟩
  by_cases hs : steps.val = 0
  · rw [(h0 hs).1, ht]
  · exact absurd ((hn hs).2.2.symm.trans hr) hs

/-- Once at least `remaining` steps have been taken, such a smoother's value is its target. -/
theorem RestsOnTarget_f64.valueAfter {s : linear_smoother.StateF64} (h : RestsOnTarget_f64 s)
    (k : ℕ) (hk : s.remaining.val ≤ k) : valueAfter_f64 s k = s.target := by
  rw [linear_smoother.process_f64_lands s k hk]
  split_ifs with h0
  · exact h h0
  · rfl

/-- **Landing.** Let sample `n₀` be a redesign at which every smoother has landed (`remaining` at
most `n₀ + 1` at the start), each smoother being on its target if no ramp was in progress at the
start. From sample `n₀` on, the coefficients are exactly those of the design at the three
targets. -/
theorem coeffsAt_f64_landed (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n₀ n : ℕ)
    (hc : RestsOnTarget_f64 f.cutoff_hz) (hq : RestsOnTarget_f64 f.q)
    (hg : RestsOnTarget_f64 f.gain_db) (hcn : f.cutoff_hz.remaining.val ≤ n₀ + 1)
    (hqn : f.q.remaining.val ≤ n₀ + 1) (hgn : f.gain_db.remaining.val ≤ n₀ + 1)
    (h : RedesignsAt_f64 fs P f n₀) (hn : n₀ ≤ n) :
    svf.CoeffsF64.design f.shape f.cutoff_hz.target fs f.q.target f.gain_db.target =
      ok (coeffsAt_f64 fs P f n) := by
  rw [design_eq_designOf_f64]
  congr 1
  have hat : ∀ m, n₀ ≤ m → RedesignsAt_f64 fs P f m → coeffsAt_f64 fs P f m =
      designOf_f64 f.shape f.cutoff_hz.target fs f.q.target f.gain_db.target := by
    intro m hm hr
    rw [coeffsAt_f64_of_redesign fs P f m hr, hc.valueAfter _ (by omega),
      hq.valueAfter _ (by omega), hg.valueAfter _ (by omega)]
  induction n, hn using Nat.le_induction with
  | base => exact (hat _ le_rfl h).symm
  | succ m hm ih =>
    by_cases hr : RedesignsAt_f64 fs P f (m + 1)
    · exact (hat _ (by omega) hr).symm
    · rw [coeffsAt_f64_eq_of_not_redesign fs P f _ hr]
      simpa using ih

/-! ## Between redesigns -/

/-- Up to the first redesign, the coefficients are the starting ones. -/
theorem coeffsAt_f64_before (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ)
    (hn : n < f.countdown.val) : coeffsAt_f64 fs P f n = f.coeffs := by
  have hr : ∀ m, m < f.countdown.val → ¬ RedesignsAt_f64 fs P f m := fun m hm h => by
    have := ((redesignsAt_f64_iff fs P f m).mp h).1
    omega
  induction n with
  | zero => simpa using coeffsAt_f64_eq_of_not_redesign fs P f 0 (hr 0 hn)
  | succ n ih =>
    rw [coeffsAt_f64_eq_of_not_redesign fs P f _ (hr _ hn)]
    simpa using ih (by omega)

/-- From a redesign at sample 0 to the next, the coefficients are those of sample 0. -/
theorem coeffsAt_f64_after (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ)
    (h0 : f.countdown.val = 0) (hn : n < max P.val 1) :
    coeffsAt_f64 fs P f n = coeffsAt_f64 fs P f 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr : ¬ RedesignsAt_f64 fs P f (n + 1) := fun h => by
      have h := ((redesignsAt_f64_iff fs P f _).mp h).2
      rw [h0, Nat.sub_zero] at h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    rw [coeffsAt_f64_eq_of_not_redesign fs P f _ hr]
    simpa using ih (by omega)

/-- Running `svf.svfStep_f64` over a list is `svf.filt_f64`. -/
theorem df1Run_svfStep_f64 (c : svf.CoeffsF64) (s : svf.StateF64) (xs : List Float) :
    df1Run (svf.svfStep_f64 c) s xs = svf.filt_f64 c s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [df1Run, svf.filt_f64, ih]

/-- Running `svf.svfStep_fma_f64` over a list is `svf.filt_fma_f64`. -/
theorem df1Run_svfStep_fma_f64 (c : svf.CoeffsF64) (s : svf.StateF64) (xs : List Float) :
    df1Run (svf.svfStep_fma_f64 c) s xs = svf.filt_fma_f64 c s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [df1Run, svf.filt_fma_f64, ih]

/-- When every sample of a block uses the coefficients `c`, `process_f64` is `svf.process_f64` with
`c`: the same outputs and the same filter state. The countdown it leaves is that of
`controlAt_f64`. -/
theorem process_f64_eq_svf_of_const (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize)
    (buf : Slice Float) (c : svf.CoeffsF64)
    (h : ∀ n < buf.length, coeffsAt_f64 fs P f n = c) :
    process_f64 f fs P buf ⦃ f' buf' =>
      svf.process_f64 c f.filter buf = ok (f'.filter, buf') ∧
      f'.countdown = (controlAt_f64 fs P f buf.length).countdown ∧
      f'.coeffs = (controlAt_f64 fs P f buf.length).coeffs ⦄ := by
  apply WP.spec_mono (process_f64_varying f fs P buf)
  rintro ⟨f', buf'⟩ ⟨hf, hb⟩
  rw [df1RunVarying_const _ c _ _ _ (by simp) (by simpa using h), df1Run_svfStep_f64] at hf hb
  obtain ⟨⟨s, b⟩, hr, hb', hs'⟩ := delay.exists_ok_of_spec (svf.process_f64_spec c f.filter buf)
  refine ⟨?_, by rw [hf], by rw [hf]⟩
  rw [hr, hf]
  exact congrArg ok (Prod.ext hs' ((Slice.eq_iff _ _).mpr (hb'.trans hb.symm)))

/-- The same for the fused functions. -/
theorem process_fma_f64_eq_svf_of_const (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize)
    (buf : Slice Float) (c : svf.CoeffsF64)
    (h : ∀ n < buf.length, coeffsAt_f64 fs P f n = c) :
    process_fma_f64 f fs P buf ⦃ f' buf' =>
      svf.process_fma_f64 c f.filter buf = ok (f'.filter, buf') ∧
      f'.countdown = (controlAt_f64 fs P f buf.length).countdown ∧
      f'.coeffs = (controlAt_f64 fs P f buf.length).coeffs ⦄ := by
  apply WP.spec_mono (process_fma_f64_varying f fs P buf)
  rintro ⟨f', buf'⟩ ⟨hf, hb⟩
  rw [df1RunVarying_const _ c _ _ _ (by simp) (by simpa using h), df1Run_svfStep_fma_f64] at hf hb
  obtain ⟨⟨s, b⟩, hr, hb', hs'⟩ :=
    delay.exists_ok_of_spec (svf.process_fma_f64_spec c f.filter buf)
  refine ⟨?_, by rw [hf], by rw [hf]⟩
  rw [hr, hf]
  exact congrArg ok (Prod.ext hs' ((Slice.eq_iff _ _).mpr (hb'.trans hb.symm)))

/-- The countdown after a block no longer than it. -/
theorem controlAt_f64_countdown_before (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ)
    (hn : n ≤ f.countdown.val) :
    (controlAt_f64 fs P f n).countdown.val = f.countdown.val - n := by
  rw [controlAt_f64_countdown, countdownNext_iterate_of_le _ _ _ hn]

/-- The countdown after a nonempty block that starts at a redesign and is no longer than the
control period. -/
theorem controlAt_f64_countdown_after (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ)
    (h0 : f.countdown.val = 0) (hn0 : n ≠ 0) (hn : n ≤ max P.val 1) :
    (controlAt_f64 fs P f n).countdown.val = max P.val 1 - n := by
  rw [controlAt_f64_countdown, h0, period_val, countdownNext_iterate_zero _ _ hn0 hn]

/-- The coefficients a nonempty block leaves are those of its last sample. -/
theorem controlAt_f64_coeffs (fs : Float) (P : Std.Usize) (f : SmoothedSvfF64) (n : ℕ)
    (hn : n ≠ 0) : (controlAt_f64 fs P f n).coeffs = coeffsAt_f64 fs P f (n - 1) := by
  rw [coeffsAt_f64, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]

/-- **The plain filter up to the next redesign.** On a block no longer than the countdown,
`process_f64` never fails, and its outputs and the filter state it leaves are those of
`svf.process_f64` with the coefficients `f.coeffs`; it leaves those coefficients, and the countdown
less the block's length. -/
theorem process_f64_eq_svf (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize) (buf : Slice Float)
    (h : buf.length ≤ f.countdown.val) :
    process_f64 f fs P buf ⦃ f' buf' =>
      svf.process_f64 f.coeffs f.filter buf = ok (f'.filter, buf') ∧ f'.coeffs = f.coeffs ∧
      f'.countdown.val = f.countdown.val - buf.length ⦄ := by
  apply WP.spec_mono (process_f64_eq_svf_of_const f fs P buf f.coeffs
    fun n hn => coeffsAt_f64_before fs P f n (by omega))
  rintro ⟨f', buf'⟩ ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, by rw [h2, controlAt_f64_countdown_before fs P f _ h]⟩
  rw [h3]
  by_cases h0 : buf.length = 0
  · rw [h0]; rfl
  · rw [controlAt_f64_coeffs fs P f _ h0, coeffsAt_f64_before fs P f _ (by omega)]

/-- **The plain filter from a redesign to the next.** On a nonempty block that starts at a redesign
(countdown 0) and is no longer than the control period (with 0 read as 1), `process_f64` never
fails, and its outputs and the filter state it leaves are those of `svf.process_f64` with the
coefficients `c` of the design at the smoothers' values after one step; it leaves the coefficients
`c`, and as countdown the period less the block's length: 0, a redesign, after a whole period. -/
theorem process_f64_eq_svf_of_redesign (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize)
    (buf : Slice Float) (h0 : f.countdown.val = 0) (hne : buf.length ≠ 0)
    (h : buf.length ≤ max P.val 1) :
    ∃ c, svf.CoeffsF64.design f.shape (nextValue_f64 f.cutoff_hz) fs (nextValue_f64 f.q)
        (nextValue_f64 f.gain_db) = ok c ∧
      process_f64 f fs P buf ⦃ f' buf' =>
        svf.process_f64 c f.filter buf = ok (f'.filter, buf') ∧ f'.coeffs = c ∧
        f'.countdown.val = max P.val 1 - buf.length ⦄ := by
  refine ⟨coeffsAt_f64 fs P f 0, ?_, ?_⟩
  · rw [design_eq_designOf_f64]
    simp [coeffsAt_f64, controlAt_f64, controlNext_f64, h0]
  · apply WP.spec_mono (process_f64_eq_svf_of_const f fs P buf (coeffsAt_f64 fs P f 0)
      fun n hn => coeffsAt_f64_after fs P f n h0 (by omega))
    rintro ⟨f', buf'⟩ ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by rw [h2, controlAt_f64_countdown_after fs P f _ h0 hne h]⟩
    rw [h3, controlAt_f64_coeffs fs P f _ hne, coeffsAt_f64_after fs P f _ h0 (by omega)]

/-- **The plain fused filter up to the next redesign**: `process_f64_eq_svf` for the fused
functions. -/
theorem process_fma_f64_eq_svf (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize)
    (buf : Slice Float) (h : buf.length ≤ f.countdown.val) :
    process_fma_f64 f fs P buf ⦃ f' buf' =>
      svf.process_fma_f64 f.coeffs f.filter buf = ok (f'.filter, buf') ∧ f'.coeffs = f.coeffs ∧
      f'.countdown.val = f.countdown.val - buf.length ⦄ := by
  apply WP.spec_mono (process_fma_f64_eq_svf_of_const f fs P buf f.coeffs
    fun n hn => coeffsAt_f64_before fs P f n (by omega))
  rintro ⟨f', buf'⟩ ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, by rw [h2, controlAt_f64_countdown_before fs P f _ h]⟩
  rw [h3]
  by_cases h0 : buf.length = 0
  · rw [h0]; rfl
  · rw [controlAt_f64_coeffs fs P f _ h0, coeffsAt_f64_before fs P f _ (by omega)]

/-- **The plain fused filter from a redesign to the next**: `process_f64_eq_svf_of_redesign` for the
fused functions. -/
theorem process_fma_f64_eq_svf_of_redesign (f : SmoothedSvfF64) (fs : Float) (P : Std.Usize)
    (buf : Slice Float) (h0 : f.countdown.val = 0) (hne : buf.length ≠ 0)
    (h : buf.length ≤ max P.val 1) :
    ∃ c, svf.CoeffsF64.design f.shape (nextValue_f64 f.cutoff_hz) fs (nextValue_f64 f.q)
        (nextValue_f64 f.gain_db) = ok c ∧
      process_fma_f64 f fs P buf ⦃ f' buf' =>
        svf.process_fma_f64 c f.filter buf = ok (f'.filter, buf') ∧ f'.coeffs = c ∧
        f'.countdown.val = max P.val 1 - buf.length ⦄ := by
  refine ⟨coeffsAt_f64 fs P f 0, ?_, ?_⟩
  · rw [design_eq_designOf_f64]
    simp [coeffsAt_f64, controlAt_f64, controlNext_f64, h0]
  · apply WP.spec_mono (process_fma_f64_eq_svf_of_const f fs P buf (coeffsAt_f64 fs P f 0)
      fun n hn => coeffsAt_f64_after fs P f n h0 (by omega))
    rintro ⟨f', buf'⟩ ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by rw [h2, controlAt_f64_countdown_after fs P f _ h0 hne h]⟩
    rw [h3, controlAt_f64_coeffs fs P f _ hne, coeffsAt_f64_after fs P f _ h0 (by omega)]

/-! ## The number of steps of a glide -/

/-- The number of steps `ramp_steps_f64` returns: `m` when `|b - a| * samples_per_unit` is NaN, and
otherwise the smaller of `m` and that product rounded up by libm's `ceil` (an unknown function) and
converted to `usize` (`Float.toUScalar`: toward zero, 0 for a negative number, saturating). -/
def rampSteps_f64 (a b samples_per_unit : Float) (m : Std.Usize) : Std.Usize :=
  let steps := (b - a).abs * samples_per_unit
  if steps.isNaN = true then m
  else
    let n := Float.toUScalar .Usize (libm.ceilModel_f64 steps)
    if m.val < n.val then m else n

/-- The Rust function never fails, and is exactly `rampSteps_f64`. -/
theorem ramp_steps_f64_eq (a b samples_per_unit : Float) (m : Std.Usize) :
    ramp_steps_f64 a b samples_per_unit m = ok (rampSteps_f64 a b samples_per_unit m) := by
  unfold ramp_steps_f64 rampSteps_f64
  simp only [lift, bind_ok, core.f64.is_nan, core.f64.abs, libm.math.ceil.ceil]
  change (if ((b - a).abs * samples_per_unit).isNaN = true then ok m
    else if Float.toUScalar .Usize (libm.ceilModel_f64 ((b - a).abs * samples_per_unit)) > m then
        ok m
      else ok (Float.toUScalar .Usize (libm.ceilModel_f64 ((b - a).abs * samples_per_unit)))) = _
  split
  · rfl
  · split
    · rw [ite_eq_left (by scalar_tac)]
    · rw [ite_eq_right (by scalar_tac)]

/-- **At most `max_steps`**, for every argument. -/
theorem ramp_steps_f64_le (a b samples_per_unit : Float) (m : Std.Usize) :
    ramp_steps_f64 a b samples_per_unit m ⦃ n => n.val ≤ m.val ⦄ := by
  rw [ramp_steps_f64_eq]
  simp only [WP.spec_ok, rampSteps_f64]
  split_ifs <;> omega

/-- When the product is NaN, the result is `max_steps`. -/
theorem ramp_steps_f64_nan (a b samples_per_unit : Float) (m : Std.Usize)
    (h : ((b - a).abs * samples_per_unit).isNaN = true) :
    ramp_steps_f64 a b samples_per_unit m = ok m := by
  rw [ramp_steps_f64_eq, rampSteps_f64]
  simp [h]

end conjure_dsp_lib.svf_smoothed

end
