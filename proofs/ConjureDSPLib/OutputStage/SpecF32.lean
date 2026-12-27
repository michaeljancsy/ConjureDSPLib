module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.LinearSmoother.SpecF32
public import ConjureDSPLib.Complex.BridgeF32
public import ConjureDSPLib.Prototype.SpecF32
public import ConjureDSPLib.OutputStage.Basic

/-!
# The output stage in f32: what the translated Rust does

About `pan_gains_f32` and `process_f32` from `src/output_stage.rs`, as Aeneas translated them. This
file proves:

1. `pan_gains_f32_eq`: `pan_gains_f32` never fails and returns exactly `panGains_f32 law p`, in
   Lean's `Float32` (IEEE binary32): the balance gains (`balanceGains_f32`) or the constant-power
   gains (`constantPowerGains_f32`, with libm's `sinf` as an unknown function) at the
   clamped position (`clampPan_f32`). `blend_gains_f32_eq`: `blend_gains_f32` never fails and
   returns exactly `blendGains_f32 blend p`.
2. `process_f32_spec`, `process_f32_ok`: `process_f32` never fails. Sample `j` of each channel, for
   `j` below the shorter slice's length, is multiplied by that channel's factor at step `j + 1` of
   the smoothers (`weightsAt_f32 s (j + 1)`, `((gain * g) * sign)`), and the other samples are
   unchanged; the state left is the one after that many steps (`AfterSteps_f32`).
3. `process_f32_lands` (with `weightsAt_f32_lands` and `set_target_f32_landedValue`): once every
   glide has ended, the factors are those of the final values, which are the targets.
4. `process_f32_append`: two blocks one after the other are one block.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.linear_smoother (nextValue_f32 valueAfter_f32 nextValue_eq_valueAfter_f32
  valueAfter_f32_add step_f32_spec set_target_f32 set_target_f32_spec)
open conjure_dsp_lib.complex (one_f32 zero_f32 one_mul_f32)
open conjure_dsp_lib.prototype (negOne_f32)

namespace conjure_dsp_lib.output_stage

/-! ## The position gains -/

/-- The clamped position: `1` if `1 < p`, `-1` if `p < -1`, else `p` (so a NaN stays NaN). -/
def clampPan_f32 (p : Float32) : Float32 :=
  if one_f32 < p then one_f32 else if p < negOne_f32 then negOne_f32 else p

/-- The balance gains in binary32, with `c` the clamped position: `1 - c` if `0 < c`, else `1`, and
`1 + c` if `c < 0`, else `1`. -/
def balanceGains_f32 (p : Float32) : Float32 × Float32 :=
  (if zero_f32 < clampPan_f32 p then one_f32 - clampPan_f32 p else one_f32,
    if clampPan_f32 p < zero_f32 then one_f32 + clampPan_f32 p else one_f32)

/-- The constant-power angles of the two channels in binary32: `(1 - c) * FRAC_PI_4` and
`(1 + c) * FRAC_PI_4`, `c` the clamped position. -/
def panAngles_f32 (p : Float32) : Float32 × Float32 :=
  ((one_f32 - clampPan_f32 p) * core.f32.consts.FRAC_PI_4,
    (one_f32 + clampPan_f32 p) * core.f32.consts.FRAC_PI_4)

/-- The constant-power gains in binary32, with `c` the clamped position: `(1, 0)` if `c ≤ -1`,
`(0, 1)` if `1 ≤ c`, else libm's `sinf` (an unknown function) of the two `panAngles_f32 p`. -/
def constantPowerGains_f32 (p : Float32) : Float32 × Float32 :=
  if clampPan_f32 p ≤ negOne_f32 then (one_f32, zero_f32)
  else if one_f32 ≤ clampPan_f32 p then (zero_f32, one_f32)
  else (libm.sinModel_f32 (panAngles_f32 p).1, libm.sinModel_f32 (panAngles_f32 p).2)

/-- The position gains `(g_left, g_right)` of a law, in binary32. -/
def panGains_f32 (law : PanLaw) (p : Float32) : Float32 × Float32 :=
  match law with
  | .Balance => balanceGains_f32 p
  | .ConstantPower => constantPowerGains_f32 p

/-- **The position gains.** `pan_gains_f32` never fails, for any law and position, and returns
exactly `panGains_f32 law p`. -/
theorem pan_gains_f32_eq (law : PanLaw) (p : Float32) :
    pan_gains_f32 law p = ok (panGains_f32 law p) := by
  have hc : (if one_f32 < p then ok one_f32 else if p < negOne_f32 then ok negOne_f32 else ok p :
      Result Float32) = ok (clampPan_f32 p) := by
    unfold clampPan_f32; split_ifs <;> rfl
  change (do let c ← (if one_f32 < p then ok one_f32 else if p < negOne_f32 then ok negOne_f32
    else ok p : Result Float32); _) = _
  rw [hc]
  simp only [bind_tc_ok]
  cases law
  · change (do let left ← (if zero_f32 < clampPan_f32 p then ok (one_f32 - clampPan_f32 p)
      else ok one_f32 : Result Float32); if clampPan_f32 p < zero_f32
      then ok (left, one_f32 + clampPan_f32 p) else ok (left, one_f32)) = _
    simp only [panGains_f32, balanceGains_f32]
    split_ifs <;> simp only [bind_tc_ok]
  · simp only [panGains_f32, constantPowerGains_f32]
    by_cases h1 : clampPan_f32 p ≤ negOne_f32
    · rw [ite_eq_left h1]; exact ite_eq_left h1
    · rw [ite_eq_right h1]
      refine (ite_eq_right h1).trans ?_
      by_cases h2 : one_f32 ≤ clampPan_f32 p
      · rw [ite_eq_left h2]; exact ite_eq_left h2
      · rw [ite_eq_right h2]; refine (ite_eq_right h2).trans ?_
        simp only [libm.math.sinf.sinf, bind_ok]
        rfl

/-- The gains of a blend of the two laws, in binary32: those of `Balance` if `blend ≤ 0`, those of
`ConstantPower` if `1 ≤ blend`, else `b + blend * (c - b)` for each channel, `b` and `c` its gains
under `Balance` and `ConstantPower`. -/
def blendGains_f32 (blend p : Float32) : Float32 × Float32 :=
  if blend ≤ zero_f32 then panGains_f32 .Balance p
  else if one_f32 ≤ blend then panGains_f32 .ConstantPower p
  else
    ((panGains_f32 .Balance p).1 +
        blend * ((panGains_f32 .ConstantPower p).1 - (panGains_f32 .Balance p).1),
      (panGains_f32 .Balance p).2 +
        blend * ((panGains_f32 .ConstantPower p).2 - (panGains_f32 .Balance p).2))

/-- **The blended gains.** `blend_gains_f32` never fails, for any blend and position, and returns
exactly `blendGains_f32 blend p`. -/
theorem blend_gains_f32_eq (blend p : Float32) :
    blend_gains_f32 blend p = ok (blendGains_f32 blend p) := by
  unfold blendGains_f32
  by_cases h1 : blend ≤ zero_f32
  · rw [ite_eq_left h1]
    exact (ite_eq_left h1).trans (pan_gains_f32_eq _ _)
  · rw [ite_eq_right h1]
    refine (ite_eq_right h1).trans ?_
    by_cases h2 : one_f32 ≤ blend
    · rw [ite_eq_left h2]
      exact (ite_eq_left h2).trans (pan_gains_f32_eq _ _)
    · rw [ite_eq_right h2]
      refine (ite_eq_right h2).trans ?_
      simp only [pan_gains_f32_eq, bind_ok]
      rfl

/-- With `blend = 0` the gains are those of `Balance`. -/
theorem blendGains_f32_zero (p : Float32) : blendGains_f32 zero_f32 p = panGains_f32 .Balance p :=
  ite_eq_left (by decide)

/-- With `blend = 1` the gains are those of `ConstantPower`. -/
theorem blendGains_f32_one (p : Float32) :
    blendGains_f32 one_f32 p = panGains_f32 .ConstantPower p :=
  (ite_eq_right (by decide)).trans (ite_eq_left (by decide))

/-! ## The factors at one step -/

/-- The factors `((gain * g_left) * sign_left, (gain * g_right) * sign_right)` in binary32, with
`(g_left, g_right)` the gains of `blend` at position `pan`. -/
def weights_f32 (blend gain pan signLeft signRight : Float32) : Float32 × Float32 :=
  ((gain * (blendGains_f32 blend pan).1) * signLeft,
    (gain * (blendGains_f32 blend pan).2) * signRight)

/-- The factors after `k` steps of the five smoothers. -/
def weightsAt_f32 (s : OutputStateF32) (k : ℕ) : Float32 × Float32 :=
  weights_f32 (valueAfter_f32 s.blend k) (valueAfter_f32 s.gain k) (valueAfter_f32 s.pan k)
    (valueAfter_f32 s.sign_left k) (valueAfter_f32 s.sign_right k)

/-- `t` is the smoother state after `n` steps from `s`: the same step and target, `remaining` less
`n` (not below 0), and as value the value after `n` steps (`s`'s own for `n = 0`). -/
structure SmootherAfter_f32 (s t : linear_smoother.StateF32) (n : ℕ) : Prop where
  step : t.step = s.step
  target : t.target = s.target
  remaining : t.remaining.val = s.remaining.val - n
  value : t.value = if n = 0 then s.value else valueAfter_f32 s n

/-- `t` is the output stage's state after `n` samples from `s`: each smoother is `n` steps
on. -/
structure AfterSteps_f32 (s t : OutputStateF32) (n : ℕ) : Prop where
  blend : SmootherAfter_f32 s.blend t.blend n
  gain : SmootherAfter_f32 s.gain t.gain n
  pan : SmootherAfter_f32 s.pan t.pan n
  sign_left : SmootherAfter_f32 s.sign_left t.sign_left n
  sign_right : SmootherAfter_f32 s.sign_right t.sign_right n

theorem SmootherAfter_f32.zero (s : linear_smoother.StateF32) : SmootherAfter_f32 s s 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The state after `n` steps is unique. -/
theorem SmootherAfter_f32.unique {s t u : linear_smoother.StateF32} {n : ℕ}
    (ht : SmootherAfter_f32 s t n) (hu : SmootherAfter_f32 s u n) : t = u := by
  obtain ⟨a1, a2, a3, a4⟩ := ht
  obtain ⟨b1, b2, b3, b4⟩ := hu
  cases t; cases u
  simp only at a1 a2 a3 a4 b1 b2 b3 b4
  subst a1 a2 a4 b1 b2 b4
  congr 1
  exact UScalar.eq_of_val_eq (a3.trans b3.symm)

/-- `k` more steps from the state after `n` steps give the value after `n + k` steps. -/
theorem SmootherAfter_f32.valueAfter {s t : linear_smoother.StateF32} {n : ℕ}
    (h : SmootherAfter_f32 s t n) (k : ℕ) : valueAfter_f32 t k = valueAfter_f32 s (n + k) :=
  valueAfter_f32_add s t n k h.step h.target h.remaining h.value

/-- `m` steps after `n` steps are `n + m` steps. -/
theorem SmootherAfter_f32.trans {s t u : linear_smoother.StateF32} {n m : ℕ}
    (h : SmootherAfter_f32 s t n) (h' : SmootherAfter_f32 t u m) :
    SmootherAfter_f32 s u (n + m) := by
  refine ⟨h'.step.trans h.step, h'.target.trans h.target, ?_, ?_⟩
  · rw [h'.remaining, h.remaining]; omega
  · rw [h'.value]
    by_cases hm : m = 0
    · subst hm; simpa using h.value
    · simp only [hm, ite_false, show n + m ≠ 0 by omega, h.valueAfter]

/-- With no ramp in progress, steps change nothing. -/
theorem SmootherAfter_f32.of_rest {s : linear_smoother.StateF32} (h0 : s.remaining.val = 0)
    (n : ℕ) : SmootherAfter_f32 s s n :=
  ⟨rfl, rfl, by omega, by simp [valueAfter_f32, h0]⟩

/-- One call of `step_f32` returns the next value and moves the state one step on. -/
theorem step_f32_after {s t : linear_smoother.StateF32} {n : ℕ} (h : SmootherAfter_f32 s t n) :
    linear_smoother.step_f32 t ⦃ y u =>
      y = valueAfter_f32 s (n + 1) ∧ SmootherAfter_f32 s u (n + 1) ⦄ := by
  apply WP.spec_mono (step_f32_spec t)
  rintro ⟨y, u⟩ ⟨hy, hv, hs, ht, hr⟩
  have e := nextValue_eq_valueAfter_f32 s t n h.step h.target h.remaining h.value
  refine ⟨hy.trans e, hs.trans h.step, ht.trans h.target, ?_, ?_⟩
  · rw [hr, h.remaining]; omega
  · simp [hv, hy, e]

theorem AfterSteps_f32.unique {s t u : OutputStateF32} {n : ℕ}
    (ht : AfterSteps_f32 s t n) (hu : AfterSteps_f32 s u n) : t = u := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := ht
  obtain ⟨b1, b2, b3, b4, b5⟩ := hu
  cases t; cases u
  simp only at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  rw [a1.unique b1, a2.unique b2, a3.unique b3, a4.unique b4, a5.unique b5]

theorem AfterSteps_f32.trans {s t u : OutputStateF32} {n m : ℕ}
    (h : AfterSteps_f32 s t n) (h' : AfterSteps_f32 t u m) : AfterSteps_f32 s u (n + m) :=
  ⟨h.blend.trans h'.blend, h.gain.trans h'.gain, h.pan.trans h'.pan, h.sign_left.trans h'.sign_left,
    h.sign_right.trans h'.sign_right⟩

/-- The factors `k` steps after the state after `n` steps are those after `n + k` steps. -/
theorem AfterSteps_f32.weightsAt {s t : OutputStateF32} {n : ℕ} (h : AfterSteps_f32 s t n)
    (k : ℕ) : weightsAt_f32 t k = weightsAt_f32 s (n + k) := by
  simp only [weightsAt_f32, h.blend.valueAfter, h.gain.valueAfter, h.pan.valueAfter,
    h.sign_left.valueAfter, h.sign_right.valueAfter]

/-! ## A block -/

/-- What a block computes from state `s` and channels `l`, `r`, with `n` the shorter length: in
each channel, sample `j < n` is multiplied (from the left) by the channel's factor after `j + 1`
steps, the other samples are unchanged, and the state is the one after `n` steps. -/
structure Processed_f32 (s : OutputStateF32) (l r : List Float32)
    (res : OutputStateF32 × Slice Float32 × Slice Float32) : Prop where
  state : AfterSteps_f32 s res.1 (min l.length r.length)
  left : res.2.1.val =
    scaled (fun j => (weightsAt_f32 s (j + 1)).1) (min l.length r.length) l
  right : res.2.2.val =
    scaled (fun j => (weightsAt_f32 s (j + 1)).2) (min l.length r.length) r

/-- The loop, started at sample 0 with `n = min(l.length, r.length)`, never fails. -/
theorem process_f32_loop_spec (s₀ : OutputStateF32) (l r : Slice Float32) (n : Std.Usize)
    (hn : n.val = min l.length r.length) :
    process_f32_loop s₀ l r n 0#usize ⦃ fun res => Processed_f32 s₀ l.val r.val res ⦄ := by
  unfold process_f32_loop
  -- Invariant on the loop state `(t, a, b, j)`: `t` is the state after `j` samples, and the first
  -- `j` samples of both channels are done, the rest untouched.
  apply loop.spec_decr_nat (fun x => n.val - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ n.val ∧ AfterSteps_f32 s₀ x.1 x.2.2.2.val ∧
      x.2.1.val = scaled (fun j => (weightsAt_f32 s₀ (j + 1)).1) x.2.2.2.val l.val ∧
      x.2.2.1.val = scaled (fun j => (weightsAt_f32 s₀ (j + 1)).2) x.2.2.2.val r.val)
  · rintro ⟨t, a, b, j⟩ ⟨hj, ht, ha, hb⟩
    simp only at hj ht ha hb
    simp only [process_f32_loop.body]
    split
    · rename_i hjn
      have hjn' : j.val < n.val := by scalar_tac
      have hjl : j.val < l.val.length := lt_of_lt_of_le hjn' (hn ▸ min_le_left _ _)
      have hjr : j.val < r.val.length := lt_of_lt_of_le hjn' (hn ▸ min_le_right _ _)
      have hla : a.length = l.length := by simp [Slice.length, ha]
      have hlb : b.length = r.length := by simp [Slice.length, hb]
      apply WP.spec_bind (step_f32_after ht.blend); rintro ⟨m, t0⟩ ⟨hm, hs0⟩
      apply WP.spec_bind (step_f32_after ht.gain); rintro ⟨g, t1⟩ ⟨hg, hs1⟩
      apply WP.spec_bind (step_f32_after ht.pan); rintro ⟨p, t2⟩ ⟨hp, hs2⟩
      apply WP.spec_bind (step_f32_after ht.sign_left); rintro ⟨sl, t3⟩ ⟨hsl, hs3⟩
      apply WP.spec_bind (step_f32_after ht.sign_right); rintro ⟨sr, t4⟩ ⟨hsr, hs4⟩
      simp only [blend_gains_f32_eq, bind_ok, gain.apply_f32_eq]
      subst hm hg hp hsl hsr
      have hw : weightsAt_f32 s₀ (j.val + 1) = weights_f32
          (valueAfter_f32 s₀.blend (j.val + 1)) (valueAfter_f32 s₀.gain (j.val + 1))
          (valueAfter_f32 s₀.pan (j.val + 1)) (valueAfter_f32 s₀.sign_left (j.val + 1))
          (valueAfter_f32 s₀.sign_right (j.val + 1)) := rfl
      unfold weights_f32 at hw
      generalize blendGains_f32 (valueAfter_f32 s₀.blend (j.val + 1))
        (valueAfter_f32 s₀.pan (j.val + 1)) = G at hw
      obtain ⟨gl, gr⟩ := G
      simp only at hw
      have hra : ∀ h, a.val[j.val]'h = l.val[j.val] := fun h =>
        (List.getElem_of_eq ha h).trans (getElem_scaled _ _ _ _)
      have hrb : ∀ h, b.val[j.val]'h = r.val[j.val] := fun h =>
        (List.getElem_of_eq hb h).trans (getElem_scaled _ _ _ _)
      step*
      subst s_post s1_post fl_post fl2_post
      refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · rw [i1_post]
        exact ⟨hs0, hs1, hs2, hs3, hs4⟩
      · rw [i1_post, Slice.set_val_eq, hra, ha, ← scaled_set _ _ _ hjl]
        simp only [hw]; rfl
      · rw [i1_post, Slice.set_val_eq, hrb, hb, ← scaled_set _ _ _ hjr]
        simp only [hw]; rfl
    · rename_i hjn
      have hjn' : j.val = min l.val.length r.val.length := by
        rw [← Slice.length, ← Slice.length, ← hn]; scalar_tac
      simp only [WP.spec_ok]
      exact ⟨hjn' ▸ ht, hjn' ▸ ha, hjn' ▸ hb⟩
  · exact ⟨by simp, ⟨.zero _, .zero _, .zero _, .zero _, .zero _⟩, by simp [scaled_zero],
      by simp [scaled_zero]⟩

/-- **A block.** `process_f32` never fails, for any state and any two slices, empty or of different
lengths: with `n` the shorter length, sample `j < n` of each channel is multiplied by
`((gain * g) * sign)` at the smoothers' values after `j + 1` steps, the other samples are
unchanged, and the state left is the one after `n` steps. -/
theorem process_f32_spec (s : OutputStateF32) (l r : Slice Float32) :
    process_f32 s l r ⦃ fun res => Processed_f32 s l.val r.val res ⦄ := by
  unfold process_f32
  simp only []
  split <;> simp only [bind_ok] <;> apply process_f32_loop_spec <;> scalar_tac

/-- `process_f32` never fails, for every state and slices. -/
theorem process_f32_ok (s : OutputStateF32) (l r : Slice Float32) :
    ∃ res, process_f32 s l r = ok res := by
  obtain ⟨res, h, -⟩ := delay.exists_ok_of_spec (process_f32_spec s l r)
  exact ⟨res, h⟩

/-! ## Landing -/

/-- The value a smoother ends on: the target of a ramp in progress, or the value itself when there
is none. -/
def landedValue_f32 (s : linear_smoother.StateF32) : Float32 :=
  if s.remaining.val = 0 then s.value else s.target

/-- After `set_target_f32 s target steps`, for any `steps`, the value it ends on is `target`. -/
theorem set_target_f32_landedValue (s : linear_smoother.StateF32) (target : Float32)
    (steps : Std.Usize) : set_target_f32 s target steps ⦃ t => landedValue_f32 t = target ⦄ := by
  apply WP.spec_mono (set_target_f32_spec s target steps)
  rintro t ⟨ht, h0, hn⟩
  by_cases hs : steps.val = 0
  · obtain ⟨hv, -, hr⟩ := h0 hs
    simp [landedValue_f32, hr, hv]
  · obtain ⟨-, -, hr⟩ := hn hs
    simp [landedValue_f32, hr, hs, ht]

/-- Once every glide has ended (`k` at least every `remaining`), the factors after `k` steps are
exactly those of the values the five smoothers end on. -/
theorem weightsAt_f32_lands (s : OutputStateF32) (k : ℕ) (hb : s.blend.remaining.val ≤ k)
    (hg : s.gain.remaining.val ≤ k)
    (hp : s.pan.remaining.val ≤ k) (hl : s.sign_left.remaining.val ≤ k)
    (hr : s.sign_right.remaining.val ≤ k) :
    weightsAt_f32 s k = weights_f32 (landedValue_f32 s.blend) (landedValue_f32 s.gain)
      (landedValue_f32 s.pan) (landedValue_f32 s.sign_left) (landedValue_f32 s.sign_right) := by
  simp only [weightsAt_f32, landedValue_f32, linear_smoother.process_f32_lands _ _ hb,
    linear_smoother.process_f32_lands _ _ hg, linear_smoother.process_f32_lands _ _ hp,
    linear_smoother.process_f32_lands _ _ hl, linear_smoother.process_f32_lands _ _ hr]

/-- **Landing.** `process_f32` never fails, and every sample pair `j` at which all five glides have
ended (`j + 1` at least every `remaining`) is multiplied by exactly the factors of the values the
smoothers end on: the targets (`set_target_f32_landedValue`). -/
theorem process_f32_lands (s : OutputStateF32) (l r : Slice Float32) :
    process_f32 s l r ⦃ fun res => ∀ j, (hjl : j < l.val.length) → (hjr : j < r.val.length) →
      s.blend.remaining.val ≤ j + 1 → s.gain.remaining.val ≤ j + 1 →
      s.pan.remaining.val ≤ j + 1 → s.sign_left.remaining.val ≤ j + 1 →
      s.sign_right.remaining.val ≤ j + 1 →
      let w := weights_f32 (landedValue_f32 s.blend) (landedValue_f32 s.gain)
        (landedValue_f32 s.pan) (landedValue_f32 s.sign_left) (landedValue_f32 s.sign_right)
      res.2.1.val[j]? = some (w.1 * l.val[j]) ∧ res.2.2.val[j]? = some (w.2 * r.val[j]) ⦄ := by
  apply WP.spec_mono (process_f32_spec s l r)
  rintro res h j hjl hjr hb hg hp hsl hsr
  simp only [← weightsAt_f32_lands s (j + 1) hb hg hp hsl hsr, h.left, h.right, scaled]
  simp [hjl, hjr]

/-! ## Blocks join -/

/-- **Two blocks join.** Let `l` be `l₁` followed by `l₂` and `r` be `r₁` followed by `r₂`, with
`l₁` and `r₁` of the same length. Running `process_f32` on `l₁`, `r₁` and then on `l₂`, `r₂` from
the state the first call left never fails, nor does one call on `l`, `r`; the two calls end in the
same state as the one, with their outputs, joined, equal to its outputs. -/
theorem process_f32_append (s : OutputStateF32) (l₁ l₂ l r₁ r₂ r : Slice Float32)
    (hl : l.val = l₁.val ++ l₂.val) (hr : r.val = r₁.val ++ r₂.val)
    (hlen : l₁.val.length = r₁.val.length) :
    process_f32 s l₁ r₁ ⦃ fun a => process_f32 a.1 l₂ r₂ ⦃ fun b => process_f32 s l r ⦃ fun c =>
      b.1 = c.1 ∧ a.2.1.val ++ b.2.1.val = c.2.1.val ∧
        a.2.2.val ++ b.2.2.val = c.2.2.val ⦄ ⦄ ⦄ := by
  refine WP.spec_mono (process_f32_spec s l₁ r₁) fun a ha => ?_
  refine WP.spec_mono (process_f32_spec a.1 l₂ r₂) fun b hb => ?_
  refine WP.spec_mono (process_f32_spec s l r) fun c hc => ?_
  have hmin : min l₁.val.length r₁.val.length = l₁.val.length := by omega
  have hsum : min l.val.length r.val.length =
      l₁.val.length + min l₂.val.length r₂.val.length := by
    rw [hl, hr, List.length_append, List.length_append]; omega
  have hst := ha.state
  rw [hmin] at hst
  refine ⟨(hst.trans hb.state).unique (hsum ▸ hc.state), ?_, ?_⟩
  · rw [ha.left, hb.left, hc.left, hsum, hmin, hl, scaled_append]
    simp only [hst.weightsAt, Nat.add_assoc]
  · rw [ha.right, hb.right, hc.right, hsum, hmin, hr, hlen, scaled_append]
    rw [hlen] at hst
    simp only [hst.weightsAt, Nat.add_assoc]

end conjure_dsp_lib.output_stage

end
