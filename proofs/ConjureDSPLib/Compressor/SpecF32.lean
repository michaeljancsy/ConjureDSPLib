module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Delay.Basic

/-!
# The compressor in f32: what the translated Rust does

About the `f32` functions of `src/compressor.rs`, as Aeneas translated them. libm's `expf`,
`log10f` and `exp10f` are the unknown functions `libm.expModel_f32`, `libm.log10Model_f32` and
`libm.exp10Model_f32`. This file proves:

1. `coeff_f32_eq`, `level_db_f32_eq`, `gain_computer_f32_eq`, `gain_reduction_f32_eq`,
   `finite_or_f32_eq`, `one_pole_f32_eq`, `detector_step_f32_eq`,
   `detector_branching_step_f32_eq`, `step_f32_eq` and `ParamsF32.new_eq`: each function is exactly
   the formula stated here (`coeffOut_f32`, `levelDb_f32`, `gainComputer_f32`,
   `gainReduction_f32`, `finiteOr_f32`, `onePole_f32`, `detectorStep_f32`, `branchingStep_f32`,
   `gainStep_f32`) in Lean's `Float32` (IEEE binary32), and never fails.
2. `process_f32_spec`, `process_sidechain_f32_spec`: the block functions never fail, and produce
   exactly the outputs and final state of `filt_f32`, which applies `gainStep_f32` to each
   side-chain sample in turn and multiplies the audio sample by the gain.
3. `filt_f32_eq_detectorRun`: that is the detector `detectorRun_f32` run over the gain reductions
   of the side chain, each audio sample multiplied by `gain_f32` of the smoothed gain reduction.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.compressor

/-! ## The formulas in binary32 -/

/-- The coefficient of a time constant: `exp (-1 / (time_s * sample_rate_hz))` if the product is
above 0, and `+0` otherwise. -/
def coeffOut_f32 (time_s sample_rate_hz : Float32) : Float32 :=
  if 0 < time_s * sample_rate_hz then libm.expModel_f32 (-1 / (time_s * sample_rate_hz)) else 0

/-- The level in decibels: `20 * log10 a`, with `a` the size of `x`. -/
def levelDb_f32 (x : Float32) : Float32 := 20 * libm.log10Model_f32 (if x < 0 then -x else x)

/-- The static curve (eq. 4), with the tests in the code's order. -/
def gainComputer_f32 (T R W x_g : Float32) : Float32 :=
  if 2 * (x_g - T) < -W then x_g
  else if W < 2 * (x_g - T) then T + (x_g - T) / R
  else if 0 < W then
    x_g + ((1 / R - 1) * ((x_g - T + W / 2) * (x_g - T + W / 2))) / (2 * W)
  else x_g

/-- The gain reduction `x_g - y_g` (eq. 23), computed without forming `y_g`, with the tests in the
code's order. -/
def gainReduction_f32 (T R W x_g : Float32) : Float32 :=
  if 2 * (x_g - T) < -W then 0
  else if W < 2 * (x_g - T) then (1 - 1 / R) * (x_g - T)
  else if 0 < W then
    ((1 - 1 / R) * ((x_g - T + W / 2) * (x_g - T + W / 2))) / (2 * W)
  else 0

/-- `v` if it is finite, tested as `-max ≤ v ≤ max` with the largest finite value `max`, else
`w`. -/
def finiteOr_f32 (v w : Float32) : Float32 :=
  if -core.f32.F32.MAX ≤ v then if v ≤ core.f32.F32.MAX then v else w else w

/-- One step of the one-pole smoother (eq. 5): `α * y + (1 - α) * x`, or `x` where that is not
finite. -/
def onePole_f32 (α y x : Float32) : Float32 := finiteOr_f32 (α * y + (1 - α) * x) x

/-- The peak stage of the decoupled detector: the larger of the input `x` and the released value
`t = onePole_f32 αR y1 x`, chosen by the test `t < x`. -/
def peak_f32 (αR y1 x : Float32) : Float32 :=
  if onePole_f32 αR y1 x < x then x else onePole_f32 αR y1 x

/-- One step of the smooth decoupled detector (eq. 17), an input that is not finite counting as 0:
the new state. -/
def detectorStep_f32 (αA αR : Float32) (s : StateF32) (x : Float32) : StateF32 :=
  { y1 := peak_f32 αR s.y1 (finiteOr_f32 x 0),
    y_l := onePole_f32 αA s.y_l (peak_f32 αR s.y1 (finiteOr_f32 x 0)) }

/-- One step of the smooth branching detector (eq. 16), an input that is not finite counting as 0:
the new state. -/
def branchingStep_f32 (αA αR : Float32) (s : StateF32) (x : Float32) : StateF32 :=
  { y1 := s.y1,
    y_l := onePole_f32 (if s.y_l < finiteOr_f32 x 0 then αA else αR) s.y_l (finiteOr_f32 x 0) }

/-- The linear gain for a smoothed gain reduction `y_l` and a make-up gain `M`, both in decibels:
`exp10 ((-y_l + M) / 20)`. -/
def gain_f32 (M y_l : Float32) : Float32 := libm.exp10Model_f32 ((-y_l + M) / 20)

/-- The gain reduction the curve asks for, for the side-chain sample `side`. -/
def reduction_f32 (p : ParamsF32) (side : Float32) : Float32 :=
  gainReduction_f32 p.threshold_db p.ratio p.knee_db (levelDb_f32 side)

/-- One sample of the side chain: the gain, and the new state. -/
def gainStep_f32 (p : ParamsF32) (s : StateF32) (side : Float32) : Float32 × StateF32 :=
  let s' := detectorStep_f32 p.alpha_a p.alpha_r s (reduction_f32 p side)
  (gain_f32 p.makeup_db s'.y_l, s')

/-- The compressor on lists: for each side-chain sample in turn, one `gainStep_f32`, and the audio
sample at the same position times the gain. When the side chain ends, the rest of the audio is
unchanged; when the audio ends, the rest of the side chain is not used. Returns the final state
and the outputs. -/
def filt_f32 (p : ParamsF32) : StateF32 → List Float32 → List Float32 → StateF32 × List Float32
  | s, side :: sides, x :: xs =>
    let r := gainStep_f32 p s side
    let t := filt_f32 p r.2 sides xs
    (t.1, x * r.1 :: t.2)
  | s, _, xs => (s, xs)

/-- The decoupled detector run over a list of gain reductions: the final state, and the list of
the smoothed values `y_l`. -/
def detectorRun_f32 (αA αR : Float32) : StateF32 → List Float32 → StateF32 × List Float32
  | s, [] => (s, [])
  | s, x :: xs =>
    let s' := detectorStep_f32 αA αR s x
    let t := detectorRun_f32 αA αR s' xs
    (t.1, s'.y_l :: t.2)

/-- **The compressor is the detector run over the gain reductions.** With `n` the shorter of the
two lengths, `filt_f32` leaves the state that `detectorRun_f32` leaves after the gain reductions of
the first `n` side-chain samples, and output sample `i < n` is audio sample `i` times `gain_f32` of
the detector's output `i`; the rest of the audio is unchanged. -/
theorem filt_f32_eq_detectorRun (p : ParamsF32) (s : StateF32) (side audio : List Float32) :
    filt_f32 p s side audio =
      ((detectorRun_f32 p.alpha_a p.alpha_r s
          ((side.take audio.length).map (reduction_f32 p))).1,
        List.zipWith (fun x y_l => x * gain_f32 p.makeup_db y_l) audio
          (detectorRun_f32 p.alpha_a p.alpha_r s
            ((side.take audio.length).map (reduction_f32 p))).2 ++ audio.drop side.length) := by
  induction side generalizing s audio with
  | nil => cases audio <;> simp [filt_f32, detectorRun_f32]
  | cons x side ih =>
    cases audio with
    | nil => simp [filt_f32, detectorRun_f32]
    | cons a audio => simp [filt_f32, detectorRun_f32, ih, gainStep_f32]

/-! ## The Rust functions are these formulas -/

/-- `coeff_f32` never fails, and is exactly `coeffOut_f32`. -/
theorem coeff_f32_eq (time_s sample_rate_hz : Float32) :
    coeff_f32 time_s sample_rate_hz = ok (coeffOut_f32 time_s sample_rate_hz) := by
  unfold coeffOut_f32
  change (if 0 < time_s * sample_rate_hz then
    ok (libm.expModel_f32 (-1 / (time_s * sample_rate_hz))) else ok 0) = _
  rw [delay.ite_ok]

/-- `level_db_f32` never fails, and is exactly `levelDb_f32`. -/
theorem level_db_f32_eq (x : Float32) : level_db_f32 x = ok (levelDb_f32 x) := by
  unfold level_db_f32 levelDb_f32
  -- The literals are stored as their bit patterns; Lean sees that they are the same.
  change Std.bind (if x < 0 then ok (-x) else ok x)
    (fun a => Std.bind (libm.math.log10f.log10f a) fun l => ok (20 * l)) = _
  simp only [delay.ite_ok, libm.math.log10f.log10f, bind_ok]

/-- `gain_computer_f32` never fails, and is exactly `gainComputer_f32`. -/
theorem gain_computer_f32_eq (threshold_db ratio knee_db x_g : Float32) :
    gain_computer_f32 threshold_db ratio knee_db x_g =
      ok (gainComputer_f32 threshold_db ratio knee_db x_g) := by
  unfold gain_computer_f32 gainComputer_f32
  change (if 2 * (x_g - threshold_db) < -knee_db then ok x_g
    else if knee_db < 2 * (x_g - threshold_db) then
      ok (threshold_db + (x_g - threshold_db) / ratio)
    else if 0 < knee_db then
      ok (x_g + ((1 / ratio - 1) * ((x_g - threshold_db + knee_db / 2) *
        (x_g - threshold_db + knee_db / 2))) / (2 * knee_db))
    else ok x_g) = _
  split_ifs <;> rfl

/-- `gain_reduction_f32` never fails, and is exactly `gainReduction_f32`. -/
theorem gain_reduction_f32_eq (threshold_db ratio knee_db x_g : Float32) :
    gain_reduction_f32 threshold_db ratio knee_db x_g =
      ok (gainReduction_f32 threshold_db ratio knee_db x_g) := by
  unfold gain_reduction_f32 gainReduction_f32
  change (if 2 * (x_g - threshold_db) < -knee_db then ok 0
    else if knee_db < 2 * (x_g - threshold_db) then ok ((1 - 1 / ratio) * (x_g - threshold_db))
    else if 0 < knee_db then
      ok (((1 - 1 / ratio) * ((x_g - threshold_db + knee_db / 2) *
        (x_g - threshold_db + knee_db / 2))) / (2 * knee_db))
    else ok 0) = _
  split_ifs <;> rfl

/-- `finite_or_f32` never fails, and is exactly `finiteOr_f32`. -/
theorem finite_or_f32_eq (v w : Float32) : finite_or_f32 v w = ok (finiteOr_f32 v w) := by
  unfold finite_or_f32 finiteOr_f32
  change (if -core.f32.F32.MAX ≤ v then if v ≤ core.f32.F32.MAX then ok v else ok w else ok w) = _
  split_ifs <;> rfl

/-- `one_pole_f32` never fails, and is exactly `onePole_f32`. -/
theorem one_pole_f32_eq (alpha y x : Float32) :
    one_pole_f32 alpha y x = ok (onePole_f32 alpha y x) :=
  finite_or_f32_eq _ _

/-- `detector_step_f32` never fails; the new state is `detectorStep_f32`, and it returns its
`y_l`. -/
theorem detector_step_f32_eq (alpha_a alpha_r : Float32) (state : StateF32) (x_l : Float32) :
    detector_step_f32 alpha_a alpha_r state x_l =
      ok ((detectorStep_f32 alpha_a alpha_r state x_l).y_l,
        detectorStep_f32 alpha_a alpha_r state x_l) := by
  unfold detector_step_f32
  simp only [finite_or_f32_eq, one_pole_f32_eq, delay.ite_ok, bind_ok]
  rfl

/-- `detector_branching_step_f32` never fails; the new state is `branchingStep_f32`, and it returns
its `y_l`. -/
theorem detector_branching_step_f32_eq (alpha_a alpha_r : Float32) (state : StateF32)
    (x_l : Float32) :
    detector_branching_step_f32 alpha_a alpha_r state x_l =
      ok ((branchingStep_f32 alpha_a alpha_r state x_l).y_l,
        branchingStep_f32 alpha_a alpha_r state x_l) := by
  unfold detector_branching_step_f32
  simp only [finite_or_f32_eq, one_pole_f32_eq, delay.ite_ok, bind_ok]
  rfl

/-- `ParamsF32::new` never fails: the four settings as given, and the coefficients of the two
times. -/
theorem ParamsF32.new_eq (threshold_db ratio knee_db makeup_db attack_s release_s
    sample_rate_hz : Float32) :
    ParamsF32.new threshold_db ratio knee_db makeup_db attack_s release_s sample_rate_hz =
      ok { threshold_db, ratio, knee_db, makeup_db,
           alpha_a := coeffOut_f32 attack_s sample_rate_hz,
           alpha_r := coeffOut_f32 release_s sample_rate_hz } := by
  unfold ParamsF32.new
  simp only [coeff_f32_eq, bind_ok]

/-- `step_f32` never fails, and is exactly `gainStep_f32`: the gain, and the new state. -/
theorem step_f32_eq (p : ParamsF32) (state : StateF32) (side : Float32) :
    step_f32 p state side = ok (gainStep_f32 p state side) := by
  unfold step_f32
  simp only [level_db_f32_eq, gain_reduction_f32_eq, detector_step_f32_eq, bind_ok,
    libm.math.exp10f.exp10f]
  rfl

/-! ## The block functions -/

/-- With no side chain left, the audio is unchanged. -/
theorem filt_f32_nil_left (p : ParamsF32) (s : StateF32) (xs : List Float32) :
    filt_f32 p s [] xs = (s, xs) := by
  cases xs <;> rfl

/-- With no audio left, there are no outputs. -/
theorem filt_f32_nil_right (p : ParamsF32) (s : StateF32) (side : List Float32) :
    filt_f32 p s side [] = (s, []) := by
  cases side <;> rfl

/-- One loop iteration on plain lists: writing output `j` and running `filt_f32` on from there is
running it from `j`. -/
theorem filt_f32_set_step (p : ParamsF32) (s : StateF32) (side l : List Float32) (j : ℕ)
    (hs : j < side.length) (hj : j < l.length) :
    (l.set j (l[j] * (gainStep_f32 p s side[j]).1)).take (j + 1) ++
        (filt_f32 p (gainStep_f32 p s side[j]).2 (side.drop (j + 1)) (l.drop (j + 1))).2 =
      l.take j ++ (filt_f32 p s (side.drop j) (l.drop j)).2 ∧
    (filt_f32 p (gainStep_f32 p s side[j]).2 (side.drop (j + 1)) (l.drop (j + 1))).1 =
      (filt_f32 p s (side.drop j) (l.drop j)).1 := by
  rw [List.drop_eq_getElem_cons hj, List.drop_eq_getElem_cons hs]
  have ht : (l.set j (l[j] * (gainStep_f32 p s side[j]).1)).take (j + 1) =
      l.take j ++ [l[j] * (gainStep_f32 p s side[j]).1] := by
    rw [List.take_add_one]
    simp [List.take_set, List.set_eq_of_length_le, hj]
  rw [ht]
  simp [filt_f32]

/-- The loop of `process_f32`, started at position `i`, leaves the first `i` samples alone and
compresses the rest. -/
theorem process_f32_loop_spec (p : ParamsF32) (state : StateF32) (audio : Slice Float32)
    (i : Std.Usize) (hi : i.val ≤ audio.length) :
    process_f32_loop p state audio i ⦃ fun r =>
      r.2.val = audio.val.take i.val ++
        (filt_f32 p state (audio.val.drop i.val) (audio.val.drop i.val)).2 ∧
      r.1 = (filt_f32 p state (audio.val.drop i.val) (audio.val.drop i.val)).1 ⦄ := by
  unfold process_f32_loop
  -- Invariant on the loop state `(st, b, j)`: compressing from `j` on gives the final answer.
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.1.length = audio.length ∧ x.2.2.val ≤ x.2.1.length ∧
      x.2.1.val.take x.2.2.val ++
          (filt_f32 p x.1 (x.2.1.val.drop x.2.2.val) (x.2.1.val.drop x.2.2.val)).2 =
        audio.val.take i.val ++
          (filt_f32 p state (audio.val.drop i.val) (audio.val.drop i.val)).2 ∧
      (filt_f32 p x.1 (x.2.1.val.drop x.2.2.val) (x.2.1.val.drop x.2.2.val)).1 =
        (filt_f32 p state (audio.val.drop i.val) (audio.val.drop i.val)).1)
  · rintro ⟨st, b, j⟩ ⟨hlen, hj, hout, hst⟩
    simp only at hlen hj hout hst
    simp only [process_f32_loop.body, step_f32_eq]
    step*
    · -- Still looping: rebuild the invariant one sample further on.
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := filt_f32_set_step p st b.val b.val j.val hjl hjl
      subst fl_post
      generalize hT : gainStep_f32 p st b.val[j.val] = T at h1 h2 ⊢
      obtain ⟨gain, st'⟩ := T
      step*
      subst s_post
      have hd : (b.val.set j.val (b.val[j.val] * gain)).drop (j.val + 1) =
          b.val.drop (j.val + 1) := by simp [List.drop_set]
      refine ⟨by simp [hlen], by simp only [Slice.set_length, i2_post]; omega, ?_, ?_,
        by simp only [Slice.set_length, i2_post]; omega⟩
      · simp only [Slice.set_val_eq, i2_post]
        rw [← hout, ← h1, ← hd]; rfl
      · simp only [Slice.set_val_eq, i2_post]
        rw [← hst, ← h2, ← hd]; rfl
    · -- Finished: the whole block is compressed.
      have hjl : j.val = b.length := by scalar_tac
      simp [hjl, filt_f32_nil_left] at hout hst
      exact ⟨hout, hst⟩
  · exact ⟨rfl, hi, rfl, rfl⟩

/-- **`process_f32` never fails**, and its output samples and final state are exactly those of
`filt_f32` with the audio, as it was before the call, as its own side chain. -/
theorem process_f32_spec (p : ParamsF32) (state : StateF32) (audio : Slice Float32) :
    process_f32 p state audio ⦃ fun r =>
      r.2.val = (filt_f32 p state audio.val audio.val).2 ∧
      r.1 = (filt_f32 p state audio.val audio.val).1 ⦄ := by
  have h := process_f32_loop_spec p state audio 0#usize (by simp)
  simp only [UScalar.ofNatCore_val_eq, List.take_zero, List.drop_zero, List.nil_append] at h
  exact h

/-- The loop of `process_sidechain_f32`, started at position `i` with `n` the shorter of the two
lengths, leaves the first `i` samples alone and compresses the rest. -/
theorem process_sidechain_f32_loop_spec (p : ParamsF32) (state : StateF32)
    (side audio : Slice Float32) (n i : Std.Usize) (hn : n.val = min side.length audio.length)
    (hi : i.val ≤ n.val) :
    process_sidechain_f32_loop p state side audio n i ⦃ fun r =>
      r.2.val = audio.val.take i.val ++
        (filt_f32 p state (side.val.drop i.val) (audio.val.drop i.val)).2 ∧
      r.1 = (filt_f32 p state (side.val.drop i.val) (audio.val.drop i.val)).1 ⦄ := by
  unfold process_sidechain_f32_loop
  have hns : n.val ≤ side.length := hn ▸ min_le_left _ _
  have hna : n.val ≤ audio.length := hn ▸ min_le_right _ _
  apply loop.spec_decr_nat (fun x => n.val - x.2.2.val)
    (fun x => x.2.1.length = audio.length ∧ x.2.2.val ≤ n.val ∧
      x.2.1.val.take x.2.2.val ++
          (filt_f32 p x.1 (side.val.drop x.2.2.val) (x.2.1.val.drop x.2.2.val)).2 =
        audio.val.take i.val ++
          (filt_f32 p state (side.val.drop i.val) (audio.val.drop i.val)).2 ∧
      (filt_f32 p x.1 (side.val.drop x.2.2.val) (x.2.1.val.drop x.2.2.val)).1 =
        (filt_f32 p state (side.val.drop i.val) (audio.val.drop i.val)).1)
  · rintro ⟨st, b, j⟩ ⟨hlen, hj, hout, hst⟩
    simp only at hlen hj hout hst
    simp only [process_sidechain_f32_loop.body, step_f32_eq]
    step*
    · have hjs : j.val < side.length := by scalar_tac
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := filt_f32_set_step p st side.val b.val j.val hjs hjl
      subst fl_post
      generalize hT : gainStep_f32 p st side.val[j.val] = T at h1 h2 ⊢
      obtain ⟨gain, st'⟩ := T
      step*
      subst s_post fl1_post
      have hd : (b.val.set j.val (b.val[j.val] * gain)).drop (j.val + 1) =
          b.val.drop (j.val + 1) := by simp [List.drop_set]
      refine ⟨by simp [hlen], by scalar_tac, ?_, ?_, by scalar_tac⟩
      · simp only [Slice.set_val_eq, i1_post]
        rw [← hout, ← h1, ← hd]; rfl
      · simp only [Slice.set_val_eq, i1_post]
        rw [← hst, ← h2, ← hd]; rfl
    · -- Finished: the side chain or the audio has ended.
      have hjn : j.val = n.val := by scalar_tac
      rcases min_choice side.length audio.length with h | h
      · have hd : side.val.drop j.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
        rw [hd, filt_f32_nil_left] at hout hst
        simp only [List.take_append_drop] at hout
        exact ⟨hout, hst⟩
      · have hd : b.val.drop j.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
        rw [hd, filt_f32_nil_right] at hout hst
        rw [List.take_of_length_le (by scalar_tac), List.append_nil] at hout
        exact ⟨hout, hst⟩
  · exact ⟨rfl, hi, rfl, rfl⟩

/-- **`process_sidechain_f32` never fails**, and its output samples and final state are exactly
those of `filt_f32` with the side chain `side`. -/
theorem process_sidechain_f32_spec (p : ParamsF32) (state : StateF32)
    (side audio : Slice Float32) :
    process_sidechain_f32 p state side audio ⦃ fun r =>
      r.2.val = (filt_f32 p state side.val audio.val).2 ∧
      r.1 = (filt_f32 p state side.val audio.val).1 ⦄ := by
  have h := fun n hn => process_sidechain_f32_loop_spec p state side audio n 0#usize hn (by simp)
  simp only [UScalar.ofNatCore_val_eq, List.take_zero, List.drop_zero, List.nil_append] at h
  unfold process_sidechain_f32
  simp only []
  split <;> simp only [bind_ok] <;> apply h <;> scalar_tac

end conjure_dsp_lib.compressor

end
