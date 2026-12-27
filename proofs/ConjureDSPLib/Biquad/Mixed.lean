module

public import ConjureDSPLib.CastFloat
public import ConjureDSPLib.Biquad.Block
public import ConjureDSPLib.Biquad.Df1
public import ConjureDSPLib.Biquad.Df1Block

/-!
# Biquads on f32 audio with f64 inside: the shared facts

The `mixed` functions of `src/biquad.rs` convert each `f32` sample to `f64`, run an `f64` step, and
round its output to `f32`. The facts here serve the fused and unfused functions of both forms. This
file proves:

1. `df1Run_mixedStep`, `df1RunVarying_mixedStep`: running such a step over a list gives the final
   state and the outputs of the `f64` step run over the converted list, with each output converted
   back.
2. `df1Run_cascadeStep`: taking each sample through all the sections in turn gives the final states
   and outputs of a cascade that runs each section over the whole list, `df1RunCascade`.
3. `filt_real_abs_le`, `df1_real_abs_le`: a bound on every output of the exact filter, for inputs
   at most `M`.
-/

@[expose] public section

open Aeneas Aeneas.Std
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.biquad

/-! ## Lists -/

/-- A binary64 step on a binary32 sample: the sample converted to binary64, and the output rounded
to binary32. -/
def mixedStep {S : Type} (step : S → Float → Float × S) (s : S) (x : Float32) : Float32 × S :=
  let r := step s (Float32.castToFloat x)
  (Float.castToFloat32 r.1, r.2)

/-- A block of `mixedStep` is the block of `step` on the converted inputs, each output rounded. -/
theorem df1Run_mixedStep {S : Type} (step : S → Float → Float × S) (s : S) (xs : List Float32) :
    df1Run (mixedStep step) s xs =
      let r := df1Run step s (xs.map Float32.castToFloat)
      (r.1, r.2.map Float.castToFloat32) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [df1Run, mixedStep, ih]

/-- The same with one set of coefficients per sample, on the samples that have coefficients. The
samples from `cs.length` on are returned unchanged. -/
theorem df1RunVarying_mixedStep {C S : Type} (step : C → S → Float → Float × S) (cs : List C)
    (s : S) (xs : List Float32) :
    df1RunVarying (fun c => mixedStep (step c)) cs s xs =
      let r := df1RunVarying step cs s ((xs.take cs.length).map Float32.castToFloat)
      (r.1, r.2.map Float.castToFloat32 ++ xs.drop cs.length) := by
  induction cs generalizing s xs with
  | nil => simp [df1RunVarying]
  | cons c cs ih =>
    cases xs with
    | nil => simp [df1RunVarying]
    | cons x xs => simp [df1RunVarying, mixedStep, ih]

/-- One sample through the sections in turn: section `k`, with the `k`-th entries of `cs` and `ss`,
runs on the output of section `k - 1`. Returns the last output and the new states; stops when either
list runs out, and returns the remaining states unchanged. -/
def cascadeStep {C S F : Type} (step : C → S → F → F × S) : List C → List S → F → F × List S
  | [], ss, x => (x, ss)
  | _ :: _, [], x => (x, [])
  | c :: cs, s :: ss, x =>
    let r := step c s x
    let t := cascadeStep step cs ss r.1
    (t.1, r.2 :: t.2)

/-- `cascadeStep` with no states left. -/
@[simp] theorem cascadeStep_nil {C S F : Type} (step : C → S → F → F × S) (cs : List C) (x : F) :
    cascadeStep step cs [] x = (x, []) := by cases cs <;> rfl

/-- **Sample by sample is section by section.** Taking each sample through all the sections gives
the final states and the outputs of running each section over the whole list. -/
theorem df1Run_cascadeStep {C S F : Type} (step : C → S → F → F × S) (cs : List C) (ss : List S)
    (xs : List F) :
    df1Run (cascadeStep step cs) ss xs = df1RunCascade step cs ss xs := by
  have one : ∀ (cs : List C) (ss : List S) (x : F), df1RunCascade step cs ss [x] =
      ((cascadeStep step cs ss x).2, [(cascadeStep step cs ss x).1]) := by
    intro cs
    induction cs with
    | nil => intro ss x; rfl
    | cons c cs ih =>
      intro ss x
      cases ss with
      | nil => rfl
      | cons s ss => simp [df1RunCascade, df1Run, cascadeStep, ih]
  have none : ∀ (cs : List C) (ss : List S), df1RunCascade step cs ss [] = (ss, []) := by
    intro cs
    induction cs with
    | nil => intro ss; rfl
    | cons c cs ih => intro ss; cases ss <;> simp [df1RunCascade, ih]
  induction xs generalizing ss with
  | nil => rw [none]; rfl
  | cons x xs ih =>
    have h := df1RunCascade_append step cs ss [x] xs
    rw [List.singleton_append, one] at h
    rw [h]
    simp [df1Run, ih]

/-- One loop iteration of `cascadeStep`, on plain lists: running section `k` and moving on to
`k + 1` does not change the final answer. -/
theorem cascadeStep_set_step {C S F : Type} (step : C → S → F → F × S) (cs : List C) (ss : List S)
    (y : F) (k : ℕ) (hc : k < cs.length) (hk : k < ss.length) :
    let r := step cs[k] ss[k] y
    let t := cascadeStep step (cs.drop (k + 1)) ((ss.set k r.2).drop (k + 1)) r.1
    t.1 = (cascadeStep step (cs.drop k) (ss.drop k) y).1 ∧
      (ss.set k r.2).take (k + 1) ++ t.2 =
        ss.take k ++ (cascadeStep step (cs.drop k) (ss.drop k) y).2 := by
  intro r t
  simp only [t]
  rw [List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons hc, drop_succ_set,
    take_succ_set _ _ _ hk]
  simp [cascadeStep, r]

/-! ## The size of the exact outputs -/

/-- **Every exact output is at most `|b0|·M + cInf·R`**, for inputs at most `M` and
`R = exactStateBound c C M s`. -/
theorem filt_real_abs_le (c : CoeffsReal) (C : Contraction c) (M : ℝ) (hM0 : 0 ≤ M) (xs : List ℝ)
    (s : ℝ × ℝ) (hM : ∀ x ∈ xs, |x| ≤ M) :
    ∀ e ∈ (filt_real c s xs).2, |e| ≤ |c.b0| * M + C.cInf * exactStateBound c C M s := by
  have hG : 0 ≤ inputGain c := by unfold inputGain; positivity
  have hR : C.ρ * exactStateBound c C M s + C.K * inputGain c * M ≤ exactStateBound c C M s :=
    C.exactBound_invariant s.1 s.2 _ M
  have hr : C.N s.1 s.2 ≤ exactStateBound c C M s := C.le_exactBound s.1 s.2 hG hM0
  generalize exactStateBound c C M s = R at hR hr
  induction xs generalizing s with
  | nil => simp [filt_real]
  | cons x xs ih =>
    have hx := hM x (by simp)
    -- One exact step keeps the state's measure within `R`.
    obtain ⟨-, hr', -⟩ := block_step c C (L := 0) (Ê := 0) (s₁ := s.1) (s₂ := s.2)
      (y := c.b0 * x + s.1) (t₁ := c.b1 * x - c.a1 * (c.b0 * x + s.1) + s.2)
      (t₂ := c.b2 * x - c.a2 * (c.b0 * x + s.1)) hR (by simp) hx hr (C.sub_self_le le_rfl)
      (by simp) (by simp) (by simp)
    intro e he
    simp only [filt_real, List.mem_cons] at he
    rcases he with rfl | he
    · refine (abs_add_le _ _).trans (add_le_add ?_ (C.fst_le hr))
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    · exact ih _ (fun z hz => hM z (List.mem_cons_of_mem _ hz)) hr' e he

/-- `filt_real_abs_le` for the textbook recurrence: every exact output of direct form I is at most
`df1OutBound c C M h`. -/
theorem df1_real_abs_le (c : CoeffsReal) (C : Contraction c) (M : ℝ) (hM0 : 0 ≤ M) (xs : List ℝ)
    (h : ℝ × ℝ × ℝ × ℝ) (hM : ∀ x ∈ xs, |x| ≤ M) :
    ∀ e ∈ df1_real c h xs, |e| ≤ df1OutBound c C M h := by
  rw [← filt_real_eq_df1_real]
  intro e he
  have h1 := filt_real_abs_le c C M hM0 xs _ hM e he
  have h2 : 0 ≤ max |h.2.2.1| |h.2.2.2| := (abs_nonneg _).trans (le_max_left _ _)
  unfold df1OutBound
  linarith

end conjure_dsp_lib.biquad

end
