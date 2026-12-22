module

public import ConjureDSPLib.Biquad.Df1SpecF32
public import ConjureDSPLib.Biquad.Df1Block
public import ConjureDSPLib.Biquad.BlockF32

/-!
# The direct form I biquad in f32 over a whole block

`process_df1_f32_block_error`: when the Rust `process_df1_f32` filters a block with fixed
coefficients, given a `Contraction` for the real values of the stored coefficients (the transposed
form's, see `Block.lean`), finite coefficients and starting state, inputs (the stored ones too) at
most `M`, no overflow and `g·β < 1`, every output is within `df1ErrBound_f32` of the textbook
recurrence `df1_real` in exact arithmetic, however long the block.
`process_df1_f32_block_error_of_inputs` replaces the no-overflow condition by finite inputs and
`df1StepValueBound_f32 c C M s ≤ maxFinite_f32`.

Here `g = df1ErrGain = 1 + cInf·K·(|a1| + |a2|)/(1 − ρ)`, `β = df1LocalErrSlope_f32 c`, and
`df1_f32_localErr` bounds one step's nine roundings by `α + β·Yb` for previous outputs at most `Yb`.
The real-number argument is in `Df1Block.lean`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.biquad

/-- The exact real values of the stored history: `(x1, x2, y1, y2)`. -/
noncomputable def realDf1State_f32 (s : Df1StateF32) : ℝ × ℝ × ℝ × ℝ :=
  (real_f32 s.x1, real_f32 s.x2, real_f32 s.y1, real_f32 s.y2)

/-- All four state values are finite. -/
def Df1StateFinite_f32 (s : Df1StateF32) : Prop :=
  s.x1.isFinite = true ∧ s.x2.isFinite = true ∧ s.y1.isFinite = true ∧ s.y2.isFinite = true

/-- One step of `df1_f32` from state `s` on input `x` does not overflow: `x` and the results of its
nine operations are finite. -/
def Df1StepFinite_f32 (c : CoeffsF32) (s : Df1StateF32) (x : Float32) : Prop :=
  x.isFinite = true ∧ (c.b0 * x).isFinite = true ∧ (c.b1 * s.x1).isFinite = true ∧
    (c.b0 * x + c.b1 * s.x1).isFinite = true ∧ (c.b2 * s.x2).isFinite = true ∧
    (c.b0 * x + c.b1 * s.x1 + c.b2 * s.x2).isFinite = true ∧ (c.a1 * s.y1).isFinite = true ∧
    (c.b0 * x + c.b1 * s.x1 + c.b2 * s.x2 - c.a1 * s.y1).isFinite = true ∧
    (c.a2 * s.y2).isFinite = true ∧ (df1Out_f32 c x s.x1 s.x2 s.y1 s.y2).isFinite = true

/-- No step overflows: running the filter from state `s` over the inputs, every step is
`Df1StepFinite_f32`. -/
def Df1NoOverflow_f32 (c : CoeffsF32) : Df1StateF32 → List Float32 → Prop
  | _, [] => True
  | s, x :: xs => Df1StepFinite_f32 c s x ∧ Df1NoOverflow_f32 c (df1_f32 c s x).2 xs

/-- `α` for binary32: `df1LocalErrBase` with binary32's `u` and `η`, for inputs at most `M`. -/
noncomputable abbrev df1LocalErrBase_f32 (c : CoeffsF32) (M : ℝ) : ℝ :=
  df1LocalErrBase (realCoeffs_f32 c) unitRoundoff_f32 underflowErr_f32 M

/-- `β` for binary32: `df1LocalErrSlope` with binary32's `u`. -/
noncomputable abbrev df1LocalErrSlope_f32 (c : CoeffsF32) : ℝ :=
  df1LocalErrSlope (realCoeffs_f32 c) unitRoundoff_f32

/-- `E` for binary32: `df1ErrBound` with `α = df1LocalErrBase_f32 c M`,
`β = df1LocalErrSlope_f32 c`, and the real values of the stored coefficients and starting state. -/
noncomputable abbrev df1ErrBound_f32 (c : CoeffsF32) (C : Contraction (realCoeffs_f32 c))
    (M : ℝ) (s : Df1StateF32) : ℝ :=
  df1ErrBound (realCoeffs_f32 c) C M (df1LocalErrBase_f32 c M) (df1LocalErrSlope_f32 c)
    (realDf1State_f32 s)

/-- `Yb` for binary32: `df1ComputedBound` with `α = df1LocalErrBase_f32 c M`,
`β = df1LocalErrSlope_f32 c`, and the real values of the stored coefficients and starting state. -/
noncomputable abbrev df1ComputedBound_f32 (c : CoeffsF32) (C : Contraction (realCoeffs_f32 c))
    (M : ℝ) (s : Df1StateF32) : ℝ :=
  df1ComputedBound (realCoeffs_f32 c) C M (df1LocalErrBase_f32 c M) (df1LocalErrSlope_f32 c)
    (realDf1State_f32 s)

/-- `V` for binary32: `df1StepValueBound` with binary32's `η`, inputs at most `M` and
`Yb = df1ComputedBound_f32 c C M s`. -/
noncomputable abbrev df1StepValueBound_f32 (c : CoeffsF32) (C : Contraction (realCoeffs_f32 c))
    (M : ℝ) (s : Df1StateF32) : ℝ :=
  df1StepValueBound (realCoeffs_f32 c) underflowErr_f32 M (df1ComputedBound_f32 c C M s)

/-- Binary32's unit roundoff is at most `1/64`. -/
theorem unitRoundoff_f32_le_small : unitRoundoff_f32 ≤ 1 / 64 := by
  rw [unitRoundoff_f32_eq]; norm_num

/-- **One step's roundings in binary32.** If the coefficients and state are finite, the step does
not overflow, the input and both stored inputs are at most `M` in size and both stored outputs at
most `Yb`, then the output of `df1_f32` is within `α + β·Yb` (`df1LocalErrBase_f32`,
`df1LocalErrSlope_f32`) of the exact step `df1Out_real` from the same state. -/
theorem df1_f32_localErr (c : CoeffsF32) (s : Df1StateF32) (x : Float32) (Yb M : ℝ)
    (hc : CoeffsFinite_f32 c) (hs : Df1StateFinite_f32 s) (hstep : Df1StepFinite_f32 c s x)
    (hX : |real_f32 x| ≤ M) (hX1 : |real_f32 s.x1| ≤ M) (hX2 : |real_f32 s.x2| ≤ M)
    (hY1 : |real_f32 s.y1| ≤ Yb) (hY2 : |real_f32 s.y2| ≤ Yb) :
    |real_f32 (df1_f32 c s x).1 -
        df1Out_real (realCoeffs_f32 c) (realDf1State_f32 s) (real_f32 x)| ≤
      df1LocalErrBase_f32 c M + df1LocalErrSlope_f32 c * Yb := by
  obtain ⟨hb0, hb1, hb2, ha1, ha2⟩ := hc
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hs
  obtain ⟨hx, hp0, hp1, hs1, hp2, hs2, hq1, hs3, hq2, hy⟩ := hstep
  exact df1_step_localErr (realCoeffs_f32 c) (Model.unitRoundoffAt_pos _).le
    unitRoundoff_f32_le_small (Model.underflowErrorAt_pos _).le hX hX1 hX2 hY1 hY2
    (abs_real_mul_sub_le_f32 _ _ hb0 hx hp0)
    (abs_real_mul_sub_le_f32 _ _ hb1 hx1 hp1)
    (abs_real_add_sub_le_f32 _ _ hp0 hp1 hs1)
    (abs_real_mul_sub_le_f32 _ _ hb2 hx2 hp2)
    (abs_real_add_sub_le_f32 _ _ hs1 hp2 hs2)
    (abs_real_mul_sub_le_f32 _ _ ha1 hy1 hq1)
    (abs_real_sub_sub_le_f32 _ _ hs2 hq1 hs3)
    (abs_real_mul_sub_le_f32 _ _ ha2 hy2 hq2)
    (abs_real_sub_sub_le_f32 _ _ hs3 hq2 hy)

/-- If the coefficients and starting state are finite and no step overflows, then for every `Yb`
and `M` the run of `df1_f32` (as real values) satisfies `Df1WithinLocalErr` with `L = α + β·Yb`
(`df1LocalErrBase_f32 c M`, `df1LocalErrSlope_f32 c`). -/
theorem df1Run_f32_withinLocalErr (c : CoeffsF32) (hc : CoeffsFinite_f32 c) (Yb M : ℝ) :
    ∀ (xs : List Float32) (s : Df1StateF32), Df1StateFinite_f32 s → Df1NoOverflow_f32 c s xs →
      Df1WithinLocalErr (realCoeffs_f32 c) Yb M
        (df1LocalErrBase_f32 c M + df1LocalErrSlope_f32 c * Yb)
        (realDf1State_f32 s) (xs.map real_f32) (realDf1State_f32 (df1Run (df1_f32 c) s xs).1)
        ((df1Run (df1_f32 c) s xs).2.map real_f32) := by
  intro xs
  induction xs with
  | nil => intro s _ _; simp [df1Run, Df1WithinLocalErr]
  | cons x xs ih =>
    intro s hs hno
    obtain ⟨hstep, hrest⟩ := hno
    have hs' : Df1StateFinite_f32 (df1_f32 c s x).2 :=
      ⟨hstep.1, hs.1, hstep.2.2.2.2.2.2.2.2.2, hs.2.2.1⟩
    -- The next history, as real values: the input and output move in.
    have e : realDf1State_f32 (df1_f32 c s x).2 = (real_f32 x, (realDf1State_f32 s).1,
        real_f32 (df1_f32 c s x).1, (realDf1State_f32 s).2.2.1) := rfl
    have h := ih _ hs' hrest
    rw [e] at h
    simp only [df1Run, List.map_cons, Df1WithinLocalErr]
    exact ⟨fun hX h1 h2 h3 h4 => df1_f32_localErr c s x Yb M hc hs hstep hX h1 h2 h3 h4, h⟩

/-- **Whole-block error of the Rust direct form I biquad `process_df1_f32`.** Let `C` be a
`Contraction` for the real values of the stored coefficients (`realCoeffs_f32 c`), with `g =
df1ErrGain (realCoeffs_f32 c) C` and `β = df1LocalErrSlope_f32 c`. If the coefficients and the
starting state are finite, every input's and both stored inputs' real values are at most `M` in
size, no step overflows (`Df1NoOverflow_f32`), and `g·β < 1`, then `process_df1_f32` never fails,
the buffer it returns has one sample per exact output, each sample's real value is within `E =
df1ErrBound_f32 c C M state` of the corresponding output of the textbook recurrence `df1_real` (run
on the real values of the inputs from the real values of `state`), the two inputs in the state it
leaves are exactly those of the exact final history `df1State_real`, and the two outputs in it are
within `E` of that history's. -/
theorem process_df1_f32_block_error (c : CoeffsF32) (C : Contraction (realCoeffs_f32 c))
    (state : Df1StateF32) (buf : Slice Float32) (M : ℝ) (hc : CoeffsFinite_f32 c)
    (hs : Df1StateFinite_f32 state) (hno : Df1NoOverflow_f32 c state buf.val)
    (hx1 : |real_f32 state.x1| ≤ M) (hx2 : |real_f32 state.x2| ≤ M)
    (hM : ∀ x ∈ buf.val, |real_f32 x| ≤ M)
    (hsmall : df1ErrGain (realCoeffs_f32 c) C * df1LocalErrSlope_f32 c < 1) :
    let E := df1ErrBound_f32 c C M state
    let xs := buf.val.map real_f32
    let F := df1State_real (realCoeffs_f32 c) (realDf1State_f32 state) xs
    process_df1_f32 c state buf ⦃ state' buf' =>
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
    (df1Run_f32_withinLocalErr c hc _ M buf.val state hs hno)
  apply WP.spec_mono (process_df1_f32_spec c state buf)
  rintro ⟨state', buf'⟩ ⟨hst, hbuf⟩
  simp only [WP.uncurry'_pair]
  rw [hbuf, hst]
  exact ⟨List.forall₂_map_left_iff.mp h.1, h.2⟩

/-- **One step does not overflow.** If the coefficients, state and input are finite, the input and
both stored inputs are at most `M` in size, both stored outputs at most `Yb`, and `V =
df1StepValueBound (realCoeffs_f32 c) η M Yb` (with binary32's `η`) is at most the largest finite
binary32 value, then none of the step's nine operations overflows (`Df1StepFinite_f32`). -/
theorem df1StepFinite_f32 (c : CoeffsF32) (s : Df1StateF32) (x : Float32) (Yb M : ℝ)
    (hc : CoeffsFinite_f32 c) (hs : Df1StateFinite_f32 s) (hx : x.isFinite = true)
    (hX : |real_f32 x| ≤ M) (hX1 : |real_f32 s.x1| ≤ M) (hX2 : |real_f32 s.x2| ≤ M)
    (hY1 : |real_f32 s.y1| ≤ Yb) (hY2 : |real_f32 s.y2| ≤ Yb)
    (hcap : df1StepValueBound (realCoeffs_f32 c) underflowErr_f32 M Yb ≤ maxFinite_f32) :
    Df1StepFinite_f32 c s x := by
  obtain ⟨hb0, hb1, hb2, ha1, ha2⟩ := hc
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hs
  obtain ⟨⟨v0, v1, v2, v3, v4⟩, r⟩ := df1_step_values_le (realCoeffs_f32 c)
    (u := unitRoundoff_f32) (P0 := real_f32 (c.b0 * x)) (P1 := real_f32 (c.b1 * s.x1))
    (S1 := real_f32 (c.b0 * x + c.b1 * s.x1)) (P2 := real_f32 (c.b2 * s.x2))
    (S2 := real_f32 (c.b0 * x + c.b1 * s.x1 + c.b2 * s.x2)) (Q1 := real_f32 (c.a1 * s.y1))
    (S3 := real_f32 (c.b0 * x + c.b1 * s.x1 + c.b2 * s.x2 - c.a1 * s.y1))
    (Q2 := real_f32 (c.a2 * s.y2))
    (Model.unitRoundoffAt_pos _).le unitRoundoff_f32_le_small (Model.underflowErrorAt_pos _).le
    hX hX1 hX2 hY1 hY2
  -- Each operation in turn: its exact value is at most `V`, so it is finite, so its rounding is
  -- within `u·|e| + η`, which bounds the next operation's exact value.
  have hp0 := isFinite_mul_f32 _ _ hb0 hx (v0.trans hcap)
  have hp1 := isFinite_mul_f32 _ _ hb1 hx1 (v1.trans hcap)
  have hp2 := isFinite_mul_f32 _ _ hb2 hx2 (v2.trans hcap)
  have hq1 := isFinite_mul_f32 _ _ ha1 hy1 (v3.trans hcap)
  have hq2 := isFinite_mul_f32 _ _ ha2 hy2 (v4.trans hcap)
  obtain ⟨w1, r⟩ := r (abs_real_mul_sub_le_f32 _ _ hb0 hx hp0)
    (abs_real_mul_sub_le_f32 _ _ hb1 hx1 hp1)
  have hs1 := isFinite_add_f32 _ _ hp0 hp1 (w1.trans hcap)
  obtain ⟨w2, r⟩ := r (abs_real_add_sub_le_f32 _ _ hp0 hp1 hs1)
    (abs_real_mul_sub_le_f32 _ _ hb2 hx2 hp2)
  have hs2 := isFinite_add_f32 _ _ hs1 hp2 (w2.trans hcap)
  obtain ⟨w3, r⟩ := r (abs_real_add_sub_le_f32 _ _ hs1 hp2 hs2)
    (abs_real_mul_sub_le_f32 _ _ ha1 hy1 hq1)
  have hs3 := isFinite_sub_f32 _ _ hs2 hq1 (w3.trans hcap)
  have w4 := r (abs_real_sub_sub_le_f32 _ _ hs2 hq1 hs3) (abs_real_mul_sub_le_f32 _ _ ha2 hy2 hq2)
  exact ⟨hx, hp0, hp1, hs1, hp2, hs2, hq1, hs3, hq2,
    isFinite_sub_f32 _ _ hs3 hq2 (w4.trans hcap)⟩

/-- **No overflow, from the inputs alone.** Let `C` be a `Contraction` for the real values of the
stored coefficients, `g = df1ErrGain` and `β = df1LocalErrSlope_f32 c`. If the coefficients, the
starting state and every input are finite, every input's and both stored inputs' real values are at
most `M` in size, `g·β < 1`, and `df1StepValueBound_f32 c C M s` is at most the largest finite
binary32 value, then no step overflows (`Df1NoOverflow_f32`). -/
theorem df1NoOverflow_f32_of_inputs (c : CoeffsF32) (C : Contraction (realCoeffs_f32 c))
    (s : Df1StateF32) (xs : List Float32) (M : ℝ) (hc : CoeffsFinite_f32 c)
    (hs : Df1StateFinite_f32 s) (hx1 : |real_f32 s.x1| ≤ M) (hx2 : |real_f32 s.x2| ≤ M)
    (hin : ∀ x ∈ xs, x.isFinite = true ∧ |real_f32 x| ≤ M)
    (hsmall : df1ErrGain (realCoeffs_f32 c) C * df1LocalErrSlope_f32 c < 1)
    (hcap : df1StepValueBound_f32 c C M s ≤ maxFinite_f32) :
    Df1NoOverflow_f32 c s xs := by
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
      Df1NoOverflow_f32 c t xs := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _ _ _; trivial
    | cons x xs ih =>
      intro t z₁ z₂ ht hin I
      obtain ⟨hx, hX⟩ := hin x (by simp)
      have hstep := df1StepFinite_f32 c t x _ M hc ht hx hX I.x1_le I.x2_le I.y_le.1 I.y_le.2
        hcap
      have hy := df1_f32_localErr c t x _ M hc ht hstep hX I.x1_le I.x2_le I.y_le.1 I.y_le.2
      exact ⟨hstep, ih _ _ _ ⟨hstep.1, ht.1, hstep.2.2.2.2.2.2.2.2.2, ht.2.2.1⟩
        (fun z hz => hin z (List.mem_cons_of_mem _ hz))
        (df1_block_step _ C hR hE hY hEL I hX hy)⟩
  exact main xs s _ _ hs hin hI

/-- **Whole-block error of the Rust direct form I biquad `process_df1_f32`, with conditions on the
inputs only.** Under the conditions of `df1NoOverflow_f32_of_inputs` (with `state` as the starting
state and the buffer as the inputs), no step overflows (`Df1NoOverflow_f32`), and the conclusion of
`process_df1_f32_block_error` holds: `process_df1_f32` never fails, each sample it returns is within
`E = df1ErrBound_f32 c C M state` of the corresponding output of the textbook recurrence `df1_real`
in exact arithmetic, the two inputs in the state it leaves are exact, and the two outputs in it are
within `E` of the exact ones. -/
theorem process_df1_f32_block_error_of_inputs (c : CoeffsF32)
    (C : Contraction (realCoeffs_f32 c)) (state : Df1StateF32) (buf : Slice Float32) (M : ℝ)
    (hc : CoeffsFinite_f32 c) (hs : Df1StateFinite_f32 state)
    (hx1 : |real_f32 state.x1| ≤ M) (hx2 : |real_f32 state.x2| ≤ M)
    (hin : ∀ x ∈ buf.val, x.isFinite = true ∧ |real_f32 x| ≤ M)
    (hsmall : df1ErrGain (realCoeffs_f32 c) C * df1LocalErrSlope_f32 c < 1)
    (hcap : df1StepValueBound_f32 c C M state ≤ maxFinite_f32) :
    let E := df1ErrBound_f32 c C M state
    let xs := buf.val.map real_f32
    let F := df1State_real (realCoeffs_f32 c) (realDf1State_f32 state) xs
    Df1NoOverflow_f32 c state buf.val ∧
      process_df1_f32 c state buf ⦃ state' buf' =>
        List.Forall₂ (fun y e => |real_f32 y - e| ≤ E) buf'.val
            (df1_real (realCoeffs_f32 c) (realDf1State_f32 state) xs) ∧
          real_f32 state'.x1 = F.1 ∧ real_f32 state'.x2 = F.2.1 ∧
          |real_f32 state'.y1 - F.2.2.1| ≤ E ∧ |real_f32 state'.y2 - F.2.2.2| ≤ E ⦄ := by
  intro E xs F
  have hno := df1NoOverflow_f32_of_inputs c C state buf.val M hc hs hx1 hx2 hin hsmall hcap
  exact ⟨hno, process_df1_f32_block_error c C state buf M hc hs hno hx1 hx2
    (fun x hx => (hin x hx).2) hsmall⟩

end conjure_dsp_lib.biquad

end
