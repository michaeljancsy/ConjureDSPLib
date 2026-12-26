module

public import ConjureDSPLib.Svf.BlockF32
public import ConjureDSPLib.Svf.Exact
public import ConjureDSPLib.Svf.Uniform
public import ConjureDSPLib.Svf.Perturb

/-!
# The state-variable filter in f32, from its design to its output

`process_f32_close_block_error` compares the output of the Rust `process_f32`, with its stored
coefficients, with an exact filter whose coefficients are close to the stored ones but need not be
equal to them. `process_f32_design_error` applies it to the eight designs: the output is compared
with the bilinear transform of the Audio EQ Cookbook's analog section, in exact arithmetic.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.svf

/-- One step's error on the output, against the step with the coefficients `e`: the rounding
(`stepErrOut_f32`) and the coefficients' differences (`outDiff`). -/
noncomputable abbrev closeErrOut_f32 (c : CoeffsF32) (e : CoeffsReal) (δg δk δd δm M Sb : ℝ) : ℝ :=
  stepErrOut_f32 c M Sb + outDiff (realCoeffs_f32 c) e δg δk δd δm M Sb

/-- One step's error on the state, against the step with the coefficients `e`: the rounding
(`stepErrState_f32`) and the coefficients' differences (`stateDiff`). -/
noncomputable abbrev closeErrState_f32 (c : CoeffsF32) (e : CoeffsReal) (δg δk δd M Sb : ℝ) : ℝ :=
  stepErrState_f32 c M Sb + stateDiff (realCoeffs_f32 c) e δg δk δd M Sb

/-- **No overflow, against the exact filter with coefficients `e`.** Let `C` be a `Contraction` for
`e`, the stored coefficients finite and `Close` to `e`, `ρ·R + K·G·M ≤ R` (`G = inputGain e`),
`ρ·Ê + K·Ls ≤ Ê` with `Ls = closeErrState_f32`, `cInf·(R + Ê) ≤ Sb`, and `stepValueBound_f32 c M Sb`
at most the largest finite binary32 value. From a finite state `s` and an exact state `r` that
measures at most `R`, with `s - r` measuring at most `Ê`, no step overflows on finite inputs at
most `M` in size. -/
theorem noOverflow_f32_of_close (c : CoeffsF32) (e : CoeffsReal) (C : Contraction e)
    {δg δk δd δm : ℝ} (hc : CoeffsFinite_f32 c) (hclose : Close (realCoeffs_f32 c) e δg δk δd δm)
    (Sb M R Ê : ℝ) (hR : C.ρ * R + C.K * inputGain e * M ≤ R)
    (hE : C.ρ * Ê + C.K * closeErrState_f32 c e δg δk δd M Sb ≤ Ê)
    (hS : C.cInf * (R + Ê) ≤ Sb) (hcap : stepValueBound_f32 c M Sb ≤ maxFinite_f32) :
    ∀ (xs : List Float32) (s : StateF32) (r : ℝ × ℝ), s.s1.isFinite = true →
      s.s2.isFinite = true → (∀ x ∈ xs, x.isFinite = true ∧ |real_f32 x| ≤ M) →
      C.N r.1 r.2 ≤ R → C.N (real_f32 s.s1 - r.1) (real_f32 s.s2 - r.2) ≤ Ê →
      NoOverflow_f32 c s xs := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ _; trivial
  | cons x xs ih =>
    intro s r hs1 hs2 hin hr he
    obtain ⟨hx, hX⟩ := hin x (by simp)
    obtain ⟨hS1, hS2⟩ := C.state_le hS hr he
    have hstep := stepFinite_f32 c s x Sb M hc hs1 hs2 hx hS1 hS2 hX hcap
    obtain ⟨hdy, hdt⟩ := svfStep_f32_localErr c s x Sb M hc hs1 hs2 hstep hS1 hS2 hX
    obtain ⟨ey, et⟩ := step_close hclose (realState_f32 s) (real_f32 x) hS1 hS2 hX
    have hdt' : |(realState_f32 (svfStep_f32 c s x).2).1 -
          (svfStep_real e (realState_f32 s) (real_f32 x)).2.1| +
        |(realState_f32 (svfStep_f32 c s x).2).2 -
          (svfStep_real e (realState_f32 s) (real_f32 x)).2.2| ≤
        closeErrState_f32 c e δg δk δd M Sb := by
      have h1 := abs_sub_le (realState_f32 (svfStep_f32 c s x).2).1
        (svfStep_real (realCoeffs_f32 c) (realState_f32 s) (real_f32 x)).2.1
        (svfStep_real e (realState_f32 s) (real_f32 x)).2.1
      have h2 := abs_sub_le (realState_f32 (svfStep_f32 c s x).2).2
        (svfStep_real (realCoeffs_f32 c) (realState_f32 s) (real_f32 x)).2.2
        (svfStep_real e (realState_f32 s) (real_f32 x)).2.2
      exact (add_le_add h1 h2).trans
        ((add_add_add_comm _ _ _ _).le.trans (add_le_add hdt et))
    obtain ⟨-, hr', he'⟩ := block_step _ C (t := realState_f32 (svfStep_f32 c s x).2) hR hE hX
      hr he ((abs_sub_le _ _ _).trans (add_le_add hdy ey)) hdt'
    exact ⟨hstep, ih _ _ hstep.next_s1_isFinite hstep.next_s2_isFinite
      (fun z hz => hin z (List.mem_cons_of_mem _ hz)) hr' he'⟩

/-- **Whole-block error against an exact filter with nearby coefficients.** Let the stored
coefficients `c` be finite and `Close` to real coefficients `e`, `C` a `Contraction` for `e`,
`0 ≤ M`, `0 ≤ Sb`, the starting state and every input finite, every input at most `M` in size,
`stepValueBound_f32 c M Sb` at most the largest finite binary32 value, and `cInf·(R + Ê) ≤ Sb`, with
`R = exactStateBound e C M` at the starting state, `Ls = closeErrState_f32 c e δg δk δd M Sb` and
`Ê = K·Ls/(1 − ρ)`. Then `process_f32` never fails, every output is within
`outGain e·cInf·Ê + closeErrOut_f32 c e δg δk δd δm M Sb` of the output of the exact filter with
coefficients `e`, and each value of the state it leaves is within `cInf·Ê` of that filter's. -/
theorem process_f32_close_block_error (c : CoeffsF32) (e : CoeffsReal) (C : Contraction e)
    {δg δk δd δm : ℝ} (state : StateF32) (buf : Slice Float32) (M Sb : ℝ)
    (hc : CoeffsFinite_f32 c) (hclose : Close (realCoeffs_f32 c) e δg δk δd δm)
    (hs1 : state.s1.isFinite = true) (hs2 : state.s2.isFinite = true)
    (hin : ∀ x ∈ buf.val, x.isFinite = true ∧ |real_f32 x| ≤ M) (hM0 : 0 ≤ M) (hSb : 0 ≤ Sb)
    (hS : C.cInf * (exactStateBound e C M (realState_f32 state) +
      stateErrBound e C (closeErrState_f32 c e δg δk δd M Sb)) ≤ Sb)
    (hcap : stepValueBound_f32 c M Sb ≤ maxFinite_f32) :
    let Ê := stateErrBound e C (closeErrState_f32 c e δg δk δd M Sb)
    let F := filt_real e (realState_f32 state) (buf.val.map real_f32)
    process_f32 c state buf ⦃ fun r =>
      List.Forall₂ (fun y z => |real_f32 y - z| ≤ outGain e * C.cInf * Ê +
          closeErrOut_f32 c e δg δk δd δm M Sb) r.2.val F.2 ∧
        |real_f32 r.1.s1 - F.1.1| ≤ C.cInf * Ê ∧ |real_f32 r.1.s2 - F.1.2| ≤ C.cInf * Ê ⦄ := by
  intro Ê F
  have hLs0 := stepErrState_nonneg (realCoeffs_f32 c) (u := unitRoundoff_f32)
    (η := underflowErr_f32) (Model.unitRoundoffAt_pos _).le (Model.underflowErrorAt_pos _).le
    hM0 hSb
  have hLs : 0 ≤ closeErrState_f32 c e δg δk δd M Sb := add_nonneg hLs0
    (diffs_nonneg _ _ ((abs_nonneg _).trans hclose.g) ((abs_nonneg _).trans hclose.k)
      ((abs_nonneg _).trans hclose.d) hM0 hSb).2.2.2
  obtain ⟨hR, hE, hr, he⟩ := block_constants e C M _ (realState_f32 state) hM0 hLs
  have hno := noOverflow_f32_of_close c e C hc hclose Sb M _ _ hR hE hS hcap buf.val state
    (realState_f32 state) hs1 hs2 hin hr he
  have h := block_error_real e C M Sb _ _ hM0 hLs (realState_f32 state) hS
    (buf.val.map real_f32) _ _ (by simpa using fun x hx => (hin x hx).2)
    (withinLocalErr_of_close hclose _ _ _ _
      (filt_f32_withinLocalErr c hc Sb M buf.val state hs1 hs2 hno))
  apply WP.spec_mono (process_f32_spec c state buf)
  rintro r ⟨hbuf, hst⟩
  rw [hbuf, hst]
  exact ⟨List.forall₂_map_left_iff.mp h.1, h.2⟩

/-- **From the design to the output, with rounding.** Let `0 < w0 < π` (the cutoff in radians per
sample), `q > 0` and `a > 0`, and let `e` be the exact design of a shape, `design_real` at
`tan(w0/2)`, with `C` the `uniformContraction` for `e`. Let the stored coefficients `c` be finite
and `Close` to `e`, the state start at zero, every input be finite and at most `M` in size, and
`Sb ≥ 0` and `stepValueBound_f32 c M Sb` satisfy the conditions of
`process_f32_close_block_error`. Then `process_f32` never fails, and every output is within
`outGain e·(3/2)·Ê + closeErrOut_f32 c e δg δk δd δm M Sb`, with
`Ê = closeErrState_f32 c e δg δk δd M Sb/(1 − ρ)`, of the output that the bilinear transform of the
Audio EQ Cookbook's analog section gives in exact arithmetic for the same inputs. -/
theorem process_f32_design_error (shape : Shape) (w0 q a : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi)
    (hq : 0 < q) (ha : 0 < a) (c : CoeffsF32) {δg δk δd δm : ℝ} (state : StateF32)
    (buf : Slice Float32) (M Sb : ℝ) (hc : CoeffsFinite_f32 c)
    (hclose : Close (realCoeffs_f32 c) (design_real shape (Real.tan (w0 / 2)) q a) δg δk δd δm)
    (hs1 : state.s1.isFinite = true) (hs2 : state.s2.isFinite = true)
    (hz1 : real_f32 state.s1 = 0) (hz2 : real_f32 state.s2 = 0)
    (hin : ∀ x ∈ buf.val, x.isFinite = true ∧ |real_f32 x| ≤ M) (hM0 : 0 ≤ M) (hSb : 0 ≤ Sb) :
    let e := design_real shape (Real.tan (w0 / 2)) q a
    let hp := design_real_pos shape (Real.tan (w0 / 2)) q a (tan_half_pos w0 h0 hπ) hq ha
    let C := uniformContraction e hp.1 hp.2
      (design_real_d shape _ q a (tan_half_pos w0 h0 hπ) hq ha)
    let Ê := closeErrState_f32 c e δg δk δd M Sb / (1 - C.ρ)
    3 / 2 * (inputGain e * M / (1 - C.ρ) + Ê) ≤ Sb →
    stepValueBound_f32 c M Sb ≤ maxFinite_f32 →
    process_f32 c state buf ⦃ fun r =>
      List.Forall₂ (fun y z => |real_f32 y - z| ≤ outGain e * (3 / 2) * Ê +
          closeErrOut_f32 c e δg δk δd δm M Sb) r.2.val
        (biquad.filt_real (biquad.bilinear_real (cookbook_real shape q a) (Real.tan (w0 / 2)))
          (0, 0) (buf.val.map real_f32)).2 ⦄ := by
  intro e hp C Ê hS hcap
  have hst : realState_f32 state = (0, 0) := by simp [realState_f32, hz1, hz2]
  have hN : C.N 0 0 = 0 := by simp [C, uniformContraction, skewSq]
  have h := process_f32_close_block_error c e C state buf M Sb hc hclose hs1 hs2 hin hM0 hSb
    (by
      rw [hst]
      simp only [exactStateBound, stateErrBound, hN, zero_add]
      simpa [C, uniformContraction, Ê] using hS) hcap
  apply WP.spec_mono h
  rintro r ⟨hy, -⟩
  rw [hst, design_real_filt shape w0 q a h0 hπ hq ha] at hy
  simpa [stateErrBound, C, uniformContraction, Ê] using hy

end conjure_dsp_lib.svf

end
