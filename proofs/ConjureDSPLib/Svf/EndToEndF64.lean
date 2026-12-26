module

public import ConjureDSPLib.Svf.DesignF64
public import ConjureDSPLib.Svf.DesignCloseF64

/-!
# The f64 state-variable filter: from the cutoff to the output

`design_process_f64_error` joins `design_close_f64` and `process_f64_design_error`: the outputs of
`process_f64`, with the coefficients that `CoeffsF64::design` returns, against the bilinear
transform of the Audio EQ Cookbook's analog section in exact arithmetic, for all eight shapes.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.svf

/-- One step's error on the output for coefficients within the relative error `relErr_f64 N` of `e`:
`closeErrOut_f64` at the differences of `CloseRel_f64`. -/
noncomputable def designErrOut_f64 (N : ℕ) (c : CoeffsF64) (e : CoeffsReal) (M Sb : ℝ) : ℝ :=
  closeErrOut_f64 c e (relErr_f64 N * |e.g|) (relErr_f64 N * |e.k|) (relErr_f64 N * |e.d|)
    (relErr_f64 N * (|e.m_hp| + |e.m_bp| + |e.m_lp|)) M Sb

/-- One step's error on the state for coefficients within the relative error `relErr_f64 N` of `e`:
`closeErrState_f64` at the differences of `CloseRel_f64`. -/
noncomputable def designErrState_f64 (N : ℕ) (c : CoeffsF64) (e : CoeffsReal) (M Sb : ℝ) : ℝ :=
  closeErrState_f64 c e (relErr_f64 N * |e.g|) (relErr_f64 N * |e.k|) (relErr_f64 N * |e.d|) M Sb

/-- **From the cutoff to the output.** Let the cutoff `fc`, the rate `fs` and `q` be finite with
values between `2⁻¹⁰⁰` and `2¹⁰⁰`, `W < π/2` with `2W ≤ κ·sin(2W)`, and `π·fc/fs` and its computed
value at most `W`. Suppose libm's `tan` is `Near` the exact one up to `W` with exponent `m`
(`TanNear_f64`) and, for the bell and the shelves, that libm's `pow(10, gain/40)` is in the same
range and `Near` `a` with exponent `p`, and libm's `sqrt` is correctly rounded. Write `e` for
`design_real shape (tan(π·fc/fs)) q a`, `N = 2(m + 3κ) + 4p + 10`, `C` for `uniformContraction e`
and `Ê = designErrState_f64 N c e M Sb/(1 − ρ)`.

Then `CoeffsF64::design` never fails. If the `g` and `k` it returns are between `2⁻¹⁰⁰` and `2¹⁰⁰`,
the state starts at zero, every input is finite and at most `M` in size, `Sb ≥ 0`,
`(3/2)·(inputGain e·M/(1 − ρ) + Ê) ≤ Sb` and `stepValueBound_f64 c M Sb` is at most the largest
finite binary64 value, then `process_f64` never fails, and every output is within
`outGain e·(3/2)·Ê + designErrOut_f64 N c e M Sb` of the output that the bilinear transform of the
Audio EQ Cookbook's analog section, with `tan(π·fc/fs)`, gives in exact arithmetic. -/
theorem design_process_f64_error (shape : Shape) (fc fs q gain : Float) (a W : ℝ) (m κ p : ℕ)
    (hfc : InRange_f64 fc) (hfs : InRange_f64 fs) (hq : InRange_f64 q) (ha : 0 < a)
    (hW : W < Real.pi / 2) (hκ : 2 * W ≤ κ * Real.sin (2 * W))
    (h1 : Real.pi * real_f64 fc / real_f64 fs ≤ W)
    (h2 : real_f64 (core.f64.consts.PI * fc / fs) ≤ W) (ht : TanNear_f64 W m)
    (hA : shape = .Bell ∨ shape = .LowShelf ∨ shape = .HighShelf →
      InRange_f64 (libm.powModel_f64 10 (gain / 40)) ∧
        Near r_f64 p (real_f64 (libm.powModel_f64 10 (gain / 40))) a ∧ complex.SqrtRounded_f64) :
    let K := Real.tan (Real.pi * real_f64 fc / real_f64 fs)
    let e := design_real shape K (real_f64 q) a
    let N := 2 * (m + κ * 3) + 4 * p + 10
    CoeffsF64.design shape fc fs q gain ⦃ fun c =>
      InRange_f64 c.g → InRange_f64 c.k →
      ∃ C : Contraction e,
        C.ρ = Real.sqrt (1 - 2 / 3 * e.g * skew e.k * e.d ^ 2) ∧
        ∀ (state : StateF64) (buf : Slice Float) (M Sb : ℝ),
          state.s1.isFinite = true → state.s2.isFinite = true →
          real_f64 state.s1 = 0 → real_f64 state.s2 = 0 →
          (∀ x ∈ buf.val, x.isFinite = true ∧ |real_f64 x| ≤ M) → 0 ≤ M → 0 ≤ Sb →
          let Ê := designErrState_f64 N c e M Sb / (1 - C.ρ)
          3 / 2 * (inputGain e * M / (1 - C.ρ) + Ê) ≤ Sb →
          stepValueBound_f64 c M Sb ≤ maxFinite_f64 →
          process_f64 c state buf ⦃ fun r =>
            List.Forall₂ (fun y z => |real_f64 y - z| ≤ outGain e * (3 / 2) * Ê +
                designErrOut_f64 N c e M Sb) r.2.val
              (biquad.filt_real (biquad.bilinear_real (cookbook_real shape (real_f64 q) a) K)
                (0, 0) (buf.val.map real_f64)).2 ⦄ ⦄ := by
  intro K e N
  have hK := near_tan_f64 fc fs W m κ hfc hfs hW hκ h1 h2 ht
  apply WP.spec_mono (design_close_f64 shape fc fs q gain K a (m + κ * 3) p hq hK hA)
  intro c hc hg hk
  obtain ⟨fin, close⟩ := hc hg hk
  have hp := design_real_pos shape K (real_f64 q) a hK.2.pos_right hq.pos ha
  refine ⟨uniformContraction e hp.1 hp.2
    (design_real_d shape K (real_f64 q) a hK.2.pos_right hq.pos ha), rfl, ?_⟩
  intro state buf M Sb s1 s2 z1 z2 hin hM hSb Ê hS hcap
  exact process_f64_design_error shape K (real_f64 q) a hK.2.pos_right hq.pos ha c state buf M Sb
    fin close s1 s2 z1 z2 hin hM hSb hS hcap

end conjure_dsp_lib.svf

end
