module

public import ConjureDSPLib.Halfband.SpecF64
public import ConjureDSPLib.MidSide.BridgeF64
public import ConjureDSPLib.Complex.RootsF64

/-!
# Half-band filters in f64: a constant input is kept exactly

`upsample_step_f64_const` and `downsample_step_f64_const`: when every stored value equals the same
finite `v`, other than `-0.0`, and every coefficient is finite, an input of `v` leaves the state
unchanged and gives exactly `v`; for the downsampler `v + v` must be finite. In binary floating
point, `v - v` is `+0`, a zero times a finite number is a zero, and adding a zero to `v` gives `v`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.mid_side
open conjure_dsp_lib.complex (zero_f64)

namespace conjure_dsp_lib.halfband

/-- A cell whose stored values both equal a finite `v` other than `-0.0`, with a finite coefficient,
turns `v` into exactly `v`. -/
theorem cellOut_f64_const (a v : Float) (ha : a.isFinite = true) (hv : v.isFinite = true)
    (hz : v.toBits ≠ 0x8000000000000000) : cellOut_f64 a v v v = v := by
  have hd : (v - v).isFinite = true := isFinite_sub_f64 v v hv hv
    (by rw [sub_self, abs_zero]; exact complex.maxFinite_f64_pos.le)
  have hd0 : real_f64 (v - v) = 0 := by
    rw [real_sub_f64 v v hv hv hd, sub_self]
    simp
  obtain ⟨hp, hp0⟩ := complex.zero_mul_f64 _ a hd hd0 ha
  obtain ⟨τ, hτ⟩ := delay.unpack_zero_of_real_eq_zero_f64 _ hp hp0
  rw [cellOut_f64, complex.add_comm_f64]
  exact add_zero_of_ne_negZero_f64 v _ τ hτ hz

/-- When `v` is finite and not `-0.0`, and `v + v` is finite, `0.5 * (v + v)` is exactly `v`. -/
theorem mix_f64_const (v : Float) (hv : v.isFinite = true) (hz : v.toBits ≠ 0x8000000000000000)
    (h2 : (v + v).isFinite = true) : mix_f64 (v, v) = v := by
  by_cases h0 : real_f64 v = 0
  · -- `v` is `+0`.
    obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f64 v hv h0
    cases s with
    | negative => exact absurd ((toBits_of_unpack_eq_zero_f64 v _ hs).trans (by decide)) hz
    | positive =>
      have : v = zero_f64 := complex.eq_of_unpack_eq_f64 _ _ (hs.trans complex.unpack_zero_f64.symm)
      subst this
      decide
  · have hs : real_f64 (v + v) = 2 * real_f64 v := by
      rw [real_add_f64 v v hv hv h2, ← two_mul, Model.roundAt_of_genericFormat _
        (genericFormat_two_mul _ _ (genericFormat_real_f64 v hv))]
    obtain ⟨-, hh⟩ := mul_half_exact_f64 (v + v) h2
      (by rw [hs, mul_div_cancel_left₀ _ two_ne_zero]; exact genericFormat_real_f64 v hv)
    rw [hs, mul_div_cancel_left₀ _ two_ne_zero] at hh
    rw [mix_f64, half_mul_comm_f64]
    exact eq_of_real_f64_eq _ _ hh (by rw [hh]; exact h0)

/-- **A constant input is kept exactly, up.** When every entry of `x1` and `y1` equals the same
finite `v`, other than `-0.0`, and every coefficient is finite, upsampling `v` gives `(v, v)` and
leaves the state unchanged. -/
theorem upsample_step_f64_const (coeffs x1 y1 : Slice Float) (v : Float)
    (hc : ∀ a ∈ coeffs.val, a.isFinite = true) (hv : v.isFinite = true)
    (hz : v.toBits ≠ 0x8000000000000000) (hx : ∀ x ∈ x1.val, x = v) (hy : ∀ y ∈ y1.val, y = v) :
    upsample_step_f64 coeffs x1 y1 v = ok ((v, v), x1, y1) := by
  obtain ⟨⟨p, x, y⟩, h, hr⟩ := delay.exists_ok_of_spec (upsample_step_f64_spec coeffs x1 y1 v)
  rw [runCells_const cellOut_f64 v _ _ _ (fun a ha => cellOut_f64_const a v (hc a ha) hv hz) hx hy]
    at hr
  simp only [Prod.mk.injEq] at hr
  have hx' : x = x1 := (Slice.eq_iff _ _).mpr hr.2.1
  have hy' : y = y1 := (Slice.eq_iff _ _).mpr hr.2.2
  rw [h, hr.1, hx', hy']

/-- **A constant input is kept exactly, down.** When every entry of `x1` and `y1` equals the same
finite `v`, other than `-0.0`, every coefficient is finite and `v + v` is finite, downsampling the
pair `v`, `v` gives `v` and leaves the state unchanged. -/
theorem downsample_step_f64_const (coeffs x1 y1 : Slice Float) (v : Float)
    (hc : ∀ a ∈ coeffs.val, a.isFinite = true) (hv : v.isFinite = true)
    (hz : v.toBits ≠ 0x8000000000000000) (h2 : (v + v).isFinite = true) (hx : ∀ x ∈ x1.val, x = v)
    (hy : ∀ y ∈ y1.val, y = v) :
    downsample_step_f64 coeffs x1 y1 v v = ok (v, x1, y1) := by
  obtain ⟨⟨o, x, y⟩, h, hr⟩ := delay.exists_ok_of_spec (downsample_step_f64_spec coeffs x1 y1 v v)
  rw [runCells_const cellOut_f64 v _ _ _ (fun a ha => cellOut_f64_const a v (hc a ha) hv hz) hx hy]
    at hr
  simp only [Prod.mk.injEq] at hr
  have hx' : x = x1 := (Slice.eq_iff _ _).mpr hr.2.1
  have hy' : y = y1 := (Slice.eq_iff _ _).mpr hr.2.2
  rw [h, hr.1, mix_f64_const v hv hz h2, hx', hy']

end conjure_dsp_lib.halfband

end
