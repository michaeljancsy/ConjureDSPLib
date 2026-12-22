module

public import ConjureDSPLib.FirDesign.Basic
public import ConjureDSPLib.FftReal.SpecF64
public import ConjureDSPLib.MidSide.SpecF64

/-!
# The window method in f64: what the translated Rust does

About the `_f64` functions of `src/fir_design.rs`, as Aeneas translated them. This file proves:

1. `linear_phase_f64_ok`, `hann_periodic_f64_ok`: they never fail, for any arguments.
2. `linear_phase_f64_eq`: for valid sizes, the kernel is exactly `linearPhase` of `Basic.lean` with
   every operation in Lean's `Float` (IEEE binary64); `linear_phase_f64_invalid`: for other sizes
   the function returns `false` and leaves the kernel unchanged.
3. `hann_periodic_f64_eq`: entry `i` of the window is `hann_f64 n i`.
4. `kernel_from_spectrum_f64_eq`: the part of the design that starts from a spectrum computes
   `kernelOf`; `swap_halves_f64_spec`: swapping the halves is the shift `i ↦ (i + n/2) mod n`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result conjure_dsp_lib.fft_real
open conjure_dsp_lib.mid_side (half_f64)

namespace conjure_dsp_lib.fir_design

/-! ## The Hann window -/

/-- Entry `i` of the periodic Hann window of length `n`, in binary64:
`0.5 - 0.5 * cos((TAU * i) / n)`, with `cos` libm's (`libm.cosModel_f64`) and `i` and `n` converted
by `castNat_f64`. -/
def hann_f64 (n i : ℕ) : Float :=
  half_f64 - half_f64 * libm.cosModel_f64
    ((core.f64.consts.TAU * gain.castNat_f64 i) / gain.castNat_f64 n)

/-- **The Hann window**, in binary64: for any slice, `hann_periodic_f64` never fails and sets entry
`i` to `hann_f64 n i`, `n` being the length. -/
theorem hann_periodic_f64_eq (window : Slice Float) : hann_periodic_f64 window ⦃ r =>
    r.val = (List.range window.length).map (hann_f64 window.length) ⦄ := by
  unfold hann_periodic_f64 hann_periodic_f64_loop
  apply loop.spec_decr_nat (fun x => window.len.val - x.2.val)
    (fun x => x.1.length = window.length ∧ x.2.val ≤ window.length ∧
      ∀ k < x.2.val, vals x.1.val k = hann_f64 window.length k)
  · rintro ⟨w, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [hann_periodic_f64_loop.body, libm.math.cos.cos, lift, bind_ok,
      gain.usize_toFloat_eq_castNat_f64]
    split
    · have hlt : i.val < window.length := by scalar_tac
      step with update_spec as ⟨w1, hw1l, hw1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by scalar_tac⟩
      rw [hw1]
      by_cases h : k = i.val
      · subst h
        simp only [↓reduceIte]
        rfl
      · simp only [h, ↓reduceIte]
        exact hv k (by omega)
    · simp only [WP.spec_ok]
      have hge : i.val = window.length := by scalar_tac
      exact eq_map_range hl fun k hk => hv k (by omega)
  · exact ⟨rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- **`hann_periodic_f64` never fails**, for any slice. -/
theorem hann_periodic_f64_ok (window : Slice Float) : ∃ r, hann_periodic_f64 window = ok r := by
  obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec (hann_periodic_f64_eq window)
  exact ⟨r, hr⟩

/-! ## From the spectrum to the kernel -/

/-- Swapping the halves of `2h` elements: never fails, and moves element `(i + h) mod 2h` to `i`. -/
theorem swap_halves_f64_spec (t : Slice Float) (h : ℕ) (ht : t.length = 2 * h) :
    swap_halves_f64 t ⦃ r => r.length = t.length ∧
      ∀ k < 2 * h, vals r.val k = centered (2 * h) (vals t.val) k ⦄ := by
  unfold swap_halves_f64
  step as ⟨half, hhalf⟩
  have hh : half.val = h := by scalar_tac
  have hmax : t.length ≤ Usize.max := by scalar_tac
  unfold swap_halves_f64_loop
  apply loop.spec_decr_nat (fun x => half.val - x.2.val)
    (fun x => x.1.length = t.length ∧ x.2.val ≤ h ∧
      vals x.1.val = fun k => if k < x.2.val ∨ h ≤ k ∧ k < h + x.2.val
        then centered (2 * h) (vals t.val) k else vals t.val k)
  · rintro ⟨s, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [swap_halves_f64_loop.body]
    split
    · have hlt : i.val < h := by scalar_tac
      step with index_spec as ⟨low, hlow⟩
      step as ⟨i1, hi1⟩
      step with index_spec as ⟨fl, hfl⟩
      step with update_spec as ⟨s1, hs1l, hs1⟩
      step with update_spec as ⟨s2, hs2l, hs2⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      have e1 : i1.val = i.val + h := by omega
      have l1 : low = vals t.val i.val := by
        rw [hlow, hv]; exact ite_eq_right (by omega)
      have l2 : fl = vals t.val (i.val + h) := by
        rw [hfl, hv, e1]; exact ite_eq_right (by omega)
      rw [hs2, hs1, hv, e1, l1, l2, hi2]
      funext k
      exact swap_step hlt (vals t.val) k
    · simp only [WP.spec_ok]
      have hge : i.val = h := by scalar_tac
      refine ⟨hl, fun k hk => ?_⟩
      rw [hv]
      exact ite_eq_left (by omega)
  · refine ⟨rfl, Nat.zero_le _, ?_⟩
    funext k
    exact (ite_eq_right (by simp)).symm

/-- The last loop: never fails, and element `i` becomes `(kernel[i] * m) * window[i]`. -/
theorem kernel_from_spectrum_f64_loop_spec (window kernel : Slice Float) (n : Std.Usize) (m : Float)
    (hn : n.val = kernel.length) (hw : window.length = kernel.length) :
    kernel_from_spectrum_f64_loop window kernel n m 0#usize ⦃ r => r.length = kernel.length ∧
      ∀ k < kernel.length, vals r.val k = vals kernel.val k * m * vals window.val k ⦄ := by
  unfold kernel_from_spectrum_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.1.length = kernel.length ∧ x.2.val ≤ kernel.length ∧
      vals x.1.val = fun k => if k < x.2.val then vals kernel.val k * m * vals window.val k
        else vals kernel.val k)
  · rintro ⟨s, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [kernel_from_spectrum_f64_loop.body]
    split
    · have hlt : i.val < kernel.length := by scalar_tac
      step with index_spec as ⟨x, hx⟩
      step with index_spec as ⟨w, hwv⟩
      step with update_spec as ⟨s1, hs1l, hs1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by omega, ?_, by scalar_tac⟩
      rw [hs1, hx, hwv, hv]
      funext k
      by_cases hk : k = i.val
      · subst hk
        simp only [↓reduceIte, lt_irrefl]
        rw [ite_eq_left (by omega)]
        rfl
      · rw [ite_eq_right hk]
        exact if_congr (by omega) rfl rfl
    · simp only [WP.spec_ok]
      have hge : i.val = kernel.length := by scalar_tac
      refine ⟨hl, fun k hk => ?_⟩
      rw [hv, hge]
      exact ite_eq_left hk
  · exact ⟨rfl, Nat.zero_le _, by funext k; simp⟩

/-- **Steps 2 to 4 of the design**, in binary64: for a `spectrum`, a `kernel` and a `window` of
`n = 2^bits` elements with `1 ≤ bits ≤ 30`, a `scratch` of at least `n` and a `trig` of at least
`trigLen n`, `kernel_from_spectrum_f64` never fails, returns `true` and fills the kernel with
`kernelOf`, whose factor is `rescaleFactor_f64 n = 1.0 / n`. -/
theorem kernel_from_spectrum_f64_eq (spectrum window kernel scratch trig : Slice Float) (bits : ℕ)
    (h1 : 1 ≤ bits) (hbits : bits ≤ 30) (hk : kernel.length = 2 ^ bits)
    (hsp : spectrum.length = 2 ^ bits) (hw : window.length = 2 ^ bits)
    (hs : 2 ^ bits ≤ scratch.length) (ht : trigLen (2 ^ bits) ≤ trig.length) :
    kernel_from_spectrum_f64 spectrum window kernel scratch trig ⦃ r => r.1 = true ∧
      r.2.1.val = (List.range (2 ^ bits)).map (kernelOf sqrt2_2_f64 two_f64
        (rescaleFactor_f64 (2 ^ bits)) (vals trig.val) bits (vals spectrum.val)
        (vals window.val)) ∧ r.2.2.length = scratch.length ⦄ := by
  have h2 : 2 ^ bits = 2 * 2 ^ (bits - 1) := by rw [← pow_succ']; congr 1; omega
  unfold kernel_from_spectrum_f64
  obtain ⟨⟨b, k1, s1⟩, hr, hb, hk1, hs1, -⟩ := delay.exists_ok_of_spec
    (inverse_f64_eq spectrum kernel scratch trig bits hbits hsp (by omega) (by omega)
      (by rw [hsp]; exact ht))
  simp only at hb hk1 hs1
  subst hb
  rw [hr, bind_ok]
  simp only [uncurry_apply_pair, ↓reduceIte]
  have hk1l : k1.length = 2 ^ bits := by
    have := congrArg List.length hk1
    simpa [hsp] using this
  step with swap_halves_f64_spec (h := 2 ^ (bits - 1)) as ⟨k2, hk2l, hk2⟩
  simp only [lift, bind_ok, gain.usize_toFloat_eq_castNat_f64]
  have hk2l' : k2.length = 2 ^ bits := by omega
  have hm : Float.div (Float.ofBits 4607182418800017408) (gain.castNat_f64 k2.len.val) =
      rescaleFactor_f64 (2 ^ bits) := by rw [← hk2l']; simp; rfl
  rw [hm]
  step with kernel_from_spectrum_f64_loop_spec as ⟨k3, hk3l, hk3⟩
  refine ⟨eq_map_range (hk3l.trans hk2l') fun k hk => ?_, hs1⟩
  have hlt := Nat.mod_lt (k + 2 ^ bits / 2) (show 0 < 2 ^ bits by positivity)
  rw [hk3 k (by omega), hk2 k (by omega), ← h2, kernelOf, centered, centered, hk1, hsp,
    vals_eq _ _ (by simpa using hlt), List.getElem_map, List.getElem_range]

/-- `kernel_from_spectrum_f64` returns `false` and writes nothing when the inverse FFT's sizes are
not valid. -/
theorem kernel_from_spectrum_f64_invalid (spectrum window kernel scratch trig : Slice Float)
    (h : ¬ fft_real.Valid spectrum.length kernel.length scratch.length trig.length) :
    kernel_from_spectrum_f64 spectrum window kernel scratch trig = ok (false, kernel, scratch) := by
  unfold kernel_from_spectrum_f64
  rw [inverse_f64_invalid _ _ _ _ h]
  simp

/-! ## The linear-phase design -/

/-- Step 1: never fails, and writes the target in the FFT's layout. -/
theorem linear_phase_f64_loop_spec (amplitude spectrum : Slice Float) (n half : Std.Usize)
    (hhalf : half.val = n.val / 2) (ha : amplitude.length = half.val + 1)
    (hsp : spectrum.length = n.val) :
    linear_phase_f64_loop amplitude spectrum n half 0#usize ⦃ r => r.length = n.val ∧
      ∀ k < n.val, vals r.val k = zeroPhase complex.zero_f64 n.val (vals amplitude.val) k ⦄ := by
  unfold linear_phase_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.1.length = n.val ∧ x.2.val ≤ n.val ∧
      ∀ k < x.2.val, vals x.1.val k = zeroPhase complex.zero_f64 n.val (vals amplitude.val) k)
  · rintro ⟨s, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [linear_phase_f64_loop.body]
    split
    · have hlt : i.val < n.val := by scalar_tac
      have hval : (if i ≤ half then Slice.index_usize amplitude i else ok (Float.ofBits 0)) ⦃ v =>
          v = zeroPhase complex.zero_f64 n.val (vals amplitude.val) i.val ⦄ := by
        unfold zeroPhase
        split
        · rename_i h
          have hle : i.val ≤ half.val := by scalar_tac
          rw [ite_eq_left (by omega)]
          exact index_spec amplitude i (by omega)
        · rename_i h
          have hgt : half.val < i.val := by scalar_tac
          rw [ite_eq_right (by omega), WP.spec_ok]
          rfl
      obtain ⟨v, hv1, hv2⟩ := delay.exists_ok_of_spec hval
      rw [hv1, bind_ok]
      step with update_spec as ⟨s1, hs1l, hs1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      rw [hs1]
      by_cases h : k = i.val
      · subst h
        simp only [↓reduceIte]
        exact hv2
      · simp only [h, ↓reduceIte]
        exact hv k (by omega)
    · simp only [WP.spec_ok]
      have hge : i.val = n.val := by scalar_tac
      exact ⟨hl, fun k hk => hv k (by omega)⟩
  · exact ⟨hsp, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- **The linear-phase design**, in binary64: for `n = 2^bits` with `1 ≤ bits ≤ 30`, an
`amplitude` of `n/2 + 1` elements, a `window`, a `kernel` and a `spectrum` of `n`, a `scratch` of
at least `n` and a `trig` of at least `trigLen n`, `linear_phase_f64` never fails, returns `true`
and fills the kernel with `linearPhase` of the target and the window, each operation in binary64 in
the order `Basic.lean` writes, with the factor `rescaleFactor_f64 n = 1.0 / n`. -/
theorem linear_phase_f64_eq (amplitude window kernel spectrum scratch trig : Slice Float) (bits : ℕ)
    (h1 : 1 ≤ bits) (hbits : bits ≤ 30) (hk : kernel.length = 2 ^ bits)
    (ha : amplitude.length = 2 ^ bits / 2 + 1) (hw : window.length = 2 ^ bits)
    (hsp : spectrum.length = 2 ^ bits) (hs : 2 ^ bits ≤ scratch.length)
    (ht : trigLen (2 ^ bits) ≤ trig.length) :
    linear_phase_f64 amplitude window kernel spectrum scratch trig ⦃ r => r.1 = true ∧
      r.2.1.val = (List.range (2 ^ bits)).map (linearPhase sqrt2_2_f64 two_f64 complex.zero_f64
        (rescaleFactor_f64 (2 ^ bits)) (vals trig.val) bits (vals amplitude.val)
        (vals window.val)) ∧
      r.2.2.1.length = spectrum.length ∧ r.2.2.2.length = scratch.length ⦄ := by
  have h2 : 2 ^ bits = 2 * 2 ^ (bits - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 0 < 2 ^ (bits - 1) := by positivity
  have hmax : kernel.length ≤ Usize.max := by scalar_tac
  unfold linear_phase_f64
  step as ⟨half, hhalf⟩
  have hh : half.val = 2 ^ bits / 2 := by rw [hhalf]; simp [hk]
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨i1, hi1⟩
  rw [ite_eq_right (by simp; scalar_tac), ite_eq_right (by simp; scalar_tac),
    ite_eq_right (by simp; scalar_tac)]
  step with linear_phase_f64_loop_spec as ⟨s1, hs1l, hs1⟩
  have hnk : kernel.len.val = 2 ^ bits := by simpa using hk
  rw [hnk] at hs1l hs1
  obtain ⟨⟨b, k1, c1⟩, hr, hb, hk1, hc1⟩ := delay.exists_ok_of_spec
    (kernel_from_spectrum_f64_eq s1 window kernel scratch trig bits h1 hbits hk hs1l hw hs ht)
  simp only at hb hk1 hc1
  rw [hr, bind_ok]
  change WP.spec (ok (b, k1, s1, c1)) _
  rw [WP.spec_ok]
  refine ⟨hb, ?_, hs1l.trans hsp.symm, hc1⟩
  rw [hk1]
  refine List.map_congr_left fun i _ => ?_
  rw [linearPhase, kernelOf, kernelOf, centered, centered,
    inverse_congr _ _ _ _ hs1 _ (Nat.mod_lt _ (by positivity))]

/-- `linear_phase_f64` returns `false` and leaves the kernel (and `scratch`) unchanged when the
sizes are not valid; only `spectrum` may have changed. -/
theorem linear_phase_f64_invalid (amplitude window kernel spectrum scratch trig : Slice Float)
    (h : ¬ Valid kernel.length amplitude.length window.length spectrum.length scratch.length
      trig.length) :
    ∃ s : Slice Float, s.length = spectrum.length ∧
      linear_phase_f64 amplitude window kernel spectrum scratch trig =
        ok (false, kernel, s, scratch) := by
  unfold linear_phase_f64
  have hhalf : kernel.len / 2#usize ⦃ r => r.val = kernel.length / 2 ⦄ := by
    step as ⟨r, hr⟩
    simpa using hr
  obtain ⟨half, hh, hhv⟩ := delay.exists_ok_of_spec hhalf
  have hmax : kernel.length ≤ Usize.max := by scalar_tac
  dsimp only
  rw [hh, bind_ok]
  by_cases c1 : kernel.length < 2
  · rw [ite_eq_left (by scalar_tac)]
    exact ⟨spectrum, rfl, rfl⟩
  rw [ite_eq_right (by scalar_tac)]
  have hadd : half + 1#usize ⦃ r => r.val = kernel.length / 2 + 1 ⦄ := by
    step as ⟨r, hr⟩
    omega
  obtain ⟨i1, hi, hiv⟩ := delay.exists_ok_of_spec hadd
  rw [hi, bind_ok]
  by_cases c2 : amplitude.length = kernel.length / 2 + 1
  swap
  · rw [ite_eq_left (by simp; scalar_tac)]
    exact ⟨spectrum, rfl, rfl⟩
  rw [ite_eq_right (by simp; scalar_tac)]
  by_cases c3 : window.length = kernel.length
  swap
  · rw [ite_eq_left (by simp; scalar_tac)]
    exact ⟨spectrum, rfl, rfl⟩
  rw [ite_eq_right (by simp; scalar_tac)]
  by_cases c4 : spectrum.length = kernel.length
  swap
  · rw [ite_eq_left (by simp; scalar_tac)]
    exact ⟨spectrum, rfl, rfl⟩
  rw [ite_eq_right (by simp; scalar_tac)]
  obtain ⟨s1, hs, hsl, _⟩ := delay.exists_ok_of_spec
    (linear_phase_f64_loop_spec amplitude spectrum kernel.len half (by simpa using hhv)
      (by omega) (by simpa using c4))
  have hsl' : s1.length = kernel.length := by simpa using hsl
  rw [hs, bind_ok, kernel_from_spectrum_f64_invalid s1 window kernel scratch trig ?_]
  · exact ⟨s1, by omega, by rw [bind_ok]; rfl⟩
  · rw [hsl']
    rintro ⟨hv, -, h5, h6⟩
    exact h ⟨by omega, hv, c2, c3, c4, h5, h6⟩

/-- **`linear_phase_f64` never fails**, for any arguments. -/
theorem linear_phase_f64_ok (amplitude window kernel spectrum scratch trig : Slice Float) :
    ∃ r, linear_phase_f64 amplitude window kernel spectrum scratch trig = ok r := by
  by_cases h : Valid kernel.length amplitude.length window.length spectrum.length scratch.length
      trig.length
  · obtain ⟨h2, ⟨bits, hb, hn⟩, ha, hw, hsp, hs, ht⟩ := h
    have h1 : 1 ≤ bits := by
      rcases Nat.eq_zero_or_pos bits with rfl | h0
      · rw [hn] at h2; norm_num at h2
      · exact h0
    rw [hn] at ha hw hsp hs ht
    obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec
      (linear_phase_f64_eq amplitude window kernel spectrum scratch trig bits h1 hb hn ha hw hsp hs
        ht)
    exact ⟨r, hr⟩
  · obtain ⟨s, _, hr⟩ := linear_phase_f64_invalid _ _ _ _ _ _ h
    exact ⟨_, hr⟩

end conjure_dsp_lib.fir_design

end
