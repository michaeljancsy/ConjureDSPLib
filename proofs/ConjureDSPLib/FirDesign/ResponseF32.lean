module

public import ConjureDSPLib.FirDesign.SpecF32
public import ConjureDSPLib.FftReal.NegF32
public import ConjureDSPLib.Complex.SpecF32

/-!
# The design from a complex response in f32: what the translated Rust does

About `from_response_f32` of `src/fir_design.rs`, as Aeneas translated it. This file proves:

1. `from_response_f32_ok`: it never fails, for any arguments.
2. `from_response_f32_eq`: for valid sizes, the kernel is exactly `fromResponse` of `Basic.lean`
   with every operation in Lean's `Float32` (IEEE binary32); `from_response_f32_invalid`: for other
   sizes the function returns `false` and leaves the kernel unchanged.
3. `linear_phase_f32_eq_from_response`: when the imaginary part is zero, it computes the taps of
   `linear_phase_f32`, except that a zero may have either sign.
-/

@[expose] public section

open Aeneas Aeneas.Std Result conjure_dsp_lib.fft_real

namespace conjure_dsp_lib.fir_design

/-- Step 1: never fails, and writes the target in the FFT's layout. -/
theorem from_response_f32_loop_spec (re im spectrum : Slice Float32) (n half : Std.Usize)
    (hhalf : half.val = n.val / 2) (hre : re.length = half.val + 1)
    (him : im.length = half.val + 1) (hsp : spectrum.length = n.val) :
    from_response_f32_loop re im spectrum n half 0#usize ⦃ r => r.length = n.val ∧
      ∀ k < n.val, vals r.val k = responseLayout n.val (vals re.val) (vals im.val) k ⦄ := by
  unfold from_response_f32_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.1.length = n.val ∧ x.2.val ≤ n.val ∧
      ∀ k < x.2.val, vals x.1.val k = responseLayout n.val (vals re.val) (vals im.val) k)
  · rintro ⟨s, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [from_response_f32_loop.body]
    split
    · have hlt : i.val < n.val := by scalar_tac
      have hval : (if i ≤ half then Slice.index_usize re i else do
            let i1 ← i - half
            let fl1 ← Slice.index_usize im i1
            ok (Float32.neg fl1)) ⦃ v =>
          v = responseLayout n.val (vals re.val) (vals im.val) i.val ⦄ := by
        unfold responseLayout
        split
        · rename_i h
          have hle : i.val ≤ half.val := by scalar_tac
          rw [ite_eq_left (by omega)]
          exact index_spec re i (by omega)
        · rename_i h
          have hgt : half.val < i.val := by scalar_tac
          rw [ite_eq_right (by omega)]
          step as ⟨i1, hi1⟩
          step with index_spec as ⟨v, hv⟩
          rw [hv, show i1.val = i.val - n.val / 2 by omega]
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

/-- **The design from a complex response**, in binary32: for `n = 2^bits` with `1 ≤ bits ≤ 30`, a
`re` and an `im` of `n/2 + 1` elements, a `window`, a `kernel` and a `spectrum` of `n`, a `scratch`
of at least `n` and a `trig` of at least `trigLen n`, `from_response_f32` never fails, returns
`true` and fills the kernel with `fromResponse` of the target and the window, each operation in
binary32 in the order `Basic.lean` writes, with the factor `rescaleFactor_f32 n`. -/
theorem from_response_f32_eq (re im window kernel spectrum scratch trig : Slice Float32) (bits : ℕ)
    (h1 : 1 ≤ bits) (hbits : bits ≤ 30) (hk : kernel.length = 2 ^ bits)
    (hre : re.length = 2 ^ bits / 2 + 1) (him : im.length = 2 ^ bits / 2 + 1)
    (hw : window.length = 2 ^ bits) (hsp : spectrum.length = 2 ^ bits)
    (hs : 2 ^ bits ≤ scratch.length) (ht : trigLen (2 ^ bits) ≤ trig.length) :
    from_response_f32 re im window kernel spectrum scratch trig ⦃ r => r.1 = true ∧
      r.2.1.val = (List.range (2 ^ bits)).map (fromResponse sqrt2_2_f32 two_f32
        (rescaleFactor_f32 (2 ^ bits)) (vals trig.val) bits (vals re.val) (vals im.val)
        (vals window.val)) ∧
      r.2.2.1.length = spectrum.length ∧ r.2.2.2.length = scratch.length ⦄ := by
  have h2 : 2 ^ bits = 2 * 2 ^ (bits - 1) := by rw [← pow_succ']; congr 1; omega
  have hp : 0 < 2 ^ (bits - 1) := by positivity
  have hmax : kernel.length ≤ Usize.max := by scalar_tac
  unfold from_response_f32
  step as ⟨half, hhalf⟩
  have hh : half.val = 2 ^ bits / 2 := by rw [hhalf]; simp [hk]
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨i1, hi1⟩
  rw [ite_eq_right (by simp; scalar_tac), ite_eq_right (by simp; scalar_tac),
    ite_eq_right (by simp; scalar_tac), ite_eq_right (by simp; scalar_tac)]
  step with from_response_f32_loop_spec as ⟨s1, hs1l, hs1⟩
  have hnk : kernel.len.val = 2 ^ bits := by simpa using hk
  rw [hnk] at hs1l hs1
  obtain ⟨⟨b, k1, c1⟩, hr, hb, hk1, hc1⟩ := delay.exists_ok_of_spec
    (kernel_from_spectrum_f32_eq s1 window kernel scratch trig bits h1 hbits hk hs1l hw hs ht)
  simp only at hb hk1 hc1
  rw [hr, bind_ok]
  change WP.spec (ok (b, k1, s1, c1)) _
  rw [WP.spec_ok]
  refine ⟨hb, ?_, hs1l.trans hsp.symm, hc1⟩
  rw [hk1]
  refine List.map_congr_left fun i _ => ?_
  rw [fromResponse, kernelOf, kernelOf, centered, centered,
    inverse_congr _ _ _ _ hs1 _ (Nat.mod_lt _ (by positivity))]

/-- `from_response_f32` returns `false` and leaves the kernel (and `scratch`) unchanged when the
sizes are not valid; only `spectrum` may have changed. -/
theorem from_response_f32_invalid (re im window kernel spectrum scratch trig : Slice Float32)
    (h : ¬ ValidResponse kernel.length re.length im.length window.length spectrum.length
      scratch.length trig.length) :
    ∃ s : Slice Float32, s.length = spectrum.length ∧
      from_response_f32 re im window kernel spectrum scratch trig =
        ok (false, kernel, s, scratch) := by
  unfold from_response_f32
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
  by_cases c2 : re.length = kernel.length / 2 + 1
  swap
  · rw [ite_eq_left (by simp; scalar_tac)]
    exact ⟨spectrum, rfl, rfl⟩
  rw [ite_eq_right (by simp; scalar_tac)]
  by_cases c5 : im.length = kernel.length / 2 + 1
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
    (from_response_f32_loop_spec re im spectrum kernel.len half (by simpa using hhv)
      (by omega) (by omega) (by simpa using c4))
  have hsl' : s1.length = kernel.length := by simpa using hsl
  rw [hs, bind_ok, kernel_from_spectrum_f32_invalid s1 window kernel scratch trig ?_]
  · exact ⟨s1, by omega, by rw [bind_ok]; rfl⟩
  · rw [hsl']
    rintro ⟨hv, -, h5, h6⟩
    exact h ⟨⟨by omega, hv, c2, c3, c4, h5, h6⟩, c5⟩

/-- **`from_response_f32` never fails**, for any arguments. -/
theorem from_response_f32_ok (re im window kernel spectrum scratch trig : Slice Float32) :
    ∃ r, from_response_f32 re im window kernel spectrum scratch trig = ok r := by
  by_cases h : ValidResponse kernel.length re.length im.length window.length spectrum.length
      scratch.length trig.length
  · obtain ⟨bits, h1, hb, hn⟩ := h.exists_bits
    obtain ⟨⟨-, -, hre, hw, hsp, hs, ht⟩, him⟩ := h
    rw [hn] at hre him hw hsp hs ht
    obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec
      (from_response_f32_eq re im window kernel spectrum scratch trig bits h1 hb hn hre him hw hsp
        hs ht)
    exact ⟨r, hr⟩
  · obtain ⟨s, _, hr⟩ := from_response_f32_invalid _ _ _ _ _ _ _ h
    exact ⟨_, hr⟩

/-! ## A zero imaginary part -/

/-- `y` is `x`, or `x` and `y` are both zeros, of any signs. -/
def IsSame_f32 (x y : Float32) : Prop := y = x ∨ (IsZero_f32 x ∧ IsZero_f32 y)

theorem isZero_neg_f32 (x : Float32) (h : IsZero_f32 x) : IsZero_f32 (-x) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨-s, by rw [complex.unpack_neg_f32, hs]; rfl⟩

/-- Binary32 addition, subtraction and multiplication by the same number preserve `IsSame_f32`. -/
theorem preserved_isSame_f32 : Preserved IsSame_f32 :=
  preserved_same_of_neg complex.neg_neg_f32 isZero_neg_f32 preserved_isNeg_f32

/-- **With a zero imaginary part, `from_response_f32` is `linear_phase_f32`**, up to the signs of
zeros: for valid sizes, when `im[k]` is `+0` or `-0` for `1 ≤ k < n/2`, both succeed, and each tap
of one is that of the other, or both are zeros. (`from_response_f32` writes `-im[k]` where
`linear_phase_f32` writes `+0`.) -/
theorem linear_phase_f32_eq_from_response
    (amplitude im window kernel spectrum scratch trig : Slice Float32)
    (h : ValidResponse kernel.length amplitude.length im.length window.length spectrum.length
      scratch.length trig.length)
    (h0 : ∀ k, 1 ≤ k → k < kernel.length / 2 → IsZero_f32 (vals im.val k)) :
    ∃ y s c y' s' c',
      linear_phase_f32 amplitude window kernel spectrum scratch trig = ok (true, y, s, c) ∧
      from_response_f32 amplitude im window kernel spectrum scratch trig = ok (true, y', s', c') ∧
      y.length = kernel.length ∧ y'.length = kernel.length ∧
      ∀ i < kernel.length, IsSame_f32 (vals y.val i) (vals y'.val i) := by
  obtain ⟨bits, h1, hb, hn⟩ := h.exists_bits
  obtain ⟨⟨-, -, hre, hw, hsp, hs, ht⟩, him⟩ := h
  rw [hn] at hre him hw hsp hs ht h0
  obtain ⟨⟨r, y, s, c⟩, e, rfl, hy, -⟩ := delay.exists_ok_of_spec
    (linear_phase_f32_eq amplitude window kernel spectrum scratch trig bits h1 hb hn hre hw hsp hs
      ht)
  obtain ⟨⟨r', y', s', c'⟩, e', rfl, hy', -⟩ := delay.exists_ok_of_spec
    (from_response_f32_eq amplitude im window kernel spectrum scratch trig bits h1 hb hn hre him hw
      hsp hs ht)
  simp only at hy hy'
  refine ⟨y, s, c, y', s', c', e, e', ?_, ?_, fun i hi => ?_⟩
  · simpa [hn] using congrArg List.length hy
  · simpa [hn] using congrArg List.length hy'
  rw [hn] at hi
  rw [hy, hy', vals_eq _ _ (by simpa using hi), vals_eq _ _ (by simpa using hi), List.getElem_map,
    List.getElem_map, List.getElem_range, linearPhase, fromResponse]
  refine kernelOf_rel preserved_isSame_f32 _ _ _ _ bits _ (fun k hk => ?_) i
  unfold zeroPhase responseLayout
  split_ifs with hle
  · exact Or.inl rfl
  · have h2 : 2 ^ bits = 2 * 2 ^ (bits - 1) := by rw [← pow_succ']; congr 1; omega
    exact Or.inr ⟨⟨.positive, by rfl⟩, isZero_neg_f32 _ (h0 _ (by omega) (by omega))⟩

end conjure_dsp_lib.fir_design

end
