module

public import ConjureDSPLib.Convolution.FmaF32
public import ConjureDSPLib.Convolution.TwoStage

/-!
# Two-stage partitioned convolution in f32: what the translated Rust does

About the `_f32` functions of `src/convolution/two_stage.rs`, as Aeneas translated them. This file
proves, with every operation in Lean's `Float32` (IEEE binary32), and the same for the fused
`process_two_stage_fma_f32`:

1. `set_filter_two_stage_f32_ok`, `reset_two_stage_f32_ok`, `process_two_stage_f32_ok`: they never
   fail, for any arguments.
2. `set_filter_two_stage_f32_eq`, `reset_two_stage_f32_eq`, `process_two_stage_f32_eq`: for valid
   sizes, what they compute, in terms of `set_filter_f32` and `process_f32`;
   `set_filter_two_stage_f32_invalid`, `process_two_stage_f32_invalid`: for other sizes they return
   `false` and write nothing.
3. `process_two_stage_f32_calls`: over any number of blocks from `reset_two_stage_f32`, when the
   second stage runs, what the state holds and what each output is, as functions of the whole input.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.convolution.two_stage

open conjure_dsp_lib.fft_real

/-! ## Exchanging the block and adding the two stages -/

/-- Exchanging the block with samples `start, …, start + B - 1` of `collect` never fails when they
exist. -/
theorem swap_block_f32_spec (audio collect : Slice Float32) (start : Std.Usize)
    (h : start.val + audio.length ≤ collect.length) :
    swap_block_f32 audio collect start ⦃ a c => a.length = audio.length ∧
      c.length = collect.length ∧
      (∀ i < audio.length, vals a.val i = vals collect.val (start.val + i)) ∧
      ∀ k, vals c.val k = if start.val ≤ k ∧ k < start.val + audio.length
        then vals audio.val (k - start.val) else vals collect.val k ⦄ := by
  unfold swap_block_f32 swap_block_f32_loop
  have hmax : collect.length ≤ Usize.max := by scalar_tac
  apply loop.spec_decr_nat (fun y => audio.length - y.2.2.val)
    (fun y => y.1.length = audio.length ∧ y.2.1.length = collect.length ∧
      y.2.2.val ≤ audio.length ∧
      (∀ k, vals y.1.val k = if k < y.2.2.val then vals collect.val (start.val + k)
        else vals audio.val k) ∧
      ∀ k, vals y.2.1.val k = if start.val ≤ k ∧ k < start.val + y.2.2.val
        then vals audio.val (k - start.val) else vals collect.val k)
  · rintro ⟨a, c, i⟩ ⟨hl1, hl2, hi, hva, hvc⟩
    simp only at hl1 hl2 hi hva hvc
    simp only [swap_block_f32_loop.body]
    split
    · have hlt : i.val < audio.length := by scalar_tac
      step with index_spec as ⟨v, hv⟩
      step as ⟨i1, hi1⟩
      step with index_spec as ⟨w, hw⟩
      step with update_spec as ⟨a1, ha1l, ha1⟩
      step with update_spec as ⟨c1, hc1l, hc1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega, by omega, fun k => ?_, fun k => ?_, by omega⟩
      · rw [ha1]
        beta_reduce
        split_ifs with h1 h2 h2
        · rw [hw, hvc, ite_eq_right (by omega), hi1, h1]
        · omega
        · rw [hva, ite_eq_left (by omega)]
        · rw [hva, ite_eq_right (by omega)]
      · rw [hc1]
        beta_reduce
        split_ifs with h1 h2 h2
        · rw [hv, hva, ite_eq_right (by omega), h1, hi1, Nat.add_sub_cancel_left]
        · omega
        · rw [hvc, ite_eq_left (by omega)]
        · rw [hvc, ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      have : i.val = audio.length := by scalar_tac
      rw [this] at hva hvc
      exact ⟨hl1, hl2, fun k hk => by rw [hva, ite_eq_left hk], hvc⟩
  · exact ⟨rfl, rfl, Nat.zero_le _, fun k => (ite_eq_right (by simp)).symm,
      fun k => (ite_eq_right (by simp)).symm⟩

/-- Adding the first stage's output: never fails when `time` has `2·B` samples, and adds its second
half to the block. -/
theorem add_output_f32_spec (audio time : Slice Float32) (ht : time.length = 2 * audio.length) :
    add_output_f32 audio time ⦃ r => r.length = audio.length ∧ ∀ i < audio.length,
      vals r.val i = vals time.val (audio.length + i) + vals audio.val i ⦄ := by
  unfold add_output_f32 add_output_f32_loop
  have hmax : time.length ≤ Usize.max := by scalar_tac
  have hal : (Slice.len audio).val = audio.length := by simp
  apply loop.spec_decr_nat (fun y => audio.length - y.2.val)
    (fun y => y.1.length = audio.length ∧ y.2.val ≤ audio.length ∧
      ∀ k, vals y.1.val k = if k < y.2.val then vals time.val (audio.length + k) + vals audio.val k
        else vals audio.val k)
  · rintro ⟨y, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [add_output_f32_loop.body]
    split
    · have hlt : i.val < audio.length := by scalar_tac
      step with index_spec as ⟨v, hv1⟩
      step as ⟨i1, hi1⟩
      rw [hal] at hi1
      step with index_spec as ⟨w, hw⟩
      step with update_spec as ⟨y1, hy1l, hy1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega, fun k => ?_, by omega⟩
      rw [hy1]
      beta_reduce
      split_ifs with h1 h2 h2
      · rw [hw, hv1, hv, ite_eq_right (by omega), hi1, h1]
        rfl
      · omega
      · rw [hv, ite_eq_left (by omega)]
      · rw [hv, ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      have : i.val = audio.length := by scalar_tac
      rw [this] at hv
      exact ⟨hl, fun k hk => by rw [hv, ite_eq_left hk]⟩
  · exact ⟨rfl, Nat.zero_le _, fun k => (ite_eq_right (by simp)).symm⟩

/-! ## Preparing the filter, and silence -/

/-- **The filter's preparation**, in binary32. For blocks of `B = 2^b` samples, a ratio `R = 2^r`
with `r ≥ 1` and `b + r ≤ 29`, `Q ≥ 1` long partitions, a filter `h` of at most `R·B + Q·R·B`
samples and buffers of the stated sizes, `set_filter_two_stage_f32` never fails and returns `true`;
`spectra` becomes what `set_filter_f32` computes for the first `R·B` samples of `h` in partitions
of `B`, and `spectra_tail` for the rest in partitions of `R·B` (each with zeros past the end). -/
theorem set_filter_two_stage_f32_eq (h spectra spectraT time timeT scratch trig : Slice Float32)
    (block : Std.Usize) (b r Q : ℕ) (hr : 1 ≤ r) (hbr : b + r ≤ 29) (hQ : 0 < Q)
    (hB : block.val = 2 ^ b) (hsp : spectra.length = 2 ^ r * (2 * 2 ^ b))
    (hspT : spectraT.length = Q * (2 * 2 ^ (b + r)))
    (hh : h.length ≤ 2 ^ (b + r) + Q * 2 ^ (b + r)) (hti : time.length = 2 * 2 ^ b)
    (htiT : timeT.length = 2 * 2 ^ (b + r)) (hsc : 2 * 2 ^ (b + r) ≤ scratch.length)
    (htr : trigLen (2 * 2 ^ (b + r)) ≤ trig.length) :
    set_filter_two_stage_f32 h block spectra spectraT time timeT scratch trig
      ⦃ done spectra' spectraT' time' timeT' scratch' => done = true ∧
        spectra'.length = spectra.length ∧ spectraT'.length = spectraT.length ∧
        time'.length = time.length ∧ timeT'.length = timeT.length ∧
        scratch'.length = scratch.length ∧
        (∀ p < 2 ^ r, ∀ k < 2 * 2 ^ b, partitionSpectrum (2 * 2 ^ b) (vals spectra'.val) p k =
          filterSpectra (fwd_f32 trig b) (rescaleFactor_f32 (2 * 2 ^ b)) complex.zero_f32 (2 ^ b)
            (headPart complex.zero_f32 (2 ^ (b + r)) (padded complex.zero_f32 h.val)) p k) ∧
        ∀ p < Q, ∀ k < 2 * 2 ^ (b + r),
          partitionSpectrum (2 * 2 ^ (b + r)) (vals spectraT'.val) p k =
            filterSpectra (fwd_f32 trig (b + r)) (rescaleFactor_f32 (2 * 2 ^ (b + r)))
              complex.zero_f32 (2 ^ (b + r))
              (tailPart (2 ^ (b + r)) (padded complex.zero_f32 h.val)) p k ⦄ := by
  have hL : 2 ^ r * 2 ^ b = 2 ^ (b + r) := by rw [pow_add, Nat.mul_comm]
  have hB0 : 0 < 2 ^ b := by positivity
  have hL0 : 0 < 2 ^ (b + r) := by positivity
  have hBL : 2 ^ b ≤ 2 ^ (b + r) := Nat.pow_le_pow_right two_pos (by omega)
  have hR2 : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right two_pos hr
  have hsp2 : spectra.length = 2 * 2 ^ (b + r) := by rw [hsp, ← hL]; ring
  have hspT2 : spectraT.length = 2 * (Q * 2 ^ (b + r)) := by rw [hspT]; ring
  have hQL : 2 ^ (b + r) ≤ Q * 2 ^ (b + r) := Nat.le_mul_of_pos_left _ hQ
  have hmax : spectra.length ≤ Usize.max := by scalar_tac
  have hmaxT : spectraT.length ≤ Usize.max := by scalar_tac
  have htr1 : trigLen (2 * 2 ^ b) ≤ trig.length := (trigLen_mono (by omega)).trans htr
  unfold set_filter_two_stage_f32
  step with partitions_spec as ⟨ratio, hratio⟩
  have hsl : (Slice.len spectra).val = 2 ^ r * (2 * block.val) := by rw [hB]; simpa using hsp
  obtain ⟨-, -, hrv⟩ := hratio.resolve_right fun h =>
    h.2 ⟨⟨b, by omega, hB⟩, _, by positivity, hsl⟩
  obtain hrv : ratio.val = 2 ^ r := by
    rw [hsl] at hrv
    exact (Nat.eq_of_mul_eq_mul_right (by omega) hrv).symm
  rw [ite_eq_right (by scalar_tac)]
  have m1 : ratio.val * block.val ≤ Usize.max := by rw [hrv, hB, hL]; omega
  step as ⟨long, hlong⟩
  rw [hrv, hB, hL] at hlong
  step with partitions_spec as ⟨tail, htail⟩
  have hslT : (Slice.len spectraT).val = Q * (2 * long.val) := by rw [hlong]; simpa using hspT
  obtain ⟨-, -, htv⟩ := htail.resolve_right fun h => h.2 ⟨⟨b + r, hbr, hlong⟩, _, hQ, hslT⟩
  obtain htv : tail.val = Q := by
    rw [hslT] at htv
    exact (Nat.eq_of_mul_eq_mul_right (by omega) htv).symm
  rw [ite_eq_right (by intro h; rw [h] at htv; simp at htv; omega)]
  step as ⟨k, hk⟩
  rw [ite_eq_right (by simp; scalar_tac)]
  step as ⟨kT, hkT⟩
  rw [ite_eq_right (by simp; scalar_tac), ite_eq_right (by scalar_tac)]
  step with trig_len_eq as ⟨t, ht⟩
  rw [hkT, hlong] at ht
  rw [ite_eq_right (by scalar_tac)]
  -- The filter's two parts.
  have hsplit : (if Slice.len h < long then ok (Slice.len h) else ok long) ⦃ s =>
      s.val ≤ h.length ∧ s.val ≤ 2 ^ (b + r) ∧ (s.val < 2 ^ (b + r) → s.val = h.length) ⦄ := by
    split <;> rw [WP.spec_ok] <;> refine ⟨?_, ?_, ?_⟩ <;> scalar_tac
  step with hsplit as ⟨s, hs1, hs2, hs3⟩
  step as ⟨rest, hrest⟩
  have m2 : tail.val * long.val ≤ Usize.max := by rw [htv, hlong]; omega
  step as ⟨room, hroom⟩
  rw [htv, hlong] at hroom
  rw [ite_eq_right (by simp only [Slice.len_val] at hrest; scalar_tac)]
  step with index_range_spec as ⟨h1, h1l, h1v⟩
  step with set_filter_f32_eq (b := b) (P := 2 ^ r) as
    ⟨d, spectra', time', scratch1, hd1, hl1, hl2, hl3, hv1⟩
  step with index_range_spec as ⟨h2, h2l, h2v⟩
  step with set_filter_f32_eq (b := b + r) (P := Q) as
    ⟨d', spectraT', timeT', scratch2, hd2, hl4, hl5, hl6, hv2⟩
  -- The slices are the two parts.
  have p1 : padded complex.zero_f32 h1.val =
      headPart complex.zero_f32 (2 ^ (b + r)) (padded complex.zero_f32 h.val) := by
    have hl : h1.val.length = s.val := by simpa using h1l
    funext m
    simp only [padded, headPart, hl]
    by_cases c : m < s.val
    · rw [ite_eq_left c, h1v m (by omega), Nat.zero_add, ite_eq_left (by omega),
        ite_eq_left (by simp only [Slice.length] at hs1; omega)]
    · rw [ite_eq_right c]
      split_ifs with c1 c2
      · simp only [Slice.length] at hs3; omega
      · rfl
      · rfl
  have p2 : padded complex.zero_f32 h2.val =
      tailPart (2 ^ (b + r)) (padded complex.zero_f32 h.val) := by
    have hl : h2.val.length = h.val.length - s.val := by simpa using h2l
    funext m
    simp only [padded, tailPart, hl]
    simp only [Slice.length] at hs1 hs3
    by_cases c : m < h.val.length - s.val
    · have e : s.val = 2 ^ (b + r) := by omega
      rw [ite_eq_left c, h2v m (by simpa using c), ite_eq_left (by omega), e]
    · rw [ite_eq_right c, ite_eq_right (by omega)]
  rw [p1] at hv1
  rw [p2] at hv2
  exact ⟨hl1, hl4, hl2, hl5, by omega, hv1, hv2⟩

/-- `set_filter_two_stage_f32` returns `false` and writes nothing when a size is not valid. -/
theorem set_filter_two_stage_f32_invalid (h spectra spectraT time timeT scratch trig :
    Slice Float32) (block : Std.Usize) (hv : ¬ ValidTwoStageFilter h.length block.val spectra.length
      spectraT.length time.length timeT.length scratch.length trig.length) :
    set_filter_two_stage_f32 h block spectra spectraT time timeT scratch trig =
      ok (false, spectra, spectraT, time, timeT, scratch) := by
  unfold set_filter_two_stage_f32
  obtain ⟨R, hR, hRv⟩ := delay.exists_ok_of_spec (partitions_spec block (Slice.len spectra))
  simp only [hR, bind_ok]
  by_cases h0 : R.val < 2
  · rw [ite_eq_left (by scalar_tac)]
  rw [ite_eq_right (by scalar_tac)]
  obtain ⟨-, hB, hsp⟩ := hRv.resolve_right fun h => by omega
  have hB0 := hB.pos
  have hsp' : spectra.length = R.val * (2 * block.val) := by simpa using hsp
  have e1 : R.val * (2 * block.val) = 2 * (R.val * block.val) := by ring
  have hBL : 2 * block.val ≤ R.val * block.val := Nat.mul_le_mul_right _ (by omega)
  have hmax : spectra.length ≤ Usize.max := by scalar_tac
  have hmaxT : spectraT.length ≤ Usize.max := by scalar_tac
  obtain ⟨L, hL, hLv⟩ := delay.exists_ok_of_spec
    (Std.Usize.mul_spec (x := R) (y := block) (by omega))
  replace hLv : L.val = R.val * block.val := hLv
  simp only [hL, bind_ok]
  obtain ⟨Q, hQ, hQv⟩ := delay.exists_ok_of_spec (partitions_spec L (Slice.len spectraT))
  simp only [hQ, bind_ok]
  by_cases h1 : Q = 0#usize
  · rw [ite_eq_left h1]
  rw [ite_eq_right h1]
  obtain ⟨hQ0, hLb, hspT⟩ := hQv.resolve_right fun h => h1 (by scalar_tac)
  have hspT' : spectraT.length = Q.val * (2 * L.val) := by simpa using hspT
  have e2 : Q.val * (2 * L.val) = 2 * (Q.val * L.val) := by ring
  have hLQ : L.val ≤ Q.val * L.val := Nat.le_mul_of_pos_left _ hQ0
  obtain ⟨k, hk, hkv⟩ := delay.exists_ok_of_spec
    (Std.Usize.mul_spec (x := 2#usize) (y := block) (by scalar_tac))
  replace hkv : k.val = 2 * block.val := hkv
  simp only [hk, bind_ok]
  by_cases h2 : time.length = 2 * block.val
  swap
  · rw [ite_eq_left (by simp; scalar_tac)]
  rw [ite_eq_right (by simp; scalar_tac)]
  obtain ⟨kT, hkT, hkTv⟩ := delay.exists_ok_of_spec
    (Std.Usize.mul_spec (x := 2#usize) (y := L) (by scalar_tac))
  replace hkTv : kT.val = 2 * L.val := hkTv
  simp only [hkT, bind_ok]
  by_cases h3 : timeT.length = 2 * L.val
  swap
  · rw [ite_eq_left (by simp; scalar_tac)]
  rw [ite_eq_right (by simp; scalar_tac)]
  by_cases h4 : 2 * L.val ≤ scratch.length
  swap
  · rw [ite_eq_left (by scalar_tac)]
  rw [ite_eq_right (by scalar_tac)]
  obtain ⟨t, ht, htv⟩ := delay.exists_ok_of_spec (trig_len_eq kT)
  rw [hkTv] at htv
  simp only [ht, bind_ok]
  by_cases h5 : trigLen (2 * L.val) ≤ trig.length
  swap
  · rw [ite_eq_left (by scalar_tac)]
  rw [ite_eq_right (by scalar_tac)]
  obtain ⟨s, hs, hsv⟩ : ∃ s, (if Slice.len h < L then ok (Slice.len h) else ok L) = ok s ∧
      s.val = min h.length L.val := by
    by_cases c : Slice.len h < L
    · exact ⟨_, ite_eq_left c, by scalar_tac⟩
    · exact ⟨_, ite_eq_right c, by scalar_tac⟩
  simp only [hs, bind_ok]
  obtain ⟨d, hd, hdv⟩ := delay.exists_ok_of_spec
    (Std.Usize.sub_spec (x := Slice.len h) (y := s) (by scalar_tac))
  obtain ⟨m, hm, hmv⟩ := delay.exists_ok_of_spec
    (Std.Usize.mul_spec (x := Q) (y := L) (by omega))
  replace hmv : m.val = Q.val * L.val := hmv
  simp only [hd, hm, bind_ok]
  rw [ite_eq_left]
  by_contra c
  refine hv ⟨R.val, Q.val, by omega, hQ0, hB, by rw [← hLv]; exact hLb, hsp', ?_, ?_, h2, ?_, ?_,
      ?_⟩
  all_goals rw [← hLv]
  · exact hspT'
  · scalar_tac
  · exact h3
  · exact h4
  · exact h5

/-- **`set_filter_two_stage_f32` never fails**, for any arguments. -/
theorem set_filter_two_stage_f32_ok (h spectra spectraT time timeT scratch trig : Slice Float32)
    (block : Std.Usize) :
    ∃ s, set_filter_two_stage_f32 h block spectra spectraT time timeT scratch trig = ok s := by
  by_cases hv : ValidTwoStageFilter h.length block.val spectra.length spectraT.length time.length
      timeT.length scratch.length trig.length
  · obtain ⟨b, r, Q, hr, hbr, hQ, hB, h1, h2, h3, h4, h5, h6, h7⟩ := hv.exists_pow
    obtain ⟨s, hs, _⟩ := delay.exists_ok_of_spec (set_filter_two_stage_f32_eq h spectra spectraT
      time timeT scratch trig block b r Q hr hbr hQ hB h1 h2 h3 h4 h5 h6 h7)
    exact ⟨s, hs⟩
  · exact ⟨_, set_filter_two_stage_f32_invalid _ _ _ _ _ _ _ _ hv⟩

/-- **`reset_two_stage_f32` never fails**, for any slices: it sets every element of the buffers to
`0`, and `slot`, `slot_tail` and `call` to `0`. -/
theorem reset_two_stage_f32_eq (input fdl collect inputT fdlT : Slice Float32)
    (slot slotT call : Std.Usize) :
    reset_two_stage_f32 input fdl slot collect inputT fdlT slotT call
      ⦃ input' fdl' slot' collect' inputT' fdlT' slotT' call' =>
        input'.val = List.replicate input.length complex.zero_f32 ∧
        fdl'.val = List.replicate fdl.length complex.zero_f32 ∧ slot'.val = 0 ∧
        collect'.val = List.replicate collect.length complex.zero_f32 ∧
        inputT'.val = List.replicate inputT.length complex.zero_f32 ∧
        fdlT'.val = List.replicate fdlT.length complex.zero_f32 ∧ slotT'.val = 0 ∧
        call'.val = 0 ⦄ := by
  unfold reset_two_stage_f32
  step with reset_f32_eq as ⟨i, f, s, hi, hf, hs⟩
  step with clear_f32_spec as ⟨c, hc⟩
  step with reset_f32_eq as ⟨iT, fT, sT, hiT, hfT, hsT⟩
  exact ⟨hi, hf, hs, hc, hiT, hfT, hsT, rfl⟩

/-- **`reset_two_stage_f32` never fails**, for any arguments. -/
theorem reset_two_stage_f32_ok (input fdl collect inputT fdlT : Slice Float32)
    (slot slotT call : Std.Usize) :
    ∃ r, reset_two_stage_f32 input fdl slot collect inputT fdlT slotT call = ok r := by
  obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec
    (reset_two_stage_f32_eq input fdl collect inputT fdlT slot slotT call)
  exact ⟨r, hr⟩

/-! ## One block -/

/-- **One block**, in binary32. For valid sizes (`ValidTwoStage`) with `R` short partitions,
`process_two_stage_f32` never fails and returns `true`. With `B` the length of `audio` and
`r = call mod R`: when `r = 0`, `process_f32` runs the second stage in place on `collect`, whose
outputs are `y_tail`; otherwise `y_tail` is `collect`, and the second stage's state is unchanged.
Then `y` is the output of `process_f32` for the first stage; output sample `i` is
`y[i] + y_tail[r·B + i]`; `collect` becomes `y_tail` with the block in place of its samples
`r·B, …, r·B + B - 1`; and `call` becomes `(r + 1) mod R`. -/
theorem process_two_stage_f32_eq (audio spectra spectraT input fdl collect inputT fdlT acc time
    accT timeT scratch trig : Slice Float32) (slot slotT call : Std.Usize) (R : ℕ)
    (hv : ValidTwoStage audio.length spectra.length spectraT.length input.length fdl.length
      collect.length inputT.length fdlT.length acc.length time.length accT.length timeT.length
      scratch.length trig.length) (hR : fdl.length = R * (2 * audio.length)) :
    process_two_stage_f32 audio spectra spectraT input fdl slot collect inputT fdlT slotT call acc
      time accT timeT scratch trig
      ⦃ done audio' input' fdl' slot' collect' inputT' fdlT' slotT' call' acc' time' accT' timeT'
          scratch' => done = true ∧ call'.val = (call.val % R + 1) % R ∧
        ∃ y y_tail scratch1 : Slice Float32,
          (call.val % R = 0 → process_f32 collect spectraT inputT fdlT slotT accT timeT scratch
            trig = ok (true, y_tail, inputT', fdlT', slotT', accT', timeT', scratch1)) ∧
          (call.val % R ≠ 0 → y_tail = collect ∧ inputT' = inputT ∧ fdlT' = fdlT ∧
            slotT' = slotT ∧ accT' = accT ∧ timeT' = timeT ∧ scratch1 = scratch) ∧
          process_f32 audio spectra input fdl slot acc time scratch1 trig =
            ok (true, y, input', fdl', slot', acc', time', scratch') ∧
          audio'.val = (List.range audio.length).map (fun i =>
            vals y.val i + vals y_tail.val (call.val % R * audio.length + i)) ∧
          collect'.val = (List.range collect.length).map (fun k =>
            if call.val % R * audio.length ≤ k ∧ k < call.val % R * audio.length + audio.length
            then vals audio.val (k - call.val % R * audio.length) else vals y_tail.val k) ⦄ := by
  have hv0 := hv
  obtain ⟨b, r, Q, hr, hbr, hQ, hB, hf, hc, hfT⟩ := hv0.exists_pow
  obtain ⟨hv1, -, hv2⟩ := hv
  have hB0 : 0 < 2 ^ b := by positivity
  obtain rfl : R = 2 ^ r := by
    rw [hf, hB] at hR
    exact (Nat.eq_of_mul_eq_mul_right (by omega) hR).symm
  have hr0 := Nat.mod_lt call.val (show 0 < 2 ^ r by positivity)
  have hL : 2 ^ (b + r) = 2 ^ r * 2 ^ b := by rw [pow_add, Nat.mul_comm]
  have room : call.val % 2 ^ r * 2 ^ b + 2 ^ b ≤ 2 ^ (b + r) := by
    rw [hL, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr0
  obtain ⟨-, -, hsp, hin, hac, hti, hsc, htr⟩ := hv1
  obtain ⟨-, -, hspT, hinT, hacT, htiT, hscT, htrT⟩ := hv2
  rw [hB] at hin hac hti hsc htr
  rw [hc] at hinT hacT htiT hscT htrT
  have hcmax : collect.length ≤ Usize.max := by scalar_tac
  -- The ratio and the call's place among the `R`.
  obtain ⟨ratio, e1, hratio⟩ := delay.exists_ok_of_spec (two_stage_ratio_spec (Slice.len audio)
    (Slice.len spectra) (Slice.len spectraT) (Slice.len input) (Slice.len fdl) (Slice.len collect)
    (Slice.len inputT) (Slice.len fdlT) (Slice.len acc) (Slice.len time) (Slice.len accT)
    (Slice.len timeT) (Slice.len scratch) (Slice.len trig))
  obtain ⟨hr2, hrf, -, -⟩ := hratio.resolve_right fun h => h.2 (by simpa using hv0)
  have hrv : ratio.val = 2 ^ r := by
    have h2 : fdl.length = ratio.val * (2 * audio.length) := by simpa using hrf
    rw [hf, hB] at h2
    exact (Nat.eq_of_mul_eq_mul_right (by omega) h2).symm
  have hr1 : 2 ≤ 2 ^ r := by omega
  obtain ⟨m, e2, hm⟩ := delay.exists_ok_of_spec
    (Std.Usize.rem_spec (x := call) (y := ratio) (by omega))
  replace hm : m.val = call.val % 2 ^ r := by rw [← hrv]; exact hm
  -- The second stage.
  obtain ⟨⟨y_tail, inT, fT, sT, aT, tT, sc⟩, e3, hyl, hscl, hT0, hT1⟩ :
      ∃ s : Slice Float32 × Slice Float32 × Slice Float32 × Std.Usize × Slice Float32 ×
          Slice Float32 × Slice Float32,
        (if m = 0#usize then (do
          let (_, a) ← process_f32 collect spectraT inputT fdlT slotT accT timeT scratch trig
          ok a) else ok (collect, inputT, fdlT, slotT, accT, timeT, scratch)) = ok s ∧
        s.1.length = collect.length ∧ s.2.2.2.2.2.2.length = scratch.length ∧
        (call.val % 2 ^ r = 0 → process_f32 collect spectraT inputT fdlT slotT accT timeT scratch
            trig = ok (true, s)) ∧
        (call.val % 2 ^ r ≠ 0 → s = (collect, inputT, fdlT, slotT, accT, timeT, scratch)) := by
    by_cases h0 : m = 0#usize
    · have h0' : call.val % 2 ^ r = 0 := by rw [← hm, h0]; rfl
      obtain ⟨⟨d, s⟩, e, hd, -, -, -, ho, -, -, hs⟩ := delay.exists_ok_of_spec
        (process_f32_eq collect spectraT inputT fdlT accT timeT scratch trig slotT (b + r) Q hbr hQ
          hc hfT hspT hinT hacT htiT hscT htrT)
      obtain rfl : d = true := hd
      refine ⟨s, ?_, ?_, hs, fun _ => e, fun h => absurd h0' h⟩
      · rw [ite_eq_left h0, e]; simp only [bind_ok, uncurry_apply_pair]
      · have := congrArg List.length ho
        simp only [List.length_map, List.length_range] at this
        exact this.trans hc.symm
    · refine ⟨_, ite_eq_right h0, rfl, rfl, fun h => absurd ?_ h0, fun _ => rfl⟩
      scalar_tac
  simp only at hyl hscl
  -- The first stage, step by step.
  obtain ⟨input', e4, hil, hi⟩ := delay.exists_ok_of_spec (push_block_f32_spec input audio
    (by rw [hin, hB]))
  obtain ⟨st, e5, hst⟩ := delay.exists_ok_of_spec
    (Std.Usize.mul_spec (x := m) (y := Slice.len audio) (by simp [hm, hB]; omega))
  replace hst : st.val = call.val % 2 ^ r * audio.length := by rw [← hm]; simpa using hst
  obtain ⟨⟨a1, c1⟩, e6, ha1l, hc1l, ha1, hc1⟩ := delay.exists_ok_of_spec
    (swap_block_f32_spec audio y_tail st (by rw [hst, hyl, hc, hB]; exact room))
  obtain ⟨s, e7, hs⟩ := delay.exists_ok_of_spec (previous_slot_spec slot ratio (by omega))
  have hsP : s.val < 2 ^ r := by rw [hs, hrv]; exact prevSlot_lt _ (by omega)
  obtain ⟨⟨fdl', sc1⟩, e8, hfl, hsl1, -⟩ := delay.exists_ok_of_spec
    (store_spectrum_f32_spec fdl input' sc trig s b (2 ^ r) (by omega) hsP hf (by omega)
      (by omega) htr)
  obtain ⟨⟨acc', time', sc2⟩, e9, hal, htl, hsl, -⟩ := delay.exists_ok_of_spec
    (apply_filter_f32_spec acc time fdl' spectra sc1 trig s ratio b (by omega) (by omega)
      (by omega) (by rw [hfl, hf, hrv]) (by omega) hac hti (by omega) htr)
  obtain ⟨a2, e10, ha2l, ha2⟩ := delay.exists_ok_of_spec (add_output_f32_spec a1 time' (by omega))
  obtain ⟨y, e11, hyl', hy⟩ := delay.exists_ok_of_spec (copy_output_f32_spec audio time' (by omega))
  obtain ⟨m1, e12, hm1⟩ := delay.exists_ok_of_spec
    (Std.Usize.add_spec (x := m) (y := 1#usize) (by scalar_tac))
  obtain ⟨m2, e13, hm2⟩ := delay.exists_ok_of_spec
    (Std.Usize.rem_spec (x := m1) (y := ratio) (by omega))
  -- The same steps in the uniform method.
  obtain ⟨parts, e14, hparts⟩ := delay.exists_ok_of_spec (stream_partitions_spec (Slice.len audio)
    (Slice.len spectra) (Slice.len input) (Slice.len fdl) (Slice.len acc) (Slice.len time)
    (Slice.len sc) (Slice.len trig))
  obtain ⟨-, hpf, -⟩ := hparts.resolve_right fun h => h.2 (by
    simp only [Slice.len_val]
    exact ⟨⟨b, by omega, hB⟩, ⟨_, by omega, hR⟩, hsp, by omega, by omega, by omega, by omega,
      by rw [hB]; exact htr⟩)
  obtain rfl : parts = ratio := by
    have h2 : fdl.length = parts.val * (2 * audio.length) := by simpa using hpf
    rw [hf, hB] at h2
    exact UScalar.eq_of_val_eq (hrv.trans (Nat.eq_of_mul_eq_mul_right (by omega) h2)).symm
  have hne : ¬ parts = 0#usize := by intro h; rw [h] at hr2; simp at hr2
  have uni : process_f32 audio spectra input fdl slot acc time sc trig =
      ok (true, y, input', fdl', s, acc', time', sc2) := by
    unfold process_f32
    simp only [e14, bind_ok, uncurry_apply_pair, ite_eq_right hne, e4, e7, e8, e9, e11]
  have run : process_two_stage_f32 audio spectra spectraT input fdl slot collect inputT fdlT slotT
      call acc time accT timeT scratch trig =
      ok (true, a2, input', fdl', s, c1, inT, fT, sT, m2, acc', time', aT, tT, sc2) := by
    unfold process_two_stage_f32
    by_cases h0 : m = 0#usize
    · have h0' : call.val % 2 ^ r = 0 := by rw [← hm, h0]; rfl
      simp only [e1, bind_ok, uncurry_apply_pair, ite_eq_right hne, e2, ite_eq_left h0, hT0 h0',
        e4, e5, e6, e7, e8, e9, e10, e12, e13]
    · have h0' : call.val % 2 ^ r ≠ 0 := by intro h; apply h0; scalar_tac
      have h1 := hT1 h0'
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h1
      simp only [e1, bind_ok, uncurry_apply_pair, ite_eq_right hne, e2, ite_eq_right h0, e4, e5,
        e6, e7, e8, e9, e10, e12, e13]
  rw [run, WP.spec_ok]
  rw [hst] at ha1 hc1
  refine ⟨rfl, ?_, y, y_tail, sc, hT0, fun h => ?_, uni, ?_, ?_⟩
  · rw [hm2, hrv, hm1, hm]; rfl
  · have h1 := hT1 h
    simp only [Prod.mk.injEq] at h1
    exact h1
  · refine eq_map_range (by simp only [Slice.length] at *; omega) fun i hi => ?_
    rw [ha2 i (by omega), hy i hi, ha1l, ha1 i hi]
  · exact eq_map_range (by simp only [Slice.length] at *; omega) fun k _ => hc1 k

/-- `process_two_stage_f32` returns `false` and writes nothing when a size is not valid. -/
theorem process_two_stage_f32_invalid (audio spectra spectraT input fdl collect inputT fdlT acc
    time accT timeT scratch trig : Slice Float32) (slot slotT call : Std.Usize)
    (h : ¬ ValidTwoStage audio.length spectra.length spectraT.length input.length fdl.length
      collect.length inputT.length fdlT.length acc.length time.length accT.length timeT.length
      scratch.length trig.length) :
    process_two_stage_f32 audio spectra spectraT input fdl slot collect inputT fdlT slotT call acc
      time accT timeT scratch trig = ok (false, audio, input, fdl, slot, collect, inputT, fdlT,
        slotT, call, acc, time, accT, timeT, scratch) := by
  unfold process_two_stage_f32
  obtain ⟨R, hR, hRv⟩ := delay.exists_ok_of_spec (two_stage_ratio_spec (Slice.len audio)
    (Slice.len spectra) (Slice.len spectraT) (Slice.len input) (Slice.len fdl) (Slice.len collect)
    (Slice.len inputT) (Slice.len fdlT) (Slice.len acc) (Slice.len time) (Slice.len accT)
    (Slice.len timeT) (Slice.len scratch) (Slice.len trig))
  have h0 : R = 0#usize := by
    rcases hRv with h1 | h1
    · exact absurd (by simpa using h1.2.2.2) h
    · scalar_tac
  simp only [hR, bind_ok, h0, ↓reduceIte]

/-- **`process_two_stage_f32` never fails**, for any arguments. -/
theorem process_two_stage_f32_ok (audio spectra spectraT input fdl collect inputT fdlT acc time
    accT timeT scratch trig : Slice Float32) (slot slotT call : Std.Usize) :
    ∃ s, process_two_stage_f32 audio spectra spectraT input fdl slot collect inputT fdlT slotT call
      acc time accT timeT scratch trig = ok s := by
  by_cases h : ValidTwoStage audio.length spectra.length spectraT.length input.length fdl.length
      collect.length inputT.length fdlT.length acc.length time.length accT.length timeT.length
      scratch.length trig.length
  · obtain ⟨R, -, hR, -⟩ := h.2.1
    obtain ⟨s, hs, _⟩ := delay.exists_ok_of_spec (process_two_stage_f32_eq audio spectra spectraT
      input fdl collect inputT fdlT acc time accT timeT scratch trig slot slotT call R h hR)
    exact ⟨s, hs⟩
  · exact ⟨_, process_two_stage_f32_invalid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩

/-! ## Block after block -/

/-- Sample `k` of the output of the second stage's run `q`, for the whole input `x`: long blocks of
`L = 2^c` samples, `Q` partitions, the spectra `spectra_tail` of the filter's tail, and the input
delayed by `L` samples. -/
def tailOut_f32 (trig spectraT : Slice Float32) (c Q : ℕ) (x : ℕ → Float32) (q k : ℕ) : Float32 :=
  filterOut (inv_f32 trig c) mulRe mulIm (2 ^ c) Q
    (pastSpectrum (fwd_f32 trig c) complex.zero_f32 (2 ^ c) (delayed complex.zero_f32 (2 ^ c) x) q)
    (partitionSpectrum (2 * 2 ^ c) (vals spectraT.val)) k

/-- **A stream of blocks in two stages**, in binary32: call `process_two_stage_f32` for `n` blocks
of `B = 2^b` samples, `R = 2^r` and `L = R·B`, with one filter, each time with the state the call
before left, starting from `reset_two_stage_f32`. If every call returns `true`, then before each
call `j`, and after the last: `call` is `j mod R`; the first stage's state is `StateAfter` for `j`
calls; the second stage's is `StateAfter` for `⌈j/R⌉` runs on the input delayed by `L` samples; and
`collect` holds `collectAt`. And sample `i` of the output of call `j` is the first stage's
`filterOut` plus sample `(j mod R)·B + i` of the second stage's run `j / R`. -/
theorem process_two_stage_f32_calls (b r Q n : ℕ) (hQ : 0 < Q)
    (trig spectra spectraT : Slice Float32)
    (audio out input fdl collect inputT fdlT acc time accT timeT scratch acc' time' accT' timeT'
      scratch' : ℕ → Slice Float32) (slot slotT call : ℕ → Std.Usize)
    (input₀ fdl₀ collect₀ inputT₀ fdlT₀ : Slice Float32) (slot₀ slotT₀ call₀ : Std.Usize)
    (ha : ∀ j < n, (audio j).length = 2 ^ b) (hin : input₀.length = 2 * 2 ^ b)
    (hf : fdl₀.length = 2 ^ r * (2 * 2 ^ b)) (hc : collect₀.length = 2 ^ (b + r))
    (hinT : inputT₀.length = 2 * 2 ^ (b + r)) (hfT : fdlT₀.length = Q * (2 * 2 ^ (b + r)))
    (h0 : reset_two_stage_f32 input₀ fdl₀ slot₀ collect₀ inputT₀ fdlT₀ slotT₀ call₀ =
      ok (input 0, fdl 0, slot 0, collect 0, inputT 0, fdlT 0, slotT 0, call 0))
    (hcall : ∀ j < n, process_two_stage_f32 (audio j) spectra spectraT (input j) (fdl j) (slot j)
      (collect j) (inputT j) (fdlT j) (slotT j) (call j) (acc j) (time j) (accT j) (timeT j)
      (scratch j) trig = ok (true, out j, input (j + 1), fdl (j + 1), slot (j + 1),
        collect (j + 1), inputT (j + 1), fdlT (j + 1), slotT (j + 1), call (j + 1), acc' j, time' j,
        accT' j, timeT' j, scratch' j)) :
    let x : ℕ → Float32 := fun t => vals (audio (t / 2 ^ b)).val (t % 2 ^ b)
    (∀ j ≤ n, (call j).val = j % 2 ^ r ∧
      StateAfter (fwd_f32 trig b) complex.zero_f32 (2 ^ b) (2 ^ r) x j (vals (input j).val)
        (vals (fdl j).val) (slot j).val ∧
      StateAfter (fwd_f32 trig (b + r)) complex.zero_f32 (2 ^ (b + r)) Q
        (delayed complex.zero_f32 (2 ^ (b + r)) x) (tailRuns (2 ^ r) j) (vals (inputT j).val)
        (vals (fdlT j).val) (slotT j).val ∧
      ∀ k < 2 ^ (b + r), vals (collect j).val k = collectAt complex.zero_f32 (2 ^ b) (2 ^ r) x
        (tailOut_f32 trig spectraT (b + r) Q x) j k) ∧
    ∀ j < n, (out j).val = (List.range (2 ^ b)).map (fun i =>
      filterOut (inv_f32 trig b) mulRe mulIm (2 ^ b) (2 ^ r)
        (pastSpectrum (fwd_f32 trig b) complex.zero_f32 (2 ^ b) x j)
        (partitionSpectrum (2 * 2 ^ b) (vals spectra.val)) i +
      tailOut_f32 trig spectraT (b + r) Q x (j / 2 ^ r) (j % 2 ^ r * 2 ^ b + i)) := by
  intro x
  have hB : 0 < 2 ^ b := by positivity
  have hR : 0 < 2 ^ r := by positivity
  have hL : 2 ^ (b + r) = 2 ^ r * 2 ^ b := by rw [pow_add, Nat.mul_comm]
  have hax : ∀ j, ∀ i < 2 ^ b, vals (audio j).val i = x (j * 2 ^ b + i) := by
    intro j i hi
    change _ = vals (audio ((j * 2 ^ b + i) / 2 ^ b)).val ((j * 2 ^ b + i) % 2 ^ b)
    rw [Nat.mul_comm j, Nat.mul_add_div hB, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi]
  clear_value x
  have get : ∀ (l : Slice Float32) (m : ℕ) (g : ℕ → Float32), l.val = (List.range m).map g →
      l.length = m ∧ ∀ i < m, vals l.val i = g i := fun l m g hl => by
    have h1 : l.val.length = m := by rw [hl]; simp
    refine ⟨h1, fun i hi => ?_⟩
    rw [vals_eq _ _ (by omega)]
    simp only [hl, List.getElem_map, List.getElem_range]
  set Y := tailOut_f32 trig spectraT (b + r) Q x with hY
  let Inv : ℕ → Prop := fun j => ((input j).length = 2 * 2 ^ b ∧
    (fdl j).length = 2 ^ r * (2 * 2 ^ b) ∧ (collect j).length = 2 ^ (b + r) ∧
    (inputT j).length = 2 * 2 ^ (b + r) ∧ (fdlT j).length = Q * (2 * 2 ^ (b + r))) ∧
    (call j).val = j % 2 ^ r ∧
      StateAfter (fwd_f32 trig b) complex.zero_f32 (2 ^ b) (2 ^ r) x j (vals (input j).val)
        (vals (fdl j).val) (slot j).val ∧
      StateAfter (fwd_f32 trig (b + r)) complex.zero_f32 (2 ^ (b + r)) Q
        (delayed complex.zero_f32 (2 ^ (b + r)) x) (tailRuns (2 ^ r) j) (vals (inputT j).val)
        (vals (fdlT j).val) (slotT j).val ∧
      ∀ k < 2 ^ (b + r), vals (collect j).val k =
        collectAt complex.zero_f32 (2 ^ b) (2 ^ r) x Y j k
  -- One call, from the state before it.
  have one : ∀ j < n, Inv j → Inv (j + 1) ∧ (out j).val = (List.range (2 ^ b)).map (fun i =>
      filterOut (inv_f32 trig b) mulRe mulIm (2 ^ b) (2 ^ r)
        (pastSpectrum (fwd_f32 trig b) complex.zero_f32 (2 ^ b) x j)
        (partitionSpectrum (2 * 2 ^ b) (vals spectra.val)) i +
      Y (j / 2 ^ r) (j % 2 ^ r * 2 ^ b + i)) := by
    rintro j hj ⟨⟨l1, l2, l3, l4, l5⟩, hcj, st1, st2, hco⟩
    have hcl := hcall j hj
    have hv : ValidTwoStage (audio j).length spectra.length spectraT.length (input j).length
        (fdl j).length (collect j).length (inputT j).length (fdlT j).length (acc j).length
        (time j).length (accT j).length (timeT j).length (scratch j).length trig.length := by
      by_contra h
      rw [process_two_stage_f32_invalid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h] at hcl
      simp at hcl
    have hs := process_two_stage_f32_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (slot j) (slotT j) (call j)
      (2 ^ r) hv (by rw [l2, ha j hj])
    rw [hcl, WP.spec_ok] at hs
    obtain ⟨-, hc1, y, y_tail, sc1, hT0, hT1, hu, ho, hc2⟩ := hs
    rw [hcj, Nat.mod_mod] at hc1 hT0 hT1 ho hc2
    rw [ha j hj] at ho hc2
    rw [l3] at hc2
    obtain ⟨⟨m1, m2, st1'⟩, hy⟩ := process_f32_step b (2 ^ r) j hR trig x (ha j hj) (hax j) l1 l2
      st1 hu
    obtain ⟨hr0, hr1⟩ := tailRuns_succ hR j
    -- The second stage, run or not.
    obtain ⟨⟨m4, m5, st2'⟩, hyT⟩ : ((inputT (j + 1)).length = 2 * 2 ^ (b + r) ∧
        (fdlT (j + 1)).length = Q * (2 * 2 ^ (b + r)) ∧
        StateAfter (fwd_f32 trig (b + r)) complex.zero_f32 (2 ^ (b + r)) Q
          (delayed complex.zero_f32 (2 ^ (b + r)) x) (tailRuns (2 ^ r) (j + 1))
          (vals (inputT (j + 1)).val) (vals (fdlT (j + 1)).val) (slotT (j + 1)).val) ∧
        ∀ k < 2 ^ r * 2 ^ b, vals y_tail.val k = if j % 2 ^ r = 0 then Y (j / 2 ^ r) k
          else collectAt complex.zero_f32 (2 ^ b) (2 ^ r) x Y j k := by
      by_cases h : j % 2 ^ r = 0
      · rw [(hr0 h).1] at st2
        rw [(hr0 h).2]
        obtain ⟨s1, s2⟩ := process_f32_step (b + r) Q (j / 2 ^ r) hQ trig
          (delayed complex.zero_f32 (2 ^ (b + r)) x) l3
          (fun i hi => by rw [hco i hi, collectAt_zero _ _ _ _ h, hL]) l4 l5 st2 (hT0 h)
        refine ⟨s1, fun k hk => ?_⟩
        rw [ite_eq_left h, (get _ _ _ s2).2 k (by omega)]
        rfl
      · obtain ⟨e1, e2, e3, e4, -⟩ := hT1 h
        rw [(hr1 h).1] at st2
        rw [(hr1 h).2, e1, e2, e3, e4]
        exact ⟨⟨l4, l5, st2⟩, fun k hk => by rw [ite_eq_right h, hco k (by omega)]⟩
    obtain ⟨hout, hnew⟩ := collectAt_step complex.zero_f32 hR x Y j (vals y_tail.val)
      (vals (audio j).val) hyT (hax j)
    obtain ⟨m3, hcv⟩ := get _ _ _ hc2
    refine ⟨⟨⟨m1, m2, m3, m4, m5⟩, ?_, st1', st2', fun k hk => ?_⟩, ?_⟩
    · rw [hc1, Nat.mod_add_mod]
    · rw [hcv k hk]
      exact hnew k (by omega)
    · rw [ho]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.mp hi
      rw [(get _ _ _ hy).2 i hi, hout i hi]
  have hz := reset_two_stage_f32_eq input₀ fdl₀ collect₀ inputT₀ fdlT₀ slot₀ slotT₀ call₀
  rw [h0, WP.spec_ok] at hz
  obtain ⟨z1, z2, -, z4, z5, z6, -, z8⟩ := hz
  have all : ∀ j ≤ n, Inv j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hin] at z1
      rw [hf] at z2
      rw [hc] at z4
      rw [hinT] at z5
      rw [hfT] at z6
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by rw [z8, Nat.zero_mod], ?_, ?_, fun k hk => ?_⟩
      · simp [Slice.length, z1]
      · simp [Slice.length, z2]
      · simp [Slice.length, z4]
      · simp [Slice.length, z5]
      · simp [Slice.length, z6]
      · rw [z1, z2]
        exact stateAfter_replicate _ _ _ hR _ _
      · rw [z5, z6, tailRuns_zero hR]
        exact stateAfter_replicate _ _ _ hQ _ _
      · rw [z4, vals_eq _ _ (by simpa using hk), collectAt_zero _ _ _ _ (Nat.zero_mod _), ← hL,
          delayed, Nat.zero_div, Nat.zero_mul, Nat.zero_add, ite_eq_left hk]
        simp
    | succ j ih => exact fun hj => (one j (by omega) (ih (by omega))).1
  exact ⟨fun j hj => (all j hj).2, fun j hj => (one j hj (all j hj.le)).2⟩

/-! ## One block -/

/-- **One block**, in binary32. For valid sizes (`ValidTwoStage`) with `R` short partitions,
`process_two_stage_fma_f32` never fails and returns `true`. With `B` the length of `audio` and
`r = call mod R`: when `r = 0`, `process_fma_f32` runs the second stage in place on `collect`, whose
outputs are `y_tail`; otherwise `y_tail` is `collect`, and the second stage's state is unchanged.
Then `y` is the output of `process_fma_f32` for the first stage; output sample `i` is
`y[i] + y_tail[r·B + i]`; `collect` becomes `y_tail` with the block in place of its samples
`r·B, …, r·B + B - 1`; and `call` becomes `(r + 1) mod R`. -/
theorem process_two_stage_fma_f32_eq (audio spectra spectraT input fdl collect inputT fdlT acc time
    accT timeT scratch trig : Slice Float32) (slot slotT call : Std.Usize) (R : ℕ)
    (hv : ValidTwoStage audio.length spectra.length spectraT.length input.length fdl.length
      collect.length inputT.length fdlT.length acc.length time.length accT.length timeT.length
      scratch.length trig.length) (hR : fdl.length = R * (2 * audio.length)) :
    process_two_stage_fma_f32 audio spectra spectraT input fdl slot collect inputT fdlT slotT call
      acc time accT timeT scratch trig
      ⦃ done audio' input' fdl' slot' collect' inputT' fdlT' slotT' call' acc' time' accT' timeT'
          scratch' => done = true ∧ call'.val = (call.val % R + 1) % R ∧
        ∃ y y_tail scratch1 : Slice Float32,
          (call.val % R = 0 → process_fma_f32 collect spectraT inputT fdlT slotT accT timeT scratch
            trig = ok (true, y_tail, inputT', fdlT', slotT', accT', timeT', scratch1)) ∧
          (call.val % R ≠ 0 → y_tail = collect ∧ inputT' = inputT ∧ fdlT' = fdlT ∧
            slotT' = slotT ∧ accT' = accT ∧ timeT' = timeT ∧ scratch1 = scratch) ∧
          process_fma_f32 audio spectra input fdl slot acc time scratch1 trig =
            ok (true, y, input', fdl', slot', acc', time', scratch') ∧
          audio'.val = (List.range audio.length).map (fun i =>
            vals y.val i + vals y_tail.val (call.val % R * audio.length + i)) ∧
          collect'.val = (List.range collect.length).map (fun k =>
            if call.val % R * audio.length ≤ k ∧ k < call.val % R * audio.length + audio.length
            then vals audio.val (k - call.val % R * audio.length) else vals y_tail.val k) ⦄ := by
  have hv0 := hv
  obtain ⟨b, r, Q, hr, hbr, hQ, hB, hf, hc, hfT⟩ := hv0.exists_pow
  obtain ⟨hv1, -, hv2⟩ := hv
  have hB0 : 0 < 2 ^ b := by positivity
  obtain rfl : R = 2 ^ r := by
    rw [hf, hB] at hR
    exact (Nat.eq_of_mul_eq_mul_right (by omega) hR).symm
  have hr0 := Nat.mod_lt call.val (show 0 < 2 ^ r by positivity)
  have hL : 2 ^ (b + r) = 2 ^ r * 2 ^ b := by rw [pow_add, Nat.mul_comm]
  have room : call.val % 2 ^ r * 2 ^ b + 2 ^ b ≤ 2 ^ (b + r) := by
    rw [hL, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr0
  obtain ⟨-, -, hsp, hin, hac, hti, hsc, htr⟩ := hv1
  obtain ⟨-, -, hspT, hinT, hacT, htiT, hscT, htrT⟩ := hv2
  rw [hB] at hin hac hti hsc htr
  rw [hc] at hinT hacT htiT hscT htrT
  have hcmax : collect.length ≤ Usize.max := by scalar_tac
  -- The ratio and the call's place among the `R`.
  obtain ⟨ratio, e1, hratio⟩ := delay.exists_ok_of_spec (two_stage_ratio_spec (Slice.len audio)
    (Slice.len spectra) (Slice.len spectraT) (Slice.len input) (Slice.len fdl) (Slice.len collect)
    (Slice.len inputT) (Slice.len fdlT) (Slice.len acc) (Slice.len time) (Slice.len accT)
    (Slice.len timeT) (Slice.len scratch) (Slice.len trig))
  obtain ⟨hr2, hrf, -, -⟩ := hratio.resolve_right fun h => h.2 (by simpa using hv0)
  have hrv : ratio.val = 2 ^ r := by
    have h2 : fdl.length = ratio.val * (2 * audio.length) := by simpa using hrf
    rw [hf, hB] at h2
    exact (Nat.eq_of_mul_eq_mul_right (by omega) h2).symm
  have hr1 : 2 ≤ 2 ^ r := by omega
  obtain ⟨m, e2, hm⟩ := delay.exists_ok_of_spec
    (Std.Usize.rem_spec (x := call) (y := ratio) (by omega))
  replace hm : m.val = call.val % 2 ^ r := by rw [← hrv]; exact hm
  -- The second stage.
  obtain ⟨⟨y_tail, inT, fT, sT, aT, tT, sc⟩, e3, hyl, hscl, hT0, hT1⟩ :
      ∃ s : Slice Float32 × Slice Float32 × Slice Float32 × Std.Usize × Slice Float32 ×
          Slice Float32 × Slice Float32,
        (if m = 0#usize then (do
          let (_, a) ← process_fma_f32 collect spectraT inputT fdlT slotT accT timeT scratch trig
          ok a) else ok (collect, inputT, fdlT, slotT, accT, timeT, scratch)) = ok s ∧
        s.1.length = collect.length ∧ s.2.2.2.2.2.2.length = scratch.length ∧
        (call.val % 2 ^ r = 0 → process_fma_f32 collect spectraT inputT fdlT slotT accT timeT
            scratch trig = ok (true, s)) ∧
        (call.val % 2 ^ r ≠ 0 → s = (collect, inputT, fdlT, slotT, accT, timeT, scratch)) := by
    by_cases h0 : m = 0#usize
    · have h0' : call.val % 2 ^ r = 0 := by rw [← hm, h0]; rfl
      obtain ⟨⟨d, s⟩, e, hd, -, -, -, ho, -, -, hs⟩ := delay.exists_ok_of_spec
        (process_fma_f32_eq collect spectraT inputT fdlT accT timeT scratch trig slotT (b + r) Q hbr
          hQ hc hfT hspT hinT hacT htiT hscT htrT)
      obtain rfl : d = true := hd
      refine ⟨s, ?_, ?_, hs, fun _ => e, fun h => absurd h0' h⟩
      · rw [ite_eq_left h0, e]; simp only [bind_ok, uncurry_apply_pair]
      · have := congrArg List.length ho
        simp only [List.length_map, List.length_range] at this
        exact this.trans hc.symm
    · refine ⟨_, ite_eq_right h0, rfl, rfl, fun h => absurd ?_ h0, fun _ => rfl⟩
      scalar_tac
  simp only at hyl hscl
  -- The first stage, step by step.
  obtain ⟨input', e4, hil, hi⟩ := delay.exists_ok_of_spec (push_block_f32_spec input audio
    (by rw [hin, hB]))
  obtain ⟨st, e5, hst⟩ := delay.exists_ok_of_spec
    (Std.Usize.mul_spec (x := m) (y := Slice.len audio) (by simp [hm, hB]; omega))
  replace hst : st.val = call.val % 2 ^ r * audio.length := by rw [← hm]; simpa using hst
  obtain ⟨⟨a1, c1⟩, e6, ha1l, hc1l, ha1, hc1⟩ := delay.exists_ok_of_spec
    (swap_block_f32_spec audio y_tail st (by rw [hst, hyl, hc, hB]; exact room))
  obtain ⟨s, e7, hs⟩ := delay.exists_ok_of_spec (previous_slot_spec slot ratio (by omega))
  have hsP : s.val < 2 ^ r := by rw [hs, hrv]; exact prevSlot_lt _ (by omega)
  obtain ⟨⟨fdl', sc1⟩, e8, hfl, hsl1, -⟩ := delay.exists_ok_of_spec
    (store_spectrum_f32_spec fdl input' sc trig s b (2 ^ r) (by omega) hsP hf (by omega)
      (by omega) htr)
  obtain ⟨⟨acc', time', sc2⟩, e9, hal, htl, hsl, -⟩ := delay.exists_ok_of_spec
    (apply_filter_fma_f32_spec acc time fdl' spectra sc1 trig s ratio b (by omega) (by omega)
      (by omega) (by rw [hfl, hf, hrv]) (by omega) hac hti (by omega) htr)
  obtain ⟨a2, e10, ha2l, ha2⟩ := delay.exists_ok_of_spec (add_output_f32_spec a1 time' (by omega))
  obtain ⟨y, e11, hyl', hy⟩ := delay.exists_ok_of_spec (copy_output_f32_spec audio time' (by omega))
  obtain ⟨m1, e12, hm1⟩ := delay.exists_ok_of_spec
    (Std.Usize.add_spec (x := m) (y := 1#usize) (by scalar_tac))
  obtain ⟨m2, e13, hm2⟩ := delay.exists_ok_of_spec
    (Std.Usize.rem_spec (x := m1) (y := ratio) (by omega))
  -- The same steps in the uniform method.
  obtain ⟨parts, e14, hparts⟩ := delay.exists_ok_of_spec (stream_partitions_spec (Slice.len audio)
    (Slice.len spectra) (Slice.len input) (Slice.len fdl) (Slice.len acc) (Slice.len time)
    (Slice.len sc) (Slice.len trig))
  obtain ⟨-, hpf, -⟩ := hparts.resolve_right fun h => h.2 (by
    simp only [Slice.len_val]
    exact ⟨⟨b, by omega, hB⟩, ⟨_, by omega, hR⟩, hsp, by omega, by omega, by omega, by omega,
      by rw [hB]; exact htr⟩)
  obtain rfl : parts = ratio := by
    have h2 : fdl.length = parts.val * (2 * audio.length) := by simpa using hpf
    rw [hf, hB] at h2
    exact UScalar.eq_of_val_eq (hrv.trans (Nat.eq_of_mul_eq_mul_right (by omega) h2)).symm
  have hne : ¬ parts = 0#usize := by intro h; rw [h] at hr2; simp at hr2
  have uni : process_fma_f32 audio spectra input fdl slot acc time sc trig =
      ok (true, y, input', fdl', s, acc', time', sc2) := by
    unfold process_fma_f32
    simp only [e14, bind_ok, uncurry_apply_pair, ite_eq_right hne, e4, e7, e8, e9, e11]
  have run : process_two_stage_fma_f32 audio spectra spectraT input fdl slot collect inputT fdlT
      slotT call acc time accT timeT scratch trig =
      ok (true, a2, input', fdl', s, c1, inT, fT, sT, m2, acc', time', aT, tT, sc2) := by
    unfold process_two_stage_fma_f32
    by_cases h0 : m = 0#usize
    · have h0' : call.val % 2 ^ r = 0 := by rw [← hm, h0]; rfl
      simp only [e1, bind_ok, uncurry_apply_pair, ite_eq_right hne, e2, ite_eq_left h0, hT0 h0',
        e4, e5, e6, e7, e8, e9, e10, e12, e13]
    · have h0' : call.val % 2 ^ r ≠ 0 := by intro h; apply h0; scalar_tac
      have h1 := hT1 h0'
      simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h1
      simp only [e1, bind_ok, uncurry_apply_pair, ite_eq_right hne, e2, ite_eq_right h0, e4, e5,
        e6, e7, e8, e9, e10, e12, e13]
  rw [run, WP.spec_ok]
  rw [hst] at ha1 hc1
  refine ⟨rfl, ?_, y, y_tail, sc, hT0, fun h => ?_, uni, ?_, ?_⟩
  · rw [hm2, hrv, hm1, hm]; rfl
  · have h1 := hT1 h
    simp only [Prod.mk.injEq] at h1
    exact h1
  · refine eq_map_range (by simp only [Slice.length] at *; omega) fun i hi => ?_
    rw [ha2 i (by omega), hy i hi, ha1l, ha1 i hi]
  · exact eq_map_range (by simp only [Slice.length] at *; omega) fun k _ => hc1 k

/-- `process_two_stage_fma_f32` returns `false` and writes nothing when a size is not valid. -/
theorem process_two_stage_fma_f32_invalid (audio spectra spectraT input fdl collect inputT fdlT acc
    time accT timeT scratch trig : Slice Float32) (slot slotT call : Std.Usize)
    (h : ¬ ValidTwoStage audio.length spectra.length spectraT.length input.length fdl.length
      collect.length inputT.length fdlT.length acc.length time.length accT.length timeT.length
      scratch.length trig.length) :
    process_two_stage_fma_f32 audio spectra spectraT input fdl slot collect inputT fdlT slotT call
      acc time accT timeT scratch trig = ok (false, audio, input, fdl, slot, collect, inputT, fdlT,
        slotT, call, acc, time, accT, timeT, scratch) := by
  unfold process_two_stage_fma_f32
  obtain ⟨R, hR, hRv⟩ := delay.exists_ok_of_spec (two_stage_ratio_spec (Slice.len audio)
    (Slice.len spectra) (Slice.len spectraT) (Slice.len input) (Slice.len fdl) (Slice.len collect)
    (Slice.len inputT) (Slice.len fdlT) (Slice.len acc) (Slice.len time) (Slice.len accT)
    (Slice.len timeT) (Slice.len scratch) (Slice.len trig))
  have h0 : R = 0#usize := by
    rcases hRv with h1 | h1
    · exact absurd (by simpa using h1.2.2.2) h
    · scalar_tac
  simp only [hR, bind_ok, h0, ↓reduceIte]

/-- **`process_two_stage_fma_f32` never fails**, for any arguments. -/
theorem process_two_stage_fma_f32_ok (audio spectra spectraT input fdl collect inputT fdlT acc time
    accT timeT scratch trig : Slice Float32) (slot slotT call : Std.Usize) :
    ∃ s, process_two_stage_fma_f32 audio spectra spectraT input fdl slot collect inputT fdlT slotT
      call acc time accT timeT scratch trig = ok s := by
  by_cases h : ValidTwoStage audio.length spectra.length spectraT.length input.length fdl.length
      collect.length inputT.length fdlT.length acc.length time.length accT.length timeT.length
      scratch.length trig.length
  · obtain ⟨R, -, hR, -⟩ := h.2.1
    obtain ⟨s, hs, _⟩ := delay.exists_ok_of_spec (process_two_stage_fma_f32_eq audio spectra
      spectraT input fdl collect inputT fdlT acc time accT timeT scratch trig slot slotT call R
      h hR)
    exact ⟨s, hs⟩
  · exact ⟨_, process_two_stage_fma_f32_invalid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h⟩

/-! ## Block after block -/

/-- Sample `k` of the output of the second stage's run `q`, for the whole input `x`: long blocks of
`L = 2^c` samples, `Q` partitions, the spectra `spectra_tail` of the filter's tail, and the input
delayed by `L` samples. -/
def tailOut_fma_f32 (trig spectraT : Slice Float32) (c Q : ℕ) (x : ℕ → Float32) (q k : ℕ) :
    Float32 :=
  filterOut (inv_f32 trig c) mulReFma_f32 mulImFma_f32 (2 ^ c) Q
    (pastSpectrum (fwd_f32 trig c) complex.zero_f32 (2 ^ c) (delayed complex.zero_f32 (2 ^ c) x) q)
    (partitionSpectrum (2 * 2 ^ c) (vals spectraT.val)) k

/-- **A stream of blocks in two stages**, in binary32: call `process_two_stage_fma_f32` for `n`
blocks of `B = 2^b` samples, `R = 2^r` and `L = R·B`, with one filter, each time with the state the
call before left, starting from `reset_two_stage_f32`. If every call returns `true`, then before
each call `j`, and after the last: `call` is `j mod R`; the first stage's state is `StateAfter` for
`j` calls; the second stage's is `StateAfter` for `⌈j/R⌉` runs on the input delayed by `L` samples;
and `collect` holds `collectAt`. And sample `i` of the output of call `j` is the first stage's
`filterOut` plus sample `(j mod R)·B + i` of the second stage's run `j / R`. -/
theorem process_two_stage_fma_f32_calls (b r Q n : ℕ) (hQ : 0 < Q)
    (trig spectra spectraT : Slice Float32)
    (audio out input fdl collect inputT fdlT acc time accT timeT scratch acc' time' accT' timeT'
      scratch' : ℕ → Slice Float32) (slot slotT call : ℕ → Std.Usize)
    (input₀ fdl₀ collect₀ inputT₀ fdlT₀ : Slice Float32) (slot₀ slotT₀ call₀ : Std.Usize)
    (ha : ∀ j < n, (audio j).length = 2 ^ b) (hin : input₀.length = 2 * 2 ^ b)
    (hf : fdl₀.length = 2 ^ r * (2 * 2 ^ b)) (hc : collect₀.length = 2 ^ (b + r))
    (hinT : inputT₀.length = 2 * 2 ^ (b + r)) (hfT : fdlT₀.length = Q * (2 * 2 ^ (b + r)))
    (h0 : reset_two_stage_f32 input₀ fdl₀ slot₀ collect₀ inputT₀ fdlT₀ slotT₀ call₀ =
      ok (input 0, fdl 0, slot 0, collect 0, inputT 0, fdlT 0, slotT 0, call 0))
    (hcall : ∀ j < n, process_two_stage_fma_f32 (audio j) spectra spectraT (input j) (fdl j)
      (slot j) (collect j) (inputT j) (fdlT j) (slotT j) (call j) (acc j) (time j) (accT j)
      (timeT j) (scratch j) trig = ok (true, out j, input (j + 1), fdl (j + 1), slot (j + 1),
        collect (j + 1), inputT (j + 1), fdlT (j + 1), slotT (j + 1), call (j + 1), acc' j, time' j,
        accT' j, timeT' j, scratch' j)) :
    let x : ℕ → Float32 := fun t => vals (audio (t / 2 ^ b)).val (t % 2 ^ b)
    (∀ j ≤ n, (call j).val = j % 2 ^ r ∧
      StateAfter (fwd_f32 trig b) complex.zero_f32 (2 ^ b) (2 ^ r) x j (vals (input j).val)
        (vals (fdl j).val) (slot j).val ∧
      StateAfter (fwd_f32 trig (b + r)) complex.zero_f32 (2 ^ (b + r)) Q
        (delayed complex.zero_f32 (2 ^ (b + r)) x) (tailRuns (2 ^ r) j) (vals (inputT j).val)
        (vals (fdlT j).val) (slotT j).val ∧
      ∀ k < 2 ^ (b + r), vals (collect j).val k = collectAt complex.zero_f32 (2 ^ b) (2 ^ r) x
        (tailOut_fma_f32 trig spectraT (b + r) Q x) j k) ∧
    ∀ j < n, (out j).val = (List.range (2 ^ b)).map (fun i =>
      filterOut (inv_f32 trig b) mulReFma_f32 mulImFma_f32 (2 ^ b) (2 ^ r)
        (pastSpectrum (fwd_f32 trig b) complex.zero_f32 (2 ^ b) x j)
        (partitionSpectrum (2 * 2 ^ b) (vals spectra.val)) i +
      tailOut_fma_f32 trig spectraT (b + r) Q x (j / 2 ^ r) (j % 2 ^ r * 2 ^ b + i)) := by
  intro x
  have hB : 0 < 2 ^ b := by positivity
  have hR : 0 < 2 ^ r := by positivity
  have hL : 2 ^ (b + r) = 2 ^ r * 2 ^ b := by rw [pow_add, Nat.mul_comm]
  have hax : ∀ j, ∀ i < 2 ^ b, vals (audio j).val i = x (j * 2 ^ b + i) := by
    intro j i hi
    change _ = vals (audio ((j * 2 ^ b + i) / 2 ^ b)).val ((j * 2 ^ b + i) % 2 ^ b)
    rw [Nat.mul_comm j, Nat.mul_add_div hB, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi]
  clear_value x
  have get : ∀ (l : Slice Float32) (m : ℕ) (g : ℕ → Float32), l.val = (List.range m).map g →
      l.length = m ∧ ∀ i < m, vals l.val i = g i := fun l m g hl => by
    have h1 : l.val.length = m := by rw [hl]; simp
    refine ⟨h1, fun i hi => ?_⟩
    rw [vals_eq _ _ (by omega)]
    simp only [hl, List.getElem_map, List.getElem_range]
  set Y := tailOut_fma_f32 trig spectraT (b + r) Q x with hY
  let Inv : ℕ → Prop := fun j => ((input j).length = 2 * 2 ^ b ∧
    (fdl j).length = 2 ^ r * (2 * 2 ^ b) ∧ (collect j).length = 2 ^ (b + r) ∧
    (inputT j).length = 2 * 2 ^ (b + r) ∧ (fdlT j).length = Q * (2 * 2 ^ (b + r))) ∧
    (call j).val = j % 2 ^ r ∧
      StateAfter (fwd_f32 trig b) complex.zero_f32 (2 ^ b) (2 ^ r) x j (vals (input j).val)
        (vals (fdl j).val) (slot j).val ∧
      StateAfter (fwd_f32 trig (b + r)) complex.zero_f32 (2 ^ (b + r)) Q
        (delayed complex.zero_f32 (2 ^ (b + r)) x) (tailRuns (2 ^ r) j) (vals (inputT j).val)
        (vals (fdlT j).val) (slotT j).val ∧
      ∀ k < 2 ^ (b + r), vals (collect j).val k =
        collectAt complex.zero_f32 (2 ^ b) (2 ^ r) x Y j k
  -- One call, from the state before it.
  have one : ∀ j < n, Inv j → Inv (j + 1) ∧ (out j).val = (List.range (2 ^ b)).map (fun i =>
      filterOut (inv_f32 trig b) mulReFma_f32 mulImFma_f32 (2 ^ b) (2 ^ r)
        (pastSpectrum (fwd_f32 trig b) complex.zero_f32 (2 ^ b) x j)
        (partitionSpectrum (2 * 2 ^ b) (vals spectra.val)) i +
      Y (j / 2 ^ r) (j % 2 ^ r * 2 ^ b + i)) := by
    rintro j hj ⟨⟨l1, l2, l3, l4, l5⟩, hcj, st1, st2, hco⟩
    have hcl := hcall j hj
    have hv : ValidTwoStage (audio j).length spectra.length spectraT.length (input j).length
        (fdl j).length (collect j).length (inputT j).length (fdlT j).length (acc j).length
        (time j).length (accT j).length (timeT j).length (scratch j).length trig.length := by
      by_contra h
      rw [process_two_stage_fma_f32_invalid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h] at hcl
      simp at hcl
    have hs := process_two_stage_fma_f32_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (slot j) (slotT j) (call j)
      (2 ^ r) hv (by rw [l2, ha j hj])
    rw [hcl, WP.spec_ok] at hs
    obtain ⟨-, hc1, y, y_tail, sc1, hT0, hT1, hu, ho, hc2⟩ := hs
    rw [hcj, Nat.mod_mod] at hc1 hT0 hT1 ho hc2
    rw [ha j hj] at ho hc2
    rw [l3] at hc2
    obtain ⟨⟨m1, m2, st1'⟩, hy⟩ := process_fma_f32_step b (2 ^ r) j hR trig x (ha j hj) (hax j) l1
      l2 st1 hu
    obtain ⟨hr0, hr1⟩ := tailRuns_succ hR j
    -- The second stage, run or not.
    obtain ⟨⟨m4, m5, st2'⟩, hyT⟩ : ((inputT (j + 1)).length = 2 * 2 ^ (b + r) ∧
        (fdlT (j + 1)).length = Q * (2 * 2 ^ (b + r)) ∧
        StateAfter (fwd_f32 trig (b + r)) complex.zero_f32 (2 ^ (b + r)) Q
          (delayed complex.zero_f32 (2 ^ (b + r)) x) (tailRuns (2 ^ r) (j + 1))
          (vals (inputT (j + 1)).val) (vals (fdlT (j + 1)).val) (slotT (j + 1)).val) ∧
        ∀ k < 2 ^ r * 2 ^ b, vals y_tail.val k = if j % 2 ^ r = 0 then Y (j / 2 ^ r) k
          else collectAt complex.zero_f32 (2 ^ b) (2 ^ r) x Y j k := by
      by_cases h : j % 2 ^ r = 0
      · rw [(hr0 h).1] at st2
        rw [(hr0 h).2]
        obtain ⟨s1, s2⟩ := process_fma_f32_step (b + r) Q (j / 2 ^ r) hQ trig
          (delayed complex.zero_f32 (2 ^ (b + r)) x) l3
          (fun i hi => by rw [hco i hi, collectAt_zero _ _ _ _ h, hL]) l4 l5 st2 (hT0 h)
        refine ⟨s1, fun k hk => ?_⟩
        rw [ite_eq_left h, (get _ _ _ s2).2 k (by omega)]
        rfl
      · obtain ⟨e1, e2, e3, e4, -⟩ := hT1 h
        rw [(hr1 h).1] at st2
        rw [(hr1 h).2, e1, e2, e3, e4]
        exact ⟨⟨l4, l5, st2⟩, fun k hk => by rw [ite_eq_right h, hco k (by omega)]⟩
    obtain ⟨hout, hnew⟩ := collectAt_step complex.zero_f32 hR x Y j (vals y_tail.val)
      (vals (audio j).val) hyT (hax j)
    obtain ⟨m3, hcv⟩ := get _ _ _ hc2
    refine ⟨⟨⟨m1, m2, m3, m4, m5⟩, ?_, st1', st2', fun k hk => ?_⟩, ?_⟩
    · rw [hc1, Nat.mod_add_mod]
    · rw [hcv k hk]
      exact hnew k (by omega)
    · rw [ho]
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.mp hi
      rw [(get _ _ _ hy).2 i hi, hout i hi]
  have hz := reset_two_stage_f32_eq input₀ fdl₀ collect₀ inputT₀ fdlT₀ slot₀ slotT₀ call₀
  rw [h0, WP.spec_ok] at hz
  obtain ⟨z1, z2, -, z4, z5, z6, -, z8⟩ := hz
  have all : ∀ j ≤ n, Inv j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [hin] at z1
      rw [hf] at z2
      rw [hc] at z4
      rw [hinT] at z5
      rw [hfT] at z6
      refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by rw [z8, Nat.zero_mod], ?_, ?_, fun k hk => ?_⟩
      · simp [Slice.length, z1]
      · simp [Slice.length, z2]
      · simp [Slice.length, z4]
      · simp [Slice.length, z5]
      · simp [Slice.length, z6]
      · rw [z1, z2]
        exact stateAfter_replicate _ _ _ hR _ _
      · rw [z5, z6, tailRuns_zero hR]
        exact stateAfter_replicate _ _ _ hQ _ _
      · rw [z4, vals_eq _ _ (by simpa using hk), collectAt_zero _ _ _ _ (Nat.zero_mod _), ← hL,
          delayed, Nat.zero_div, Nat.zero_mul, Nat.zero_add, ite_eq_left hk]
        simp
    | succ j ih => exact fun hj => (one j (by omega) (ih (by omega))).1
  exact ⟨fun j hj => (all j hj).2, fun j hj => (one j hj (all j hj.le)).2⟩

end conjure_dsp_lib.convolution.two_stage

end
