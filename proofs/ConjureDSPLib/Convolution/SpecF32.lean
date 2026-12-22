module

public import ConjureDSPLib.Convolution.Spec
public import ConjureDSPLib.FftReal.SpecF32
public import ConjureDSPLib.Gain.SpecF32
public import ConjureDSPLib.Complex.BridgeF32
public import ConjureDSPLib.Crossfade.SpecF32

/-!
# Partitioned convolution in f32: what the translated Rust does

About the `_f32` functions of `src/convolution.rs`, as Aeneas translated them (the fused ones are in
`FmaF32.lean`). This file proves, with every operation in Lean's `Float32` (IEEE binary32):

1. `set_filter_f32_ok`, `reset_f32_ok`, `process_f32_ok`, `process_crossfade_f32_ok`: they never
   fail, for any arguments.
2. `set_filter_f32_eq`, `reset_f32_eq`, `process_f32_eq`, `process_crossfade_f32_eq`: for valid
   sizes they compute exactly the steps of `Basic.lean`; `set_filter_f32_invalid`,
   `process_f32_invalid`, `process_crossfade_f32_invalid`: for other sizes they return `false` and
   write nothing.
3. `process_f32_step`, `process_f32_calls`: over one more block, and any number of blocks from
   `reset_f32`, what the delay line holds and what each output is, as functions of the whole input.
4. `process_crossfade_f32_eq_process`: the crossfade block is `crossfade.linMix_f32`, at position
   `fadeGain_f32`, of the outputs `process_f32` gives with either filter, and leaves the same state.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.convolution

open conjure_dsp_lib.fft_real

/-- The forward transform of size `2^(b + 1)` in binary32, with the table `trig`. -/
def fwd_f32 (trig : Slice Float32) (b : ℕ) : (ℕ → Float32) → ℕ → Float32 :=
  forward sqrt2_2_f32 (vals trig.val) (b + 1)

/-- The inverse transform of size `2^(b + 1)` in binary32, with the table `trig`. -/
def inv_f32 (trig : Slice Float32) (b : ℕ) : (ℕ → Float32) → ℕ → Float32 :=
  inverse sqrt2_2_f32 two_f32 (vals trig.val) (b + 1)

/-- The position of sample `i` in a crossfade over `B` samples, and the new filter's weight there:
`(i + 1) / B`. -/
def fadeGain_f32 (B i : ℕ) : Float32 := gain.castNat_f32 (i + 1) / gain.castNat_f32 B

/-! ## The filter's preparation -/

/-- `load_partition_f32` never fails when the buffer has `2·B` samples, and fills it with
`partitionTime`. -/
theorem load_partition_f32_spec (time h : Slice Float32) (start block : Std.Usize)
    (ht : time.length = 2 * block.val) (hs : start.val + block.val ≤ Usize.max) :
    load_partition_f32 time h start block ⦃ r => r.length = time.length ∧
      ∀ k < 2 * block.val, vals r.val k = if k < block.val
        then padded complex.zero_f32 h.val (start.val + k) else complex.zero_f32 ⦄ := by
  unfold load_partition_f32 load_partition_f32_loop
  have hmax : time.length ≤ Usize.max := by scalar_tac
  apply loop.spec_decr_nat (fun y => block.val - y.2.val)
    (fun y => y.1.length = time.length ∧ y.2.val ≤ block.val ∧
      ∀ k < 2 * block.val, k < y.2.val ∨ (block.val ≤ k ∧ k < block.val + y.2.val) →
        vals y.1.val k = if k < block.val
          then padded complex.zero_f32 h.val (start.val + k) else complex.zero_f32)
  · rintro ⟨t, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [load_partition_f32_loop.body]
    split
    · have hlt : i.val < block.val := by scalar_tac
      step as ⟨i1, hi1⟩
      have hval : (if i1 < Slice.len h then Slice.index_usize h i1 else ok (Float32.ofBits 0)) =
          ok (padded complex.zero_f32 h.val i1.val) := by
        unfold padded
        split
        · rename_i hc
          have hc' : i1.val < h.length := by scalar_tac
          obtain ⟨v, hv1, hv2⟩ := delay.exists_ok_of_spec (index_spec h i1 hc')
          rw [hv1, hv2, ite_eq_left (by simpa using hc')]
        · rename_i hc
          rw [ite_eq_right (by scalar_tac)]
          rfl
      rw [hval, bind_ok]
      step with update_spec as ⟨t1, ht1l, ht1⟩
      step as ⟨i3, hi3⟩
      step with update_spec as ⟨t2, ht2l, ht2⟩
      step as ⟨i4, hi4⟩
      refine ⟨by omega, by omega, fun k hk hc => ?_, by omega⟩
      rw [ht2, ht1]
      beta_reduce
      by_cases k1 : k = i3.val
      · rw [ite_eq_left k1, ite_eq_right (by omega)]
        rfl
      by_cases k2 : k = i.val
      · rw [ite_eq_right k1, ite_eq_left k2, ite_eq_left (by omega), hi1, k2]
      · rw [ite_eq_right k1, ite_eq_right k2]
        exact hv k hk (by omega)
    · simp only [WP.spec_ok]
      have : i.val = block.val := by scalar_tac
      exact ⟨hl, fun k hk => hv k hk (by omega)⟩
  · exact ⟨rfl, Nat.zero_le _, fun k _ hc => by simp at hc; omega⟩

/-- **The filter's preparation**, in binary32. For blocks of `B = 2^b` samples with `b ≤ 29`,
`P ≥ 1` partitions (`spectra` of `P·K` values, `K = 2·B`), a filter `h` of at most `P·B` samples and
buffers of the stated sizes, `set_filter_f32` never fails and returns `true`, and partition `p`,
bin `k` of `spectra` becomes `filterSpectra`: the forward transform of samples
`p·B, …, p·B + B - 1` of `h` (zeros past its end) followed by `B` zeros, times `1.0 / K`. -/
theorem set_filter_f32_eq (h spectra time scratch trig : Slice Float32) (block : Std.Usize)
    (b P : ℕ) (hb : b ≤ 29) (hP : 0 < P) (hB : block.val = 2 ^ b)
    (hsp : spectra.length = P * (2 * 2 ^ b)) (hh : h.length ≤ P * 2 ^ b)
    (hti : time.length = 2 * 2 ^ b) (hsc : 2 * 2 ^ b ≤ scratch.length)
    (htr : trigLen (2 * 2 ^ b) ≤ trig.length) :
    set_filter_f32 h block spectra time scratch trig ⦃ done spectra' time' scratch' =>
      done = true ∧ spectra'.length = spectra.length ∧ time'.length = time.length ∧
      scratch'.length = scratch.length ∧
      ∀ p < P, ∀ k < 2 * 2 ^ b, partitionSpectrum (2 * 2 ^ b) (vals spectra'.val) p k =
        filterSpectra (fwd_f32 trig b) (rescaleFactor_f32 (2 * 2 ^ b)) complex.zero_f32 (2 ^ b)
          (padded complex.zero_f32 h.val) p k ⦄ := by
  have hB0 : 0 < 2 ^ b := by positivity
  have hK : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b
  unfold set_filter_f32
  step with partitions_spec as ⟨parts, hparts⟩
  have hsl : (Slice.len spectra).val = P * (2 * block.val) := by rw [hB]; simpa using hsp
  obtain ⟨hP0, -, hfp⟩ := hparts.resolve_right fun h => h.2 ⟨⟨b, hb, hB⟩, P, hP, hsl⟩
  obtain rfl : P = parts.val := by
    rw [hsl] at hfp
    exact Nat.eq_of_mul_eq_mul_right (by omega) hfp
  have hmax : spectra.length ≤ Usize.max := by scalar_tac
  have hPB : parts.val * (2 * 2 ^ b) = 2 * (parts.val * 2 ^ b) := by ring
  rw [ite_eq_right (by intro h; rw [h] at hP; exact absurd hP (by simp))]
  step as ⟨i2, hi2⟩
  rw [hB] at hi2
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨k, hk⟩
  rw [hB] at hk
  rw [ite_eq_right (by simp; scalar_tac), ite_eq_right (by scalar_tac)]
  step with trig_len_eq as ⟨t, ht⟩
  rw [hk] at ht
  rw [ite_eq_right (by scalar_tac)]
  have hloop : set_filter_f32_loop h block spectra time scratch trig parts k 0#usize
      ⦃ spectra' time' scratch' => spectra'.length = spectra.length ∧ time'.length = time.length ∧
        scratch'.length = scratch.length ∧
        ∀ p < parts.val, ∀ i < 2 * 2 ^ b, partitionSpectrum (2 * 2 ^ b) (vals spectra'.val) p i =
          filterSpectra (fwd_f32 trig b) (rescaleFactor_f32 (2 * 2 ^ b)) complex.zero_f32 (2 ^ b)
            (padded complex.zero_f32 h.val) p i ⦄ := by
    unfold set_filter_f32_loop
    apply loop.spec_decr_nat (fun y => parts.val - y.2.2.2.val)
      (fun y => y.1.length = spectra.length ∧ y.2.1.length = time.length ∧
        y.2.2.1.length = scratch.length ∧ y.2.2.2.val ≤ parts.val ∧
        ∀ p < y.2.2.2.val, ∀ i < 2 * 2 ^ b, partitionSpectrum (2 * 2 ^ b) (vals y.1.val) p i =
          filterSpectra (fwd_f32 trig b) (rescaleFactor_f32 (2 * 2 ^ b)) complex.zero_f32 (2 ^ b)
            (padded complex.zero_f32 h.val) p i)
    · rintro ⟨sp, ti, sc, p⟩ ⟨hl1, hl2, hl3, hp, hv⟩
      simp only at hl1 hl2 hl3 hp hv
      simp only [set_filter_f32_loop.body]
      split
      · have hlt : p.val < parts.val := by scalar_tac
        have room : p.val * (2 * 2 ^ b) + 2 * 2 ^ b ≤ spectra.length := by
          rw [hsp, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
        have e0 : p.val * (2 * 2 ^ b) = 2 * (p.val * 2 ^ b) := by ring
        have hple : p.val ≤ p.val * 2 ^ b := Nat.le_mul_of_pos_right _ hB0
        step as ⟨i, hi⟩
        rw [hB] at hi
        step with load_partition_f32_spec as ⟨ti1, hti1l, hti1⟩
        have m1 : p.val * k.val ≤ Usize.max := by rw [hk]; omega
        step as ⟨i1, hi1⟩
        rw [hk] at hi1
        step as ⟨p1, hp1⟩
        have e1 : p1.val * k.val = p.val * (2 * 2 ^ b) + 2 * 2 ^ b := by
          rw [hp1, hk, Nat.succ_mul]
        step as ⟨i3, hi3⟩
        step with index_mut_range_spec as ⟨r, back, hrl, hback⟩
        have hrl' : r.length = 2 * 2 ^ b := by rw [hrl, hi3, e1, hi1, Nat.add_sub_cancel_left]
        have htr' : trigLen ti1.length ≤ trig.length := by
          rw [hti1l, hl2, hti]; exact htr
        step with forward_f32_eq (bits := b + 1) as ⟨d, f, sc1, hd, hf, hsc1, _⟩
        have hfl : f.length = 2 * 2 ^ b := by
          have := congrArg List.length hf
          simp only [List.length_map, List.length_range] at this
          simp only [Slice.length] at this hti1l hl2 hti ⊢
          omega
        step with rescale_f32_eq as ⟨g, hg⟩
        have hgl : g.length = 2 * 2 ^ b := by
          have := congrArg List.length hg
          simp only [List.length_map] at this
          simp only [Slice.length] at this hfl ⊢
          omega
        obtain ⟨hbl, hbv⟩ := hback g (by omega)
        refine ⟨by omega, by omega, by omega, by omega, fun q hq n hn => ?_, by omega⟩
        rw [partitionSpectrum, hbv]
        beta_reduce
        rcases Nat.lt_or_ge q p.val with hqp | hqp
        · have h1 : q * (2 * 2 ^ b) + 2 * 2 ^ b ≤ p.val * (2 * 2 ^ b) := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hqp
          rw [ite_eq_right (by omega)]
          exact hv q hqp n hn
        · obtain rfl : q = p.val := by omega
          rw [ite_eq_left (by omega), hi1, Nat.add_sub_cancel_left,
            vals_eq _ _ (by simp only [Slice.length] at hgl; omega)]
          simp only [hg, hf, List.getElem_map, List.getElem_range, filterSpectra]
          rw [hfl]
          congr 1
          refine forward_congr _ _ (b + 1) (fun m hm => ?_) n (by omega)
          rw [hti1 m (by omega), hB, hi, partitionTime]
      · simp only [WP.spec_ok]
        have : p.val = parts.val := by scalar_tac
        exact ⟨hl1, hl2, hl3, fun q hq => hv q (by omega)⟩
    · exact ⟨rfl, rfl, rfl, Nat.zero_le _, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
  step with hloop as ⟨sp, ti, sc, h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3, h4⟩

/-- `set_filter_f32` returns `false` and writes nothing when a size is not valid. -/
theorem set_filter_f32_invalid (h spectra time scratch trig : Slice Float32) (block : Std.Usize)
    (hv : ¬ ValidFilter h.length block.val spectra.length time.length scratch.length
      trig.length) :
    set_filter_f32 h block spectra time scratch trig = ok (false, spectra, time, scratch) := by
  unfold set_filter_f32
  obtain ⟨P, hP, hPv⟩ := delay.exists_ok_of_spec (partitions_spec block (Slice.len spectra))
  simp only [hP, bind_ok]
  by_cases h0 : P = 0#usize
  · rw [ite_eq_left h0]
  rw [ite_eq_right h0]
  obtain ⟨hP0, hB, hsp⟩ := hPv.resolve_right fun h => h0 (by scalar_tac)
  have hsp' : spectra.length = P.val * (2 * block.val) := by simpa using hsp
  have hmax : spectra.length ≤ Usize.max := by scalar_tac
  have hPB : P.val * (2 * block.val) = 2 * (P.val * block.val) := by ring
  have hBP : 2 * block.val ≤ P.val * (2 * block.val) := Nat.le_mul_of_pos_left _ hP0
  obtain ⟨i, hi, hiv⟩ := delay.exists_ok_of_spec
    (Std.Usize.mul_spec (x := P) (y := block) (by scalar_tac))
  simp only [hi, bind_ok]
  by_cases h1 : h.length ≤ P.val * block.val
  swap
  · rw [ite_eq_left (by scalar_tac)]
  rw [ite_eq_right (by scalar_tac)]
  obtain ⟨k, hk, hkv⟩ := delay.exists_ok_of_spec
    (Std.Usize.mul_spec (x := 2#usize) (y := block) (by scalar_tac))
  have hkv' : k.val = 2 * block.val := hkv
  simp only [hk, bind_ok]
  by_cases h2 : time.length = 2 * block.val
  swap
  · rw [ite_eq_left (by simp; scalar_tac)]
  rw [ite_eq_right (by simp; scalar_tac)]
  by_cases h3 : 2 * block.val ≤ scratch.length
  swap
  · rw [ite_eq_left (by scalar_tac)]
  rw [ite_eq_right (by scalar_tac)]
  obtain ⟨t, ht, htv⟩ := delay.exists_ok_of_spec (trig_len_eq k)
  rw [hkv'] at htv
  simp only [ht, bind_ok]
  by_cases h4 : trigLen (2 * block.val) ≤ trig.length
  swap
  · rw [ite_eq_left (by scalar_tac)]
  exact absurd ⟨hB, ⟨_, hP0, hsp', h1⟩, h2, h3, h4⟩ hv

/-- **`set_filter_f32` never fails**, for any arguments. -/
theorem set_filter_f32_ok (h spectra time scratch trig : Slice Float32) (block : Std.Usize) :
    ∃ r, set_filter_f32 h block spectra time scratch trig = ok r := by
  by_cases hv : ValidFilter h.length block.val spectra.length time.length scratch.length
      trig.length
  · obtain ⟨⟨b, hb, hB⟩, ⟨P, hP, hsp, hh⟩, ht, hs, htr⟩ := hv
    rw [hB] at hsp hh ht hs htr
    obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec (set_filter_f32_eq h spectra time scratch trig
      block b P hb hP hB hsp hh ht hs htr)
    exact ⟨r, hr⟩
  · exact ⟨_, set_filter_f32_invalid _ _ _ _ _ _ hv⟩

/-! ## Silence -/

/-- `clear_f32` never fails, and sets every element to `0`. -/
theorem clear_f32_spec (x : Slice Float32) :
    clear_f32 x ⦃ r => r.val = List.replicate x.length complex.zero_f32 ⦄ := by
  unfold clear_f32 clear_f32_loop
  apply loop.spec_decr_nat (fun y => x.length - y.2.val)
    (fun y => y.1.length = x.length ∧ y.2.val ≤ x.length ∧
      ∀ k < y.2.val, vals y.1.val k = complex.zero_f32)
  · rintro ⟨y, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [clear_f32_loop.body]
    split
    · have hlt : i.val < x.length := by scalar_tac
      step with update_spec as ⟨y1, hy1l, hy1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      rw [hy1]
      beta_reduce
      split_ifs with h
      · rfl
      · exact hv k (by omega)
    · simp only [WP.spec_ok]
      have hge : i.val = x.length := by scalar_tac
      apply List.ext_getElem (by simpa using hl)
      intro k hk hk'
      rw [← vals_eq _ _ hk, hv k (by rw [hge]; simpa using hk'), List.getElem_replicate]
  · exact ⟨rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩

/-- **`reset_f32` never fails**, for any slices, and sets every element of `input` and `fdl` to `0`
and `slot` to `0`. -/
theorem reset_f32_eq (input fdl : Slice Float32) (slot : Std.Usize) :
    reset_f32 input fdl slot ⦃ input' fdl' slot' =>
      input'.val = List.replicate input.length complex.zero_f32 ∧
      fdl'.val = List.replicate fdl.length complex.zero_f32 ∧ slot'.val = 0 ⦄ := by
  unfold reset_f32
  step with clear_f32_spec as ⟨i, hi⟩
  step with clear_f32_spec as ⟨f, hf⟩
  exact ⟨hi, hf, rfl⟩

/-- **`reset_f32` never fails**, for any arguments. -/
theorem reset_f32_ok (input fdl : Slice Float32) (slot : Std.Usize) :
    ∃ r, reset_f32 input fdl slot = ok r := by
  obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec (reset_f32_eq input fdl slot)
  exact ⟨r, hr⟩

/-! ## Steps 1 and 2, and copying the output -/

/-- Step 1: never fails when the buffer has `2·B` samples, and computes `pushBlock`. -/
theorem push_block_f32_spec (input audio : Slice Float32) (hi : input.length = 2 * audio.length) :
    push_block_f32 input audio ⦃ r => r.length = input.length ∧ ∀ k < 2 * audio.length,
      vals r.val k = pushBlock audio.length (vals input.val) (vals audio.val) k ⦄ := by
  unfold push_block_f32 push_block_f32_loop
  have hmax : input.length ≤ Usize.max := by scalar_tac
  have hal : (Slice.len audio).val = audio.length := by simp
  apply loop.spec_decr_nat (fun y => audio.length - y.2.val)
    (fun y => y.1.length = input.length ∧ y.2.val ≤ audio.length ∧
      ∀ k < 2 * audio.length, vals y.1.val k =
        if k < y.2.val ∨ (audio.length ≤ k ∧ k < audio.length + y.2.val)
        then pushBlock audio.length (vals input.val) (vals audio.val) k else vals input.val k)
  · rintro ⟨y, i⟩ ⟨hl, hile, hv⟩
    simp only at hl hile hv
    simp only [push_block_f32_loop.body]
    split
    · have hlt : i.val < audio.length := by scalar_tac
      step as ⟨i1, hi1⟩
      rw [hal] at hi1
      step with index_spec as ⟨v, hv1⟩
      step with update_spec as ⟨y1, hy1l, hy1⟩
      step with index_spec as ⟨w, hw⟩
      step with update_spec as ⟨y2, hy2l, hy2⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      rw [hv _ (by omega), ite_eq_right (by omega)] at hv1
      rw [hy2, hy1, hi2, hi1]
      beta_reduce
      by_cases k1 : k = audio.length + i.val
      · rw [ite_eq_left k1, ite_eq_left (by omega), pushBlock, ite_eq_right (by omega), hw, k1,
          Nat.add_sub_cancel_left]
      by_cases k2 : k = i.val
      · rw [ite_eq_right k1, ite_eq_left k2, ite_eq_left (by omega), pushBlock,
          ite_eq_left (by omega), hv1, hi1, k2]
      · rw [ite_eq_right k1, ite_eq_right k2, hv k hk]
        exact if_congr (by omega) rfl rfl
    · simp only [WP.spec_ok]
      have : i.val = audio.length := by scalar_tac
      refine ⟨hl, fun k hk => ?_⟩
      rw [hv k hk, ite_eq_left (by omega)]
  · refine ⟨rfl, Nat.zero_le _, fun k _ => ?_⟩
    exact (ite_eq_right (by simp)).symm

/-- Step 2, for the new slot `s`: never fails, and computes `storeSlot` of the forward transform. -/
theorem store_spectrum_f32_spec (fdl input scratch trig : Slice Float32) (s : Std.Usize) (b P : ℕ)
    (hb : b ≤ 29) (hs : s.val < P) (hf : fdl.length = P * (2 * 2 ^ b))
    (hi : input.length = 2 * 2 ^ b) (hsc : 2 * 2 ^ b ≤ scratch.length)
    (htr : trigLen (2 * 2 ^ b) ≤ trig.length) :
    store_spectrum_f32 fdl input s scratch trig ⦃ fdl' scratch' => fdl'.length = fdl.length ∧
      scratch'.length = scratch.length ∧ vals fdl'.val =
        storeSlot (2 * 2 ^ b) s.val (fwd_f32 trig b (vals input.val)) (vals fdl.val) ⦄ := by
  have hK : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b
  have hB0 : 0 < 2 ^ b := by positivity
  have hmax : fdl.length ≤ Usize.max := by scalar_tac
  have room : s.val * (2 * 2 ^ b) + 2 * 2 ^ b ≤ fdl.length := by
    rw [hf, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hs
  have hsle : s.val ≤ s.val * (2 * 2 ^ b) := Nat.le_mul_of_pos_right _ (by omega)
  have hil : (Slice.len input).val = 2 * 2 ^ b := by simpa using hi
  have m1 : s.val * (Slice.len input).val ≤ Usize.max := by rw [hil]; omega
  unfold store_spectrum_f32
  step as ⟨i, hi'⟩
  rw [hil] at hi'
  step as ⟨i1, hi1⟩
  have e1 : i1.val * (Slice.len input).val = s.val * (2 * 2 ^ b) + 2 * 2 ^ b := by
    rw [hi1, hil, Nat.succ_mul]
  step as ⟨i2, hi2⟩
  step with index_mut_range_spec as ⟨r, back, hrl, hback⟩
  have hrl' : r.length = 2 * 2 ^ b := by rw [hrl, hi2, e1, hi', Nat.add_sub_cancel_left]
  have htr' : trigLen input.length ≤ trig.length := by rw [hi]; exact htr
  step with forward_f32_eq (bits := b + 1) as ⟨d, f, sc, hd, hfv, hsc1, _⟩
  have hfl : f.length = 2 * 2 ^ b := by
    have := congrArg List.length hfv
    simp only [List.length_map, List.length_range] at this
    simp only [Slice.length] at this hi ⊢
    omega
  obtain ⟨hbl, hbv⟩ := hback f (by omega)
  refine ⟨hbl, hsc1, ?_⟩
  rw [hbv]
  funext k
  unfold storeSlot
  have e2 : (s.val + 1) * (2 * 2 ^ b) = s.val * (2 * 2 ^ b) + 2 * 2 ^ b := Nat.succ_mul _ _
  rw [hi2, e1, hi', e2]
  split_ifs with hc
  · rw [vals_eq _ _ (by simp only [Slice.length] at hfl; omega)]
    simp only [hfv, List.getElem_map, List.getElem_range]
    rfl
  · rfl

/-- Copying the output: never fails when `time` has `2·B` samples, and copies its second half. -/
theorem copy_output_f32_spec (time audio : Slice Float32) (ht : time.length = 2 * audio.length) :
    copy_output_f32 time audio ⦃ r => r.length = audio.length ∧
      ∀ i < audio.length, vals r.val i = vals time.val (audio.length + i) ⦄ := by
  unfold copy_output_f32 copy_output_f32_loop
  have hmax : time.length ≤ Usize.max := by scalar_tac
  have hal : (Slice.len audio).val = audio.length := by simp
  apply loop.spec_decr_nat (fun y => audio.length - y.2.val)
    (fun y => y.1.length = audio.length ∧ y.2.val ≤ audio.length ∧
      ∀ k < y.2.val, vals y.1.val k = vals time.val (audio.length + k))
  · rintro ⟨y, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [copy_output_f32_loop.body]
    split
    · have hlt : i.val < audio.length := by scalar_tac
      step as ⟨i1, hi1⟩
      rw [hal] at hi1
      step with index_spec as ⟨v, hv1⟩
      step with update_spec as ⟨y1, hy1l, hy1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      rw [hy1]
      beta_reduce
      split_ifs with h
      · rw [hv1, hi1, h]
      · exact hv k (by omega)
    · simp only [WP.spec_ok]
      have : i.val = audio.length := by scalar_tac
      exact ⟨hl, fun k hk => hv k (by omega)⟩
  · exact ⟨rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩

/-- Crossfading the output: never fails when both buffers have `2·B` samples, and computes
the linear crossfade of their second halves. -/
theorem crossfade_output_f32_spec (time time_new audio : Slice Float32)
    (ht : time.length = 2 * audio.length) (htn : time_new.length = 2 * audio.length) :
    crossfade_output_f32 time time_new audio ⦃ r => r.length = audio.length ∧
      ∀ i < audio.length, vals r.val i = crossfade.linMix_f32 (fadeGain_f32 audio.length i)
        (vals time.val (audio.length + i)) (vals time_new.val (audio.length + i)) ⦄ := by
  unfold crossfade_output_f32 crossfade_output_f32_loop
  have hmax : time.length ≤ Usize.max := by scalar_tac
  have hal : (Slice.len audio).val = audio.length := by simp
  apply loop.spec_decr_nat (fun y => audio.length - y.2.val)
    (fun y => y.1.length = audio.length ∧ y.2.val ≤ audio.length ∧
      ∀ k < y.2.val, vals y.1.val k = crossfade.linMix_f32 (fadeGain_f32 audio.length k)
        (vals time.val (audio.length + k)) (vals time_new.val (audio.length + k)))
  · rintro ⟨y, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [crossfade_output_f32_loop.body, lift, bind_ok, gain.usize_toFloat32_eq_castNat_f32]
    split
    · have hlt : i.val < audio.length := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      rw [hal] at hi2
      step with index_spec as ⟨v, hv1⟩
      step with index_spec as ⟨w, hw⟩
      rw [crossfade.linear_step_f32_eq, bind_ok]
      step with update_spec as ⟨y1, hy1l, hy1⟩
      refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
      rw [hy1]
      beta_reduce
      split_ifs with h
      · rw [hv1, hw, hi2, hi1, hal, h]
        rfl
      · exact hv k (by omega)
    · simp only [WP.spec_ok]
      have : i.val = audio.length := by scalar_tac
      exact ⟨hl, fun k hk => hv k (by omega)⟩
  · exact ⟨rfl, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩

/-! ## Step 3: the products -/

/-- The loop of `first_product`: never fails, and writes the bins `0 < i < B`. -/
theorem first_product_f32_loop_spec (acc x h : Slice Float32) (half : Std.Usize)
    (h0 : 0 < half.val) (ha : acc.length = 2 * half.val) (hx : x.length = 2 * half.val)
    (hh : h.length = 2 * half.val) :
    first_product_f32_loop acc x h half 1#usize ⦃ r => r.length = acc.length ∧
      ∀ k < 2 * half.val, vals r.val k = if k = 0 ∨ k = half.val then vals acc.val k
        else binProduct mulRe mulIm half.val (vals x.val) (vals h.val) k ⦄ := by
  unfold first_product_f32_loop
  have hmax : acc.length ≤ Usize.max := by scalar_tac
  apply loop.spec_decr_nat (fun y => half.val - y.2.val)
    (fun y => y.1.length = acc.length ∧ 1 ≤ y.2.val ∧ y.2.val ≤ half.val ∧
      ∀ k < 2 * half.val, vals y.1.val k =
        if (0 < k ∧ k < y.2.val) ∨ (half.val < k ∧ k < half.val + y.2.val)
        then binProduct mulRe mulIm half.val (vals x.val) (vals h.val) k
        else vals acc.val k)
  · rintro ⟨a, i⟩ ⟨hl, hi1, hih, hv⟩
    simp only at hl hi1 hih hv
    simp only [first_product_f32_loop.body]
    split
    · have hlt : i.val < half.val := by scalar_tac
      step with index_spec as ⟨xr, hxr⟩
      step as ⟨i1, hi1v⟩
      step with index_spec as ⟨xs, hxs⟩
      step with index_spec as ⟨hr, hhr⟩
      step with index_spec as ⟨hs, hhs⟩
      step with update_spec as ⟨a1, ha1l, ha1⟩
      step with update_spec as ⟨a2, ha2l, ha2⟩
      step as ⟨i2, hi2v⟩
      refine ⟨by omega, by omega, by omega, fun k hk => ?_, by omega⟩
      rw [ha2, ha1, hi2v]
      beta_reduce
      rw [hi1v] at hxs hhs ⊢
      subst hxr hxs hhr hhs
      by_cases k1 : k = half.val + i.val
      · subst k1
        rw [ite_eq_left rfl, ite_eq_left (by omega), binProduct, ite_eq_right (by omega),
          ite_eq_right (by omega), Nat.add_sub_cancel_left]
        rfl
      by_cases k2 : k = i.val
      · subst k2
        rw [ite_eq_right k1, ite_eq_left rfl, ite_eq_left (by omega), binProduct,
          ite_eq_right (by omega), ite_eq_left hlt]
        rfl
      · rw [ite_eq_right k1, ite_eq_right k2, hv k hk]
        exact if_congr (by omega) rfl rfl
    · simp only [WP.spec_ok]
      have : i.val = half.val := by scalar_tac
      refine ⟨hl, fun k hk => ?_⟩
      rw [hv k hk, this]
      by_cases k1 : k = 0 ∨ k = half.val
      · rw [ite_eq_left k1, ite_eq_right (by omega)]
      · rw [ite_eq_right k1, ite_eq_left (by omega)]
  · refine ⟨rfl, le_rfl, by change 1 ≤ half.val; omega, fun k hk => ?_⟩
    refine (ite_eq_right ?_).symm
    change ¬ ((0 < k ∧ k < 1) ∨ (half.val < k ∧ k < half.val + 1))
    omega

/-- The first partition's product: never fails, and writes `binProduct`. -/
theorem first_product_f32_spec (acc x h : Slice Float32) (B : ℕ) (hB : 0 < B)
    (ha : acc.length = 2 * B) (hx : x.length = 2 * B) (hh : h.length = 2 * B) :
    first_product_f32 acc x h ⦃ r => r.length = acc.length ∧ ∀ k < 2 * B, vals r.val k =
      binProduct mulRe mulIm B (vals x.val) (vals h.val) k ⦄ := by
  unfold first_product_f32
  step as ⟨half, hhalf⟩
  obtain rfl : B = half.val := by scalar_tac
  step with index_spec as ⟨v, hv⟩
  step with index_spec as ⟨v1, hv1⟩
  step with update_spec as ⟨a1, ha1l, ha1⟩
  step with index_spec as ⟨v2, hv2⟩
  step with index_spec as ⟨v3, hv3⟩
  step with update_spec as ⟨a2, ha2l, ha2⟩
  step with first_product_f32_loop_spec as ⟨r, hrl, hr⟩
  refine ⟨by omega, fun k hk => ?_⟩
  rw [hr k hk]
  split_ifs with h1
  · rw [binProduct, ite_eq_left h1, ha2, ha1, hv, hv1, hv2, hv3]
    beta_reduce
    rcases h1 with rfl | rfl
    · rw [ite_eq_right (by omega)]
      simp
      rfl
    · rw [ite_eq_left rfl]
      rfl
  · rfl

/-- The loop of `add_product`: never fails, and adds the bins `0 < i < B`. -/
theorem add_product_f32_loop_spec (acc x h : Slice Float32) (half : Std.Usize)
    (h0 : 0 < half.val) (ha : acc.length = 2 * half.val) (hx : x.length = 2 * half.val)
    (hh : h.length = 2 * half.val) :
    add_product_f32_loop acc x h half 1#usize ⦃ r => r.length = acc.length ∧
      ∀ k < 2 * half.val, vals r.val k = if k = 0 ∨ k = half.val then vals acc.val k
        else vals acc.val k +
          binProduct mulRe mulIm half.val (vals x.val) (vals h.val) k ⦄ := by
  unfold add_product_f32_loop
  have hmax : acc.length ≤ Usize.max := by scalar_tac
  apply loop.spec_decr_nat (fun y => half.val - y.2.val)
    (fun y => y.1.length = acc.length ∧ 1 ≤ y.2.val ∧ y.2.val ≤ half.val ∧
      ∀ k < 2 * half.val, vals y.1.val k =
        if (0 < k ∧ k < y.2.val) ∨ (half.val < k ∧ k < half.val + y.2.val)
        then vals acc.val k +
          binProduct mulRe mulIm half.val (vals x.val) (vals h.val) k
        else vals acc.val k)
  · rintro ⟨a, i⟩ ⟨hl, hi1, hih, hv⟩
    simp only at hl hi1 hih hv
    simp only [add_product_f32_loop.body]
    split
    · have hlt : i.val < half.val := by scalar_tac
      step with index_spec as ⟨xr, hxr⟩
      step as ⟨i1, hi1v⟩
      step with index_spec as ⟨xs, hxs⟩
      step with index_spec as ⟨hr, hhr⟩
      step with index_spec as ⟨hs, hhs⟩
      step with index_spec as ⟨o1, ho1⟩
      step with update_spec as ⟨a1, ha1l, ha1⟩
      step with index_spec as ⟨o2, ho2⟩
      step with update_spec as ⟨a2, ha2l, ha2⟩
      step as ⟨i2, hi2v⟩
      refine ⟨by omega, by omega, by omega, fun k hk => ?_, by omega⟩
      rw [ha1] at ho2
      beta_reduce at ho2
      rw [ite_eq_right (by omega)] at ho2
      rw [ha2, ha1, hi2v]
      beta_reduce
      rw [hi1v] at hxs hhs ho2 ⊢
      rw [hv _ (by omega), ite_eq_right (by omega)] at ho1 ho2
      subst hxr hxs hhr hhs ho1 ho2
      by_cases k1 : k = half.val + i.val
      · subst k1
        rw [ite_eq_left rfl, ite_eq_left (by omega), binProduct, ite_eq_right (by omega),
          ite_eq_right (by omega), Nat.add_sub_cancel_left]
        rfl
      by_cases k2 : k = i.val
      · subst k2
        rw [ite_eq_right k1, ite_eq_left rfl, ite_eq_left (by omega), binProduct,
          ite_eq_right (by omega), ite_eq_left hlt]
        rfl
      · rw [ite_eq_right k1, ite_eq_right k2, hv k hk]
        exact if_congr (by omega) rfl rfl
    · simp only [WP.spec_ok]
      have : i.val = half.val := by scalar_tac
      refine ⟨hl, fun k hk => ?_⟩
      rw [hv k hk, this]
      by_cases k1 : k = 0 ∨ k = half.val
      · rw [ite_eq_left k1, ite_eq_right (by omega)]
      · rw [ite_eq_right k1, ite_eq_left (by omega)]
  · refine ⟨rfl, le_rfl, by change 1 ≤ half.val; omega, fun k hk => ?_⟩
    refine (ite_eq_right ?_).symm
    change ¬ ((0 < k ∧ k < 1) ∨ (half.val < k ∧ k < half.val + 1))
    omega

/-- A later partition's product: never fails, and adds `binProduct`. -/
theorem add_product_f32_spec (acc x h : Slice Float32) (B : ℕ) (hB : 0 < B)
    (ha : acc.length = 2 * B) (hx : x.length = 2 * B) (hh : h.length = 2 * B) :
    add_product_f32 acc x h ⦃ r => r.length = acc.length ∧ ∀ k < 2 * B, vals r.val k =
      vals acc.val k + binProduct mulRe mulIm B (vals x.val) (vals h.val) k ⦄ := by
  unfold add_product_f32
  step as ⟨half, hhalf⟩
  obtain rfl : B = half.val := by scalar_tac
  step with index_spec as ⟨v, hv⟩
  step with index_spec as ⟨v1, hv1⟩
  step with index_spec as ⟨o1, ho1⟩
  step with update_spec as ⟨a1, ha1l, ha1⟩
  step with index_spec as ⟨v2, hv2⟩
  step with index_spec as ⟨v3, hv3⟩
  step with index_spec as ⟨o2, ho2⟩
  step with update_spec as ⟨a2, ha2l, ha2⟩
  step with add_product_f32_loop_spec as ⟨r, hrl, hr⟩
  rw [ha1] at ho2
  beta_reduce at ho2
  rw [ite_eq_right (by omega)] at ho2
  refine ⟨by omega, fun k hk => ?_⟩
  have e2 : vals a2.val k = if k = half.val then vals acc.val half.val +
      vals x.val half.val * vals h.val half.val
      else if k = 0 then vals acc.val 0 + vals x.val 0 * vals h.val 0 else vals acc.val k := by
    rw [ha2, ha1, hv, hv1, hv2, hv3, ho1, ho2]
    rfl
  rw [hr k hk, e2]
  split_ifs with h1 h2 h3 h4 h5 <;> first
    | omega
    | (rw [binProduct, ite_eq_left h1]; subst_vars; rfl)
    | rfl

/-! ## The steps of one block -/

/-- The loop of `apply_filter`: never fails, and adds the products of partitions `1, …, P - 1`. -/
theorem apply_filter_f32_loop_spec (acc fdl spectra : Slice Float32) (s parts k : Std.Usize)
    (B : ℕ) (hB : 0 < B) (hk : k.val = 2 * B) (hP : 0 < parts.val) (hs : s.val < parts.val)
    (hf : fdl.length = parts.val * (2 * B)) (hsp : spectra.length = fdl.length)
    (ha : acc.length = 2 * B)
    (h0 : ∀ i < 2 * B, vals acc.val i = spectrumSum mulRe mulIm B
      (slotSpectrum (2 * B) parts.val s.val (vals fdl.val))
      (partitionSpectrum (2 * B) (vals spectra.val)) 0 i) :
    apply_filter_f32_loop acc fdl spectra parts k s 1#usize ⦃ r => r.length = acc.length ∧
      ∀ i < 2 * B, vals r.val i = spectrumSum mulRe mulIm B
        (slotSpectrum (2 * B) parts.val s.val (vals fdl.val))
        (partitionSpectrum (2 * B) (vals spectra.val)) (parts.val - 1) i ⦄ := by
  unfold apply_filter_f32_loop
  have hmax : fdl.length ≤ Usize.max := by scalar_tac
  apply loop.spec_decr_nat (fun y => parts.val - y.2.2.val)
    (fun y => y.1.length = acc.length ∧ 1 ≤ y.2.2.val ∧ y.2.2.val ≤ parts.val ∧
      y.2.1.val = (s.val + (y.2.2.val - 1)) % parts.val ∧
      ∀ i < 2 * B, vals y.1.val i = spectrumSum mulRe mulIm B
        (slotSpectrum (2 * B) parts.val s.val (vals fdl.val))
        (partitionSpectrum (2 * B) (vals spectra.val)) (y.2.2.val - 1) i)
  · rintro ⟨a, q, p⟩ ⟨hl, hp1, hpP, hq, hv⟩
    simp only at hl hp1 hpP hq hv
    simp only [apply_filter_f32_loop.body]
    split
    · have hlt : p.val < parts.val := by scalar_tac
      have hqP : q.val < parts.val := by rw [hq]; exact Nat.mod_lt _ hP
      -- A partition's range is inside the buffer.
      have room : ∀ n < parts.val, n * (2 * B) + 2 * B ≤ fdl.length := fun n hn => by
        rw [hf, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hn
      have hPB : parts.val ≤ fdl.length := by
        rw [hf]; exact Nat.le_mul_of_pos_right _ (by omega)
      step as ⟨q1, hq1⟩
      obtain ⟨q2, hq2, hq2v⟩ : ∃ q2 : Std.Usize, (if q1 = parts then ok 0#usize
          else (ok q1 : Result Std.Usize)) = ok q2 ∧ q2.val = (s.val + p.val) % parts.val := by
        have e : (s.val + p.val) % parts.val = if q.val + 1 = parts.val then 0 else q.val + 1 := by
          rw [show s.val + p.val = s.val + (p.val - 1) + 1 by omega, delay.succ_mod_eq _ _ hP, ← hq]
        split
        · rename_i h
          exact ⟨_, rfl, by rw [e, ite_eq_left (by rw [← hq1, h])]; rfl⟩
        · rename_i h
          exact ⟨_, rfl, by rw [e, ite_eq_right (by intro h'; apply h; scalar_tac), hq1]⟩
      have hq2P : q2.val < parts.val := by rw [hq2v]; exact Nat.mod_lt _ hP
      have r1 := room q2.val hq2P
      have r2 := room p.val hlt
      have m1 : q2.val * k.val ≤ Usize.max := by rw [hk]; omega
      have m2 : p.val * k.val ≤ Usize.max := by rw [hk]; omega
      rw [hq2, bind_ok]
      step as ⟨i, hi⟩
      rw [hk] at hi
      step as ⟨i1, hi1⟩
      have e1 : i1.val * k.val = q2.val * (2 * B) + 2 * B := by rw [hi1, hk, Nat.succ_mul]
      step as ⟨i2, hi2⟩
      step with index_range_spec as ⟨X, hXl, hX⟩
      have hXl' : X.length = 2 * B := by rw [hXl, hi2, e1, hi, Nat.add_sub_cancel_left]
      step as ⟨i3, hi3⟩
      rw [hk] at hi3
      step as ⟨i4, hi4⟩
      have e2 : i4.val * k.val = p.val * (2 * B) + 2 * B := by rw [hi4, hk, Nat.succ_mul]
      step as ⟨i5, hi5⟩
      step with index_range_spec as ⟨H, hHl, hH⟩
      have hHl' : H.length = 2 * B := by rw [hHl, hi5, e2, hi3, Nat.add_sub_cancel_left]
      step with add_product_f32_spec (B := B) as ⟨a1, ha1l, ha1⟩
      refine ⟨by omega, by omega, by omega, by rw [hi4, hq2v, Nat.add_sub_cancel], ?_, by omega⟩
      intro n hn
      obtain ⟨m, hm⟩ : ∃ m, p.val = m + 1 := ⟨p.val - 1, by omega⟩
      have hv' := hv n hn
      rw [hm, Nat.add_sub_cancel] at hv'
      rw [ha1 n hn, hi4, Nat.add_sub_cancel, hm, spectrumSum, hv']
      congr 1
      refine binProduct_congr _ _ (fun k hk => ?_) (fun k hk => ?_) n hn
      · rw [hX k (by omega), slotSpectrum, ← hm, ← hq2v, hi]
      · rw [hH k (by omega), partitionSpectrum, ← hm, hi3]
    · simp only [WP.spec_ok]
      have : p.val = parts.val := by scalar_tac
      exact ⟨hl, fun i hi => by have := hv i hi; rwa [‹p.val = parts.val›] at this⟩
  · refine ⟨rfl, le_rfl, hP, ?_, h0⟩
    exact (Nat.mod_eq_of_lt hs).symm

/-- **Steps 3 and 4**, for the new slot `s`: never fail; `time` becomes the inverse transform of the
sum of the products. -/
theorem apply_filter_f32_spec (acc time fdl spectra scratch trig : Slice Float32)
    (s parts : Std.Usize) (b : ℕ) (hb : b ≤ 29) (hP : 0 < parts.val) (hs : s.val < parts.val)
    (hf : fdl.length = parts.val * (2 * 2 ^ b)) (hsp : spectra.length = fdl.length)
    (ha : acc.length = 2 * 2 ^ b) (ht : time.length = 2 * 2 ^ b)
    (hsc : 2 * 2 ^ b ≤ scratch.length) (htr : trigLen (2 * 2 ^ b) ≤ trig.length) :
    apply_filter_f32 acc time fdl spectra s parts scratch trig ⦃ acc' time' scratch' =>
      acc'.length = acc.length ∧ time'.length = time.length ∧ scratch'.length = scratch.length ∧
      ∀ i < 2 ^ b, vals time'.val (2 ^ b + i) =
        filterOut (inv_f32 trig b) mulRe mulIm (2 ^ b) parts.val
          (slotSpectrum (2 * 2 ^ b) parts.val s.val (vals fdl.val))
          (partitionSpectrum (2 * 2 ^ b) (vals spectra.val)) i ⦄ := by
  have hK : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b
  have hB : 0 < 2 ^ b := by positivity
  have room : ∀ n < parts.val, n * (2 * 2 ^ b) + 2 * 2 ^ b ≤ fdl.length := fun n hn => by
    rw [hf, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hn
  have hPB : parts.val ≤ fdl.length := by
    rw [hf]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hmax : fdl.length ≤ Usize.max := by scalar_tac
  have r1 := room s.val hs
  have r2 := room 0 hP
  have hal : (Slice.len acc).val = 2 * 2 ^ b := by simpa using ha
  have m1 : s.val * (Slice.len acc).val ≤ Usize.max := by rw [hal]; omega
  unfold apply_filter_f32
  step as ⟨i, hi⟩
  rw [hal] at hi
  step as ⟨i1, hi1⟩
  have e1 : i1.val * (Slice.len acc).val = s.val * (2 * 2 ^ b) + 2 * 2 ^ b := by
    rw [hi1, hal, Nat.succ_mul]
  step as ⟨i2, hi2⟩
  step with index_range_spec as ⟨X, hXl, hX⟩
  have hXl' : X.length = 2 * 2 ^ b := by rw [hXl, hi2, e1, hi, Nat.add_sub_cancel_left]
  step with index_range_spec as ⟨H, hHl, hH⟩
  step with first_product_f32_spec (B := 2 ^ b) as ⟨a1, ha1l, ha1⟩
  step with apply_filter_f32_loop_spec (B := 2 ^ b) as ⟨a2, ha2l, ha2⟩
  · intro n hn
    rw [ha1 n hn, spectrumSum]
    refine binProduct_congr _ _ (fun k hk => ?_) (fun k hk => ?_) n hn
    · rw [hX k (by omega), slotSpectrum, Nat.add_zero, Nat.mod_eq_of_lt hs, hi]
    · rw [hH k (by rw [hal]; simpa using hk), partitionSpectrum, Nat.zero_mul]
  have htr' : trigLen a2.length ≤ trig.length := by rw [ha2l, ha1l, ha]; exact htr
  step with inverse_f32_eq (bits := b + 1) as ⟨ok', time', scratch', hok, ht', hs', _⟩
  have hl : time'.val.length = a2.length := by rw [ht']; simp
  refine ⟨by omega, by simp only [Slice.length] at *; omega, hs', fun i hi => ?_⟩
  rw [vals_eq _ _ (by simp only [Slice.length] at *; omega)]
  simp only [ht', List.getElem_map, List.getElem_range]
  exact inverse_congr _ _ _ _ (fun k hk => ha2 k (by omega)) _ (by omega)

/-! ## One block -/

/-- **One block**, in binary32. For blocks of `B = 2^b` samples with `b ≤ 29`, `P ≥ 1` partitions
and buffers of the stated sizes (`K = 2·B`), `process_f32` never fails and returns `true`; with
`s = prevSlot slot P` the new slot, each operation in binary32 in the order `Basic.lean` writes:
`input` becomes `pushBlock` of the old one and the block; the delay line `fdl` changes only in slot
`s`, which becomes the forward transform of the new `input`; and output sample `i` is `filterOut` of
the new delay line and the filter's `spectra`. -/
theorem process_f32_eq (spectra input fdl acc time scratch trig audio : Slice Float32)
    (slot : Std.Usize) (b P : ℕ) (hb : b ≤ 29) (hP : 0 < P) (ha : audio.length = 2 ^ b)
    (hf : fdl.length = P * (2 * 2 ^ b)) (hsp : spectra.length = fdl.length)
    (hin : input.length = 2 * 2 ^ b) (hac : acc.length = 2 * 2 ^ b)
    (hti : time.length = 2 * 2 ^ b) (hsc : 2 * 2 ^ b ≤ scratch.length)
    (htr : trigLen (2 * 2 ^ b) ≤ trig.length) :
    process_f32 spectra input fdl slot acc time scratch trig audio
      ⦃ done input' fdl' slot' acc' time' scratch' audio' => done = true ∧
        slot'.val = prevSlot slot.val P ∧
        input'.val = (List.range (2 * 2 ^ b)).map
          (pushBlock (2 ^ b) (vals input.val) (vals audio.val)) ∧
        fdl'.val = (List.range (P * (2 * 2 ^ b))).map (storeSlot (2 * 2 ^ b) slot'.val
          (fwd_f32 trig b (pushBlock (2 ^ b) (vals input.val) (vals audio.val)))
          (vals fdl.val)) ∧
        audio'.val = (List.range (2 ^ b)).map (filterOut (inv_f32 trig b) mulRe mulIm
          (2 ^ b) P (slotSpectrum (2 * 2 ^ b) P slot'.val (vals fdl'.val))
          (partitionSpectrum (2 * 2 ^ b) (vals spectra.val))) ∧
        acc'.length = acc.length ∧ time'.length = time.length ∧
        scratch'.length = scratch.length ⦄ := by
  have hv : ValidStream audio.length spectra.length input.length fdl.length acc.length time.length
      scratch.length trig.length := by
    rw [ha]; exact ⟨⟨b, hb, rfl⟩, ⟨P, hP, hf⟩, hsp, hin, hac, hti, hsc, htr⟩
  unfold process_f32
  step with stream_partitions_spec as ⟨parts, hparts⟩
  obtain ⟨hP0, hfp, -⟩ := hparts.resolve_right fun h => h.2 (by simpa using hv)
  obtain rfl : P = parts.val := by
    have h2 : fdl.length = parts.val * (2 * audio.length) := by simpa using hfp
    rw [ha, hf] at h2
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h2
  rw [ite_eq_right (by intro h; rw [h] at hP; exact absurd hP (by simp))]
  step with push_block_f32_spec as ⟨input', hil, hi⟩
  rw [ha] at hi
  step with previous_slot_spec as ⟨s, hs⟩
  have hsP : s.val < parts.val := by rw [hs]; exact prevSlot_lt _ hP
  step with store_spectrum_f32_spec (b := b) (P := parts.val) as ⟨fdl', scratch1, hfl, hsl1, hfv⟩
  step with apply_filter_f32_spec (b := b) as ⟨acc', time', scratch', hal, htl, hsl, htv⟩
  step with copy_output_f32_spec as ⟨audio', hol, hov⟩
  have e2 : (s.val + 1) * (2 * 2 ^ b) = s.val * (2 * 2 ^ b) + 2 * 2 ^ b := Nat.succ_mul _ _
  have l1 : input'.val.length = 2 * 2 ^ b := by change input'.length = _; omega
  have l2 : fdl'.val.length = parts.val * (2 * 2 ^ b) := by change fdl'.length = _; omega
  have l3 : audio'.val.length = 2 ^ b := by change audio'.length = _; omega
  refine ⟨hs, eq_map_range l1 hi, ?_, ?_, by omega⟩
  · refine eq_map_range l2 fun k _ => ?_
    rw [hfv]
    unfold storeSlot
    split_ifs with h
    · rw [e2] at h
      exact forward_congr _ _ (b + 1) (fun k hk => hi k (by rw [pow_succ'] at hk; omega)) _
        (by rw [pow_succ']; omega)
    · rfl
  · refine eq_map_range l3 fun i hi => ?_
    rw [hov i (by omega), ha, htv i hi]

/-- `process_f32` returns `false` and writes nothing when a size is not valid. -/
theorem process_f32_invalid (spectra input fdl acc time scratch trig audio : Slice Float32)
    (slot : Std.Usize) (h : ¬ ValidStream audio.length spectra.length input.length fdl.length
      acc.length time.length scratch.length trig.length) :
    process_f32 spectra input fdl slot acc time scratch trig audio =
      ok (false, input, fdl, slot, acc, time, scratch, audio) := by
  unfold process_f32
  obtain ⟨P, hP, hPv⟩ := delay.exists_ok_of_spec (stream_partitions_spec (Slice.len audio)
    (Slice.len spectra) (Slice.len input) (Slice.len fdl) (Slice.len acc) (Slice.len time)
    (Slice.len scratch) (Slice.len trig))
  have h0 : P = 0#usize := by
    rcases hPv with h1 | h1
    · exact absurd (by simpa using h1.2.2) h
    · scalar_tac
  simp only [hP, bind_ok, h0, ↓reduceIte]

/-- **`process_f32` never fails**, for any arguments. -/
theorem process_f32_ok (spectra input fdl acc time scratch trig audio : Slice Float32)
    (slot : Std.Usize) :
    ∃ r, process_f32 spectra input fdl slot acc time scratch trig audio = ok r := by
  by_cases h : ValidStream audio.length spectra.length input.length fdl.length acc.length
      time.length scratch.length trig.length
  · obtain ⟨⟨b, hb, hB⟩, ⟨P, hP, hf⟩, hsp, hi, ha, ht, hs, htr⟩ := h
    rw [hB] at hf hi ha ht hs htr
    obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec (process_f32_eq spectra input fdl acc time
      scratch trig audio slot b P hb hP hB hf hsp hi ha ht hs htr)
    exact ⟨r, hr⟩
  · exact ⟨_, process_f32_invalid _ _ _ _ _ _ _ _ _ h⟩

/-! ## The block in which the filter changes -/

/-- **The crossfade block**, in binary32: under the conditions of `process_f32_eq`, with a
second filter `spectra_new` and work buffers `acc_new` and `time_new` of the same sizes,
`process_crossfade_f32` never fails and returns `true`; the new `input`, `fdl` and `slot` are
those of `process_f32`, and output sample `i` is the linear crossfade of the two filters'
outputs at position `fadeGain_f32 B i`. -/
theorem process_crossfade_f32_eq (spectra_old spectra_new input fdl acc acc_new time time_new
    scratch trig audio : Slice Float32) (slot : Std.Usize) (b P : ℕ) (hb : b ≤ 29) (hP : 0 < P)
    (ha : audio.length = 2 ^ b) (hf : fdl.length = P * (2 * 2 ^ b))
    (hso : spectra_old.length = fdl.length) (hsn : spectra_new.length = fdl.length)
    (hin : input.length = 2 * 2 ^ b) (hac : acc.length = 2 * 2 ^ b)
    (hacn : acc_new.length = 2 * 2 ^ b) (hti : time.length = 2 * 2 ^ b)
    (htin : time_new.length = 2 * 2 ^ b) (hsc : 2 * 2 ^ b ≤ scratch.length)
    (htr : trigLen (2 * 2 ^ b) ≤ trig.length) :
    process_crossfade_f32 spectra_old spectra_new input fdl slot acc acc_new time time_new scratch
      trig audio
      ⦃ done input' fdl' slot' acc' acc_new' time' time_new' scratch' audio' => done = true ∧
        slot'.val = prevSlot slot.val P ∧
        input'.val = (List.range (2 * 2 ^ b)).map
          (pushBlock (2 ^ b) (vals input.val) (vals audio.val)) ∧
        fdl'.val = (List.range (P * (2 * 2 ^ b))).map (storeSlot (2 * 2 ^ b) slot'.val
          (fwd_f32 trig b (pushBlock (2 ^ b) (vals input.val) (vals audio.val)))
          (vals fdl.val)) ∧
        audio'.val = (List.range (2 ^ b)).map (fun i =>
          crossfade.linMix_f32 (fadeGain_f32 (2 ^ b) i)
          (filterOut (inv_f32 trig b) mulRe mulIm (2 ^ b) P
            (slotSpectrum (2 * 2 ^ b) P slot'.val (vals fdl'.val))
            (partitionSpectrum (2 * 2 ^ b) (vals spectra_old.val)) i)
          (filterOut (inv_f32 trig b) mulRe mulIm (2 ^ b) P
            (slotSpectrum (2 * 2 ^ b) P slot'.val (vals fdl'.val))
            (partitionSpectrum (2 * 2 ^ b) (vals spectra_new.val)) i)) ∧
        acc'.length = acc.length ∧ acc_new'.length = acc_new.length ∧ time'.length = time.length ∧
        time_new'.length = time_new.length ∧ scratch'.length = scratch.length ⦄ := by
  have hv : ValidStream audio.length spectra_old.length input.length fdl.length acc.length
      time.length scratch.length trig.length := by
    rw [ha]; exact ⟨⟨b, hb, rfl⟩, ⟨P, hP, hf⟩, hso, hin, hac, hti, hsc, htr⟩
  unfold process_crossfade_f32
  step with stream_partitions_spec as ⟨parts, hparts⟩
  obtain ⟨hP0, hfp, -⟩ := hparts.resolve_right fun h => h.2 (by simpa using hv)
  obtain rfl : P = parts.val := by
    have h2 : fdl.length = parts.val * (2 * audio.length) := by simpa using hfp
    rw [ha, hf] at h2
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h2
  rw [ite_eq_right (by intro h; rw [h] at hP; exact absurd hP (by simp)),
    ite_eq_right (by simp; scalar_tac), ite_eq_right (by simp; scalar_tac),
    ite_eq_right (by simp; scalar_tac)]
  step with push_block_f32_spec as ⟨input', hil, hi⟩
  rw [ha] at hi
  step with previous_slot_spec as ⟨s, hs⟩
  have hsP : s.val < parts.val := by rw [hs]; exact prevSlot_lt _ hP
  step with store_spectrum_f32_spec (b := b) (P := parts.val) as ⟨fdl', scratch1, hfl, hsl1, hfv⟩
  step with apply_filter_f32_spec (b := b) as ⟨acc', time', scratch2, hal, htl, hsl, htv⟩
  step with apply_filter_f32_spec (b := b) as ⟨accn', timen', scratch', haln, htln, hsln, htvn⟩
  step with crossfade_output_f32_spec as ⟨audio', hol, hov⟩
  have e2 : (s.val + 1) * (2 * 2 ^ b) = s.val * (2 * 2 ^ b) + 2 * 2 ^ b := Nat.succ_mul _ _
  have l1 : input'.val.length = 2 * 2 ^ b := by change input'.length = _; omega
  have l2 : fdl'.val.length = parts.val * (2 * 2 ^ b) := by change fdl'.length = _; omega
  have l3 : audio'.val.length = 2 ^ b := by change audio'.length = _; omega
  refine ⟨hs, eq_map_range l1 hi, ?_, ?_, by omega⟩
  · refine eq_map_range l2 fun k _ => ?_
    rw [hfv]
    unfold storeSlot
    split_ifs with h
    · rw [e2] at h
      exact forward_congr _ _ (b + 1) (fun k hk => hi k (by rw [pow_succ'] at hk; omega)) _
        (by rw [pow_succ']; omega)
    · rfl
  · refine eq_map_range l3 fun i hi => ?_
    rw [hov i (by omega), ha, htv i hi, htvn i hi]

/-- `process_crossfade_f32` returns `false` and writes nothing when a size is not valid. -/
theorem process_crossfade_f32_invalid (spectra_old spectra_new input fdl acc acc_new time
    time_new scratch trig audio : Slice Float32) (slot : Std.Usize)
    (h : ¬ (ValidStream audio.length spectra_old.length input.length fdl.length acc.length
        time.length scratch.length trig.length ∧
      ValidStream audio.length spectra_new.length input.length fdl.length acc_new.length
        time_new.length scratch.length trig.length)) :
    process_crossfade_f32 spectra_old spectra_new input fdl slot acc acc_new time time_new scratch
      trig audio =
      ok (false, input, fdl, slot, acc, acc_new, time, time_new, scratch, audio) := by
  unfold process_crossfade_f32
  obtain ⟨P, hP, hPv⟩ := delay.exists_ok_of_spec (stream_partitions_spec (Slice.len audio)
    (Slice.len spectra_old) (Slice.len input) (Slice.len fdl) (Slice.len acc) (Slice.len time)
    (Slice.len scratch) (Slice.len trig))
  simp only [hP, bind_ok]
  by_cases h0 : P = 0#usize
  · rw [ite_eq_left h0]
  rw [ite_eq_right h0]
  by_cases h1 : spectra_new.length = fdl.length
  swap
  · rw [ite_eq_left (by simp; scalar_tac)]
  rw [ite_eq_right (by simp; scalar_tac)]
  by_cases h2 : acc_new.length = input.length
  swap
  · rw [ite_eq_left (by simp; scalar_tac)]
  rw [ite_eq_right (by simp; scalar_tac)]
  by_cases h3 : time_new.length = input.length
  swap
  · rw [ite_eq_left (by simp; scalar_tac)]
  exfalso
  rcases hPv with h4 | h4
  · have hv : ValidStream audio.length spectra_old.length input.length fdl.length acc.length
        time.length scratch.length trig.length := by simpa using h4.2.2
    refine h ⟨hv, ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hv
    exact ⟨a1, a2, h1, a4, by omega, by omega, a7, a8⟩
  · exact h0 (by scalar_tac)

/-- **`process_crossfade_f32` never fails**, for any arguments. -/
theorem process_crossfade_f32_ok (spectra_old spectra_new input fdl acc acc_new time
    time_new scratch trig audio : Slice Float32) (slot : Std.Usize) :
    ∃ r, process_crossfade_f32 spectra_old spectra_new input fdl slot acc acc_new time time_new
      scratch trig audio = ok r := by
  by_cases h : ValidStream audio.length spectra_old.length input.length fdl.length acc.length
      time.length scratch.length trig.length ∧
    ValidStream audio.length spectra_new.length input.length fdl.length acc_new.length
      time_new.length scratch.length trig.length
  · obtain ⟨⟨⟨b, hb, hB⟩, ⟨P, hP, hf⟩, hso, hi, ha, ht, hs, htr⟩, -, -, hsn, -, han, htn, -, -⟩ := h
    rw [hB] at hf hi ha ht hs htr han htn
    obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec (process_crossfade_f32_eq spectra_old spectra_new
      input fdl acc acc_new time time_new scratch trig audio slot b P hb hP hB hf hso hsn hi
      ha han ht htn hs htr)
    exact ⟨r, hr⟩
  · exact ⟨_, process_crossfade_f32_invalid _ _ _ _ _ _ _ _ _ _ _ _ h⟩

/-- **The crossfade block from two calls of `process_f32`.** If, from the same state and block,
`process_f32` returns `true` with the filter `spectra_old`, giving `out_old`, and with
`spectra_new`, giving `out_new`, then the crossfade block's output sample `i` is
the linear crossfade of `out_old[i]` and `out_new[i]` at position `fadeGain_f32 B i`, and it leaves
the state (`input`, `fdl`, `slot`) either call leaves. -/
theorem process_crossfade_f32_eq_process (spectra_old spectra_new input fdl acc acc_new
    time time_new scratch trig audio inputo inputn fdlo fdln acco accn timeo timen
    scratcho scratchn out_old out_new : Slice Float32) (slot sloto slotn : Std.Usize)
    (ho : process_f32 spectra_old input fdl slot acc time scratch trig audio =
      ok (true, inputo, fdlo, sloto, acco, timeo, scratcho, out_old))
    (hn : process_f32 spectra_new input fdl slot acc_new time_new scratch trig audio =
      ok (true, inputn, fdln, slotn, accn, timen, scratchn, out_new)) :
    process_crossfade_f32 spectra_old spectra_new input fdl slot acc acc_new time time_new scratch
      trig audio
      ⦃ done input' fdl' slot' _ _ _ _ _ audio' => done = true ∧
        audio'.val = (List.range audio.length).map (fun i =>
          crossfade.linMix_f32 (fadeGain_f32 audio.length i)
            (vals out_old.val i) (vals out_new.val i)) ∧
        (input' = inputo ∧ fdl' = fdlo ∧ slot' = sloto) ∧
        (input' = inputn ∧ fdl' = fdln ∧ slot' = slotn) ⦄ := by
  have vo : ValidStream audio.length spectra_old.length input.length fdl.length acc.length
      time.length scratch.length trig.length := by
    by_contra h
    rw [process_f32_invalid _ _ _ _ _ _ _ _ _ h] at ho
    simp at ho
  have vn : ValidStream audio.length spectra_new.length input.length fdl.length acc_new.length
      time_new.length scratch.length trig.length := by
    by_contra h
    rw [process_f32_invalid _ _ _ _ _ _ _ _ _ h] at hn
    simp at hn
  obtain ⟨⟨b, hb, hB⟩, ⟨P, hP, hf⟩, hso, hi, ha, ht, hs, htr⟩ := vo
  obtain ⟨-, -, hsn, -, han, htn, -, -⟩ := vn
  rw [hB] at hf hi ha ht hs htr han htn
  have eo := process_f32_eq spectra_old input fdl acc time scratch trig audio slot b P hb hP
    hB hf hso hi ha ht hs htr
  have en := process_f32_eq spectra_new input fdl acc_new time_new scratch trig audio slot b P
    hb hP hB hf hsn hi han htn hs htr
  rw [ho, WP.spec_ok] at eo
  rw [hn, WP.spec_ok] at en
  obtain ⟨-, o1, o2, o3, o4, -⟩ := eo
  obtain ⟨-, n1, n2, n3, n4, -⟩ := en
  obtain ⟨⟨d, inp, fd, sl, a, an, t, tn, sc, au⟩, hr, hd, h1, h2, h3, h4, -⟩ :=
    delay.exists_ok_of_spec
    (process_crossfade_f32_eq spectra_old spectra_new input fdl acc acc_new time time_new scratch
      trig audio slot b P hb hP hB hf hso hsn hi ha han ht htn hs htr)
  rw [hr, WP.spec_ok]
  have s1 : sl = sloto := UScalar.eq_of_val_eq (h1.trans o1.symm)
  have s2 : sl = slotn := UScalar.eq_of_val_eq (h1.trans n1.symm)
  subst s1
  subst s2
  have f1 : fd = fdlo := Slice.ext _ _ (h3.trans o3.symm)
  have f2 : fd = fdln := Slice.ext _ _ (h3.trans n3.symm)
  refine ⟨hd, ?_, ⟨Slice.ext _ _ (h2.trans o2.symm), f1, rfl⟩,
    ⟨Slice.ext _ _ (h2.trans n2.symm), f2, rfl⟩⟩
  have get : ∀ (l : Slice Float32) (g : ℕ → Float32), l.val = (List.range (2 ^ b)).map g →
      ∀ i < 2 ^ b, vals l.val i = g i := fun l g hl i hi => by
    rw [vals_eq _ _ (by rw [hl]; simpa using hi)]
    simp only [hl, List.getElem_map, List.getElem_range]
  rw [h4, hB]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [get _ _ o4 i hi, get _ _ n4 i hi, f1, ← f2, f1]

/-! ## Block after block -/

/-- **One block of a stream**, in binary32: if `process_f32` returns `true` from the state
`StateAfter` for `j` calls of a stream `x`, on block `j` of `x`, then it leaves `StateAfter` for
`j + 1` calls, and sample `i` of its output is `filterOut` of the spectra of `x` up to that block
and the filter's. -/
theorem process_f32_step (b P j : ℕ) (hP : 0 < P) (trig : Slice Float32) (x : ℕ → Float32)
    {spectra input input' fdl fdl' acc time scratch audio acc' time' scratch' out : Slice Float32}
    {slot slot' : Std.Usize} (hal : audio.length = 2 ^ b)
    (ha : ∀ i < 2 ^ b, vals audio.val i = x (j * 2 ^ b + i)) (hil : input.length = 2 * 2 ^ b)
    (hfl : fdl.length = P * (2 * 2 ^ b))
    (hst : StateAfter (fwd_f32 trig b) complex.zero_f32 (2 ^ b) P x j (vals input.val)
      (vals fdl.val) slot.val)
    (hc : process_f32 spectra input fdl slot acc time scratch trig audio =
      ok (true, input', fdl', slot', acc', time', scratch', out)) :
    (input'.length = 2 * 2 ^ b ∧ fdl'.length = P * (2 * 2 ^ b) ∧
      StateAfter (fwd_f32 trig b) complex.zero_f32 (2 ^ b) P x (j + 1) (vals input'.val)
        (vals fdl'.val) slot'.val) ∧
    out.val = (List.range (2 ^ b)).map
      (filterOut (inv_f32 trig b) mulRe mulIm (2 ^ b) P
        (pastSpectrum (fwd_f32 trig b) complex.zero_f32 (2 ^ b) x j)
        (partitionSpectrum (2 * 2 ^ b) (vals spectra.val))) := by
  have hv : ValidStream audio.length spectra.length input.length fdl.length
      acc.length time.length scratch.length trig.length := by
    by_contra h
    rw [process_f32_invalid _ _ _ _ _ _ _ _ _ h] at hc
    simp at hc
  obtain ⟨⟨c, hcb, hBc⟩, -, hsp, -, hac, hti, hsc, htr⟩ := hv
  obtain rfl : b = c := Nat.pow_right_injective le_rfl (hal.symm.trans hBc)
  rw [hal] at hac hti hsc htr
  have hs := process_f32_eq _ _ _ _ _ _ _ _ slot b P hcb hP hal hfl hsp hil hac hti
    hsc htr
  rw [hc, WP.spec_ok] at hs
  obtain ⟨-, hs1, hs2, hs3, hs4, -⟩ := hs
  have hil' : input'.length = 2 * 2 ^ b := by
    have := congrArg List.length hs2; simpa using this
  have hfl' : fdl'.length = P * (2 * 2 ^ b) := by
    have := congrArg List.length hs3; simpa using this
  have hiv : ∀ k < 2 * 2 ^ b, vals input'.val k =
      pushBlock (2 ^ b) (vals input.val) (vals audio.val) k := fun k hk => by
    rw [vals_eq _ _ (by simp only [Slice.length] at hil'; omega)]
    simp only [hs2, List.getElem_map, List.getElem_range]
  have hfv : ∀ k < P * (2 * 2 ^ b), vals fdl'.val k = storeSlot (2 * 2 ^ b)
      slot'.val (fwd_f32 trig b
        (pushBlock (2 ^ b) (vals input.val) (vals audio.val))) (vals fdl.val) k :=
    fun k hk => by
      rw [vals_eq _ _ (by simp only [Slice.length] at hfl'; omega)]
      simp only [hs3, List.getElem_map, List.getElem_range]
  obtain ⟨⟨st1, st2⟩, hpast⟩ := hst.step hP ha
    (fun s s' h k hk => forward_congr _ _ (b + 1)
      (fun k hk => h k (by rw [pow_succ'] at hk; omega)) k (by rw [pow_succ']; omega))
    (X := fwd_f32 trig b (pushBlock (2 ^ b) (vals input.val) (vals audio.val)))
    (fun _ _ => rfl)
  rw [← hs1] at st2 hpast
  have hslot : ∀ p < P, ∀ k < 2 * 2 ^ b,
      slotSpectrum (2 * 2 ^ b) P slot'.val (vals fdl'.val) p k =
        slotSpectrum (2 * 2 ^ b) P slot'.val (storeSlot (2 * 2 ^ b)
          slot'.val (fwd_f32 trig b (pushBlock (2 ^ b) (vals input.val)
            (vals audio.val))) (vals fdl.val)) p k := by
    intro p _ k hk
    refine hfv _ ?_
    have := Nat.mul_le_mul_right (2 * 2 ^ b) (Nat.succ_le_of_lt (Nat.mod_lt
      (slot'.val + p) hP))
    rw [Nat.succ_mul] at this
    omega
  refine ⟨⟨hil', hfl', fun k hk => by rw [hiv k hk]; exact st1 k hk, fun p hp k hk => by
    rw [hslot p hp k hk]; exact st2 p hp k hk⟩, ?_⟩
  rw [hs4]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  exact inverse_congr _ _ _ _ (fun k hk => spectrumSum_congr _ _ _
    (fun r hr k hk => by rw [hslot r (by omega) k hk, hpast r (by omega) k hk])
    (fun _ _ _ _ => rfl) k (by rw [pow_succ'] at hk; omega)) _ (by rw [pow_succ']; omega)

/-- **A stream of blocks**, in binary32: call `process_f32` for `n` blocks of `B = 2^b` samples,
each time with the state the call before left (`input`, `fdl`, `slot` at `j` are what call `j`
is given), starting from `reset_f32`. If every call returns `true`, then before each call `j`, and
after the last, the state is `StateAfter` for `j` calls: slot `(slot + p) mod P` of the delay line
holds exactly the forward transform of the input buffer of the call `p` before the last one, and
zeros when there was none. And sample `i` of the output of call `j` is `filterOut` of those
spectra and the filter's. The filter may differ from call to call. -/
theorem process_f32_calls (b P n : ℕ) (hP : 0 < P) (trig : Slice Float32)
    (spectra input fdl acc time scratch audio acc' time' scratch' out : ℕ → Slice Float32)
    (slot : ℕ → Std.Usize) (input₀ fdl₀ : Slice Float32) (slot₀ : Std.Usize)
    (ha : ∀ j < n, (audio j).length = 2 ^ b) (hf : fdl₀.length = P * (2 * 2 ^ b))
    (hin : input₀.length = 2 * 2 ^ b)
    (h0 : reset_f32 input₀ fdl₀ slot₀ = ok (input 0, fdl 0, slot 0))
    (hcall : ∀ j < n, process_f32 (spectra j) (input j) (fdl j) (slot j) (acc j) (time j)
      (scratch j) trig (audio j) =
        ok (true, input (j + 1), fdl (j + 1), slot (j + 1), acc' j, time' j, scratch' j, out j)) :
    (∀ j ≤ n, StateAfter (fwd_f32 trig b) complex.zero_f32 (2 ^ b) P
      (fun t => vals (audio (t / 2 ^ b)).val (t % 2 ^ b)) j (vals (input j).val) (vals (fdl j).val)
      (slot j).val) ∧
    ∀ j < n, (out j).val = (List.range (2 ^ b)).map
      (filterOut (inv_f32 trig b) mulRe mulIm (2 ^ b) P
        (pastSpectrum (fwd_f32 trig b) complex.zero_f32 (2 ^ b)
          (fun t => vals (audio (t / 2 ^ b)).val (t % 2 ^ b)) j)
        (partitionSpectrum (2 * 2 ^ b) (vals (spectra j).val))) := by
  have hB : 0 < 2 ^ b := by positivity
  set x : ℕ → Float32 := fun t => vals (audio (t / 2 ^ b)).val (t % 2 ^ b) with hx
  have hax : ∀ j, ∀ i < 2 ^ b, vals (audio j).val i = x (j * 2 ^ b + i) := by
    intro j i hi
    rw [hx]
    beta_reduce
    rw [Nat.mul_comm j, Nat.mul_add_div hB, Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hi]
  -- One call, from the state before it.
  have one := fun j (hj : j < n) hil hfl hst =>
    process_f32_step b P j hP trig x (ha j hj) (hax j) hil hfl hst (hcall j hj)
  -- The state before each call.
  have hr := reset_f32_eq input₀ fdl₀ slot₀
  rw [h0, WP.spec_ok] at hr
  obtain ⟨hr1, hr2, hr3⟩ := hr
  have all : ∀ j ≤ n, (input j).length = 2 * 2 ^ b ∧ (fdl j).length = P * (2 * 2 ^ b) ∧
      StateAfter (fwd_f32 trig b) complex.zero_f32 (2 ^ b) P x j (vals (input j).val)
        (vals (fdl j).val) (slot j).val := by
    intro j
    induction j with
    | zero =>
      intro _
      have e1 : (input 0).length = 2 * 2 ^ b := by
        have := congrArg List.length hr1; simpa [hin] using this
      have e2 : (fdl 0).length = P * (2 * 2 ^ b) := by
        have := congrArg List.length hr2; simpa [hf] using this
      refine ⟨e1, e2, fun k hk => ?_, fun p _ k hk => ?_⟩
      · rw [vals_eq _ _ (by simp only [Slice.length] at e1; omega)]
        simp [hr1]
      · have := Nat.mul_le_mul_right (2 * 2 ^ b) (Nat.succ_le_of_lt (Nat.mod_lt
          ((slot 0).val + p) hP))
        rw [Nat.succ_mul] at this
        rw [slotSpectrum, vals_eq _ _ (by simp only [Slice.length] at e2; omega)]
        simp [hr2]
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      exact (one j (by omega) h1 h2 h3).1
  exact ⟨fun j hj => (all j hj).2.2, fun j hj => by
    obtain ⟨h1, h2, h3⟩ := all j hj.le
    exact (one j hj h1 h2 h3).2⟩

end conjure_dsp_lib.convolution

end
