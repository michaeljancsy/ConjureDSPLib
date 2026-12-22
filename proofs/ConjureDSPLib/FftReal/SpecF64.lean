module

public import ConjureDSPLib.FftReal.Spec
public import ConjureDSPLib.Gain.SpecF64
public import ConjureDSPLib.Delay.Basic
public import ConjureDSPLib.Complex.BridgeF64

/-!
# The real FFT in f64: what the translated Rust does

About the `_f64` functions of `src/fft_real.rs`, as Aeneas translated them. This file proves, for
any arguments:

1. `forward_f64_ok`, `inverse_f64_ok`, `init_trig_f64_ok`, `rescale_f64_ok`: they never fail.
2. `forward_f64_eq`, `inverse_f64_eq`: for valid sizes, the output is exactly `forward` or
   `inverse` of `Basic.lean` with every operation in Lean's `Float` (IEEE binary64), and `scratch`
   changes only in its first `n` numbers, for `n ≥ 8`; `forward_f64_invalid`,
   `inverse_f64_invalid`: for other sizes they return `false` and write nothing.
3. `init_trig_f64_eq`, `init_trig_f64_invalid`: entry `k` of the table is `trigEntry_f64 k`, which
   is `libm.cosModel_f64` of the stated argument (`trigEntry_f64_level`).
4. `rescale_f64_eq`: every element is multiplied by `1.0 / n`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.fft_real

/-- `√2/2` in binary64: `core::f64::consts::FRAC_1_SQRT_2`, bits `0x3FE6A09E667F3BCD`. -/
def sqrt2_2_f64 : Float := Float.ofBits 0x3FE6A09E667F3BCD

theorem SQRT2_2_F64_eq : SQRT2_2_F64 = sqrt2_2_f64 := by
  unfold SQRT2_2_F64 core.f64.consts.FRAC_1_SQRT_2
  rfl

/-! ## The passes -/

set_option maxHeartbeats 1600000 in
/-- The butterflies of one forward block: never fail, write outputs `r` of `directBlock` other
than `0`, `h`, `2h` and `3h`, and change nothing else. -/
theorem direct_block_f64_loop_spec (df sf trig : Slice Float) (nbr b h : Std.Usize)
    (hh : 4 ≤ h.val) (hnbr : nbr.val = 2 * h.val) (hsf : b.val + 4 * h.val ≤ sf.length)
    (hdf : b.val + 4 * h.val ≤ df.length) (ht : 2 * h.val - 4 ≤ trig.length) :
    direct_block_f64_loop df sf trig nbr b h 1#usize ⦃ d => d.length = df.length ∧
      vals d.val = fun k => if DirectDone b.val h.val h.val k
        then directBlock (level (vals trig.val) h.val) h.val
          (fun r => vals sf.val (b.val + r)) (k - b.val)
        else vals df.val k ⦄ := by
  unfold direct_block_f64_loop
  have hmax : sf.length ≤ Usize.max := by scalar_tac
  apply loop.spec_decr_nat (fun x => h.val - x.2.val)
    (fun x => x.1.length = df.length ∧ 1 ≤ x.2.val ∧ x.2.val ≤ h.val ∧
      vals x.1.val = fun k => if DirectDone b.val h.val x.2.val k
        then directBlock (level (vals trig.val) h.val) h.val
          (fun r => vals sf.val (b.val + r)) (k - b.val)
        else vals df.val k)
  · rintro ⟨d, i⟩ ⟨hl, hi1, hih, hd⟩
    simp only at hl hi1 hih hd
    simp only [direct_block_f64_loop.body]
    split
    · rename_i hlt
      have hi0 : 0 < i.val := by omega
      have hi2 : i.val < h.val := by scalar_tac
      step as ⟨i1, hi1v⟩
      step as ⟨i2, hi2v⟩
      step with index_spec as ⟨c, hc⟩
      step as ⟨i3, hi3v⟩
      step as ⟨i4, hi4v⟩
      step with index_spec as ⟨s, hs⟩
      step as ⟨i5, hi5v⟩
      step as ⟨i6, hi6v⟩
      step with index_spec as ⟨re, hre⟩
      step as ⟨i7, hi7v⟩
      step as ⟨i8, hi8v⟩
      step with index_spec as ⟨im, him⟩
      step as ⟨i9, hi9v⟩
      step with index_spec as ⟨fl, hfl⟩
      step with update_spec as ⟨d1, hd1l, hd1⟩
      step with index_spec as ⟨fl1, hfl1⟩
      step as ⟨i10, hi10v⟩
      step as ⟨i11, hi11v⟩
      step with update_spec as ⟨d2, hd2l, hd2⟩
      step as ⟨i12, hi12v⟩
      step as ⟨i13, hi13v⟩
      step with index_spec as ⟨fl2, hfl2⟩
      step as ⟨i14, hi14v⟩
      step with update_spec as ⟨d3, hd3l, hd3⟩
      step as ⟨i15, hi15v⟩
      step with index_spec as ⟨fl3, hfl3⟩
      step as ⟨i16, hi16v⟩
      step with update_spec as ⟨d4, hd4l, hd4⟩
      step as ⟨i17, hi17v⟩
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      clear hd1l hd2l hd3l hd4l hmax hsf hdf ht hl hlt
      have e9 : i9.val = b.val + i.val := hi9v
      have e11 : i11.val = b.val + (2 * h.val - i.val) := by omega
      have e14 : i14.val = b.val + (2 * h.val + i.val) := by omega
      have e16 : i16.val = b.val + (4 * h.val - i.val) := by omega
      have e6 : i6.val = b.val + (2 * h.val + i.val) := by omega
      have e8 : i8.val = b.val + (3 * h.val + i.val) := by omega
      have e13 : i13.val = b.val + (h.val + i.val) := by omega
      have e15 : i15.val = b.val + (h.val + i.val) := by omega
      have e2 : i2.val = h.val - 4 + i.val := by omega
      have e4 : i4.val = h.val - 4 + (h.val - i.val) := by omega
      rw [e2] at hc
      rw [e4] at hs
      rw [e6] at hre
      rw [e8] at him
      rw [e9] at hfl hfl1 hd1
      rw [e13] at hfl2
      rw [e15] at hfl3
      rw [e11] at hd2
      rw [e14] at hd3
      rw [e16] at hd4
      subst hc hs hre him hfl hfl1 hfl2 hfl3
      rw [hd4, hd3, hd2, hd1, hd, hi17v]
      funext k
      refine four_writes (O := fun k => directBlock (level (vals trig.val) h.val) h.val
        (fun r => vals sf.val (b.val + r)) (k - b.val)) ?_ ?_ ?_ ?_ (directDone_succ hi0 hi2) k
      · simp only [Nat.add_sub_cancel_left, directBlock_lo _ _ hi0 hi2]; rfl
      · simp only [Nat.add_sub_cancel_left, directBlock_two_h_sub _ _ hi0 hi2]; rfl
      · simp only [Nat.add_sub_cancel_left, directBlock_two_h_add _ _ hi0 hi2]; rfl
      · simp only [Nat.add_sub_cancel_left, directBlock_four_h_sub _ _ hi0 hi2]; rfl
    · rename_i hge
      simp only [WP.spec_ok]
      have : i.val = h.val := by scalar_tac
      exact ⟨hl, by rw [hd, this]⟩
  · refine ⟨rfl, le_rfl, by change 1 ≤ h.val; omega, ?_⟩
    funext k
    exact (ite_eq_right (directDone_one _ _ _)).symm

/-- One forward block: never fails, writes the outputs of `directBlock` from `b` on, and changes
nothing else. -/
theorem direct_block_f64_spec (df sf trig : Slice Float) (nbr b : Std.Usize) (h : ℕ)
    (hh : 4 ≤ h) (hnbr : nbr.val = 2 * h) (hsf : b.val + 4 * h ≤ sf.length)
    (hdf : b.val + 4 * h ≤ df.length) (ht : 2 * h - 4 ≤ trig.length) :
    direct_block_f64 df sf trig nbr b ⦃ d => d.length = df.length ∧
      vals d.val = fun k => if b.val ≤ k ∧ k < b.val + 4 * h
        then directBlock (level (vals trig.val) h) h (fun r => vals sf.val (b.val + r)) (k - b.val)
        else vals df.val k ⦄ := by
  unfold direct_block_f64
  have hmax : sf.length ≤ Usize.max := by scalar_tac
  step as ⟨h', hh'⟩
  obtain rfl : h = h'.val := by omega
  step with index_spec as ⟨fl, hfl⟩
  step as ⟨i, hi⟩
  step with index_spec as ⟨fl1, hfl1⟩
  step with update_spec as ⟨d1, hd1l, hd1⟩
  step with index_spec as ⟨fl2, hfl2⟩
  step with update_spec as ⟨d2, hd2l, hd2⟩
  step as ⟨i1, hi1⟩
  step with index_spec as ⟨fl3, hfl3⟩
  step with update_spec as ⟨d3, hd3l, hd3⟩
  step as ⟨i2, hi2⟩
  step with index_spec as ⟨fl4, hfl4⟩
  step as ⟨i3, hi3⟩
  step with update_spec as ⟨d4, hd4l, hd4⟩
  step with direct_block_f64_loop_spec as ⟨d, hdl, hd⟩
  refine ⟨by omega, ?_⟩
  clear hd1l hd2l hd3l hd4l hdl hmax hsf hdf ht
  have e0 : i.val = b.val + 2 * h'.val := by omega
  have e2 : i2.val = b.val + 3 * h'.val := by omega
  have e3 : i3.val = b.val + 3 * h'.val := by omega
  have hh0 : 0 < h'.val := by omega
  rw [e0] at hfl1 hfl2 hd2
  rw [hi1] at hfl3 hd3
  rw [e2] at hfl4
  rw [e3] at hd4
  subst hfl hfl1 hfl2 hfl3 hfl4
  rw [hd, hd4, hd3, hd2, hd1]
  funext k
  simp only [directDone_h _ _ _ hh0]
  exact block_ends (directBlock (level (vals trig.val) h'.val) h'.val
    (fun r => vals sf.val (b.val + r))) (vals df.val) hh0 (directBlock_zero _ _)
    (directBlock_h _ _ hh0) (directBlock_two_h _ _ hh0) (directBlock_three_h _ _ hh0) k

/-- One later forward pass: never fails, and writes the pass's first `n` outputs. -/
theorem direct_pass_n_f64_spec (df sf trig : Slice Float) (nbr n : Std.Usize) (h : ℕ)
    (hh : 4 ≤ h) (hnbr : nbr.val = 2 * h) (hn : 4 * h ∣ n.val) (hsf : n.val ≤ sf.length)
    (hdf : n.val ≤ df.length) (ht : 2 * h - 4 ≤ trig.length) :
    direct_pass_n_f64 df sf trig nbr n ⦃ d => d.length = df.length ∧
      vals d.val = fun k => if k < n.val
        then blocks (4 * h) (directBlock (level (vals trig.val) h) h) (vals sf.val) k
        else vals df.val k ⦄ := by
  unfold direct_pass_n_f64 direct_pass_n_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.1.length = df.length ∧ 4 * h ∣ x.2.val ∧ x.2.val ≤ n.val ∧
      vals x.1.val = fun k => if k < x.2.val
        then blocks (4 * h) (directBlock (level (vals trig.val) h) h) (vals sf.val) k
        else vals df.val k)
  · rintro ⟨d, b⟩ ⟨hl, hb, hbn, hd⟩
    simp only at hl hb hbn hd
    simp only [direct_pass_n_f64_loop.body]
    split
    · have hle : b.val + 4 * h ≤ n.val := next_block_le hb hn (by scalar_tac)
      step with direct_block_f64_spec (h := h) as ⟨d1, hd1l, hd1⟩
      step as ⟨i, hi⟩
      step as ⟨b1, hb1⟩
      have e1 : b1.val = b.val + 4 * h := by omega
      refine ⟨by omega, by rw [e1]; exact Nat.dvd_add hb (dvd_refl _), by omega, ?_, by omega⟩
      rw [hd1, hd, e1]
      funext k
      exact blocks_step hb (by omega) _ _ _ k
    · simp only [WP.spec_ok]
      have : b.val = n.val := by scalar_tac
      exact ⟨hl, by rw [hd, this]⟩
  · exact ⟨rfl, dvd_zero _, Nat.zero_le _, by funext k; simp⟩

set_option maxHeartbeats 1600000 in
/-- Pass 3 of the forward transform: never fails, and writes the pass's first `n` outputs. -/
theorem direct_pass_3_f64_spec (df sf : Slice Float) (n : Std.Usize) (hn : 8 ∣ n.val)
    (hsf : n.val ≤ sf.length) (hdf : n.val ≤ df.length) :
    direct_pass_3_f64 df sf n ⦃ d => d.length = df.length ∧
      vals d.val = fun k => if k < n.val then blocks 8 (direct8 sqrt2_2_f64) (vals sf.val) k
        else vals df.val k ⦄ := by
  unfold direct_pass_3_f64 direct_pass_3_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.1.length = df.length ∧ 8 ∣ x.2.val ∧ x.2.val ≤ n.val ∧
      vals x.1.val = fun k => if k < x.2.val then blocks 8 (direct8 sqrt2_2_f64) (vals sf.val) k
        else vals df.val k)
  · rintro ⟨d, b⟩ ⟨hl, hb, hbn, hd⟩
    simp only at hl hb hbn hd
    simp only [direct_pass_3_f64_loop.body, SQRT2_2_F64_eq]
    split
    · have hle : b.val + 8 ≤ n.val := next_block_le hb hn (by scalar_tac)
      have hmax : sf.length ≤ Usize.max := by scalar_tac
      step with index_spec as ⟨fl, hfl⟩
      step as ⟨i, hi⟩
      step with index_spec as ⟨fl1, hfl1⟩
      step with update_spec as ⟨d1, hd1l, hd1⟩
      step with index_spec as ⟨fl2, hfl2⟩
      step with update_spec as ⟨d2, hd2l, hd2⟩
      step as ⟨i1, hi1⟩
      step with index_spec as ⟨fl3, hfl3⟩
      step with update_spec as ⟨d3, hd3l, hd3⟩
      step as ⟨i2, hi2⟩
      step with index_spec as ⟨fl4, hfl4⟩
      step with update_spec as ⟨d4, hd4l, hd4⟩
      step as ⟨i3, hi3⟩
      step with index_spec as ⟨fl5, hfl5⟩
      step as ⟨i4, hi4⟩
      step with index_spec as ⟨fl6, hfl6⟩
      step as ⟨i5, hi5⟩
      step with index_spec as ⟨fl7, hfl7⟩
      step with update_spec as ⟨d5, hd5l, hd5⟩
      step with index_spec as ⟨fl8, hfl8⟩
      step as ⟨i6, hi6⟩
      step with update_spec as ⟨d6, hd6l, hd6⟩
      step with index_spec as ⟨fl9, hfl9⟩
      step with index_spec as ⟨fl10, hfl10⟩
      step with index_spec as ⟨fl11, hfl11⟩
      step with update_spec as ⟨d7, hd7l, hd7⟩
      step with index_spec as ⟨fl12, hfl12⟩
      step with update_spec as ⟨d8, hd8l, hd8⟩
      step as ⟨b1, hb1⟩
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      rw [hb1]
      funext k
      rw [← blocks_step hb (by norm_num)]
      simp only [hd8, hd7, hd6, hd5, hd4, hd3, hd2, hd1, hd, hi, hi1, hi2, hi3, hi4, hi5, hi6,
        hfl, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11, hfl12]
      clear * -
      by_cases hk : b.val ≤ k ∧ k < b.val + 8
      · obtain ⟨r, rfl⟩ : ∃ r, k = b.val + r := ⟨k - b.val, by omega⟩
        rw [ite_eq_left hk, Nat.add_sub_cancel_left]
        have hr : r < 8 := by omega
        clear hk
        interval_cases r <;> simp <;> rfl
      · rw [ite_eq_right hk]
        repeat rw [ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      have : b.val = n.val := by scalar_tac
      exact ⟨hl, by rw [hd, this]⟩
  · exact ⟨rfl, dvd_zero _, Nat.zero_le _, by funext k; simp⟩

/-- Passes 1 and 2 of the forward transform: never fail, and write the passes' first `n`
outputs. -/
theorem direct_pass_1_2_f64_spec (df x : Slice Float) (n : Std.Usize) (bits : ℕ)
    (hbits : 2 ≤ bits) (hn : n.val = 2 ^ bits) (hx : n.val ≤ x.length) (hdf : n.val ≤ df.length) :
    direct_pass_1_2_f64 df x n ⦃ d => d.length = df.length ∧
      vals d.val = fun k => if k < n.val then directPass12 bits (vals x.val) k
        else vals df.val k ⦄ := by
  have hn4 : 4 ∣ n.val := hn ▸ pow_dvd_pow 2 hbits
  unfold direct_pass_1_2_f64 direct_pass_1_2_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.1.val)
    (fun y => y.1.length = df.length ∧ 4 ∣ y.2.1.val ∧ y.2.1.val ≤ n.val ∧
      (y.2.1.val < n.val → y.2.2.val = rev bits y.2.1.val) ∧
      vals y.1.val = fun k => if k < y.2.1.val then directPass12 bits (vals x.val) k
        else vals df.val k)
  · rintro ⟨d, b, r0⟩ ⟨hl, hb, hbn, hr0, hd⟩
    simp only at hl hb hbn hr0 hd
    simp only [direct_pass_1_2_f64_loop.body]
    split
    · have hle : b.val + 4 ≤ n.val := next_block_le hb hn4 (by scalar_tac)
      have hmax : x.length ≤ Usize.max := by scalar_tac
      replace hr0 := hr0 (by omega)
      have l0 := rev_lt bits b.val
      have l1 := rev_lt bits (b.val + 1)
      have l2 := rev_lt bits (b.val + 2)
      have l3 := rev_lt bits (b.val + 3)
      rw [← hr0] at l0
      step with next_reversed_spec bits as ⟨r1, hr1⟩
      rw [hr0, revSucc_rev _ _ (by omega)] at hr1
      rw [← hr1] at l1
      step with next_reversed_spec bits as ⟨r2, hr2⟩
      rw [hr1, revSucc_rev _ _ (by omega)] at hr2
      rw [← hr2] at l2
      step with next_reversed_spec bits as ⟨r3, hr3⟩
      rw [hr2, revSucc_rev _ _ (by omega)] at hr3
      rw [← hr3] at l3
      step with index_spec as ⟨fl, hfl⟩
      step with index_spec as ⟨fl1, hfl1⟩
      step as ⟨i, hi⟩
      step with update_spec as ⟨d1, hd1l, hd1⟩
      step with index_spec as ⟨fl2, hfl2⟩
      step with index_spec as ⟨fl3, hfl3⟩
      step as ⟨i1, hi1⟩
      step with update_spec as ⟨d2, hd2l, hd2⟩
      step with update_spec as ⟨d3, hd3l, hd3⟩
      step as ⟨i2, hi2⟩
      step with update_spec as ⟨d4, hd4l, hd4⟩
      step with next_reversed_spec bits as ⟨r4, hr4⟩
      step as ⟨b1, hb1⟩
      refine ⟨by omega, by omega, by omega, fun h => ?_, ?_, by omega⟩
      · rw [hr4, hr3, revSucc_rev _ _ (by omega), hb1]
      rw [hb1]
      funext k
      simp only [directPass12]
      rw [← blocks_step hb (by norm_num)]
      simp only [hd4, hd3, hd2, hd1, hd, hi, hi1, hi2, hfl, hfl1, hfl2, hfl3, hr0, hr1, hr2, hr3]
      clear * -
      by_cases hk : b.val ≤ k ∧ k < b.val + 4
      · obtain ⟨r, rfl⟩ : ∃ r, k = b.val + r := ⟨k - b.val, by omega⟩
        rw [ite_eq_left hk, Nat.add_sub_cancel_left]
        have hr : r < 4 := by omega
        clear hk
        interval_cases r <;> simp <;> rfl
      · rw [ite_eq_right hk]
        repeat rw [ite_eq_right (by omega)]
        rfl
    · simp only [WP.spec_ok]
      have : b.val = n.val := by scalar_tac
      exact ⟨hl, by rw [hd, this]⟩
  · exact ⟨rfl, dvd_zero _, Nat.zero_le _, fun _ => (rev_zero _).symm, by funext k; simp⟩

/-! ## The forward transform -/

/-- The buffer that holds the data and the other one, from the two buffers `f` and `scratch`:
`inF` says that the data are in `f`. -/
theorem forward_f64_loop_spec (f scratch trig x : Slice Float) (n : Std.Usize) (b : ℕ)
    (toS : Bool) (hn : n.val = 2 ^ (b + 3)) (hf : f.length = n.val) (hs : n.val ≤ scratch.length)
    (ht : 2 ^ (b + 2) - 4 ≤ trig.length) (htoS : toS = decide (b % 2 = 0))
    (h0 : ∀ k < n.val, vals (if toS then f else scratch).val k =
      directPasses sqrt2_2_f64 (vals trig.val) (b + 3) (vals x.val) 0 k) :
    forward_f64_loop f scratch trig n toS 8#usize ⦃ r =>
      r.1.length = f.length ∧ r.2.length = scratch.length ∧
      (∀ k < n.val, vals r.1.val k =
        directPasses sqrt2_2_f64 (vals trig.val) (b + 3) (vals x.val) b k) ∧
      ∀ k, n.val ≤ k → vals r.2.val k = vals scratch.val k ⦄ := by
  unfold forward_f64_loop
  apply loop.spec_decr_nat (fun y => n.val - y.2.2.2.val)
    (fun y => ∃ j ≤ b, y.2.2.2.val = 2 ^ (j + 3) ∧ y.1.length = f.length ∧
      y.2.1.length = scratch.length ∧ y.2.2.1 = decide ((b - j) % 2 = 0) ∧
      (∀ k < n.val, vals (if y.2.2.1 then y.1 else y.2.1).val k =
        directPasses sqrt2_2_f64 (vals trig.val) (b + 3) (vals x.val) j k) ∧
      ∀ k, n.val ≤ k → vals y.2.1.val k = vals scratch.val k)
  · rintro ⟨f1, s1, t1, nbr⟩ ⟨j, hj, hnbr, hfl, hsl, ht1, hd, hr⟩
    simp only at hnbr hfl hsl ht1 hd hr
    simp only [forward_f64_loop.body]
    split
    · rename_i hlt
      have hjb : j < b := by
        have h1 : nbr.val < n.val := by scalar_tac
        rw [hnbr, hn] at h1
        have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
        omega
      have h4 : 4 ≤ 2 ^ (j + 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hnbr2 : nbr.val = 2 * 2 ^ (j + 2) := by rw [hnbr]; ring
      have hdvd : 4 * 2 ^ (j + 2) ∣ n.val := by
        rw [hn, show 4 * 2 ^ (j + 2) = 2 ^ (j + 4) by ring]; exact pow_dvd_pow 2 (by omega)
      have htl : 2 * 2 ^ (j + 2) - 4 ≤ trig.length := by
        have : 2 * 2 ^ (j + 2) ≤ 2 ^ (b + 2) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hle : 4 * 2 ^ (j + 2) ≤ n.val := Nat.le_of_dvd (by rw [hn]; positivity) hdvd
      have hnext : 2 ^ (j + 1 + 3) = 2 * nbr.val := by rw [hnbr]; ring
      cases t1
      · -- The pass reads `scratch` and writes `f`.
        have hodd : (b - j) % 2 = 1 := by simp at ht1; omega
        simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢
        obtain ⟨f2, hf2, hf2l, hf2v⟩ := delay.exists_ok_of_spec
          (direct_pass_n_f64_spec f1 s1 trig nbr n (2 ^ (j + 2)) h4 hnbr2 hdvd (by omega)
            (by omega) htl)
        rw [hf2]
        simp only [bind_ok]
        step as ⟨nbr1, hnbr1⟩
        refine ⟨⟨j + 1, hjb, by omega, by omega, hsl, ?_, fun k hk => ?_, hr⟩, by omega⟩
        · simp; omega
        · simp only [not_false_eq_true, decide_true, ↓reduceIte, hf2v, hk]
          exact blocks_congr hdvd (by positivity) _ (directBlock_congr _ _) hd k hk
      · -- The pass reads `f` and writes `scratch`.
        have heven : (b - j) % 2 = 0 := by simpa using ht1
        simp only [↓reduceIte] at hd ⊢
        obtain ⟨s2, hs2, hs2l, hs2v⟩ := delay.exists_ok_of_spec
          (direct_pass_n_f64_spec s1 f1 trig nbr n (2 ^ (j + 2)) h4 hnbr2 hdvd (by omega)
            (by omega) htl)
        rw [hs2]
        simp only [bind_ok]
        step as ⟨nbr1, hnbr1⟩
        refine ⟨⟨j + 1, hjb, by omega, hfl, by omega, ?_, fun k hk => ?_, fun k hk => ?_⟩,
          by omega⟩
        · simp; omega
        · simp only [not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hs2v, hk]
          exact blocks_congr hdvd (by positivity) _ (directBlock_congr _ _) hd k hk
        · rw [hs2v]
          simp only [ite_eq_right (Nat.not_lt.mpr hk)]
          exact hr k hk
    · rename_i hge
      simp only [WP.spec_ok]
      have hjb : j = b := by
        have h1 : ¬ nbr.val < n.val := by scalar_tac
        rw [hnbr, hn, Nat.pow_lt_pow_iff_right (by norm_num)] at h1
        omega
      subst hjb
      simp only [Nat.sub_self, Nat.zero_mod, decide_true] at ht1
      subst ht1
      exact ⟨hfl, hsl, hd, hr⟩
  · exact ⟨0, Nat.zero_le _, by norm_num, rfl, rfl, htoS, h0, fun _ _ => rfl⟩

/-- **The forward transform**, in binary64. For an input of `n = 2^bits` samples with `bits ≤ 30`,
an `f` of `n` numbers, a `scratch` of at least `n` and a `trig` of at least `trigLen n`:
`forward_f64` never fails and returns `true`; `f` becomes `forward` of the samples, each operation
in binary64 in the order `Basic.lean` writes; and `scratch` changes only for `n ≥ 8`, and only in
its first `n` numbers. -/
theorem forward_f64_eq (x f scratch trig : Slice Float) (bits : ℕ) (hbits : bits ≤ 30)
    (hx : x.length = 2 ^ bits) (hf : f.length = x.length) (hs : x.length ≤ scratch.length)
    (ht : trigLen x.length ≤ trig.length) :
    forward_f64 x f scratch trig ⦃ r => r.1 = true ∧
      r.2.1.val = (List.range x.length).map
        (forward sqrt2_2_f64 (vals trig.val) bits (vals x.val)) ∧
      r.2.2.length = scratch.length ∧ (x.length < 8 → r.2.2 = scratch) ∧
      r.2.2.val.drop x.length = scratch.val.drop x.length ⦄ := by
  unfold forward_f64
  obtain ⟨b, hb, hbv⟩ := delay.exists_ok_of_spec (size_bits_spec x.len)
  obtain ⟨l, hl, hlv⟩ := delay.exists_ok_of_spec (trig_len_eq x.len)
  have hxl : x.len.val = x.length := by simp
  rw [hxl] at hbv hlv
  have hbe : b.val = bits := by
    rcases hbv with ⟨_, h⟩ | ⟨_, h⟩
    · exact Nat.pow_right_injective le_rfl (h.symm.trans hx)
    · exact absurd ⟨bits, hbits, hx⟩ h
  simp only [hb, hl, bind_ok, MAX_BITS]
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by simp; scalar_tac),
    ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
  split
  · -- `n = 1`
    have h0 : bits = 0 := by scalar_tac
    subst h0
    have hx1 : x.length = 1 := by simpa using hx
    step with index_spec as ⟨v, hv⟩
    step with update_spec as ⟨f1, hf1l, hf1⟩
    refine ⟨eq_map_range (n := x.length) (by scalar_tac) fun k hk => ?_, by simp⟩
    rw [hf1, hv]
    obtain rfl : k = 0 := by omega
    simp [forward]
  split
  · -- `n = 2`
    have h1 : bits = 1 := by scalar_tac
    subst h1
    have hx1 : x.length = 2 := by simpa using hx
    step with index_spec as ⟨v, hv⟩
    step with index_spec as ⟨v1, hv1⟩
    step with update_spec as ⟨f1, hf1l, hf1⟩
    step with update_spec as ⟨f2, hf2l, hf2⟩
    refine ⟨eq_map_range (n := x.length) (by scalar_tac) fun k hk => ?_, by simp⟩
    rw [hf2, hf1, hv, hv1]
    rw [hx1] at hk
    interval_cases k <;> simp [forward] <;> rfl
  split
  · -- `n = 4`
    have h2 : bits = 2 := by scalar_tac
    subst h2
    have hx1 : x.length = 4 := by simpa using hx
    step with index_spec as ⟨v, hv⟩
    step with index_spec as ⟨v1, hv1⟩
    step with update_spec as ⟨f1, hf1l, hf1⟩
    step with index_spec as ⟨v2, hv2⟩
    step with index_spec as ⟨v3, hv3⟩
    step with update_spec as ⟨f2, hf2l, hf2⟩
    step with update_spec as ⟨f3, hf3l, hf3⟩
    step with update_spec as ⟨f4, hf4l, hf4⟩
    refine ⟨eq_map_range (n := x.length) (by scalar_tac) fun k hk => ?_, by simp⟩
    rw [hf4, hf3, hf2, hf1, hv, hv1, hv2, hv3]
    rw [hx1] at hk
    interval_cases k <;> simp [forward, direct4] <;> rfl
  -- `n ≥ 8`
  obtain ⟨c, rfl⟩ : ∃ c, bits = c + 3 := ⟨bits - 3, by scalar_tac⟩
  have h8 : 8 ∣ x.len.val := by rw [hxl, hx]; exact ⟨2 ^ c, by ring⟩
  have hx8 : 8 ≤ x.length := Nat.le_of_dvd (by rw [hx]; positivity) (hxl ▸ h8)
  rw [hx, trigLen_two_pow] at ht
  step as ⟨i, hi⟩
  -- After the first three passes, the data are in `f` when `bits` is odd, else in `scratch`.
  have key : (if i = 1#usize then do
        let scratch2 ← direct_pass_1_2_f64 scratch x x.len
        let f2 ← direct_pass_3_f64 f scratch2 x.len
        ok (f2, scratch2)
      else do
        let f2 ← direct_pass_1_2_f64 f x x.len
        let scratch2 ← direct_pass_3_f64 scratch f2 x.len
        ok (f2, scratch2)) ⦃ r => r.1.length = f.length ∧ r.2.length = scratch.length ∧
      (∀ k < x.length, vals (if (decide (i = 1#usize)) then r.1 else r.2).val k =
        directPasses sqrt2_2_f64 (vals trig.val) (c + 3) (vals x.val) 0 k) ∧
      ∀ k, x.length ≤ k → vals r.2.val k = vals scratch.val k ⦄ := by
    split
    · rename_i h
      step with direct_pass_1_2_f64_spec (bits := c + 3) as ⟨s1, hs1l, hs1⟩
      step with direct_pass_3_f64_spec as ⟨f1, hf1l, hf1⟩
      refine ⟨hf1l, hs1l, fun k hk => ?_, fun k hk => ?_⟩
      · simp only [h, decide_true, ↓reduceIte, hf1, hxl, hk]
        exact blocks_congr (hxl ▸ h8) (by norm_num) _ (direct8_congr _)
          (fun k hk => by simp only [hs1, hxl, hk, ↓reduceIte]) k hk
      · simp only [hs1, hxl, ite_eq_right (Nat.not_lt.mpr hk)]
    · rename_i h
      step with direct_pass_1_2_f64_spec (bits := c + 3) as ⟨f1, hf1l, hf1⟩
      step with direct_pass_3_f64_spec as ⟨s1, hs1l, hs1⟩
      refine ⟨hf1l, hs1l, fun k hk => ?_, fun k hk => ?_⟩
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hs1, hxl, hk]
        exact blocks_congr (hxl ▸ h8) (by norm_num) _ (direct8_congr _)
          (fun k hk => by simp only [hf1, hxl, hk, ↓reduceIte]) k hk
      · simp only [hs1, hxl, ite_eq_right (Nat.not_lt.mpr hk)]
  obtain ⟨⟨f1, s1⟩, hr, hf1l, hs1l, hd, hrest⟩ := delay.exists_ok_of_spec key
  simp only at hf1l hs1l hd hrest
  rw [hr, bind_ok]
  step with forward_f64_loop_spec (x := x) (b := c) as ⟨f2, s2, hf2l, hs2l, hf2, hs2⟩
  refine ⟨eq_map_range (n := x.length) (by scalar_tac) fun k hk => ?_, by omega,
    fun h => by omega, ?_⟩
  · rw [hf2 k (by omega)]; rfl
  · exact drop_eq_drop (by scalar_tac) fun k hk => by rw [hs2 k (by omega), hrest k hk]

/-- `forward_f64` returns `false` and writes nothing when the sizes are not valid. -/
theorem forward_f64_invalid (x f scratch trig : Slice Float)
    (h : ¬ Valid x.length f.length scratch.length trig.length) :
    forward_f64 x f scratch trig = ok (false, f, scratch) := by
  unfold forward_f64
  obtain ⟨b, hb, hbv⟩ := delay.exists_ok_of_spec (size_bits_spec x.len)
  obtain ⟨l, hl, hlv⟩ := delay.exists_ok_of_spec (trig_len_eq x.len)
  have hxl : x.len.val = x.length := by simp
  rw [hxl] at hbv hlv
  simp only [hb, hl, bind_ok, MAX_BITS]
  by_cases h1 : b > 30#usize
  · rw [ite_eq_left h1]
  rw [ite_eq_right h1]
  by_cases h2 : f.length = x.length
  swap
  · rw [ite_eq_left (by simp; scalar_tac)]
  rw [ite_eq_right (by simp; scalar_tac)]
  by_cases h3 : scratch.length < x.length
  · rw [ite_eq_left (by scalar_tac)]
  rw [ite_eq_right (by scalar_tac)]
  by_cases h4 : trig.length < trigLen x.length
  · rw [ite_eq_left (by scalar_tac)]
  exfalso
  refine h ⟨?_, h2, by omega, by omega⟩
  rcases hbv with ⟨hb30, hb⟩ | ⟨hb31, _⟩
  · exact ⟨b.val, hb30, hb⟩
  · exact absurd (show b > 30#usize by scalar_tac) h1

/-- **`forward_f64` never fails**, for any arguments. -/
theorem forward_f64_ok (x f scratch trig : Slice Float) :
    ∃ r, forward_f64 x f scratch trig = ok r := by
  by_cases h : Valid x.length f.length scratch.length trig.length
  · obtain ⟨⟨bits, hb, hx⟩, hf, hs, ht⟩ := h
    obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec
      (forward_f64_eq x f scratch trig bits hb hx hf hs ht)
    exact ⟨r, hr⟩
  · exact ⟨_, forward_f64_invalid x f scratch trig h⟩

/-! ## The passes of the inverse transform -/

/-- `2` in binary64, bits `0x4000000000000000`. -/
def two_f64 : Float := Float.ofBits 0x4000000000000000

set_option maxHeartbeats 1600000 in
/-- The butterflies of one inverse block: never fail, write the outputs `r` of `inverseBlock` other
than `0`, `h`, `2h` and `3h`, and change nothing else. -/
theorem inverse_block_f64_loop_spec (df sf trig : Slice Float) (nbr b h : Std.Usize)
    (hh : 4 ≤ h.val) (hnbr : nbr.val = 2 * h.val) (hsf : b.val + 4 * h.val ≤ sf.length)
    (hdf : b.val + 4 * h.val ≤ df.length) (ht : 2 * h.val - 4 ≤ trig.length) :
    inverse_block_f64_loop df sf trig nbr b h 1#usize ⦃ d => d.length = df.length ∧
      vals d.val = fun k => if InverseDone b.val h.val h.val k
        then inverseBlock two_f64 (level (vals trig.val) h.val) h.val
          (fun r => vals sf.val (b.val + r)) (k - b.val)
        else vals df.val k ⦄ := by
  unfold inverse_block_f64_loop
  have hmax : sf.length ≤ Usize.max := by scalar_tac
  apply loop.spec_decr_nat (fun x => h.val - x.2.val)
    (fun x => x.1.length = df.length ∧ 1 ≤ x.2.val ∧ x.2.val ≤ h.val ∧
      vals x.1.val = fun k => if InverseDone b.val h.val x.2.val k
        then inverseBlock two_f64 (level (vals trig.val) h.val) h.val
          (fun r => vals sf.val (b.val + r)) (k - b.val)
        else vals df.val k)
  · rintro ⟨d, i⟩ ⟨hl, hi1, hih, hd⟩
    simp only at hl hi1 hih hd
    simp only [inverse_block_f64_loop.body]
    split
    · rename_i hlt
      have hi0 : 0 < i.val := by omega
      have hi2 : i.val < h.val := by scalar_tac
      step as ⟨i1, hi1v⟩
      step with index_spec as ⟨r1, hr1⟩
      step as ⟨i2, hi2v⟩
      step as ⟨i3, hi3v⟩
      step with index_spec as ⟨r2, hr2⟩
      step as ⟨i4, hi4v⟩
      step as ⟨i5, hi5v⟩
      step with index_spec as ⟨m1, hm1⟩
      step as ⟨i6, hi6v⟩
      step with index_spec as ⟨m2, hm2⟩
      step with update_spec as ⟨d1, hd1l, hd1⟩
      step as ⟨i7, hi7v⟩
      step as ⟨i8, hi8v⟩
      step with update_spec as ⟨d2, hd2l, hd2⟩
      step as ⟨i9, hi9v⟩
      step as ⟨i10, hi10v⟩
      step with index_spec as ⟨c, hc⟩
      step as ⟨i12, hi12v⟩
      step as ⟨i13, hi13v⟩
      step with index_spec as ⟨s, hs⟩
      step as ⟨i14, hi14v⟩
      step with update_spec as ⟨d3, hd3l, hd3⟩
      step as ⟨i15, hi15v⟩
      step as ⟨i16, hi16v⟩
      step with update_spec as ⟨d4, hd4l, hd4⟩
      step as ⟨i17, hi17v⟩
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      clear hd1l hd2l hd3l hd4l hmax hsf hdf ht hl hlt
      have e3 : i3.val = b.val + (2 * h.val - i.val) := by omega
      have e5 : i5.val = b.val + (2 * h.val + i.val) := by omega
      have e6 : i6.val = b.val + (4 * h.val - i.val) := by omega
      have e8 : i8.val = b.val + (h.val + i.val) := by omega
      have e10 : i10.val = h.val - 4 + i.val := by omega
      have e13 : i13.val = h.val - 4 + (h.val - i.val) := by omega
      have e14 : i14.val = b.val + (2 * h.val + i.val) := by omega
      have e16 : i16.val = b.val + (3 * h.val + i.val) := by omega
      rw [hi1v] at hr1 hd1
      rw [e3] at hr2
      rw [e5] at hm1
      rw [e6] at hm2
      rw [e8] at hd2
      rw [e10] at hc
      rw [e13] at hs
      rw [e14] at hd3
      rw [e16] at hd4
      subst hr1 hr2 hm1 hm2 hc hs
      rw [hd4, hd3, hd2, hd1, hd, hi17v]
      funext k
      refine four_writes (O := fun k => inverseBlock two_f64 (level (vals trig.val) h.val) h.val
        (fun r => vals sf.val (b.val + r)) (k - b.val)) ?_ ?_ ?_ ?_ (inverseDone_succ hi0 hi2) k
      · simp only [Nat.add_sub_cancel_left, inverseBlock_lo _ _ _ hi0 hi2]; rfl
      · simp only [Nat.add_sub_cancel_left, inverseBlock_h_add _ _ _ hi0 hi2]; rfl
      · simp only [Nat.add_sub_cancel_left, inverseBlock_two_h_add _ _ _ hi0 hi2]; rfl
      · simp only [Nat.add_sub_cancel_left, inverseBlock_three_h_add _ _ _ hi0 hi2]; rfl
    · rename_i hge
      simp only [WP.spec_ok]
      have : i.val = h.val := by scalar_tac
      exact ⟨hl, by rw [hd, this]⟩
  · refine ⟨rfl, le_rfl, by change 1 ≤ h.val; omega, ?_⟩
    funext k
    exact (ite_eq_right (inverseDone_one _ _ _)).symm

/-- One inverse block: never fails, writes the outputs of `inverseBlock` from `b` on, and changes
nothing else. -/
theorem inverse_block_f64_spec (df sf trig : Slice Float) (nbr b : Std.Usize) (h : ℕ)
    (hh : 4 ≤ h) (hnbr : nbr.val = 2 * h) (hsf : b.val + 4 * h ≤ sf.length)
    (hdf : b.val + 4 * h ≤ df.length) (ht : 2 * h - 4 ≤ trig.length) :
    inverse_block_f64 df sf trig nbr b ⦃ d => d.length = df.length ∧
      vals d.val = fun k => if b.val ≤ k ∧ k < b.val + 4 * h
        then inverseBlock two_f64 (level (vals trig.val) h) h (fun r => vals sf.val (b.val + r))
          (k - b.val)
        else vals df.val k ⦄ := by
  unfold inverse_block_f64
  have hmax : sf.length ≤ Usize.max := by scalar_tac
  step as ⟨h', hh'⟩
  obtain rfl : h = h'.val := by omega
  step with index_spec as ⟨fl, hfl⟩
  step as ⟨i, hi⟩
  step with index_spec as ⟨fl1, hfl1⟩
  step with update_spec as ⟨d1, hd1l, hd1⟩
  step with index_spec as ⟨fl2, hfl2⟩
  step with update_spec as ⟨d2, hd2l, hd2⟩
  step as ⟨i1, hi1⟩
  step with index_spec as ⟨fl3, hfl3⟩
  step with update_spec as ⟨d3, hd3l, hd3⟩
  step as ⟨i2, hi2⟩
  step with index_spec as ⟨fl4, hfl4⟩
  step as ⟨i3, hi3⟩
  step with update_spec as ⟨d4, hd4l, hd4⟩
  step with inverse_block_f64_loop_spec as ⟨d, hdl, hd⟩
  refine ⟨by omega, ?_⟩
  clear hd1l hd2l hd3l hd4l hdl hmax hsf hdf ht
  have e0 : i.val = b.val + 2 * h'.val := by omega
  have e2 : i2.val = b.val + 3 * h'.val := by omega
  have e3 : i3.val = b.val + 3 * h'.val := by omega
  have hh0 : 0 < h'.val := by omega
  rw [e0] at hfl1 hfl2 hd2
  rw [hi1] at hfl3 hd3
  rw [e2] at hfl4
  rw [e3] at hd4
  subst hfl hfl1 hfl2 hfl3 hfl4
  rw [hd, hd4, hd3, hd2, hd1]
  funext k
  simp only [inverseDone_h _ _ _ hh0]
  exact block_ends (inverseBlock two_f64 (level (vals trig.val) h'.val) h'.val
    (fun r => vals sf.val (b.val + r))) (vals df.val) hh0 (inverseBlock_zero _ _ _)
    (inverseBlock_h _ _ _ hh0) (inverseBlock_two_h _ _ _ hh0) (inverseBlock_three_h _ _ _ hh0) k

/-- One earlier inverse pass: never fails, and writes the pass's first `n` outputs. -/
theorem inverse_pass_n_f64_spec (df sf trig : Slice Float) (nbr n : Std.Usize) (h : ℕ)
    (hh : 4 ≤ h) (hnbr : nbr.val = 2 * h) (hn : 4 * h ∣ n.val) (hsf : n.val ≤ sf.length)
    (hdf : n.val ≤ df.length) (ht : 2 * h - 4 ≤ trig.length) :
    inverse_pass_n_f64 df sf trig nbr n ⦃ d => d.length = df.length ∧
      vals d.val = fun k => if k < n.val
        then blocks (4 * h) (inverseBlock two_f64 (level (vals trig.val) h) h) (vals sf.val) k
        else vals df.val k ⦄ := by
  unfold inverse_pass_n_f64 inverse_pass_n_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.1.length = df.length ∧ 4 * h ∣ x.2.val ∧ x.2.val ≤ n.val ∧
      vals x.1.val = fun k => if k < x.2.val
        then blocks (4 * h) (inverseBlock two_f64 (level (vals trig.val) h) h) (vals sf.val) k
        else vals df.val k)
  · rintro ⟨d, b⟩ ⟨hl, hb, hbn, hd⟩
    simp only at hl hb hbn hd
    simp only [inverse_pass_n_f64_loop.body]
    split
    · have hle : b.val + 4 * h ≤ n.val := next_block_le hb hn (by scalar_tac)
      step with inverse_block_f64_spec (h := h) as ⟨d1, hd1l, hd1⟩
      step as ⟨i, hi⟩
      step as ⟨b1, hb1⟩
      have e1 : b1.val = b.val + 4 * h := by omega
      refine ⟨by omega, by rw [e1]; exact Nat.dvd_add hb (dvd_refl _), by omega, ?_, by omega⟩
      rw [hd1, hd, e1]
      funext k
      exact blocks_step hb (by omega) _ _ _ k
    · simp only [WP.spec_ok]
      have : b.val = n.val := by scalar_tac
      exact ⟨hl, by rw [hd, this]⟩
  · exact ⟨rfl, dvd_zero _, Nat.zero_le _, by funext k; simp⟩

set_option maxHeartbeats 1600000 in
/-- Pass 3 of the inverse transform: never fails, and writes the pass's first `n` outputs. -/
theorem inverse_pass_3_f64_spec (df sf : Slice Float) (n : Std.Usize) (hn : 8 ∣ n.val)
    (hsf : n.val ≤ sf.length) (hdf : n.val ≤ df.length) :
    inverse_pass_3_f64 df sf n ⦃ d => d.length = df.length ∧
      vals d.val = fun k => if k < n.val
        then blocks 8 (inverse8 sqrt2_2_f64 two_f64) (vals sf.val) k else vals df.val k ⦄ := by
  unfold inverse_pass_3_f64 inverse_pass_3_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.1.length = df.length ∧ 8 ∣ x.2.val ∧ x.2.val ≤ n.val ∧
      vals x.1.val = fun k => if k < x.2.val
        then blocks 8 (inverse8 sqrt2_2_f64 two_f64) (vals sf.val) k else vals df.val k)
  · rintro ⟨d, b⟩ ⟨hl, hb, hbn, hd⟩
    simp only at hl hb hbn hd
    simp only [inverse_pass_3_f64_loop.body, SQRT2_2_F64_eq]
    split
    · have hle : b.val + 8 ≤ n.val := next_block_le hb hn (by scalar_tac)
      have hmax : sf.length ≤ Usize.max := by scalar_tac
      step with index_spec as ⟨fl, hfl⟩
      step as ⟨i, hi⟩
      step with index_spec as ⟨fl1, hfl1⟩
      step with update_spec as ⟨d1, hd1l, hd1⟩
      step with index_spec as ⟨fl2, hfl2⟩
      step with update_spec as ⟨d2, hd2l, hd2⟩
      step as ⟨i1, hi1⟩
      step with index_spec as ⟨fl3, hfl3⟩
      step with update_spec as ⟨d3, hd3l, hd3⟩
      step as ⟨i2, hi2⟩
      step with index_spec as ⟨fl4, hfl4⟩
      step with update_spec as ⟨d4, hd4l, hd4⟩
      step as ⟨i3, hi3⟩
      step with index_spec as ⟨fl5, hfl5⟩
      step as ⟨i4, hi4⟩
      step with index_spec as ⟨fl6, hfl6⟩
      step with update_spec as ⟨d5, hd5l, hd5⟩
      step as ⟨i5, hi5⟩
      step with index_spec as ⟨fl7, hfl7⟩
      step as ⟨i6, hi6⟩
      step with index_spec as ⟨fl8, hfl8⟩
      step with update_spec as ⟨d6, hd6l, hd6⟩
      step with index_spec as ⟨fl9, hfl9⟩
      step with index_spec as ⟨fl10, hfl10⟩
      step with index_spec as ⟨fl11, hfl11⟩
      step with index_spec as ⟨fl12, hfl12⟩
      step with update_spec as ⟨d7, hd7l, hd7⟩
      step with update_spec as ⟨d8, hd8l, hd8⟩
      step as ⟨b1, hb1⟩
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      rw [hb1]
      funext k
      rw [← blocks_step hb (by norm_num)]
      simp only [hd8, hd7, hd6, hd5, hd4, hd3, hd2, hd1, hd, hi, hi1, hi2, hi3, hi4, hi5, hi6,
        hfl, hfl1, hfl2, hfl3, hfl4, hfl5, hfl6, hfl7, hfl8, hfl9, hfl10, hfl11, hfl12]
      clear * -
      by_cases hk : b.val ≤ k ∧ k < b.val + 8
      · obtain ⟨r, rfl⟩ : ∃ r, k = b.val + r := ⟨k - b.val, by omega⟩
        rw [ite_eq_left hk, Nat.add_sub_cancel_left]
        have hr : r < 8 := by omega
        clear hk
        interval_cases r <;> simp <;> rfl
      · rw [ite_eq_right hk]
        repeat rw [ite_eq_right (by omega)]
    · simp only [WP.spec_ok]
      have : b.val = n.val := by scalar_tac
      exact ⟨hl, by rw [hd, this]⟩
  · exact ⟨rfl, dvd_zero _, Nat.zero_le _, by funext k; simp⟩

/-- The last two passes of the inverse transform: never fail, and write the passes' `n` outputs. -/
theorem inverse_pass_1_2_f64_spec (x sf : Slice Float) (n : Std.Usize) (bits : ℕ)
    (hbits : 2 ≤ bits) (hn : n.val = 2 ^ bits) (hx : n.val ≤ x.length) (hsf : n.val ≤ sf.length) :
    inverse_pass_1_2_f64 x sf n ⦃ d => d.length = x.length ∧
      vals d.val = fun k => if k < n.val then inversePass12 two_f64 bits (vals sf.val) k
        else vals x.val k ⦄ := by
  have hn4 : 4 ∣ n.val := hn ▸ pow_dvd_pow 2 hbits
  unfold inverse_pass_1_2_f64 inverse_pass_1_2_f64_loop
  apply loop.spec_decr_nat (fun y => n.val - y.2.1.val)
    (fun y => y.1.length = x.length ∧ 4 ∣ y.2.1.val ∧ y.2.1.val ≤ n.val ∧
      (y.2.1.val < n.val → y.2.2.val = rev bits y.2.1.val) ∧
      vals y.1.val = fun k => if k < 2 ^ bits ∧ rev bits k < y.2.1.val
        then blocks 4 (inverse4 two_f64) (vals sf.val) (rev bits k) else vals x.val k)
  · rintro ⟨d, b, r0⟩ ⟨hl, hb, hbn, hr0, hd⟩
    simp only at hl hb hbn hr0 hd
    simp only [inverse_pass_1_2_f64_loop.body]
    split
    · have hle : b.val + 4 ≤ n.val := next_block_le hb hn4 (by scalar_tac)
      have hmax : sf.length ≤ Usize.max := by scalar_tac
      replace hr0 := hr0 (by omega)
      have l0 := rev_lt bits b.val
      have l1 := rev_lt bits (b.val + 1)
      have l2 := rev_lt bits (b.val + 2)
      have l3 := rev_lt bits (b.val + 3)
      rw [← hr0] at l0
      step with next_reversed_spec bits as ⟨r1, hr1⟩
      rw [hr0, revSucc_rev _ _ (by omega)] at hr1
      rw [← hr1] at l1
      step with next_reversed_spec bits as ⟨r2, hr2⟩
      rw [hr1, revSucc_rev _ _ (by omega)] at hr2
      rw [← hr2] at l2
      step with next_reversed_spec bits as ⟨r3, hr3⟩
      rw [hr2, revSucc_rev _ _ (by omega)] at hr3
      rw [← hr3] at l3
      step with index_spec as ⟨fl, hfl⟩
      step as ⟨i, hi⟩
      step with index_spec as ⟨fl1, hfl1⟩
      step with index_spec as ⟨fl2, hfl2⟩
      step as ⟨i1, hi1⟩
      step with index_spec as ⟨fl3, hfl3⟩
      step as ⟨i2, hi2⟩
      step with index_spec as ⟨fl4, hfl4⟩
      step with update_spec as ⟨d1, hd1l, hd1⟩
      step with update_spec as ⟨d2, hd2l, hd2⟩
      step with update_spec as ⟨d3, hd3l, hd3⟩
      step with update_spec as ⟨d4, hd4l, hd4⟩
      step with next_reversed_spec bits as ⟨r4, hr4⟩
      step as ⟨b1, hb1⟩
      refine ⟨by omega, by omega, by omega, fun h => ?_, ?_, by omega⟩
      · rw [hr4, hr3, revSucc_rev _ _ (by omega), hb1]
      rw [hb1]
      funext k
      rw [← blocks_step_rev hb (by omega)]
      simp only [hd4, hd3, hd2, hd1, hd, hi, hi1, hi2, hfl, hfl1, hfl2, hfl3, hfl4, hr0, hr1, hr2,
        hr3]
      rfl
    · simp only [WP.spec_ok]
      have : b.val = n.val := by scalar_tac
      refine ⟨hl, ?_⟩
      rw [hd, this, hn]
      funext k
      simp only [rev_lt, and_true]
      rfl
  · exact ⟨rfl, dvd_zero _, Nat.zero_le _, fun _ => (rev_zero _).symm, by funext k; simp⟩

/-! ## The inverse transform -/

/-- The inverse passes with `nbr` from `n/4` down to `8`, after the first one (`j = 1`), whose
output is in `scratch` when `toS`, else in `x`: never fail, and end with the output in `x`. -/
theorem inverse_f64_loop_spec (x scratch trig f : Slice Float) (n nbr : Std.Usize) (b : ℕ)
    (toS : Bool) (hb : 1 ≤ b) (hn : n.val = 2 ^ (b + 3)) (hnbr : nbr.val = 2 ^ (b + 2))
    (hx : x.length = n.val) (hs : n.val ≤ scratch.length)
    (ht : 2 ^ (b + 2) - 4 ≤ trig.length) (htoS : toS = decide ((b - 1) % 2 = 1))
    (h0 : ∀ k < n.val, vals (if toS then scratch else x).val k =
      inversePasses two_f64 (vals trig.val) b (vals f.val) 1 k) :
    inverse_f64_loop x scratch trig n nbr toS ⦃ r =>
      r.1.length = x.length ∧ r.2.length = scratch.length ∧
      (∀ k < n.val, vals r.1.val k =
        inversePasses two_f64 (vals trig.val) b (vals f.val) b k) ∧
      ∀ k, n.val ≤ k → vals r.2.val k = vals scratch.val k ⦄ := by
  unfold inverse_f64_loop
  apply loop.spec_decr_nat (fun y => y.2.2.1.val)
    (fun y => ∃ j ≤ b, 1 ≤ j ∧ y.2.2.1.val = 2 ^ (b - j + 3) ∧ y.1.length = x.length ∧
      y.2.1.length = scratch.length ∧ y.2.2.2 = decide ((b - j) % 2 = 1) ∧
      (∀ k < n.val, vals (if y.2.2.2 then y.2.1 else y.1).val k =
        inversePasses two_f64 (vals trig.val) b (vals f.val) j k) ∧
      ∀ k, n.val ≤ k → vals y.2.1.val k = vals scratch.val k)
  · rintro ⟨x1, s1, m, t1⟩ ⟨j, hj, hj1, hm, hxl, hsl, ht1, hd, hr⟩
    simp only at hm hxl hsl ht1 hd hr
    simp only [inverse_f64_loop.body]
    split
    · rename_i hgt
      have hjb : j < b := by
        have h1 : 2 ^ 3 < m.val := by scalar_tac
        rw [hm] at h1
        have := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
        omega
      have h4 : 4 ≤ 2 ^ (b + 1 - j) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hdvd : 4 * 2 ^ (b + 1 - j) ∣ n.val := by
        rw [hn, show 4 = 2 ^ 2 by norm_num, ← pow_add]; exact pow_dvd_pow 2 (by omega)
      have htl : 2 * 2 ^ (b + 1 - j) - 4 ≤ trig.length := by
        have : 2 * 2 ^ (b + 1 - j) ≤ 2 ^ (b + 2) := by
          rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hle : 4 * 2 ^ (b + 1 - j) ≤ n.val := Nat.le_of_dvd (by rw [hn]; positivity) hdvd
      have hm4 : m.val = 4 * 2 ^ (b + 1 - j) := by
        rw [hm, show 4 = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
      step as ⟨m1, hm1⟩
      have hm2 : m1.val = 2 * 2 ^ (b + 1 - j) := by omega
      have hnext : m1.val = 2 ^ (b - (j + 1) + 3) := by
        rw [hm2, ← pow_succ']; congr 1; omega
      cases t1
      · -- The pass reads `x` and writes `scratch`.
        have heven : (b - j) % 2 = 0 := by simp at ht1; omega
        simp only [Bool.false_eq_true, ↓reduceIte, not_false_eq_true] at hd ⊢
        step with inverse_pass_n_f64_spec (h := 2 ^ (b + 1 - j)) as ⟨s2, hs2l, hs2v⟩
        refine ⟨⟨j + 1, hjb, by omega, hnext, hxl, by omega, ?_, fun k hk => ?_, fun k hk => ?_⟩,
          by omega⟩
        · simp; omega
        · simp only [decide_true, ↓reduceIte, hs2v, hk]
          exact blocks_congr hdvd (by positivity) _ (inverseBlock_congr _ _ _) hd k hk
        · rw [hs2v]
          simp only [ite_eq_right (Nat.not_lt.mpr hk)]
          exact hr k hk
      · -- The pass reads `scratch` and writes `x`.
        have hodd : (b - j) % 2 = 1 := by simpa using ht1
        simp only [↓reduceIte, not_true_eq_false] at hd ⊢
        step with inverse_pass_n_f64_spec (h := 2 ^ (b + 1 - j)) as ⟨x2, hx2l, hx2v⟩
        refine ⟨⟨j + 1, hjb, by omega, hnext, by omega, hsl, ?_, fun k hk => ?_, hr⟩, by omega⟩
        · simp; omega
        · simp only [decide_false, Bool.false_eq_true, ↓reduceIte, hx2v, hk]
          exact blocks_congr hdvd (by positivity) _ (inverseBlock_congr _ _ _) hd k hk
    · rename_i hle
      simp only [WP.spec_ok]
      have hjb : j = b := by
        have h1 : ¬ 2 ^ 3 < m.val := by scalar_tac
        rw [hm, Nat.pow_lt_pow_iff_right (by norm_num)] at h1
        omega
      subst hjb
      have : t1 = false := by simpa using ht1
      subst this
      exact ⟨hxl, hsl, hd, hr⟩
  · exact ⟨1, hb, le_rfl, by rw [hnbr]; congr 1; omega, rfl, rfl, htoS, h0, fun _ _ => rfl⟩

/-- **The inverse transform**, in binary64. For an input of `n = 2^bits` numbers with `bits ≤ 30`,
an `x` of `n` numbers, a `scratch` of at least `n` and a `trig` of at least `trigLen n`:
`inverse_f64` never fails and returns `true`; `x` becomes `inverse` of the input, each operation in
binary64 in the order `Basic.lean` writes; and `scratch` changes only for `n ≥ 8`, and only in its
first `n` numbers. -/
theorem inverse_f64_eq (f x scratch trig : Slice Float) (bits : ℕ) (hbits : bits ≤ 30)
    (hf : f.length = 2 ^ bits) (hx : x.length = f.length) (hs : f.length ≤ scratch.length)
    (ht : trigLen f.length ≤ trig.length) :
    inverse_f64 f x scratch trig ⦃ r => r.1 = true ∧
      r.2.1.val = (List.range f.length).map
        (inverse sqrt2_2_f64 two_f64 (vals trig.val) bits (vals f.val)) ∧
      r.2.2.length = scratch.length ∧ (f.length < 8 → r.2.2 = scratch) ∧
      r.2.2.val.drop f.length = scratch.val.drop f.length ⦄ := by
  unfold inverse_f64
  obtain ⟨b, hb, hbv⟩ := delay.exists_ok_of_spec (size_bits_spec f.len)
  obtain ⟨l, hl, hlv⟩ := delay.exists_ok_of_spec (trig_len_eq f.len)
  have hfl : f.len.val = f.length := by simp
  rw [hfl] at hbv hlv
  have hbe : b.val = bits := by
    rcases hbv with ⟨_, h⟩ | ⟨_, h⟩
    · exact Nat.pow_right_injective le_rfl (h.symm.trans hf)
    · exact absurd ⟨bits, hbits, hf⟩ h
  simp only [hb, hl, bind_ok, MAX_BITS]
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by simp; scalar_tac),
    ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
  split
  · -- `n = 1`
    have h0 : bits = 0 := by scalar_tac
    subst h0
    have hf1 : f.length = 1 := by simpa using hf
    step with index_spec as ⟨v, hv⟩
    step with update_spec as ⟨x1, hx1l, hx1⟩
    refine ⟨eq_map_range (n := f.length) (by scalar_tac) fun k hk => ?_, by simp⟩
    rw [hx1, hv]
    obtain rfl : k = 0 := by omega
    simp [inverse]
  split
  · -- `n = 2`
    have h1 : bits = 1 := by scalar_tac
    subst h1
    have hf1 : f.length = 2 := by simpa using hf
    step with index_spec as ⟨v, hv⟩
    step with index_spec as ⟨v1, hv1⟩
    step with update_spec as ⟨x1, hx1l, hx1⟩
    step with update_spec as ⟨x2, hx2l, hx2⟩
    refine ⟨eq_map_range (n := f.length) (by scalar_tac) fun k hk => ?_, by simp⟩
    rw [hx2, hx1, hv, hv1]
    rw [hf1] at hk
    interval_cases k <;> simp [inverse] <;> rfl
  split
  · -- `n = 4`
    have h2 : bits = 2 := by scalar_tac
    subst h2
    have hf1 : f.length = 4 := by simpa using hf
    step with index_spec as ⟨v, hv⟩
    step with index_spec as ⟨v1, hv1⟩
    step with index_spec as ⟨v2, hv2⟩
    step with update_spec as ⟨x1, hx1l, hx1⟩
    step with update_spec as ⟨x2, hx2l, hx2⟩
    step with index_spec as ⟨v3, hv3⟩
    step with update_spec as ⟨x3, hx3l, hx3⟩
    step with update_spec as ⟨x4, hx4l, hx4⟩
    refine ⟨eq_map_range (n := f.length) (by scalar_tac) fun k hk => ?_, by simp⟩
    rw [hx4, hx3, hx2, hx1, hv, hv1, hv2, hv3]
    rw [hf1] at hk
    interval_cases k <;> simp [inverse, inverse4, rev] <;> rfl
  -- `n ≥ 8`
  obtain ⟨c, rfl⟩ : ∃ c, bits = c + 3 := ⟨bits - 3, by scalar_tac⟩
  have h8 : 8 ∣ f.len.val := by rw [hfl, hf]; exact ⟨2 ^ c, by ring⟩
  have h4 : 4 ∣ 2 ^ (c + 3) := ⟨2 ^ (c + 1), by ring⟩
  have hf8 : 8 ≤ f.length := Nat.le_of_dvd (by rw [hf]; positivity) (hfl ▸ h8)
  rw [hf, trigLen_two_pow] at ht
  -- Pass 3 and the last two passes, from a buffer holding the earlier passes' output.
  have last : ∀ {s' g : ℕ → Float} {k : ℕ},
      (∀ k < 2 ^ (c + 3), g k = inversePasses two_f64 (vals trig.val) c (vals f.val) c k) →
      (∀ k < 2 ^ (c + 3), s' k = blocks 8 (inverse8 sqrt2_2_f64 two_f64) g k) →
      inversePass12 two_f64 (c + 3) s' k =
        inverse sqrt2_2_f64 two_f64 (vals trig.val) (c + 3) (vals f.val) k := by
    intro s' g k hg hs'
    refine blocks_congr h4 (by norm_num) _ (inverse4_congr _) (fun k hk => ?_) _ (rev_lt _ k)
    rw [hs' k hk]
    exact blocks_congr ⟨2 ^ c, by ring⟩ (by norm_num) _ (inverse8_congr _ _) hg k hk
  split
  · -- `n = 8`
    have h3 : c = 0 := by scalar_tac
    subst h3
    step with inverse_pass_3_f64_spec as ⟨s1, hs1l, hs1⟩
    step with inverse_pass_1_2_f64_spec (bits := 3) as ⟨x1, hx1l, hx1⟩
    refine ⟨eq_map_range (n := f.length) (by scalar_tac) fun k hk => ?_, by omega,
      fun h => by omega, ?_⟩
    · simp only [hx1, hfl, hk, ↓reduceIte]
      exact last (g := vals f.val) (fun _ _ => rfl) fun k hk => by
        simp only [hs1, hfl, hf, hk, ↓reduceIte]
    · exact drop_eq_drop (by scalar_tac) fun k hk => by
        simp only [hs1, hfl, ite_eq_right (Nat.not_lt.mpr hk)]
  -- `n ≥ 16`
  have hc : 1 ≤ c := by scalar_tac
  have h4' : 4 ≤ 2 ^ (c + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e2 : 2 ^ (c + 2) = 2 * 2 ^ (c + 1) := by ring
  have e3 : 2 ^ (c + 3) = 4 * 2 ^ (c + 1) := by ring
  have hdvd : 4 * 2 ^ (c + 1) ∣ f.len.val := by rw [hfl, hf, e3]
  step as ⟨nbr, hnbr⟩
  have hnbr2 : nbr.val = 2 * 2 ^ (c + 1) := by omega
  step as ⟨i, hi⟩
  -- After the first pass, the data are in `scratch` when `bits` is odd, else in `x`.
  have key : (if i = 1#usize then do
        let scratch2 ← inverse_pass_n_f64 scratch f trig nbr f.len
        ok (x, scratch2)
      else do
        let x2 ← inverse_pass_n_f64 x f trig nbr f.len
        ok (x2, scratch)) ⦃ r => r.1.length = x.length ∧ r.2.length = scratch.length ∧
      (∀ k < f.length, vals (if (decide (i = 1#usize)) then r.2 else r.1).val k =
        inversePasses two_f64 (vals trig.val) c (vals f.val) 1 k) ∧
      ∀ k, f.length ≤ k → vals r.2.val k = vals scratch.val k ⦄ := by
    split
    · rename_i h
      step with inverse_pass_n_f64_spec (h := 2 ^ (c + 1)) as ⟨s1, hs1l, hs1⟩
      refine ⟨hs1l, fun k hk => ?_, fun k hk => ?_⟩
      · simp only [h, decide_true, ↓reduceIte, hs1, hfl, hk]
        rfl
      · simp only [hs1, hfl, ite_eq_right (Nat.not_lt.mpr hk)]
    · rename_i h
      step with inverse_pass_n_f64_spec (h := 2 ^ (c + 1)) as ⟨x1, hx1l, hx1⟩
      refine ⟨hx1l, fun k hk => ?_, by simp⟩
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, hx1, hfl, hk]
      rfl
  obtain ⟨⟨x1, s1⟩, hr, hx1l, hs1l, hd, hrest⟩ := delay.exists_ok_of_spec key
  simp only at hx1l hs1l hd hrest
  rw [hr, bind_ok]
  step with inverse_f64_loop_spec (f := f) (b := c) as ⟨x2, s2, hx2l, hs2l, hx2, hs2⟩
  step with inverse_pass_3_f64_spec as ⟨s3, hs3l, hs3⟩
  step with inverse_pass_1_2_f64_spec (bits := c + 3) as ⟨x3, hx3l, hx3⟩
  refine ⟨eq_map_range (n := f.length) (by scalar_tac) fun k hk => ?_, by omega,
    fun h => by omega, ?_⟩
  · simp only [hx3, hfl, hk, ↓reduceIte]
    exact last (g := vals x2.val) (fun k hk => hx2 k (by omega)) fun k hk => by
      simp only [hs3, hfl, hf, hk, ↓reduceIte]
  · exact drop_eq_drop (by scalar_tac) fun k hk => by
      simp only [hs3, hfl, ite_eq_right (Nat.not_lt.mpr hk)]
      rw [hs2 k (by omega), hrest k hk]

/-- `inverse_f64` returns `false` and writes nothing when the sizes are not valid. -/
theorem inverse_f64_invalid (f x scratch trig : Slice Float)
    (h : ¬ Valid f.length x.length scratch.length trig.length) :
    inverse_f64 f x scratch trig = ok (false, x, scratch) := by
  unfold inverse_f64
  obtain ⟨b, hb, hbv⟩ := delay.exists_ok_of_spec (size_bits_spec f.len)
  obtain ⟨l, hl, hlv⟩ := delay.exists_ok_of_spec (trig_len_eq f.len)
  have hfl : f.len.val = f.length := by simp
  rw [hfl] at hbv hlv
  simp only [hb, hl, bind_ok, MAX_BITS]
  by_cases h1 : b > 30#usize
  · rw [ite_eq_left h1]
  rw [ite_eq_right h1]
  by_cases h2 : x.length = f.length
  swap
  · rw [ite_eq_left (by simp; scalar_tac)]
  rw [ite_eq_right (by simp; scalar_tac)]
  by_cases h3 : scratch.length < f.length
  · rw [ite_eq_left (by scalar_tac)]
  rw [ite_eq_right (by scalar_tac)]
  by_cases h4 : trig.length < trigLen f.length
  · rw [ite_eq_left (by scalar_tac)]
  exfalso
  refine h ⟨?_, h2, by omega, by omega⟩
  rcases hbv with ⟨hb30, hb⟩ | ⟨hb31, _⟩
  · exact ⟨b.val, hb30, hb⟩
  · exact absurd (show b > 30#usize by scalar_tac) h1

/-- **`inverse_f64` never fails**, for any arguments. -/
theorem inverse_f64_ok (f x scratch trig : Slice Float) :
    ∃ r, inverse_f64 f x scratch trig = ok r := by
  by_cases h : Valid f.length x.length scratch.length trig.length
  · obtain ⟨⟨bits, hb, hx⟩, hf, hs, ht⟩ := h
    obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec
      (inverse_f64_eq f x scratch trig bits hb hx hf hs ht)
    exact ⟨r, hr⟩
  · exact ⟨_, inverse_f64_invalid f x scratch trig h⟩

/-! ## The cosine table -/

/-- Entry `k` of the cosine table in binary64: with `len` the largest power of two that is at most
`k + 4` and `i = k + 4 - len`, `libm.cosModel_f64 (i * (PI / (len * 2)))`, with `i` and `len * 2`
converted by `castNat_f64`. -/
def trigEntry_f64 (k : ℕ) : Float :=
  libm.cosModel_f64 (gain.castNat_f64 (k + 4 - 2 ^ Nat.log2 (k + 4)) *
    (core.f64.consts.PI / gain.castNat_f64 (2 ^ Nat.log2 (k + 4) * 2)))

/-- Entry `i` of level `l ≥ 3`, at `2^(l-1) - 4 + i`, is `cos(i * (PI / (2^(l-1) * 2)))`. -/
theorem trigEntry_f64_level (l i : ℕ) (hl : 3 ≤ l) (hi : i < 2 ^ (l - 1)) :
    trigEntry_f64 (2 ^ (l - 1) - 4 + i) = libm.cosModel_f64 (gain.castNat_f64 i *
      (core.f64.consts.PI / gain.castNat_f64 (2 ^ (l - 1) * 2))) := by
  have h4 : 2 ^ 2 ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ (l - 1) - 4 + i + 4 = 2 ^ (l - 1) + i := by omega
  have hlog : Nat.log2 (2 ^ (l - 1) + i) = l - 1 :=
    (Nat.log2_eq_iff (by positivity)).mpr ⟨by omega, by rw [pow_succ]; omega⟩
  rw [trigEntry_f64, e, hlog, Nat.add_sub_cancel_left]

/-- One level of the table: never fails, writes its `len` entries from `len - 4` on, and changes
nothing else. -/
theorem init_level_f64_spec (trig : Slice Float) (len : Std.Usize) (m : Float)
    (h4 : 4 ≤ len.val) (ht : 2 * len.val - 4 ≤ trig.length) :
    init_level_f64 trig len m ⦃ t => t.length = trig.length ∧
      vals t.val = fun k => if len.val ≤ k + 4 ∧ k + 4 < 2 * len.val
        then libm.cosModel_f64 (gain.castNat_f64 (k + 4 - len.val) * m) else vals trig.val k ⦄ := by
  unfold init_level_f64 init_level_f64_loop
  apply loop.spec_decr_nat (fun x => len.val - x.2.val)
    (fun x => x.1.length = trig.length ∧ x.2.val ≤ len.val ∧
      vals x.1.val = fun k => if len.val ≤ k + 4 ∧ k + 4 < len.val + x.2.val
        then libm.cosModel_f64 (gain.castNat_f64 (k + 4 - len.val) * m) else vals trig.val k)
  · rintro ⟨t, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [init_level_f64_loop.body, libm.math.cos.cos, lift, bind_ok,
      gain.usize_toFloat_eq_castNat_f64]
    split
    · have hlt : i.val < len.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with update_spec as ⟨t1, ht1l, ht1⟩
      step as ⟨i3, hi3⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [ht1, hv]
      funext k
      by_cases hk : k = i2.val
      · rw [ite_eq_left hk, ite_eq_left (by omega), show k + 4 - len.val = i.val by omega]
        rfl
      · rw [ite_eq_right hk]
        exact if_congr (by omega) rfl rfl
    · simp only [WP.spec_ok]
      have : i.val = len.val := by scalar_tac
      refine ⟨hl, ?_⟩
      rw [hv, this, two_mul]
  · refine ⟨rfl, Nat.zero_le _, ?_⟩
    funext k
    exact (ite_eq_right (by simp)).symm

/-- **The cosine table**, in binary64: for `n = 2^bits` with `bits ≤ 30` and a `trig` of at least
`trigLen n` entries, `init_trig_f64` never fails, returns `true`, sets entry `k < trigLen n` to
`trigEntry_f64 k` (which does not depend on `n`), and leaves the others unchanged. -/
theorem init_trig_f64_eq (trig : Slice Float) (n : Std.Usize) (hn : ValidSize n.val)
    (ht : trigLen n.val ≤ trig.length) :
    init_trig_f64 trig n ⦃ r => r.1 = true ∧
      r.2.val = (List.range (trigLen n.val)).map trigEntry_f64 ++
        trig.val.drop (trigLen n.val) ⦄ := by
  unfold init_trig_f64
  obtain ⟨b, hb, hbv⟩ := delay.exists_ok_of_spec (size_bits_spec n)
  obtain ⟨l, hl, hlv⟩ := delay.exists_ok_of_spec (trig_len_eq n)
  obtain ⟨hb30, hnb⟩ : b.val ≤ 30 ∧ n.val = 2 ^ b.val := by
    rcases hbv with h | ⟨_, h⟩
    · exact h
    · exact absurd hn h
  simp only [hb, hl, bind_ok, MAX_BITS]
  rw [ite_eq_right (by scalar_tac), ite_eq_right (by scalar_tac)]
  have hloop : init_trig_f64_loop trig n 4#usize ⦃ t => t.length = trig.length ∧
      vals t.val = fun k => if k < trigLen n.val then trigEntry_f64 k else vals trig.val k ⦄ := by
    unfold init_trig_f64_loop
    apply loop.spec_decr_nat (fun x => n.val - x.2.val)
      (fun x => ∃ j, x.2.val = 2 ^ (j + 2) ∧ x.1.length = trig.length ∧
        x.2.val - 4 ≤ trigLen n.val ∧
        vals x.1.val = fun k => if k + 4 < x.2.val then trigEntry_f64 k else vals trig.val k)
    · rintro ⟨t, len⟩ ⟨j, hj, htl, hle, hv⟩
      simp only at hj htl hle hv
      simp only [init_trig_f64_loop.body, lift, bind_ok, gain.usize_toFloat_eq_castNat_f64]
      have h4 : 2 ^ 2 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      step as ⟨i, hi⟩
      split
      · have hlt : len.val < n.val / 2 := by scalar_tac
        -- `len < n/2` are both powers of two, so `2·len ≤ n/2`.
        obtain ⟨c, hc⟩ : ∃ c, b.val = c + 1 := ⟨b.val - 1, by
          rcases Nat.eq_zero_or_pos b.val with h | h
          · rw [h] at hnb; omega
          · omega⟩
        have hn2 : n.val / 2 = 2 ^ c := by rw [hnb, hc, pow_succ]; omega
        have hjc : j + 2 < c := by
          rw [hn2, hj] at hlt
          exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
        have hdbl : 2 * len.val ≤ n.val / 2 := by
          rw [hn2, hj, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hT : trigLen n.val = n.val / 2 - 4 := by
          unfold trigLen; rw [ite_eq_left (by omega)]
        step as ⟨i1, hi1⟩
        step with init_level_f64_spec as ⟨t1, ht1l, ht1⟩
        refine ⟨⟨j + 1, by rw [hi1, hj]; ring, by omega, by omega, ?_⟩, by omega⟩
        rw [ht1, hv]
        funext k
        by_cases hk : len.val ≤ k + 4 ∧ k + 4 < 2 * len.val
        · rw [ite_eq_left hk, ite_eq_left (by omega)]
          have hlog : Nat.log2 (k + 4) = j + 2 :=
            (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by rw [pow_succ]; omega⟩
          rw [trigEntry_f64, hlog, ← hj, ← hi1]
          rfl
        · rw [ite_eq_right hk]
          exact if_congr (by omega) rfl rfl
      · simp only [WP.spec_ok]
        have hge : n.val / 2 ≤ len.val := by scalar_tac
        have hT : len.val - 4 = trigLen n.val := by
          refine le_antisymm hle ?_
          unfold trigLen
          split_ifs <;> omega
        refine ⟨htl, ?_⟩
        rw [hv]
        funext k
        exact if_congr (by omega) rfl rfl
    · exact ⟨0, rfl, rfl, by simp, by funext k; simp⟩
  obtain ⟨t, htr, htl, htv⟩ := delay.exists_ok_of_spec hloop
  rw [htr, bind_ok, WP.spec_ok]
  refine ⟨rfl, eq_map_range_append _ _ _ _ htl ht (fun k hk => ?_) fun k hk => ?_⟩
  · simp only [htv, hk, ↓reduceIte]
  · simp only [htv, ite_eq_right (Nat.not_lt.mpr hk)]

/-- `init_trig_f64` returns `false` and writes nothing when `n` is not `2^bits` with `bits ≤ 30`,
or `trig` is shorter than `trigLen n`. -/
theorem init_trig_f64_invalid (trig : Slice Float) (n : Std.Usize)
    (h : ¬ (ValidSize n.val ∧ trigLen n.val ≤ trig.length)) :
    init_trig_f64 trig n = ok (false, trig) := by
  unfold init_trig_f64
  obtain ⟨b, hb, hbv⟩ := delay.exists_ok_of_spec (size_bits_spec n)
  obtain ⟨l, hl, hlv⟩ := delay.exists_ok_of_spec (trig_len_eq n)
  simp only [hb, hl, bind_ok, MAX_BITS]
  by_cases h1 : b > 30#usize
  · rw [ite_eq_left h1]
  rw [ite_eq_right h1]
  by_cases h4 : trig.length < trigLen n.val
  · rw [ite_eq_left (by scalar_tac)]
  exfalso
  refine h ⟨?_, by omega⟩
  rcases hbv with ⟨hb30, hb⟩ | ⟨hb31, _⟩
  · exact ⟨b.val, hb30, hb⟩
  · exact absurd (show b > 30#usize by scalar_tac) h1

/-- **`init_trig_f64` never fails**, for any arguments. -/
theorem init_trig_f64_ok (trig : Slice Float) (n : Std.Usize) :
    ∃ r, init_trig_f64 trig n = ok r := by
  by_cases h : ValidSize n.val ∧ trigLen n.val ≤ trig.length
  · obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec (init_trig_f64_eq trig n h.1 h.2)
    exact ⟨r, hr⟩
  · exact ⟨_, init_trig_f64_invalid trig n h⟩

/-! ## Rescaling -/

/-- The factor of `rescale_f64` for `n` elements: `1.0 / n` in binary64. -/
def rescaleFactor_f64 (n : ℕ) : Float := complex.one_f64 / gain.castNat_f64 n

/-- **`rescale_f64` never fails**, for any slice, and multiplies every element by
`rescaleFactor_f64` of the length, in binary64. -/
theorem rescale_f64_eq (x : Slice Float) : rescale_f64 x ⦃ r =>
    r.val = x.val.map (fun v => v * rescaleFactor_f64 x.length) ⦄ := by
  unfold rescale_f64
  simp only [lift, bind_ok, gain.usize_toFloat_eq_castNat_f64]
  have hm : Float.div (Float.ofBits 4607182418800017408) (gain.castNat_f64 x.len.val) =
      rescaleFactor_f64 x.length := by simp; rfl
  rw [hm]
  generalize rescaleFactor_f64 x.length = m
  unfold rescale_f64_loop
  apply loop.spec_decr_nat (fun y => x.len.val - y.2.val)
    (fun y => y.1.length = x.length ∧ y.2.val ≤ x.length ∧
      vals y.1.val = fun k => if k < y.2.val then vals x.val k * m else vals x.val k)
  · rintro ⟨y, i⟩ ⟨hl, hi, hv⟩
    simp only at hl hi hv
    simp only [rescale_f64_loop.body]
    split
    · have hlt : i.val < x.length := by scalar_tac
      step with index_spec as ⟨v, hv1⟩
      step with update_spec as ⟨y1, hy1l, hy1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by omega, ?_, by scalar_tac⟩
      rw [hy1, hv1, hv]
      funext k
      by_cases hk : k = i.val
      · subst hk
        simp only [↓reduceIte, lt_irrefl]
        rw [ite_eq_left (by omega)]
        rfl
      · rw [ite_eq_right hk]
        exact if_congr (by omega) rfl rfl
    · simp only [WP.spec_ok]
      have hge : i.val = x.length := by scalar_tac
      apply List.ext_getElem (by simpa using hl)
      intro k hk hk'
      have hkx : k < x.val.length := by simpa using hk'
      rw [← vals_eq _ _ hk, hv, List.getElem_map, ← vals_eq _ _ hkx]
      exact ite_eq_left (by rw [hge]; exact hkx)
  · exact ⟨rfl, Nat.zero_le _, by funext k; simp⟩

/-- **`rescale_f64` never fails**, for any slice. -/
theorem rescale_f64_ok (x : Slice Float) : ∃ r, rescale_f64 x = ok r := by
  obtain ⟨r, hr, _⟩ := delay.exists_ok_of_spec (rescale_f64_eq x)
  exact ⟨r, hr⟩

end conjure_dsp_lib.fft_real

end
