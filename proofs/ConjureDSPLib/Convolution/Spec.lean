module

public import ConjureDSPLib.FftReal.Spec
public import ConjureDSPLib.Delay.Basic
public import ConjureDSPLib.Convolution.Basic

/-!
# Partitioned convolution: what the translated integer code does

About `partitions`, `previous_slot` and `stream_partitions` from `src/convolution.rs`, as Aeneas
translated them, shared by both precisions: `partitions_spec`, `previous_slot_spec` and
`stream_partitions_spec` say what they compute, and that they never fail (`previous_slot` for at
least one partition).
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.convolution

open conjure_dsp_lib.fft_real (trigLen trig_len_eq)

theorem MAX_BLOCK_eq : MAX_BLOCK ⦃ m => m.val = 2 ^ 29 ⦄ := by
  unfold MAX_BLOCK
  have h : (29#i32 : Std.I32).val < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  step as ⟨m, hm⟩
  have h29 : 1 <<< 29 < Usize.size := by
    change 536870912 < Usize.size
    scalar_tac
  rw [hm, Nat.mod_eq_of_lt h29]
  rfl

/-- `partitions` never fails; it returns `P` when `block` is a valid block length and
`len = P·2·block` with `P ≥ 1`, and `0` when there is no such `P`. -/
theorem partitions_spec (block len : Std.Usize) : partitions block len ⦃ P =>
    (0 < P.val ∧ ValidBlock block.val ∧ len.val = P.val * (2 * block.val)) ∨
      (P.val = 0 ∧ ¬ (ValidBlock block.val ∧ ∃ P, 0 < P ∧ len.val = P * (2 * block.val))) ⦄ := by
  have hloop : partitions_loop block 1#usize ⦃ size =>
      size.val ≤ 2 ^ 29 ∧ 0 < size.val ∧ (size = block ↔ ValidBlock block.val) ⦄ := by
    unfold partitions_loop
    apply loop.spec_decr_nat (fun s => 2 ^ 29 - s.val)
      (fun s => ∃ b ≤ 29, s.val = 2 ^ b ∧ ∀ c < b, block.val ≠ 2 ^ c)
    · rintro size ⟨b, hb, hs, hlt⟩
      have h29 : size.val ≤ 2 ^ 29 := by rw [hs]; exact Nat.pow_le_pow_right two_pos hb
      have hpos : 0 < size.val := by rw [hs]; positivity
      have hend : ¬ (size.val < block.val ∧ size.val < 2 ^ 29) →
          (size = block ↔ ValidBlock block.val) := by
        intro hn
        constructor
        · rintro rfl
          exact ⟨b, hb, hs⟩
        · rintro ⟨c, hc, hbc⟩
          have hbc' : b ≤ c := by
            by_contra h
            exact hlt c (by omega) hbc
          have h1 : size.val ≤ block.val := by
            rw [hs, hbc]; exact Nat.pow_le_pow_right two_pos hbc'
          have h2 : block.val ≤ 2 ^ 29 := by rw [hbc]; exact Nat.pow_le_pow_right two_pos hc
          have : size.val = block.val := by omega
          scalar_tac
      simp only [partitions_loop.body]
      split
      · rename_i h1
        step with MAX_BLOCK_eq as ⟨m, hm⟩
        split
        · rename_i h2
          have h2' : size.val < 2 ^ 29 := by scalar_tac
          step as ⟨s1, hs1⟩
          have hb' : b < 29 := by
            rw [hs] at h2'
            exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2'
          refine ⟨⟨b + 1, by omega, by rw [hs1, hs, pow_succ], fun c hc => ?_⟩, by omega⟩
          rcases Nat.lt_or_ge c b with h | h
          · exact hlt c h
          · rw [show c = b by omega, ← hs]
            scalar_tac
        · rename_i h2
          rw [WP.spec_ok]
          exact ⟨h29, hpos, hend (by scalar_tac)⟩
      · rename_i h1
        rw [WP.spec_ok]
        exact ⟨h29, hpos, hend (by scalar_tac)⟩
    · exact ⟨0, by omega, rfl, by omega⟩
  unfold partitions
  step with hloop as ⟨size, hs29, hs0, hsv⟩
  step as ⟨i, hi⟩
  step as ⟨parts, hparts⟩
  split
  · rename_i he
    subst he
    have hv := hsv.mp rfl
    have hmul : parts.val * i.val ≤ len.val := by rw [hparts]; exact Nat.div_mul_le_self _ _
    step as ⟨i1, hi1⟩
    split
    · rename_i h1
      rw [WP.spec_ok]
      have h1' : parts.val * (2 * size.val) = len.val := by rw [← hi, ← hi1, h1]
      rcases Nat.eq_zero_or_pos parts.val with h0 | h0
      · right
        refine ⟨h0, ?_⟩
        rintro ⟨-, P, hP, hl⟩
        rw [← h1', h0, Nat.zero_mul] at hl
        have : 0 < P * (2 * size.val) := by positivity
        omega
      · exact Or.inl ⟨h0, hv, h1'.symm⟩
    · rename_i h1
      rw [WP.spec_ok]
      right
      refine ⟨rfl, ?_⟩
      rintro ⟨-, P, hP, hl⟩
      apply h1
      have : parts.val = P := by
        rw [hparts, hi, hl, Nat.mul_div_cancel _ (by omega)]
      exact UScalar.eq_of_val_eq (by rw [hi1, this, hi, hl])
  · rename_i he
    rw [WP.spec_ok]
    exact Or.inr ⟨rfl, fun h => he (hsv.mpr h.1)⟩

/-- `previous_slot` never fails for `parts ≥ 1`, and returns `prevSlot`. -/
theorem previous_slot_spec (slot parts : Std.Usize) (hP : 0 < parts.val) :
    previous_slot slot parts ⦃ s => s.val = prevSlot slot.val parts.val ⦄ := by
  unfold previous_slot prevSlot
  step as ⟨s, hs⟩
  split
  · rename_i h
    have h0 : slot.val % parts.val = 0 := by rw [← hs, h]; rfl
    step as ⟨r, hr⟩
    rw [ite_eq_left h0]
    omega
  · rename_i h
    have h0 : slot.val % parts.val ≠ 0 := by rw [← hs]; intro h'; apply h; scalar_tac
    step as ⟨r, hr⟩
    rw [ite_eq_right h0]
    omega

/-- `stream_partitions` never fails; it returns the number of partitions `P ≥ 1` for valid sizes,
and `0` for others. -/
theorem stream_partitions_spec (block spectra input fdl acc time scratch trig : Std.Usize) :
    stream_partitions block spectra input fdl acc time scratch trig ⦃ P =>
      (0 < P.val ∧ fdl.val = P.val * (2 * block.val) ∧ ValidStream block.val spectra.val input.val
        fdl.val acc.val time.val scratch.val trig.val) ∨
      (P.val = 0 ∧ ¬ ValidStream block.val spectra.val input.val fdl.val acc.val time.val
        scratch.val trig.val) ⦄ := by
  unfold stream_partitions
  step with partitions_spec as ⟨P, hP⟩
  split
  · rename_i h0
    rw [WP.spec_ok]
    refine Or.inr ⟨rfl, fun hv => ?_⟩
    rcases hP with ⟨h, _⟩ | ⟨_, h⟩
    · rw [h0] at h; exact absurd h (by simp)
    · exact h ⟨hv.1, hv.2.1⟩
  rename_i h0
  obtain ⟨hP0, hB, hf⟩ : 0 < P.val ∧ ValidBlock block.val ∧ fdl.val = P.val * (2 * block.val) := by
    rcases hP with h | ⟨h, _⟩
    · exact h
    · exact absurd (show P = 0#usize by scalar_tac) h0
  have hB29 : block.val ≤ 2 ^ 29 := by
    obtain ⟨b, hb, h⟩ := hB; rw [h]; exact Nat.pow_le_pow_right two_pos hb
  have bad : (¬ ValidStream block.val spectra.val input.val fdl.val acc.val time.val scratch.val
      trig.val) → (ok 0#usize : Result Std.Usize) ⦃ P' =>
        (0 < P'.val ∧ fdl.val = P'.val * (2 * block.val) ∧ ValidStream block.val spectra.val
          input.val fdl.val acc.val time.val scratch.val trig.val) ∨
        (P'.val = 0 ∧ ¬ ValidStream block.val spectra.val input.val fdl.val acc.val time.val
          scratch.val trig.val) ⦄ := fun h => by
    rw [WP.spec_ok]; exact Or.inr ⟨rfl, h⟩
  split
  · rename_i h
    exact bad fun ⟨_, _, h1, _⟩ => by simp at h; scalar_tac
  rename_i h1
  step as ⟨k, hk⟩
  split
  · rename_i h
    exact bad fun ⟨_, _, _, h1, _⟩ => by simp at h; scalar_tac
  rename_i h2
  split
  · rename_i h
    exact bad fun ⟨_, _, _, _, h1, _⟩ => by simp at h; scalar_tac
  rename_i h3
  split
  · rename_i h
    exact bad fun ⟨_, _, _, _, _, h1, _⟩ => by simp at h; scalar_tac
  rename_i h4
  split
  · rename_i h
    exact bad fun ⟨_, _, _, _, _, _, h1, _⟩ => by scalar_tac
  rename_i h5
  step with trig_len_eq as ⟨t, ht⟩
  rw [hk] at ht
  split
  · rename_i h
    exact bad fun ⟨_, _, _, _, _, _, _, h1⟩ => by scalar_tac
  rename_i h6
  rw [WP.spec_ok]
  simp only [bne_iff_ne, ne_eq, not_not] at h1 h2 h3 h4
  refine Or.inl ⟨hP0, hf, hB, ⟨_, hP0, hf⟩, by rw [h1], ?_, ?_, ?_, ?_, ?_⟩ <;> scalar_tac

end conjure_dsp_lib.convolution

end
