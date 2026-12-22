module

public import ConjureDSPLib.Stft.Basic
public import ConjureDSPLib.FftReal.Spec

/-!
# Short-time Fourier analysis: what the translated size check does

About `valid_sizes` from `src/stft.rs`, as Aeneas translated it, shared by both precisions:
`valid_sizes_spec` says that it never fails and decides `Valid`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result conjure_dsp_lib.fft_real

namespace conjure_dsp_lib.stft

/-- `MAX_LEN` is `2^30`. -/
theorem MAX_LEN_eq : MAX_LEN ⦃ m => m.val = 2 ^ 30 ⦄ := by
  unfold MAX_LEN
  have h : (30#i32 : Std.I32).val < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  step as ⟨m, hm⟩
  have h30 : 1 <<< 30 < Usize.size := by
    change 1073741824 < Usize.size
    scalar_tac
  rw [hm, Nat.mod_eq_of_lt h30]
  rfl

/-- `valid_sizes` never fails, and returns whether the sizes are `Valid`. -/
theorem valid_sizes_spec (n window frame spectrum scratch trig mag : Std.Usize) :
    valid_sizes n window frame spectrum scratch trig mag ⦃ b =>
      b = true ↔ Valid n.val window.val frame.val spectrum.val scratch.val trig.val mag.val ⦄ := by
  have hmax : (2 : ℕ) ^ 30 ≤ Usize.max := by scalar_tac
  unfold valid_sizes
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨h4, -⟩
    scalar_tac
  · have h4 : 4 ≤ n.val := by scalar_tac
    step as ⟨i, hi⟩
    simp only [lift, bind_ok]
    have hand : (n &&& i).val = n.val &&& (n.val - 1) := by
      rw [UScalar.val_and, hi]
    have hpow := and_pred_eq_zero_iff (show 0 < n.val by omega)
    split
    · rename_i hne
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨-, ⟨b, -, hb⟩, -⟩
      have h0 := hpow.mpr ⟨b, hb⟩
      rw [← hand] at h0
      have : ¬ (n &&& i) = 0#usize := by simpa using hne
      exact this (by scalar_tac)
    · rename_i hne
      have h0 : (n &&& i) = 0#usize := by
        by_contra hc
        exact hne (by simp only [bne_iff_ne, ne_eq]; exact hc)
      obtain ⟨b, hb⟩ := hpow.mp (by rw [← hand, h0]; rfl)
      step with MAX_LEN_eq as ⟨i2, hi2⟩
      have hsize : ValidSize n.val ↔ n.val ≤ i2.val := by
        rw [hi2]
        constructor
        · rintro ⟨c, hc, h⟩
          rw [h]
          exact Nat.pow_le_pow_right (by norm_num) hc
        · intro h
          rw [hb] at h
          exact ⟨b, (Nat.pow_le_pow_iff_right (by norm_num)).mp h, hb⟩
      have e : Valid n.val window.val frame.val spectrum.val scratch.val trig.val mag.val ↔
          n ≤ i2 ∧ window = n ∧ frame = n ∧ spectrum = n ∧ n ≤ scratch ∧
            trigLen n.val ≤ trig.val ∧ mag.val = n.val / 2 + 1 := by
        unfold Valid
        rw [hsize]
        simp only [UScalar.eq_equiv, UScalar.le_equiv, h4, true_and]
      rw [e]
      by_cases h1 : n ≤ i2
      swap
      · simp [h1]
      by_cases h2 : window = n
      swap
      · simp [h1, h2]
      by_cases h3 : frame = n
      swap
      · simp [h1, h2, h3]
      by_cases h5 : spectrum = n
      swap
      · simp [h1, h2, h3, h5]
      by_cases h6 : n ≤ scratch
      swap
      · simp [h1, h2, h3, h5, h6]
      simp only [h1, h2, h3, h5, h6, ge_iff_le, ↓reduceIte, true_and]
      step with trig_len_eq as ⟨i3, hi3⟩
      split
      · step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        simp only [decide_eq_true_eq, UScalar.eq_equiv]
        have : trigLen n.val ≤ trig.val := by scalar_tac
        simp only [this, true_and, hi5, hi4]
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
        intro h
        scalar_tac

end conjure_dsp_lib.stft

end
