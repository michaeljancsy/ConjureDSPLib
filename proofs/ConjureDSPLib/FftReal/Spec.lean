module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.FftReal.Basic

/-!
# The real FFT: what the translated integer code does

About `trig_len`, `size_bits` and `next_reversed` from `src/fft_real.rs`, as Aeneas translated
them, shared by both precisions: `trig_len_eq`, `size_bits_spec` and `next_reversed_spec` say what
they compute, and that they never fail (`next_reversed` for an index below the size).
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.fft_real

/-- `trig_len` never fails and returns `trigLen n`. -/
theorem trig_len_eq (n : Std.Usize) : trig_len n ⦃ r => r.val = trigLen n.val ⦄ := by
  unfold trig_len trigLen
  split
  · step*
  · simp only [WP.spec_ok]
    split_ifs <;> scalar_tac

/-- `size_bits` never fails; it returns `bits` when `n = 2^bits` with `bits ≤ 30`, and `31` when
`n` is no such power. -/
theorem size_bits_spec (n : Std.Usize) : size_bits n ⦃ b =>
    (b.val ≤ 30 ∧ n.val = 2 ^ b.val) ∨ (b.val = 31 ∧ ¬ ValidSize n.val) ⦄ := by
  unfold size_bits size_bits_loop
  apply loop.spec_decr_nat (fun x => 31 - x.1.val)
    (fun x => x.1.val ≤ 31 ∧ x.2.val = 2 ^ x.1.val ∧ ∀ j < x.1.val, n.val ≠ 2 ^ j)
  · rintro ⟨b, len⟩ ⟨hb, hl, hj⟩
    simp only at hb hl hj
    simp only [size_bits_loop.body, MAX_BITS]
    have h31 : len.val ≤ 2 ^ 31 := by rw [hl]; exact Nat.pow_le_pow_right two_pos hb
    split
    · split
      · rename_i h1 h2
        have hne : n.val ≠ 2 ^ b.val := by rw [← hl]; intro h; simp at h2; scalar_tac
        have hb30 : b.val ≤ 30 := by scalar_tac
        have h30 : len.val ≤ 2 ^ 30 := by rw [hl]; exact Nat.pow_le_pow_right two_pos hb30
        step as ⟨l1, hl1⟩
        step as ⟨b1, hb1⟩
        refine ⟨by scalar_tac, by rw [hl1, hl, hb1, pow_succ], fun j hj' => ?_, by scalar_tac⟩
        rcases Nat.lt_or_ge j b.val with h | h
        · exact hj j h
        · rwa [show j = b.val by omega]
      · rename_i h1 h2
        simp only [WP.spec_ok]
        left
        refine ⟨by scalar_tac, ?_⟩
        rw [← hl]
        simp at h2
        scalar_tac
    · simp only [WP.spec_ok]
      right
      have hb31 : b.val = 31 := by scalar_tac
      refine ⟨hb31, ?_⟩
      rintro ⟨j, hj30, h⟩
      exact hj j (by omega) h
  · simp

/-- `next_reversed` never fails for `r < n = 2^b`, and returns the bit-reversed index after `r`:
`revSucc b r`. -/
theorem next_reversed_spec (b : ℕ) (r n : Std.Usize) (hn : n.val = 2 ^ b) (hr : r.val < 2 ^ b) :
    next_reversed r n ⦃ r' => r'.val = revSucc b r.val ⦄ := by
  have hlt := revSucc_lt b r.val hr
  have hloop : ∀ bit : Std.Usize, bit.val = 2 ^ b / 2 → next_reversed_loop r bit ⦃ p =>
      p.1.val + p.2.val = revSucc b r.val ⦄ := by
    intro bit hbit
    unfold next_reversed_loop
    apply loop.spec_decr_nat (fun x => x.2.val)
      (fun x => ∃ j, x.2.val = 2 ^ j / 2 ∧ x.1.val < 2 ^ j ∧ revSucc j x.1.val = revSucc b r.val)
    · rintro ⟨r1, bit1⟩ ⟨j, hj, hr1, he⟩
      simp only at hj hr1 he
      simp only [next_reversed_loop.body]
      cases j with
      | zero =>
        have h0 : bit1.val = 0 := by simpa using hj
        rw [ite_eq_right (by scalar_tac)]
        simp only [WP.spec_ok]
        rw [h0, Nat.add_zero, ← he]
        rfl
      | succ j =>
        have hj' : bit1.val = 2 ^ j := by rw [hj, pow_succ]; omega
        have hp : 0 < 2 ^ j := by positivity
        rw [ite_eq_left (by scalar_tac)]
        rw [pow_succ] at hr1
        rw [revSucc] at he
        split
        · rename_i hge
          have hge' : 2 ^ j ≤ r1.val := by rw [← hj']; scalar_tac
          rw [ite_eq_left hge'] at he
          step as ⟨r2, hr2⟩
          step as ⟨bit2, hbit2⟩
          refine ⟨⟨j, by rw [hbit2, hj'], by omega, ?_⟩, by omega⟩
          rw [hr2, hj', he]
        · rename_i hge
          have hge' : ¬ 2 ^ j ≤ r1.val := by rw [← hj']; scalar_tac
          rw [ite_eq_right hge'] at he
          simp only [WP.spec_ok]
          rw [hj', he]
    · exact ⟨b, hbit, hr, rfl⟩
  unfold next_reversed
  step as ⟨bit, hbit⟩
  obtain ⟨⟨r1, bit1⟩, hp, hpv⟩ : ∃ p, next_reversed_loop r bit = ok p ∧
      p.1.val + p.2.val = revSucc b r.val := by
    have h := hloop bit (by rw [hbit, hn])
    revert h
    cases next_reversed_loop r bit <;> simp
  rw [hp, bind_ok]
  simp only at hpv ⊢
  step as ⟨r', hr'⟩
  rw [hr', hpv]

end conjure_dsp_lib.fft_real

end
