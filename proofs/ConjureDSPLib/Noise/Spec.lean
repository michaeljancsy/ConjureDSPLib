module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Noise.Basic
public import ConjureDSPLib.Delay.Basic

/-!
# The noise generator's integer code: what the translated Rust does

About `LcgState::new` and `next_u15` from `src/noise.rs`, as Aeneas translated them, shared by
both precisions. This file proves:

1. `LcgState.new_eq`: `LcgState::new(seed)` never fails and stores `seed mod 2^31`.
2. `next_u15_eq`: `next_u15` never fails, for any state; the new state is
   `lcgStep s = (1103515245·s + 12345) mod 2^31` (as natural numbers) and the result is the new
   state divided by `2^16`, rounded down (`out`). `next_u15_lt`: the result is below `2^15`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.noise

/-- Masking with `0x7fff_ffff` keeps the value modulo `2^31`. -/
theorem val_and_mask (x : Std.U32) : (x &&& 2147483647#u32).val = x.val % 2 ^ 31 := by
  rw [UScalar.val_and, show (2147483647#u32 : Std.U32).val = 2 ^ 31 - 1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The value of the translated step before the shift: `(1103515245·s + 12345) mod 2^31`. -/
theorem val_step (x : Std.U32) :
    (core.num.U32.wrapping_add (core.num.U32.wrapping_mul x 1103515245#u32) 12345#u32 &&&
      2147483647#u32).val = lcgStep x.val := by
  rw [val_and_mask, core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq]
  have hs : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
  have hd : (2 : ℕ) ^ 31 ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 (by norm_num)
  rw [hs, Nat.mod_mod_of_dvd _ hd, Nat.add_mod, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod]
  show (x.val * 1103515245 + 12345) % 2 ^ 31 = (1103515245 * x.val + 12345) % 2 ^ 31
  rw [Nat.mul_comm]

/-- `LcgState::new(seed)` never fails and stores `seed mod 2^31`. -/
theorem LcgState.new_eq (seed : Std.U32) :
    ∃ st, LcgState.new seed = ok st ∧ st.s.val = seed.val % 2 ^ 31 := by
  unfold LcgState.new
  simp only [lift, bind_ok]
  exact ⟨_, rfl, val_and_mask seed⟩

/-- `next_u15` never fails, for any state `st`; the new state's value is `lcgStep` of the old
one's, and the result is `out` of the new state: `(new state) / 2^16`, rounded down. -/
theorem next_u15_eq (st : LcgState) :
    ∃ r st', next_u15 st = ok (r, st') ∧ st'.s.val = lcgStep st.s.val ∧
      r.val = out st'.s.val := by
  unfold next_u15
  simp only [lift, bind_ok]
  obtain ⟨z, hz, hzv, -⟩ := delay.exists_ok_of_spec (U32.ShiftRight_IScalar_spec
    (core.num.U32.wrapping_add (core.num.U32.wrapping_mul st.s 1103515245#u32) 12345#u32 &&&
      2147483647#u32) 16#i32 (by decide) (by decide))
  rw [hz, bind_ok]
  refine ⟨z, _, rfl, val_step st.s, ?_⟩
  rw [hzv, val_step, Nat.shiftRight_eq_div_pow]
  rfl

/-- The result of `next_u15` is below `2^15`. -/
theorem next_u15_lt (st : LcgState) :
    ∃ r st', next_u15 st = ok (r, st') ∧ r.val < 2 ^ 15 := by
  obtain ⟨r, st', h, hs, hr⟩ := next_u15_eq st
  exact ⟨r, st', h, by rw [hr, hs]; exact out_lt _ (lcgStep_lt _)⟩

end conjure_dsp_lib.noise

end
