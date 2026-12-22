module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Interp2.Basic

/-!
# Polyphase 2x interpolation: the index helpers

What the two integer helpers of `src/interp2.rs`, shared by both precisions, compute.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.interp2

/-- `previous`, the index before `index` in a circular buffer: for `index = (p + L - n) mod L` it
never fails and gives `(p + L - (n + 1)) mod L`. -/
theorem previous_spec (index len : Std.Usize) (p n : ℕ) (hn : n < len.val)
    (hi : index.val = (p + len.val - n) % len.val) :
    previous index len ⦃ r => r.val = (p + len.val - (n + 1)) % len.val ⦄ := by
  rw [previous_mod len.val p n (by omega) hn, ← hi]
  unfold previous
  split
  · rename_i h
    subst h
    step
    simp_all
  · rename_i h
    have h0 : index.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
    step
    simp only [h0, ↓reduceIte]
    omega

/-- `min_usize` is the minimum. -/
theorem min_usize_spec (a b : Std.Usize) : min_usize a b ⦃ c => c.val = min a.val b.val ⦄ := by
  unfold min_usize
  split <;> simp only [WP.spec_ok] <;> scalar_tac

end conjure_dsp_lib.interp2

end
