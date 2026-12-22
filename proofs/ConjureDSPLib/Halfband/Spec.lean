module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Halfband.Basic

/-!
# The number of cells

About `cell_count` from `src/halfband.rs`, which both precisions share, as Aeneas translated it.
`cell_count_eq`: it never fails and returns the smallest of the three lengths it is given.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.halfband

/-- `cell_count` never fails and returns the smallest of its three arguments. -/
theorem cell_count_eq (a b c : Std.Usize) :
    cell_count a b c ⦃ fun r => r.val = min (min a.val b.val) c.val ⦄ := by
  unfold cell_count
  split <;> simp only [bind_ok] <;> split <;> simp only [WP.spec_ok] <;> scalar_tac

end conjure_dsp_lib.halfband

end
