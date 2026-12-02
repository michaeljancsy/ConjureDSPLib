module

public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

/-!
# Mid/side in exact arithmetic

On real numbers, the encoding matrix `(L, R) ↦ ((L + R)/2, (L - R)/2)` and the decoding matrix
`(M, S) ↦ (M + S, M - S)` are inverse to each other:

1. `decode_encode_real`: decoding an encoded pair gives it back.
2. `encode_decode_real`: encoding a decoded pair gives it back.
-/

@[expose] public section

namespace conjure_dsp_lib.mid_side

/-- Encoding on real numbers: `(M, S) = ((L + R)/2, (L - R)/2)`. -/
noncomputable def encReal (L R : ℝ) : ℝ × ℝ := ((L + R) / 2, (L - R) / 2)

/-- Decoding on real numbers: `(L, R) = (M + S, M - S)`. -/
def decReal (M S : ℝ) : ℝ × ℝ := (M + S, M - S)

/-- In exact arithmetic, decoding an encoded pair gives it back. -/
theorem decode_encode_real (L R : ℝ) :
    decReal (encReal L R).1 (encReal L R).2 = (L, R) := by
  simp only [decReal, encReal, Prod.mk.injEq]
  constructor <;> ring

/-- In exact arithmetic, encoding a decoded pair gives it back. -/
theorem encode_decode_real (M S : ℝ) :
    encReal (decReal M S).1 (decReal M S).2 = (M, S) := by
  simp only [decReal, encReal, Prod.mk.injEq]
  constructor <;> ring

end conjure_dsp_lib.mid_side

end
