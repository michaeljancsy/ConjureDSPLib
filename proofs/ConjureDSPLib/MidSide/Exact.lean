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
noncomputable def enc_real (L R : ℝ) : ℝ × ℝ := ((L + R) / 2, (L - R) / 2)

/-- Decoding on real numbers: `(L, R) = (M + S, M - S)`. -/
def dec_real (M S : ℝ) : ℝ × ℝ := (M + S, M - S)

/-- In exact arithmetic, decoding an encoded pair gives it back. -/
theorem decode_encode_real (L R : ℝ) :
    dec_real (enc_real L R).1 (enc_real L R).2 = (L, R) := by
  simp only [dec_real, enc_real, Prod.mk.injEq]
  constructor <;> ring

/-- In exact arithmetic, encoding a decoded pair gives it back. -/
theorem encode_decode_real (M S : ℝ) :
    enc_real (dec_real M S).1 (dec_real M S).2 = (M, S) := by
  simp only [dec_real, enc_real, Prod.mk.injEq]
  constructor <;> ring

end conjure_dsp_lib.mid_side

end
