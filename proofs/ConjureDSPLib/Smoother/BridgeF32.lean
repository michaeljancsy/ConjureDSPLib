module

public import ConjureDSPLib.FloatFacts
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Sterbenz

/-!
# `1 - a` in f32

The binary32 versions of facts in `BridgeF64.lean` that the other blocks use: `1 - a` is finite for
`a` near enough to 1 (`isFinite_one_sub_f32`), and exactly 1 minus the value of `a` when that value
is between 1/2 and 2 (`coeff_f32_exact`, Sterbenz's lemma).
-/

@[expose] public section

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.smoother

/-- The binary32 number 1 is finite. -/
theorem one_isFinite_f32 : (1 : Float32).isFinite = true := by decide

/-- The binary32 number 1 has the value 1. -/
theorem real_f32_one : real_f32 1 = 1 := by
  unfold real_f32
  have : (ofFloat32 (1 : Float32) : Binary32) = 1 := by decide
  rw [this, toReal_one]

/-- When `a` is finite and `|1 - v| ≤ 2`, where `v` is the value of `a` (for example when
`|v| ≤ 1`), `1 - a` is finite. -/
theorem isFinite_one_sub_f32 (a : Float32) (ha : a.isFinite = true) (h : |1 - real_f32 a| ≤ 2) :
    (1 - a).isFinite = true := by
  refine isFinite_sub_f32 1 a one_isFinite_f32 ha ?_
  rw [real_f32_one, maxFinite_f32_eq]
  have : (2 : ℝ) ≤ (2 ^ 24 - 1) * 2 ^ 104 := by
    have : (1 : ℝ) ≤ 2 ^ 104 := one_le_pow₀ (by norm_num)
    calc (2 : ℝ) ≤ (2 ^ 24 - 1) * 1 := by norm_num
      _ ≤ (2 ^ 24 - 1) * 2 ^ 104 := mul_le_mul_of_nonneg_left this (by norm_num)
  exact h.trans this

/-- When `a` is finite and its value is at most 1 in size, `1 - a` is finite. -/
theorem isFinite_one_sub_f32_of_abs_le_one (a : Float32) (ha : a.isFinite = true)
    (ha1 : |real_f32 a| ≤ 1) : (1 - a).isFinite = true := by
  refine isFinite_one_sub_f32 a ha ?_
  have := abs_le.mp ha1
  rw [abs_le]; constructor <;> linarith

/-- **The stored coefficient is exact when the value of `a` is between 1/2 and 2, f32.** When `a`
is finite and its value `v` satisfies `1/2 ≤ v ≤ 2` (for example a slow smoother's `a` near 1),
`1 - a` is computed with no rounding error: its value is exactly `1 - v` (Sterbenz's lemma). -/
theorem coeff_f32_exact (a : Float32) (ha : a.isFinite = true) (h1 : 1 / 2 ≤ real_f32 a)
    (h2 : real_f32 a ≤ 2) : real_f32 (1 - a) = 1 - real_f32 a := by
  have hc : (1 - a).isFinite = true :=
    isFinite_one_sub_f32 a ha (by rw [abs_le]; constructor <;> linarith)
  have h := isFinite_ofFloat32 _ hc
  have hgen : ∀ v : Float32, v.isFinite = true →
      Formats.Flocq.genericFormat FloatLib.Numerics.binaryRadix
        (Model.fexpOf FloatFormat.binary32) (real_f32 v) :=
    fun v hv => Model.toReal_genericFormat_of_isFinite _ (isFinite_ofFloat32 v hv)
  have e : real_f32 (1 - a) =
      Model.roundAt FloatFormat.binary32 (real_f32 1 - real_f32 a) := by
    unfold real_f32
    rw [ofFloat32_sub_of_isFinite 1 a one_isFinite_f32 ha] at h ⊢
    exact toReal_sub_eq_roundAt h
  rw [e, Model.roundAt_sub_eq_of_sterbenz FloatFormat.binary32 (hgen 1 one_isFinite_f32)
    (hgen a ha) (by rw [real_f32_one]; linarith) (by rw [real_f32_one]; linarith), real_f32_one]

end conjure_dsp_lib.smoother

end
