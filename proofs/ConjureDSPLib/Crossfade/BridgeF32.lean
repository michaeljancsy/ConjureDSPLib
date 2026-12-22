module

public import ConjureDSPLib.Crossfade.SpecF32
public import ConjureDSPLib.MidSide.BridgeF32
public import ConjureDSPLib.Smoother.BridgeF32

/-!
# The linear crossfade in f32: its weights and its error

With `F`, `A`, `B` the values of the position `f` and the samples `x`, `y`, `u = 2^-24` and
`η = 2^-150`, this file proves:

1. `linFrom_f32_exact`, `linWeights_f32_sum`: for `1/2 ≤ F ≤ 1` the weight `1 - f` is computed
   with no rounding, so the weights `1 - f` and `f` add to exactly 1; for `0 ≤ F ≤ 1` they add to
   1 within `u/2`.
2. `linMix_f32_error`, `linMixFma_f32_error`: for finite inputs with `0 ≤ F ≤ 1` and `|A|`, `|B|`
   at most `2^124`, the linear mix, unfused or fused, is finite and within
   `4u·((1 - F)·|A| + F·|B|) + 4η` of `(1 - F)·A + F·B`.

The real-number arguments are in `Basic.lean`.
-/

@[expose] public section

open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.crossfade

/-- `1 - f` is finite for a finite `f` with value from 0 to 1. -/
theorem linFrom_f32_isFinite (f : Float32) (hf : f.isFinite = true) (h0 : 0 ≤ real_f32 f)
    (h1 : real_f32 f ≤ 1) : (1 - f).isFinite = true :=
  smoother.isFinite_one_sub_f32 f hf (by rw [abs_le]; constructor <;> linarith)

/-- **The upper half is exact.** For a finite `f` of value `F` with `1/2 ≤ F ≤ 1`, the weight
`1 - f` has the value `1 - F` (Sterbenz's lemma), so the two linear weights add to exactly 1. -/
theorem linFrom_f32_exact (f : Float32) (hf : f.isFinite = true) (h0 : 1 / 2 ≤ real_f32 f)
    (h1 : real_f32 f ≤ 1) :
    real_f32 (1 - f) = 1 - real_f32 f ∧ real_f32 (1 - f) + real_f32 f = 1 := by
  have h := smoother.coeff_f32_exact f hf h0 (by linarith)
  exact ⟨h, by rw [h]; ring⟩

/-- **The linear weights add to 1 within `u/2`**, for a finite `f` with value from 0 to 1. -/
theorem linWeights_f32_sum (f : Float32) (hf : f.isFinite = true) (h0 : 0 ≤ real_f32 f)
    (h1 : real_f32 f ≤ 1) : |real_f32 (1 - f) + real_f32 f - 1| ≤ unitRoundoff_f32 / 2 := by
  have hc := linFrom_f32_isFinite f hf h0 h1
  have h := roundAt_one_sub_error FloatFormat.binary32 (real_f32 f) h0 h1 (by decide)
  have e : real_f32 (1 - f) = Model.roundAt FloatFormat.binary32 (1 - real_f32 f) := by
    rw [real_sub_f32 1 f smoother.one_isFinite_f32 hf hc, smoother.real_f32_one]
  rw [show real_f32 (1 - f) + real_f32 f - 1 = real_f32 (1 - f) - (1 - real_f32 f) by ring, e,
    unitRoundoff_f32_eq]
  rw [mid_side.fracWidth_f32] at h
  exact h

/-- The computed weight `1 - f` is within `u·(1 - F)` of `1 - F`. -/
theorem linFrom_f32_error (f : Float32) (hf : f.isFinite = true) (h0 : 0 ≤ real_f32 f)
    (h1 : real_f32 f ≤ 1) :
    |real_f32 (1 - f) - (1 - real_f32 f)| ≤ unitRoundoff_f32 * (1 - real_f32 f) := by
  have hu0 : 0 ≤ unitRoundoff_f32 := by rw [unitRoundoff_f32_eq]; positivity
  rcases le_total (1 / 2) (real_f32 f) with h | h
  · rw [(linFrom_f32_exact f hf h h1).1, sub_self, abs_zero]
    exact mul_nonneg hu0 (by linarith)
  · have hs := linWeights_f32_sum f hf h0 h1
    rw [show real_f32 (1 - f) + real_f32 f - 1 = real_f32 (1 - f) - (1 - real_f32 f) by ring] at hs
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ 1 - real_f32 f by linarith) hu0
    linarith

/-- A finite `f` with `f == 0` has the value 0. -/
theorem real_f32_of_beq_zero (f : Float32) (hf : f.isFinite = true) (h : (f == 0) = true) :
    real_f32 f = 0 := by
  by_contra hne
  have h' := complex.bne_zero_f32 f hf hne
  rw [show complex.zero_f32 = 0 from ofBits_zero_f32] at h'
  simp [bne, h] at h'

/-- An `f` with `f == 1` is 1. -/
theorem eq_one_of_beq_f32 (f : Float32) (h : (f == 1) = true) : f = 1 := by
  rw [← show complex.one_f32 = 1 from ofBits_one_f32] at h ⊢
  have hu : f.toModel.unpack = complex.one_f32.toModel.unpack := by
    rw [complex.unpack_one_f32]
    refine eq_of_beq_finite_pos _ _ _ _ ?_
    rw [← complex.unpack_one_f32]
    exact h
  rw [← ofModel_pack_eq_of_unpack_f32 f _ hu.symm]
  exact ofModel_pack_eq_of_unpack_f32 _ _ rfl

/-- The error bound for a mix with the ends selected follows from the one for the formula `m`. -/
theorem selectEnds_f32_error (f x y m : Float32) (E : ℝ) (hf : f.isFinite = true)
    (hx : x.isFinite = true) (hy : y.isFinite = true) (hE : 0 ≤ E)
    (h : m.isFinite = true ∧
      |real_f32 m - ((1 - real_f32 f) * real_f32 x + real_f32 f * real_f32 y)| ≤ E) :
    (selectEnds_f32 f x y m).isFinite = true ∧
      |real_f32 (selectEnds_f32 f x y m) -
        ((1 - real_f32 f) * real_f32 x + real_f32 f * real_f32 y)| ≤ E := by
  unfold selectEnds_f32
  split
  · rename_i h0
    rw [real_f32_of_beq_zero f hf h0]
    exact ⟨hx, by simpa using hE⟩
  · split
    · rename_i h1
      rw [eq_one_of_beq_f32 f h1, smoother.real_f32_one]
      exact ⟨hy, by simpa using hE⟩
    · exact h

/-- The product `(1 - f) * x` and its size, for the error bounds below. -/
theorem linProd_f32 (f x : Float32) (hf : f.isFinite = true) (hx : x.isFinite = true)
    (h0 : 0 ≤ real_f32 f) (h1 : real_f32 f ≤ 1) (hA : |real_f32 x| ≤ 2 ^ 124) :
    ((1 - f) * x).isFinite = true ∧
      |real_f32 ((1 - f) * x) - real_f32 (1 - f) * real_f32 x| ≤
        unitRoundoff_f32 * |real_f32 (1 - f) * real_f32 x| + underflowErr_f32 ∧
      |real_f32 ((1 - f) * x)| ≤ 3 * 2 ^ 124 + 1 := by
  have hw := linFrom_f32_isFinite f hf h0 h1
  have ew := linFrom_f32_error f hf h0 h1
  have hu := unitRoundoff_f32_le
  have hmax := maxFinite_f32_ge
  obtain ⟨P, hPe⟩ : ∃ P : ℝ, P = 2 ^ 124 := ⟨_, rfl⟩
  rw [← hPe] at hA hmax ⊢; clear hPe
  have hP : 0 ≤ P := (abs_nonneg _).trans hA
  have bw : |real_f32 (1 - f)| ≤ 3 / 2 := by
    have t := abs_sub_abs_le_abs_sub (real_f32 (1 - f)) (1 - real_f32 f)
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - real_f32 f)] at t
    have := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 1 - real_f32 f)
    linarith
  have bp : |real_f32 (1 - f) * real_f32 x| ≤ 3 / 2 * P := by
    rw [abs_mul]; exact mul_le_mul bw hA (abs_nonneg _) (by norm_num)
  have hp := isFinite_mul_f32 _ _ hw hx (by linarith)
  have ep := abs_real_mul_sub_le_f32 _ _ hw hx hp
  have := mid_side.abs_le_of_round_f32 _ _ ep
  exact ⟨hp, ep, by linarith⟩

/-- `f * y` for `0 ≤ F ≤ 1` is at most `|B|` in size. -/
theorem abs_real_mul_le_f32 (f y : Float32) (h0 : 0 ≤ real_f32 f) (h1 : real_f32 f ≤ 1) :
    |real_f32 f * real_f32 y| ≤ |real_f32 y| := by
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

/-- The bound `4u·((1 - F)·|A| + F·|B|) + 4η` is not negative. -/
theorem linBound_f32_nonneg (F A B : ℝ) (h0 : 0 ≤ F) (h1 : F ≤ 1) :
    0 ≤ 4 * unitRoundoff_f32 * ((1 - F) * |A| + F * |B|) + 4 * underflowErr_f32 := by
  have hu0 : 0 ≤ unitRoundoff_f32 := by rw [unitRoundoff_f32_eq]; positivity
  have hη := underflowErr_f32_nonneg
  have hG : 0 ≤ 1 - F := by linarith
  positivity

/-- **The error of the linear crossfade, f32.** When `f`, `x`, `y` are finite, with values `F`,
`A`, `B`, `0 ≤ F ≤ 1` and `|A|`, `|B|` at most `2^124`: `linMix_f32 f x y` is finite and within
`4u·((1 - F)·|A| + F·|B|) + 4η` of `(1 - F)·A + F·B`, with `u = 2^-24` and `η = 2^-150`. -/
theorem linMix_f32_error (f x y : Float32) (hf : f.isFinite = true) (hx : x.isFinite = true)
    (hy : y.isFinite = true) (h0 : 0 ≤ real_f32 f) (h1 : real_f32 f ≤ 1)
    (hA : |real_f32 x| ≤ 2 ^ 124) (hB : |real_f32 y| ≤ 2 ^ 124) :
    (linMix_f32 f x y).isFinite = true ∧
      |real_f32 (linMix_f32 f x y) -
        ((1 - real_f32 f) * real_f32 x + real_f32 f * real_f32 y)| ≤
        4 * unitRoundoff_f32 * ((1 - real_f32 f) * |real_f32 x| + real_f32 f * |real_f32 y|) +
          4 * underflowErr_f32 := by
  refine selectEnds_f32_error f x y _ _ hf hx hy (linBound_f32_nonneg _ _ _ h0 h1) ?_
  obtain ⟨hp, ep, bp⟩ := linProd_f32 f x hf hx h0 h1 hA
  have bq := (abs_real_mul_le_f32 f y h0 h1).trans hB
  have hmax := maxFinite_f32_ge
  have hP1 : (1 : ℝ) ≤ 2 ^ 124 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 1020 = P at bp bq hmax hP1
  have hq := isFinite_mul_f32 _ _ hf hy (by linarith)
  have eq := abs_real_mul_sub_le_f32 _ _ hf hy hq
  have bq' := mid_side.abs_le_of_round_f32 _ _ eq
  have ht := abs_add_le (real_f32 ((1 - f) * x)) (real_f32 (f * y))
  have hs := isFinite_add_f32 _ _ hp hq (by linarith)
  exact ⟨hs, linMix_error_real _ _ _ _ _ _ _ _ _
    (by rw [unitRoundoff_f32_eq]; positivity) unitRoundoff_f32_le underflowErr_f32_nonneg h0 h1
    (linFrom_f32_error f hf h0 h1) ep eq (abs_real_add_sub_le_f32 _ _ hp hq hs)⟩

/-- **The error of the fused linear crossfade, f32**: the bound of `linMix_f32_error`, under the
same conditions, for `linMixFma_f32`. -/
theorem linMixFma_f32_error (f x y : Float32) (hf : f.isFinite = true) (hx : x.isFinite = true)
    (hy : y.isFinite = true) (h0 : 0 ≤ real_f32 f) (h1 : real_f32 f ≤ 1)
    (hA : |real_f32 x| ≤ 2 ^ 124) (hB : |real_f32 y| ≤ 2 ^ 124) :
    (linMixFma_f32 f x y).isFinite = true ∧
      |real_f32 (linMixFma_f32 f x y) -
        ((1 - real_f32 f) * real_f32 x + real_f32 f * real_f32 y)| ≤
        4 * unitRoundoff_f32 * ((1 - real_f32 f) * |real_f32 x| + real_f32 f * |real_f32 y|) +
          4 * underflowErr_f32 := by
  refine selectEnds_f32_error f x y _ _ hf hx hy (linBound_f32_nonneg _ _ _ h0 h1) ?_
  obtain ⟨hp, ep, bp⟩ := linProd_f32 f x hf hx h0 h1 hA
  have bq := (abs_real_mul_le_f32 f y h0 h1).trans hB
  have hu0 : 0 ≤ unitRoundoff_f32 := by rw [unitRoundoff_f32_eq]; positivity
  have hη := underflowErr_f32_nonneg
  have hmax := maxFinite_f32_ge
  have hP1 : (1 : ℝ) ≤ 2 ^ 124 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 1020 = P at bp bq hmax hP1
  have ht := abs_add_le (real_f32 f * real_f32 y) (real_f32 ((1 - f) * x))
  have hs := isFinite_fma_f32 _ _ _ hf hy hp (by linarith)
  have es := abs_real_fma_sub_le_f32 _ _ _ hf hy hp hs
  rw [add_comm (real_f32 f * real_f32 y)] at es
  -- The unfused argument, with the product `F·B` exact.
  exact ⟨hs, linMix_error_real _ _ _ _ _ _ _ _ _ hu0 unitRoundoff_f32_le hη h0 h1
    (linFrom_f32_error f hf h0 h1) ep (by rw [sub_self, abs_zero]; positivity) es⟩

end conjure_dsp_lib.crossfade

end
