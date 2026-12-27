module

public import ConjureDSPLib.CastFloat
public import ConjureDSPLib.Smoother.SpecF32
public import ConjureDSPLib.Smoother.BlockF64

/-!
# The smoother on f32 audio: a whole block against exact arithmetic

`process_f32` and `process_coeff_f32` run the binary64 smoother and round each output once
(`SpecF32.lean`), so their errors follow from the theorems of `BlockF64.lean`. This file proves:

1. `process_f32_block_error_of_inputs`, `process_coeff_f32_block_error_of_inputs`: with `E` the
   binary64 smoother's whole-block bound, the state left is within `E` of the exact smoother, and
   each output is finite and within `E + (u·(|e| + E) + η)` of the exact output `e`, `u = 2⁻²⁴` and
   `η = 2⁻¹⁵⁰`, for a block of any length.
2. `process_f32_settle_of_inputs`, `process_coeff_f32_settle_of_inputs`: with every sample the same,
   how close the state left and the last output are to it.
3. `output_row_of_le_0999_f32`: the f32 rows of the smoother table in `proofs/README.md`, and
   `sizeCondition_of_le_0999_f32`, the size condition of the theorems above for those rows.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.smoother

/-- The samples of a block converted to binary64. -/
def widenSlice (buf : Slice Float32) : Slice Float :=
  Slice.from (buf.val.map Float32.castToFloat) (by simp)

/-- The list of `widenSlice`. -/
theorem widenSlice_val (buf : Slice Float32) :
    (widenSlice buf).val = buf.val.map Float32.castToFloat := by
  simp [widenSlice, Slice.from_val]

/-- binary64's unit roundoff is not negative. -/
theorem unitRoundoff_f64_nonneg : 0 ≤ unitRoundoff_f64 := (Model.unitRoundoffAt_pos _).le

/-- `errGrowth` is not negative. -/
theorem errGrowth_nonneg (A u : ℝ) (hu : 0 ≤ u) : 0 ≤ errGrowth A u := by
  unfold errGrowth; positivity

/-- **The size condition of the binary64 theorems follows from the binary32 one.** When the exact
outputs plus the error bound fit in binary32, no binary64 step comes near overflow. -/
theorem sizeCondition_of_le_maxFinite_f32 (C M S : ℝ) (hM0 : 0 ≤ M)
    (hstab : |1 - C| + errGrowth (1 - C) unitRoundoff_f64 < 1)
    (hcap : outBound (1 - C) M S + errBound (1 - C) unitRoundoff_f64 underflowErr_f64 M S ≤
      maxFinite_f32) :
    let A := 1 - C
    let W := outBound A M S + errBound A unitRoundoff_f64 underflowErr_f64 M S
    let G := (1 + unitRoundoff_f64) * (M + W) + underflowErr_f64
    G + W + (1 + unitRoundoff_f64) * |C| * G + underflowErr_f64 ≤ maxFinite_f64 := by
  intro A W G
  have hu0 := unitRoundoff_f64_nonneg
  have hu1 : unitRoundoff_f64 ≤ 1 := unitRoundoff_f64_le.trans (by norm_num)
  have hη0 := underflowErr_f64_nonneg
  have hη1 : underflowErr_f64 ≤ 1 := underflowErr_f64_le.trans (by norm_num)
  obtain ⟨hE0, -, -, -⟩ := block_constants A _ _ M S hu0 hη0 hM0 hstab
  have hA : |A| < 1 := by have := errGrowth_nonneg A _ hu0; linarith
  have hC : |C| ≤ 2 := by
    have h := abs_sub 1 A
    simp only [A, sub_sub_cancel, abs_one] at h hA
    linarith
  -- `M` is at most the bound on the exact outputs.
  have hMB : M ≤ outBound A M S := by
    unfold outBound
    have h1 : 1 - |A| ≤ |1 - A| := by
      have := abs_sub_abs_le_abs_sub 1 A
      rwa [abs_one] at this
    have h2 : M ≤ |1 - A| * M / (1 - |A|) := by
      rw [le_div_iff₀ (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_right h1 hM0
    linarith [abs_nonneg S]
  have hMW : M ≤ W := by simp only [W]; linarith
  have hW0 : 0 ≤ W := hM0.trans hMW
  have hG : G ≤ 4 * W + 1 := by simp only [G]; nlinarith
  have hG0 : 0 ≤ G := by simp only [G]; positivity
  have hk : (1 + unitRoundoff_f64) * |C| ≤ 4 := by nlinarith [abs_nonneg C]
  have h4 := mul_le_mul_of_nonneg_right hk hG0
  have hWm : W ≤ maxFinite_f32 := hcap
  have hbig : 21 * maxFinite_f32 + 6 ≤ maxFinite_f64 := by
    rw [maxFinite_f32_eq, maxFinite_f64_eq]
    have h : (2 : ℝ) ^ 200 ≤ 2 ^ 971 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    calc (21 : ℝ) * ((2 ^ 24 - 1) * 2 ^ 104) + 6 ≤ (2 ^ 53 - 1) * 2 ^ 200 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
  linarith

/-- Without overflow, the state `filt_f64 c` leaves and every output it writes are finite. -/
theorem filt_f64_finite (c : Float) : ∀ (xs : List Float) (s : Float), s.isFinite = true →
    NoOverflow_f64 c s xs →
      (filt_f64 c s xs).1.isFinite = true ∧ ∀ y ∈ (filt_f64 c s xs).2, y.isFinite = true := by
  intro xs
  induction xs with
  | nil => intro s hs _; exact ⟨hs, by simp [filt_f64]⟩
  | cons x xs ih =>
    intro s hs hno
    obtain ⟨-, -, -, hr, hrest⟩ := hno
    obtain ⟨h1, h2⟩ := ih _ hr hrest
    refine ⟨h1, ?_⟩
    intro y hy
    simp only [filt_f64, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hr
    · exact h2 y hy

/-- The last output of `filt_f64 c` is the state it leaves. -/
theorem filt_f64_getLast? (c : Float) : ∀ (xs : List Float) (s : Float), xs ≠ [] →
    (filt_f64 c s xs).2.getLast? = some (filt_f64 c s xs).1 := by
  intro xs
  induction xs with
  | nil => intro s h; exact absurd rfl h
  | cons x xs ih =>
    intro s _
    cases xs with
    | nil => simp [filt_f64]
    | cons x' xs' =>
      have h := ih (s + c * (x - s)) (by simp)
      simp only [filt_f64] at h ⊢
      rw [List.getLast?_cons_cons]
      exact h

/-- **Whole-block error of `process_coeff_f32`.** Let `C` be the value of `c`, `A = 1 - C`, `S` the
value
of the starting state, `B = outBound A M S`, and `E = errBound A u₆₄ η₆₄ M S` with binary64's
rounding constants. If `c`, the starting state and every sample are finite, every sample is at most
`M` in size, `|A| + errGrowth A u₆₄ < 1`, and `B + E` is at most the largest finite binary32 value,
then `process_coeff_f32` never fails, the state it leaves is finite and within `E` of the exact
smoother
`filt_real A`, and each output is finite and within `E + (u·(|e| + E) + η)` of the exact output `e`,
with `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. -/
theorem process_coeff_f32_block_error_of_inputs (c state : Float) (buf : Slice Float32) (M : ℝ)
    (hc : c.isFinite = true) (hs : state.isFinite = true)
    (hin : ∀ x ∈ buf.val, x.isFinite = true ∧ |real_f32 x| ≤ M) (hM0 : 0 ≤ M)
    (hstab : |1 - real_f64 c| + errGrowth (1 - real_f64 c) unitRoundoff_f64 < 1)
    (hcap : outBound (1 - real_f64 c) M (real_f64 state) +
      errBound (1 - real_f64 c) unitRoundoff_f64 underflowErr_f64 M (real_f64 state) ≤
        maxFinite_f32) :
    let A := 1 - real_f64 c
    let E := errBound A unitRoundoff_f64 underflowErr_f64 M (real_f64 state)
    process_coeff_f32 c state buf ⦃ fun r =>
      List.Forall₂ (fun y e => y.isFinite = true ∧
          |real_f32 y - e| ≤ E + (unitRoundoff_f32 * (|e| + E) + underflowErr_f32)) r.2.val
        (filt_real A (real_f64 state) (buf.val.map real_f32)).2 ∧
      r.1.isFinite = true ∧
      |real_f64 r.1 - (filt_real A (real_f64 state) (buf.val.map real_f32)).1| ≤ E ⦄ := by
  intro A E
  obtain ⟨hw, hin'⟩ := widen_inputs hin
  obtain ⟨hno, hspec⟩ := process_coeff_f64_block_error_of_inputs c state (widenSlice buf) M hc hs
    (by rw [widenSlice_val]; exact hin') hM0
    hstab (sizeCondition_of_le_maxFinite_f32 _ M _ hM0 hstab hcap)
  obtain ⟨r, e, h1, h2⟩ := delay.exists_ok_of_spec hspec
  obtain ⟨r', e', h3, h4⟩ := delay.exists_ok_of_spec (process_coeff_f64_spec c state (widenSlice
      buf))
  obtain rfl : r = r' := by rw [e] at e'; simpa using e'
  rw [h3] at h1
  rw [h4] at h2
  rw [widenSlice_val] at h1 h2 hno
  rw [hw] at h1 h2
  obtain ⟨f1, f2⟩ := filt_f64_finite c _ state hs hno
  have hA : |A| < 1 := by
    have : 0 ≤ errGrowth A unitRoundoff_f64 := errGrowth_nonneg _ _ unitRoundoff_f64_nonneg
    linarith
  have hB := (filt_real_abs_le_outBound A M (real_f64 state) hA hM0 (buf.val.map real_f32) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hin y hy).2)).1
  apply WP.spec_mono (process_coeff_f32_spec c state buf)
  rintro r ⟨hout, hst⟩
  rw [hout, hst]
  exact ⟨narrow_errors h1 f2 hB hcap, f1, h2⟩

/-- **Settling on a steady input, `process_coeff_f32`.** With `C`, `A`, `S` and `E` as in
`process_coeff_f32_block_error_of_inputs`, `X` the value of the input `x` and `n` the length of the
block: if every sample in the buffer is `x`, `|X| ≤ M`, and that theorem's conditions hold, then the
state left is within `D = |A|^n·|S - X| + E` of `X`, and the last output is within
`D + (u·(|X| + D) + η)` of `X`, with `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. -/
theorem process_coeff_f32_settle_of_inputs (c state : Float) (x : Float32) (buf : Slice Float32) (M
    : ℝ)
    (hc : c.isFinite = true) (hs : state.isFinite = true)
    (hx : x.isFinite = true) (hbuf : ∀ y ∈ buf.val, y = x) (hXM : |real_f32 x| ≤ M)
    (hstab : |1 - real_f64 c| + errGrowth (1 - real_f64 c) unitRoundoff_f64 < 1)
    (hcap : outBound (1 - real_f64 c) M (real_f64 state) +
      errBound (1 - real_f64 c) unitRoundoff_f64 underflowErr_f64 M (real_f64 state) ≤
        maxFinite_f32) :
    let A := 1 - real_f64 c
    let D := |A| ^ buf.val.length * |real_f64 state - real_f32 x| +
      errBound A unitRoundoff_f64 underflowErr_f64 M (real_f64 state)
    process_coeff_f32 c state buf ⦃ fun r =>
      |real_f64 r.1 - real_f32 x| ≤ D ∧
      ∀ y ∈ r.2.val.getLast?, y.isFinite = true ∧
        |real_f32 y - real_f32 x| ≤
          D + (unitRoundoff_f32 * (|real_f32 x| + D) + underflowErr_f32) ⦄ := by
  intro A D
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hXM
  have hin : ∀ y ∈ buf.val, y.isFinite = true ∧ |real_f32 y| ≤ M := by
    intro y hy; rw [hbuf y hy]; exact ⟨hx, hXM⟩
  obtain ⟨hfx, hvx⟩ := castToFloat_real x hx
  obtain ⟨r, e, h2⟩ := delay.exists_ok_of_spec (process_coeff_f64_settle_of_inputs c state
    (Float32.castToFloat x) (widenSlice buf) M hc hs hfx
    (by
      intro y hy
      rw [widenSlice_val] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      rw [hbuf z hz])
    (by rw [hvx]; exact hXM) hstab (sizeCondition_of_le_maxFinite_f32 _ M _ hM0 hstab hcap))
  obtain ⟨r', e', -, h4⟩ := delay.exists_ok_of_spec (process_coeff_f64_spec c state (widenSlice
      buf))
  obtain rfl : r = r' := by rw [e] at e'; simpa using e'
  rw [h4, hvx] at h2
  rw [widenSlice_val, List.length_map] at h2
  obtain ⟨r3, e3, -, hf, hE⟩ := delay.exists_ok_of_spec
    (process_coeff_f32_block_error_of_inputs c state buf M hc hs hin hM0 hstab hcap)
  obtain ⟨r4, e4, hout, hst⟩ := delay.exists_ok_of_spec (process_coeff_f32_spec c state buf)
  obtain rfl : r3 = r4 := by rw [e3] at e4; simpa using e4
  rw [e3]
  simp only [WP.spec_ok]
  rw [← hst] at h2
  refine ⟨h2, ?_⟩
  intro y hy
  -- The last output is the state left, rounded once.
  have hne : buf.val.map Float32.castToFloat ≠ [] := by
    rintro h
    rw [hout, h] at hy
    simp [filt_f64] at hy
  rw [hout, List.getLast?_map, filt_f64_getLast? c _ state hne, ← hst] at hy
  obtain rfl : Float.castToFloat32 r3.1 = y := by simpa using hy
  -- The state left is at most the largest finite binary32 value.
  have hA : |A| < 1 := by
    have : 0 ≤ errGrowth A unitRoundoff_f64 := errGrowth_nonneg _ _ unitRoundoff_f64_nonneg
    linarith
  have hB := (filt_real_abs_le_outBound A M (real_f64 state) hA hM0 (buf.val.map real_f32) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hin y hy).2)).2
  have hsize : |real_f64 r3.1| ≤ maxFinite_f32 := by
    have h := abs_add_le (real_f64 r3.1 -
      (filt_real A (real_f64 state) (buf.val.map real_f32)).1)
      (filt_real A (real_f64 state) (buf.val.map real_f32)).1
    rw [sub_add_cancel] at h
    exact h.trans (by linarith)
  exact narrow_error_of_size _ _ _ hf h2 hsize

/-- `process_coeff_f32_block_error_of_inputs` for `process_f32`: `C` is the value of `1 - a` as
computed in
binary64, for a finite `a` at most 1 in size. -/
theorem process_f32_block_error_of_inputs (a state : Float) (buf : Slice Float32) (M : ℝ)
    (ha : a.isFinite = true) (ha1 : |real_f64 a| ≤ 1) (hs : state.isFinite = true)
    (hin : ∀ x ∈ buf.val, x.isFinite = true ∧ |real_f32 x| ≤ M) (hM0 : 0 ≤ M)
    (hstab : |1 - real_f64 (1 - a)| + errGrowth (1 - real_f64 (1 - a)) unitRoundoff_f64 < 1)
    (hcap : outBound (1 - real_f64 (1 - a)) M (real_f64 state) +
      errBound (1 - real_f64 (1 - a)) unitRoundoff_f64 underflowErr_f64 M (real_f64 state) ≤
        maxFinite_f32) :
    let A := 1 - real_f64 (1 - a)
    let E := errBound A unitRoundoff_f64 underflowErr_f64 M (real_f64 state)
    process_f32 a state buf ⦃ fun r =>
      List.Forall₂ (fun y e => y.isFinite = true ∧
          |real_f32 y - e| ≤ E + (unitRoundoff_f32 * (|e| + E) + underflowErr_f32)) r.2.val
        (filt_real A (real_f64 state) (buf.val.map real_f32)).2 ∧
      r.1.isFinite = true ∧
      |real_f64 r.1 - (filt_real A (real_f64 state) (buf.val.map real_f32)).1| ≤ E ⦄ := by
  rw [process_f32_eq_process_coeff]
  exact process_coeff_f32_block_error_of_inputs (1 - a) state buf M
    (isFinite_one_sub_f64_of_abs_le_one a ha ha1) hs hin hM0 hstab hcap

/-- `process_coeff_f32_settle_of_inputs` for `process_f32`: `C` is the value of `1 - a` as computed
in
binary64, for a finite `a` at most 1 in size. -/
theorem process_f32_settle_of_inputs (a state : Float) (x : Float32) (buf : Slice Float32) (M : ℝ)
    (ha : a.isFinite = true) (ha1 : |real_f64 a| ≤ 1) (hs : state.isFinite = true)
    (hx : x.isFinite = true) (hbuf : ∀ y ∈ buf.val, y = x) (hXM : |real_f32 x| ≤ M)
    (hstab : |1 - real_f64 (1 - a)| + errGrowth (1 - real_f64 (1 - a)) unitRoundoff_f64 < 1)
    (hcap : outBound (1 - real_f64 (1 - a)) M (real_f64 state) +
      errBound (1 - real_f64 (1 - a)) unitRoundoff_f64 underflowErr_f64 M (real_f64 state) ≤
        maxFinite_f32) :
    let A := 1 - real_f64 (1 - a)
    let D := |A| ^ buf.val.length * |real_f64 state - real_f32 x| +
      errBound A unitRoundoff_f64 underflowErr_f64 M (real_f64 state)
    process_f32 a state buf ⦃ fun r =>
      |real_f64 r.1 - real_f32 x| ≤ D ∧
      ∀ y ∈ r.2.val.getLast?, y.isFinite = true ∧
        |real_f32 y - real_f32 x| ≤
          D + (unitRoundoff_f32 * (|real_f32 x| + D) + underflowErr_f32) ⦄ := by
  rw [process_f32_eq_process_coeff]
  exact process_coeff_f32_settle_of_inputs (1 - a) state x buf M
    (isFinite_one_sub_f64_of_abs_le_one a ha ha1) hs hx hbuf hXM hstab hcap

/-! ## The f32 rows of the smoother table -/

-- The dB step checks a power of 10 with 361 digits; norm_num needs a higher limit for that.
set_option exponentiation.threshold 1000 in
/-- **The f32 rows of the smoother table in `proofs/README.md`.** For every real `A` with
`0 ≤ A ≤ 0.999` (`A = 1 - C`, `C` the value of the stored binary64 coefficient), inputs at most 1 in
size and a starting state of value 0: the stability condition holds, `outBound A 1 0 = 1`, and the
bound of `process_f32_block_error_of_inputs` for an exact output at most 1 in size,
`T = E + (u·(1 + E) + η)`, satisfies `T ≤ 5.97 × 10⁻⁸` and `20·log₁₀ T ≤ -144.4`. -/
theorem output_row_of_le_0999_f32 (A : ℝ) (hA0 : 0 ≤ A) (hA : A ≤ 0.999) :
    let E := errBound A unitRoundoff_f64 underflowErr_f64 1 0
    let T := E + (unitRoundoff_f32 * (1 + E) + underflowErr_f32)
    |A| + errGrowth A unitRoundoff_f64 < 1 ∧ outBound A 1 0 = 1 ∧ T ≤ 5.97 * 10 ^ (-8 : ℤ) ∧
      20 * Real.logb 10 T ≤ -144.4 := by
  intro E T
  obtain ⟨h1, h2, h3, -⟩ := table_row_le_of_le_0999_f64 A hA0 hA
  obtain ⟨hE0, -, -, -⟩ := block_constants A _ _ 1 0 unitRoundoff_f64_nonneg
    underflowErr_f64_nonneg zero_le_one h1
  have hT : T ≤ 5.97 * 10 ^ (-8 : ℤ) := by
    have hE : E ≤ 1.12 * 10 ^ (-13 : ℤ) := h3
    simp only [T]
    rw [unitRoundoff_f32_eq, underflowErr_f32_eq]
    norm_num at hE ⊢
    linarith
  have hT0 : 0 < T := by
    have h : 0 < unitRoundoff_f32 := by rw [unitRoundoff_f32_eq]; positivity
    have := underflowErr_f32_nonneg
    have hE0' : 0 ≤ E := hE0
    simp only [T]
    positivity
  refine ⟨h1, h2, hT, ?_⟩
  have h := twenty_logb_le_of_pow_le T _ 50 361 hT0 hT (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

/-- **The size condition holds for the f32 rows of the smoother table**: for `0 ≤ A ≤ 0.999`,
inputs at most 1 in size and a starting state of value 0. -/
theorem sizeCondition_of_le_0999_f32 (A : ℝ) (hA0 : 0 ≤ A) (hA : A ≤ 0.999) :
    outBound A 1 0 + errBound A unitRoundoff_f64 underflowErr_f64 1 0 ≤ maxFinite_f32 := by
  obtain ⟨-, h2, h3, -⟩ := table_row_le_of_le_0999_f64 A hA0 hA
  rw [h2, maxFinite_f32_eq]
  exact (add_le_add_right h3 1).trans (by norm_num)

end conjure_dsp_lib.smoother

end
