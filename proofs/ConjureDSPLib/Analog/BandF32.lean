module

public import ConjureDSPLib.Analog.BandExact
public import ConjureDSPLib.Analog.BridgeF32
public import ConjureDSPLib.Complex.RootsF32

/-!
# Band edges and bandwidth in f32: what the translated Rust does

About the functions of `src/analog/band.rs` in `f32`, as Aeneas translated them, each operation in
Lean's `Float32` (IEEE binary32). libm's `sqrtf`, `asinhf` and `sinhf` are the unknown
functions `libm.sqrtModel_f32`, `libm.asinhModel_f32` and `libm.sinhModel_f32`
(`Code/FunsExternal.lean`), written `sqrt`, `asinh` and `sinh` below.
With `u = 2^-24` and `η = 2^-150`, this file proves:

1. `band_edges_f32_eq`, `q_from_edges_f32_eq`, `octaves_from_q_f32_eq`, `q_from_octaves_f32_eq`:
   each function never fails and returns exactly the stated operations, for any arguments.
2. `band_edges_f32_order`: for finite `w0 > 0` and `q > 0`, with no overflow (`2 * q`,
   `1 + h * h` and `w0 * k` finite), if `sqrt` returns at least 1 for arguments of at least 1
   (`SqrtGeOne_f32`, a hypothesis): `k ≥ 1` and `w1 ≤ w0 ≤ w2` in value, with `w1` finite and at
   least 0.
3. `band_edges_f32_error`: under the same conditions on the arguments, if `sqrt` is correctly
   rounded (`complex.SqrtRounded_f32`, a hypothesis): `k` is within `5u·K` of the exact `K`, and
   each edge within `7u·W + η` of the exact edge `W` of the values of `w0` and `q`.
4. On the way: `sqrtGeOne_of_rounded_f32` (a correctly rounded `sqrt` meets `SqrtGeOne_f32`),
   `real_two_mul_f32` (doubling is exact when finite) and `bandRatio_f32_facts` (the values
   of the intermediate results).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.complex conjure_dsp_lib.analog.band

namespace conjure_dsp_lib.analog

/-! ## What the code computes -/

/-- `h = 1 / (2 * q)`, in binary32. -/
def bandH_f32 (q : Float32) : Float32 := one_f32 / (two_f32 * q)

/-- `k = sqrt(1 + h * h) + h`, in binary32, with libm's `sqrtf` an unknown function. -/
def bandRatio_f32 (q : Float32) : Float32 :=
  libm.sqrtModel_f32 (one_f32 + bandH_f32 q * bandH_f32 q) + bandH_f32 q

/-- `band_edges_f32` never fails, and returns exactly `(w0 / k, w0 * k)`, with
`k = sqrt(1 + h * h) + h` and `h = 1 / (2 * q)`, each operation in binary32. -/
theorem band_edges_f32_eq (w0 q : Float32) :
    band_edges_f32 w0 q = ok (w0 / bandRatio_f32 q, w0 * bandRatio_f32 q) := by
  simp only [band_edges_f32, libm.math.sqrt.sqrtf, bind_ok]
  rfl

/-- `q_from_edges_f32` never fails, and returns exactly `(w0, w0 / (w2 - w1))` with
`w0 = sqrt(w1) * sqrt(w2)`, each operation in binary32. -/
theorem q_from_edges_f32_eq (w1 w2 : Float32) :
    q_from_edges_f32 w1 w2 =
      let w0 := libm.sqrtModel_f32 w1 * libm.sqrtModel_f32 w2
      ok (w0, w0 / (w2 - w1)) := by
  simp only [q_from_edges_f32, libm.math.sqrt.sqrtf, bind_ok]
  rfl

/-- `octaves_from_q_f32` never fails, and returns exactly
`(2 / LN_2) * asinh(1 / (2 * q))`, each operation in binary32. -/
theorem octaves_from_q_f32_eq (q : Float32) :
    octaves_from_q_f32 q =
      ok ((2 / core.f32.consts.LN_2) * libm.asinhModel_f32 (1 / (2 * q))) := by
  simp only [octaves_from_q_f32, libm.math.asinhf.asinhf, bind_ok]
  rfl

/-- `q_from_octaves_f32` never fails, and returns exactly
`1 / (2 * sinh((LN_2 / 2) * bw))`, each operation in binary32. -/
theorem q_from_octaves_f32_eq (bw : Float32) :
    q_from_octaves_f32 bw =
      ok (1 / (2 * libm.sinhModel_f32 ((core.f32.consts.LN_2 / 2) * bw))) := by
  simp only [q_from_octaves_f32, libm.math.sinhf.sinhf, bind_ok]
  rfl

/-! ## The computed edges as real numbers -/

/-- The hypothesis that libm's `sqrtf`, for a finite argument of value at least 1, returns a finite
number of value at least 1. (Not proved here.) -/
def SqrtGeOne_f32 : Prop :=
  ∀ x : Float32, x.isFinite = true → 1 ≤ real_f32 x →
    (libm.sqrtModel_f32 x).isFinite = true ∧ 1 ≤ real_f32 (libm.sqrtModel_f32 x)

/-- Rounding a real number of at least 1 gives at least 1. -/
theorem one_le_roundAt_f32 {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ Model.roundAt FloatFormat.binary32 x := by
  have h := roundAt_real_f32 one_f32 one_isFinite_f32
  rw [real_f32_one] at h
  exact h.symm.le.trans (Model.roundAt_mono _ hx)

/-- A correctly rounded `sqrt` returns at least 1 for arguments of at least 1. -/
theorem sqrtGeOne_of_rounded_f32 (h : SqrtRounded_f32) : SqrtGeOne_f32 := by
  intro x hx h1
  obtain ⟨hf, hv⟩ := h x hx (zero_le_one.trans h1)
  exact ⟨hf, by rw [hv]; exact one_le_roundAt_f32 (Real.one_le_sqrt.2 h1)⟩

/-- Doubling is exact when the result is finite. -/
theorem real_two_mul_f32 (x : Float32) (hx : x.isFinite = true)
    (h : (two_f32 * x).isFinite = true) : real_f32 (two_f32 * x) = 2 * real_f32 x := by
  rw [real_mul_f32 _ _ two_isFinite_f32 hx h, real_two_f32]
  exact Model.roundAt_of_genericFormat _
    (mid_side.genericFormat_two_mul _ _ (mid_side.genericFormat_real_f32 x hx))

/-- The intermediate results for finite `q > 0`, when `2 * q`, `1 + h * h` and `k` are finite and
`sqrt` returns at least 1 for arguments of at least 1: `h`, `h * h` and the square root are finite,
`h ≥ 0`, `1 + h * h ≥ 1` and `k ≥ 1`. -/
theorem bandRatio_f32_facts (q : Float32) (hq : q.isFinite = true) (hq0 : 0 < real_f32 q)
    (h2q : (two_f32 * q).isFinite = true)
    (ht : (one_f32 + bandH_f32 q * bandH_f32 q).isFinite = true)
    (hk : (bandRatio_f32 q).isFinite = true) (hsqrt : SqrtGeOne_f32) :
    (bandH_f32 q).isFinite = true ∧ (bandH_f32 q * bandH_f32 q).isFinite = true ∧
      (libm.sqrtModel_f32 (one_f32 + bandH_f32 q * bandH_f32 q)).isFinite = true ∧
      0 ≤ real_f32 (bandH_f32 q) ∧ 1 ≤ real_f32 (one_f32 + bandH_f32 q * bandH_f32 q) ∧
      1 ≤ real_f32 (bandRatio_f32 q) := by
  have hpf : (bandH_f32 q * bandH_f32 q).isFinite = true := by
    by_contra hc
    rw [isFinite_add_eq_false_f32 _ _ (Or.inr (Bool.eq_false_of_not_eq_true hc))] at ht
    exact absurd ht (by decide)
  have hhf := (isFinite_of_mul_f32 _ _ hpf).1
  have hh0 : 0 ≤ real_f32 (bandH_f32 q) := by
    unfold bandH_f32
    rw [real_div_f32 _ _ one_isFinite_f32 h2q hhf, real_f32_one, real_two_mul_f32 q hq h2q]
    exact Model.roundAt_nonneg _ (by positivity)
  have hp0 : 0 ≤ real_f32 (bandH_f32 q * bandH_f32 q) := by
    rw [real_mul_f32 _ _ hhf hhf hpf]
    exact Model.roundAt_nonneg _ (mul_self_nonneg _)
  have ht1 : 1 ≤ real_f32 (one_f32 + bandH_f32 q * bandH_f32 q) := by
    rw [real_add_f32 _ _ one_isFinite_f32 hpf ht, real_f32_one]
    exact one_le_roundAt_f32 (by linarith)
  obtain ⟨hsf, hs1⟩ := hsqrt _ ht ht1
  refine ⟨hhf, hpf, hsf, hh0, ht1, ?_⟩
  unfold bandRatio_f32 at hk ⊢
  rw [real_add_f32 _ _ hsf hhf hk]
  exact one_le_roundAt_f32 (by linarith)

/-- The lower edge is finite when `w0` and `k` are and `k ≥ 1`. -/
theorem isFinite_div_of_one_le_f32 (w k : Float32) (hw : w.isFinite = true)
    (hk : k.isFinite = true) (hk1 : 1 ≤ real_f32 k) : (w / k).isFinite = true := by
  refine isFinite_div_f32 w k hw hk (by linarith) ?_
  rw [abs_div, abs_of_pos (by linarith : 0 < real_f32 k)]
  exact (div_le_self (abs_nonneg _) hk1).trans (abs_real_le_maxFinite_f32 w hw)

/-- **The computed edges are in order.** For finite `w0` and `q` of positive value, when `2 * q`,
`1 + h * h` and `w0 * k` are finite, and given that `sqrt` returns at least 1 for arguments of at
least 1: `k ≥ 1`, `w0 / k` is finite, and `0 ≤ w0 / k ≤ w0 ≤ w0 * k` in value. -/
theorem band_edges_f32_order (w0 q : Float32) (hw : w0.isFinite = true) (hw0 : 0 < real_f32 w0)
    (hq : q.isFinite = true) (hq0 : 0 < real_f32 q) (h2q : (two_f32 * q).isFinite = true)
    (ht : (one_f32 + bandH_f32 q * bandH_f32 q).isFinite = true)
    (hw2 : (w0 * bandRatio_f32 q).isFinite = true) (hsqrt : SqrtGeOne_f32) :
    1 ≤ real_f32 (bandRatio_f32 q) ∧ (w0 / bandRatio_f32 q).isFinite = true ∧
      0 ≤ real_f32 (w0 / bandRatio_f32 q) ∧ real_f32 (w0 / bandRatio_f32 q) ≤ real_f32 w0 ∧
      real_f32 w0 ≤ real_f32 (w0 * bandRatio_f32 q) := by
  have hkf := (isFinite_of_mul_f32 _ _ hw2).2
  obtain ⟨-, -, -, -, -, hk1⟩ := bandRatio_f32_facts q hq hq0 h2q ht hkf hsqrt
  have hw1 := isFinite_div_of_one_le_f32 w0 _ hw hkf hk1
  have hr := roundAt_real_f32 w0 hw
  refine ⟨hk1, hw1, ?_, ?_, ?_⟩
  · rw [real_div_f32 _ _ hw hkf hw1]
    exact Model.roundAt_nonneg _ (by positivity)
  · rw [real_div_f32 _ _ hw hkf hw1]
    exact (Model.roundAt_mono _ (div_le_self hw0.le hk1)).trans hr.le
  · rw [real_mul_f32 _ _ hw hkf hw2]
    exact hr.symm.le.trans (Model.roundAt_mono _ (le_mul_of_one_le_right hw0.le hk1))

/-- **Error of the computed edges.** For finite `w0` and `q` of positive values `W` and `Q`, when
`2 * q`, `1 + h * h` and `w0 * k` are finite, and given that `sqrt` is correctly rounded: with
`K = bandRatio_real Q` and the exact edges `bandEdges_real W Q = (W/K, W·K)`, `k` is within
`5u·K` of `K`, `w0 / k` within `7u·(W/K) + η` of `W/K`, and `w0 * k` within `7u·(W·K) + η` of
`W·K`. -/
theorem band_edges_f32_error (w0 q : Float32) (hw : w0.isFinite = true) (hw0 : 0 < real_f32 w0)
    (hq : q.isFinite = true) (hq0 : 0 < real_f32 q) (h2q : (two_f32 * q).isFinite = true)
    (ht : (one_f32 + bandH_f32 q * bandH_f32 q).isFinite = true)
    (hw2 : (w0 * bandRatio_f32 q).isFinite = true) (hsqrt : SqrtRounded_f32) :
    |real_f32 (bandRatio_f32 q) - bandRatio_real (real_f32 q)| ≤
        5 * unitRoundoff_f32 * bandRatio_real (real_f32 q) ∧
      |real_f32 (w0 / bandRatio_f32 q) - (bandEdges_real (real_f32 w0) (real_f32 q)).1| ≤
        7 * unitRoundoff_f32 * (bandEdges_real (real_f32 w0) (real_f32 q)).1 +
          underflowErr_f32 ∧
      |real_f32 (w0 * bandRatio_f32 q) - (bandEdges_real (real_f32 w0) (real_f32 q)).2| ≤
        7 * unitRoundoff_f32 * (bandEdges_real (real_f32 w0) (real_f32 q)).2 +
          underflowErr_f32 := by
  have hkf := (isFinite_of_mul_f32 _ _ hw2).2
  obtain ⟨hhf, hpf, hsf, hh0, ht1, hk1⟩ := bandRatio_f32_facts q hq hq0 h2q ht hkf
    (sqrtGeOne_of_rounded_f32 hsqrt)
  have hw1 := isFinite_div_of_one_le_f32 w0 _ hw hkf hk1
  have hu0 : 0 ≤ unitRoundoff_f32 := by rw [unitRoundoff_f32_eq]; positivity
  have hu1 : unitRoundoff_f32 ≤ 2 ^ (-20 : ℤ) := by rw [unitRoundoff_f32_eq]; norm_num
  have hη : underflowErr_f32 ≤ unitRoundoff_f32 ^ 2 := by
    rw [underflowErr_f32_eq, unitRoundoff_f32_eq, ← zpow_natCast, ← zpow_mul]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e1 := abs_real_div_sub_le_f32 one_f32 (two_f32 * q) one_isFinite_f32 h2q hhf
  rw [real_f32_one, real_two_mul_f32 q hq h2q] at e1
  have e3 := abs_real_add_sub_le_f32 one_f32 _ one_isFinite_f32 hpf ht
  rw [real_f32_one] at e3
  have e4 := Model.abs_roundAt_sub_le_unitRoundoffAt FloatFormat.binary32
    (Real.sqrt (real_f32 (one_f32 + bandH_f32 q * bandH_f32 q)))
  rw [← (hsqrt _ ht (zero_le_one.trans ht1)).2] at e4
  have hK := bandRatio_error hq0 hu0 hu1 hη e1 (abs_real_mul_sub_le_f32 _ _ hhf hhf hpf) e3
    (zero_le_one.trans ht1) e4 (abs_real_add_sub_le_f32 _ _ hsf hhf hkf)
  have hK0 := bandRatio_real_pos (real_f32 q)
  exact ⟨hK, edge_low_error hu0 hu1 hw0.le hK0 hK (abs_real_div_sub_le_f32 _ _ hw hkf hw1),
    edge_high_error hu0 hu1 hw0.le hK0 hK (abs_real_mul_sub_le_f32 _ _ hw hkf hw2)⟩

end conjure_dsp_lib.analog

end
