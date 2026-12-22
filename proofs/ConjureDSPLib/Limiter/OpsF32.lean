module

public import ConjureDSPLib.Compressor.BridgeF32
public import ConjureDSPLib.Limiter.Basic
public import ConjureDSPLib.Limiter.ModelF32
public import ConjureDSPLib.Limiter.Unpacked
public import ConjureDSPLib.Smoother.BridgeF32
public import ConjureDSPLib.Special.BesselF32

/-!
# The limiter in f32: single operations, overflow included

Write `u = 2^-24` and `η = 2^-150` for binary32's unit roundoff and underflow error.
`IsInf_f32 v` says that `v` is `+∞`, `NonNeg_f32 v` that `v` is `+∞` or finite with a value at least
0 (`-0` included), and `AtLeast_f32 r v` that `v` is `+∞` or finite with a value at least `r`.
This file proves, for each operation the limiter uses:

1. which results are finite or `+∞`: `add_nonNeg_f32`, `mul_nonNeg_f32`, `div_nonNeg_f32`;
2. one-sided rounding bounds: `add_ge_f32`, `mul_ge_f32`, `mul_le_f32`, `sub_ge_f32`, `div_ge_f32`,
   `one_sub_f32` (`1 - k` for `k ≤ 1`);
3. comparisons: `lt_inf_f32`, `not_inf_lt_f32`, `of_lt_f32`;
4. `real_div_inf_f32`: a finite number divided by `+∞` has the value 0;
5. `inf_of_not_nan_f32`: a number that is neither finite nor NaN is `+∞` or `-∞`.
   `not_lt_nan_f32`, `negInf_lt_f32`, `not_lt_negInf_f32`: the comparisons with NaN and `-∞`.
-/

@[expose] public section

namespace conjure_dsp_lib.limiter

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Float.Model (UnpackedFloat)
open complex (one_f32 zero_f32 one_isFinite_f32 zero_isFinite_f32 real_f32_one real_f32_zero)
open special (roundAt_nonneg_f32)

/-- `v` is `+∞`. -/
def IsInf_f32 (v : Float32) : Prop := v.toModel.unpack = .infinity .positive

/-- `v` is `+∞`, or finite with a value at least 0. -/
def NonNeg_f32 (v : Float32) : Prop := IsInf_f32 v ∨ (v.isFinite = true ∧ 0 ≤ real_f32 v)

/-- `v` is `+∞`, or finite with a value at least `r`. -/
def AtLeast_f32 (r : ℝ) (v : Float32) : Prop := IsInf_f32 v ∨ (v.isFinite = true ∧ r ≤ real_f32 v)

/-- `isFinite` read from the unpacked form. -/
theorem isFinite_iff_f32 (v : Float32) : v.isFinite = true ↔ v.toModel.unpack.isFinite = true := by
  simp only [Float32.isFinite, Float32.Model.isFinite]

/-- `+∞` is not finite. -/
theorem IsInf_f32.not_finite {v : Float32} (h : IsInf_f32 v) : v.isFinite = false := by
  rw [Bool.eq_false_iff]
  intro h1
  rw [isFinite_iff_f32, h] at h1
  exact absurd h1 (by simp [UnpackedFloat.isFinite])

/-- `NonNeg_f32` read from the unpacked form. -/
theorem NonNeg_f32.isPos {v : Float32} (h : NonNeg_f32 v) : IsPos v.toModel.unpack := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨(isFinite_iff_f32 v).mp h1, by rwa [← real_f32_eq_unpack]⟩

/-! ## Results that are finite or `+∞` -/

/-- A sum of two values that are `+∞` or at least 0 is finite or `+∞`. -/
theorem add_inf_or_finite_f32 {x y : Float32} (hx : NonNeg_f32 x) (hy : NonNeg_f32 y) :
    IsInf_f32 (x + y) ∨ (x + y).isFinite = true := by
  have h := add_isPos FloatFormat.binary32 (by decide) hx.isPos hy.isPos
  rw [isFinite_iff_f32]
  change (Float32.Model.pack _).unpack = _ ∨ (Float32.Model.pack _).unpack.isFinite = true
  rw [unpack_pack_f32]
  exact h

/-- A sum of two values that are `+∞` or at least 0 is `+∞` or at least 0. -/
theorem add_nonNeg_f32 {x y : Float32} (hx : NonNeg_f32 x) (hy : NonNeg_f32 y) :
    NonNeg_f32 (x + y) := by
  rcases add_inf_or_finite_f32 hx hy with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    obtain ⟨hxf, hyf⟩ := complex.isFinite_of_add_f32 x y h
    rcases hx with hx | ⟨-, hx⟩
    · rw [hx.not_finite] at hxf; cases hxf
    rcases hy with hy | ⟨-, hy⟩
    · rw [hy.not_finite] at hyf; cases hyf
    rw [real_add_f32 x y hxf hyf h]
    exact roundAt_nonneg_f32 (add_nonneg hx hy)

/-- A finite value above 0 times a value that is `+∞` or at least 0 is `+∞` or at least 0. -/
theorem mul_nonNeg_f32 {k x : Float32} (hk : k.isFinite = true) (hk0 : 0 < real_f32 k)
    (hx : NonNeg_f32 x) : NonNeg_f32 (k * x) := by
  have h := mul_isPos FloatFormat.binary32 (by decide) hx.isPos ((isFinite_iff_f32 k).mp hk)
    (by rwa [← real_f32_eq_unpack])
  have h' : IsInf_f32 (k * x) ∨ (k * x).isFinite = true := by
    rw [isFinite_iff_f32]
    change (Float32.Model.pack _).unpack = _ ∨ (Float32.Model.pack _).unpack.isFinite = true
    rw [unpack_pack_f32]
    exact h
  rcases h' with h' | h'
  · exact Or.inl h'
  · refine Or.inr ⟨h', ?_⟩
    rcases hx with hx | ⟨hxf, hx⟩
    · rw [isFinite_mul_eq_false_f32 k x (Or.inr hx.not_finite)] at h'; cases h'
    rw [real_mul_f32 k x hk hxf h']
    exact roundAt_nonneg_f32 (mul_nonneg hk0.le hx)

/-- A finite value above 0 times `+∞` is `+∞`. -/
theorem mul_inf_f32 {k x : Float32} (hk : k.isFinite = true) (hk0 : 0 < real_f32 k)
    (hx : IsInf_f32 x) : IsInf_f32 (k * x) := by
  rcases mul_nonNeg_f32 hk hk0 (Or.inl hx) with h | ⟨h, -⟩
  · exact h
  · rw [isFinite_mul_eq_false_f32 k x (Or.inr hx.not_finite)] at h; cases h

/-- `+∞` plus a value that is `+∞` or at least 0 is `+∞`, in either order. -/
theorem add_inf_f32 {x y : Float32} (hx : NonNeg_f32 x) (hy : NonNeg_f32 y)
    (h : IsInf_f32 x ∨ IsInf_f32 y) : IsInf_f32 (x + y) := by
  rcases add_inf_or_finite_f32 hx hy with h1 | h1
  · exact h1
  · rw [isFinite_add_eq_false_f32 x y (h.imp IsInf_f32.not_finite IsInf_f32.not_finite)] at h1
    cases h1

/-- A finite value at least 0 divided by a finite value above 0 is `+∞` or at least 0. -/
theorem div_nonNeg_f32 {x d : Float32} (hx : x.isFinite = true) (hx0 : 0 ≤ real_f32 x)
    (hd : d.isFinite = true) (hd0 : 0 < real_f32 d) : NonNeg_f32 (x / d) := by
  have h := div_isPos FloatFormat.binary32 (by decide) (NonNeg_f32.isPos (Or.inr ⟨hx, hx0⟩))
    ((isFinite_iff_f32 d).mp hd) (by rwa [← real_f32_eq_unpack])
  have h' : IsInf_f32 (x / d) ∨ (x / d).isFinite = true := by
    rw [isFinite_iff_f32]
    change (Float32.Model.pack _).unpack = _ ∨ (Float32.Model.pack _).unpack.isFinite = true
    rw [unpack_pack_f32]
    exact h
  rcases h' with h' | h'
  · exact Or.inl h'
  · refine Or.inr ⟨h', ?_⟩
    rw [real_div_f32 x d hx hd h']
    exact roundAt_nonneg_f32 (div_nonneg hx0 hd0.le)

/-- A finite value divided by `+∞` is finite, with the value 0. -/
theorem real_div_inf_f32 {x d : Float32} (hx : x.isFinite = true) (hd : IsInf_f32 d) :
    (x / d).isFinite = true ∧ real_f32 (x / d) = 0 := by
  obtain ⟨s, h⟩ := compressor.div_inf_f32 x d hx hd
  rw [isFinite_iff_f32, real_f32_eq_unpack, h]
  exact ⟨rfl, Model.unpackedToReal_zero _⟩

/-! ## One-sided rounding bounds -/

/-- Binary32's unit roundoff is not negative. -/
theorem unitRoundoff_f32_nonneg : 0 ≤ unitRoundoff_f32 := by
  rw [unitRoundoff_f32_eq]; positivity

/-- The rounded value of an exact value `z ≥ 0` is at least `z·(1 - u) - η`. -/
private theorem ge_of_abs_f32 {v z : ℝ} (hz : 0 ≤ z)
    (h : |v - z| ≤ unitRoundoff_f32 * |z| + underflowErr_f32) :
    z * (1 - unitRoundoff_f32) - underflowErr_f32 ≤ v ∧
      v ≤ z * (1 + unitRoundoff_f32) + underflowErr_f32 := by
  rw [abs_of_nonneg hz, abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- A finite sum of values at least 0 is at least the exact sum less the rounding error. -/
theorem add_ge_f32 {x y : Float32} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hx0 : 0 ≤ real_f32 x) (hy0 : 0 ≤ real_f32 y) (h : (x + y).isFinite = true) :
    (real_f32 x + real_f32 y) * (1 - unitRoundoff_f32) - underflowErr_f32 ≤ real_f32 (x + y) :=
  (ge_of_abs_f32 (add_nonneg hx0 hy0) (abs_real_add_sub_le_f32 x y hx hy h)).1

/-- A finite product of values at least 0, from below and above. -/
theorem mul_ge_f32 {x y : Float32} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hx0 : 0 ≤ real_f32 x) (hy0 : 0 ≤ real_f32 y) (h : (x * y).isFinite = true) :
    real_f32 x * real_f32 y * (1 - unitRoundoff_f32) - underflowErr_f32 ≤ real_f32 (x * y) ∧
      real_f32 (x * y) ≤ real_f32 x * real_f32 y * (1 + unitRoundoff_f32) + underflowErr_f32 :=
  ge_of_abs_f32 (mul_nonneg hx0 hy0) (abs_real_mul_sub_le_f32 x y hx hy h)

/-- A finite quotient of a value at least 0 by one above 0, from below and above. -/
theorem div_ge_f32 {x y : Float32} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hx0 : 0 ≤ real_f32 x) (hy0 : 0 < real_f32 y) (h : (x / y).isFinite = true) :
    real_f32 x / real_f32 y * (1 - unitRoundoff_f32) - underflowErr_f32 ≤ real_f32 (x / y) ∧
      real_f32 (x / y) ≤ real_f32 x / real_f32 y * (1 + unitRoundoff_f32) + underflowErr_f32 :=
  ge_of_abs_f32 (div_nonneg hx0 hy0.le) (abs_real_div_sub_le_f32 x y hx hy h)

/-- A factor between 0 and 1 keeps a finite value at least 0 finite, at least 0 and no larger. -/
theorem mul_le_f32 {k x : Float32} (hk : k.isFinite = true) (hk0 : 0 ≤ real_f32 k)
    (hk1 : real_f32 k ≤ 1) (hx : x.isFinite = true) (hx0 : 0 ≤ real_f32 x) :
    (k * x).isFinite = true ∧ 0 ≤ real_f32 (k * x) ∧ real_f32 (k * x) ≤ real_f32 x := by
  have h1 : 0 ≤ real_f32 k * real_f32 x := mul_nonneg hk0 hx0
  have h2 : real_f32 k * real_f32 x ≤ real_f32 x := mul_le_of_le_one_left hx0 hk1
  have hmax := abs_real_le_maxFinite_f32 x hx
  rw [abs_of_nonneg hx0] at hmax
  have hf := isFinite_mul_f32 k x hk hx (by rw [abs_of_nonneg h1]; exact h2.trans hmax)
  rw [real_mul_f32 k x hk hx hf]
  refine ⟨hf, roundAt_nonneg_f32 h1, ?_⟩
  have h3 := Model.roundAt_mono FloatFormat.binary32 h2
  rwa [complex.roundAt_real_f32 x hx] at h3

/-- A finite value in size at most `y ≥ 0` times a factor between 0 and 1, both signs: finite, at
most the size of the value. -/
theorem abs_mul_le_f32 {x k : Float32} (hx : x.isFinite = true) (hk : k.isFinite = true)
    (hk0 : 0 ≤ real_f32 k) (hk1 : real_f32 k ≤ 1) :
    (x * k).isFinite = true ∧ |real_f32 (x * k)| ≤ |real_f32 x| := by
  have h1 : |real_f32 x * real_f32 k| ≤ |real_f32 x| := by
    rw [abs_mul, abs_of_nonneg hk0]
    exact mul_le_of_le_one_right (abs_nonneg _) hk1
  have hf := isFinite_mul_f32 x k hx hk (h1.trans (abs_real_le_maxFinite_f32 x hx))
  refine ⟨hf, ?_⟩
  rw [real_mul_f32 x k hx hk hf]
  have hr := complex.roundAt_real_f32 x hx
  have hr' : Model.roundAt FloatFormat.binary32 (-real_f32 x) = -real_f32 x := by
    rw [← real_neg_f32 x hx]; exact complex.roundAt_real_f32 _ (isFinite_neg_f32 x hx)
  rw [abs_le] at h1 ⊢
  rcases le_total 0 (real_f32 x) with h0 | h0
  · rw [abs_of_nonneg h0] at h1 ⊢
    exact ⟨hr' ▸ Model.roundAt_mono _ h1.1, (Model.roundAt_mono _ h1.2).trans hr.le⟩
  · rw [abs_of_nonpos h0] at h1 ⊢
    rw [neg_neg] at h1 ⊢
    exact ⟨hr.ge.trans (Model.roundAt_mono _ h1.1), (Model.roundAt_mono _ h1.2).trans hr'.le⟩

/-- A difference of two finite values at least 0 is finite; if the exact difference is at least 0,
so is the computed one, and it is at least the exact one less the rounding error. -/
theorem sub_ge_f32 {x y : Float32} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hy0 : 0 ≤ real_f32 y) (hxy : real_f32 y ≤ real_f32 x) :
    (x - y).isFinite = true ∧ 0 ≤ real_f32 (x - y) ∧
      (real_f32 x - real_f32 y) * (1 - unitRoundoff_f32) - underflowErr_f32 ≤
        real_f32 (x - y) := by
  have h0 : 0 ≤ real_f32 x - real_f32 y := by linarith
  have hmax := abs_real_le_maxFinite_f32 x hx
  rw [abs_of_nonneg (hy0.trans hxy)] at hmax
  have hf := isFinite_sub_f32 x y hx hy (by rw [abs_of_nonneg h0]; linarith)
  refine ⟨hf, ?_, (ge_of_abs_f32 h0 (abs_real_sub_sub_le_f32 x y hx hy hf)).1⟩
  rw [real_sub_f32 x y hx hy hf]
  exact roundAt_nonneg_f32 h0

/-- **`1 - k` for a finite `k` with `0 ≤ k ≤ 1`**: finite, between 0 and 1, within a factor
`1 ± 2u` of the exact value, 1 for `k = 0`, and above 0 for `k < 1`. -/
theorem one_sub_f32 {k : Float32} (hk : k.isFinite = true) (hk0 : 0 ≤ real_f32 k)
    (hk1 : real_f32 k ≤ 1) :
    (one_f32 - k).isFinite = true ∧ 0 ≤ real_f32 (one_f32 - k) ∧ real_f32 (one_f32 - k) ≤ 1 ∧
      (1 - real_f32 k) * (1 - 2 * unitRoundoff_f32) ≤ real_f32 (one_f32 - k) ∧
      real_f32 (one_f32 - k) ≤ (1 - real_f32 k) * (1 + 2 * unitRoundoff_f32) ∧
      (real_f32 k < 1 → 0 < real_f32 (one_f32 - k)) := by
  obtain ⟨hf, h0, -⟩ := sub_ge_f32 one_isFinite_f32 hk hk0 (by rwa [real_f32_one])
  have hu0 := unitRoundoff_f32_nonneg
  have hu1 := unitRoundoff_f32_le
  have hle : real_f32 (one_f32 - k) ≤ 1 := by
    have h := Model.roundAt_mono FloatFormat.binary32 (sub_le_self 1 hk0)
    rwa [Model.roundAt_one, ← real_f32_one, ← real_sub_f32 _ _ one_isFinite_f32 hk hf,
      real_f32_one] at h
  have hlu : (1 - real_f32 k) * (1 - 2 * unitRoundoff_f32) ≤ real_f32 (one_f32 - k) ∧
      real_f32 (one_f32 - k) ≤ (1 - real_f32 k) * (1 + 2 * unitRoundoff_f32) := by
    have hq : 0 ≤ 1 - real_f32 k := by linarith
    rcases le_total (1 / 2) (real_f32 k) with h | h
    · have he : real_f32 (one_f32 - k) = 1 - real_f32 k :=
        smoother.coeff_f32_exact k hk h (by linarith)
      rw [he]
      constructor <;> nlinarith [mul_nonneg hq hu0]
    · have hb := abs_real_sub_sub_le_f32 one_f32 k one_isFinite_f32 hk hf
      rw [real_f32_one, abs_of_nonneg hq, abs_le] at hb
      have hη : underflowErr_f32 ≤ unitRoundoff_f32 * (1 - real_f32 k) := by
        have : underflowErr_f32 ≤ unitRoundoff_f32 * (1 / 2) := by
          rw [underflowErr_f32_eq, unitRoundoff_f32_eq]
          rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        nlinarith
      constructor <;> linarith [hb.1, hb.2]
  refine ⟨hf, h0, hle, hlu.1, hlu.2, fun h => lt_of_lt_of_le ?_ hlu.1⟩
  exact mul_pos (by linarith) (by linarith)

/-! ## Comparisons -/

/-- Every finite number is below `+∞`. -/
theorem lt_inf_f32 {a b : Float32} (ha : a.isFinite = true) (hb : IsInf_f32 b) : a < b := by
  change decide (a.toModel.unpack.lt b.toModel.unpack = true) = true
  rw [decide_eq_true_iff, show b.toModel.unpack = _ from hb]
  exact unpacked_lt_inf ((isFinite_iff_f32 a).mp ha)

/-- `+∞` is below nothing. -/
theorem not_inf_lt_f32 {a b : Float32} (ha : IsInf_f32 a) : ¬ a < b := by
  change ¬ decide (a.toModel.unpack.lt b.toModel.unpack = true) = true
  rw [decide_eq_true_iff, show a.toModel.unpack = _ from ha, unpacked_inf_lt]
  exact Bool.false_ne_true

/-- A number that is neither finite nor NaN is an infinity. -/
theorem inf_of_not_nan_f32 {x : Float32} (hf : x.isFinite = false) (hn : x.isNaN = false) :
    IsInf_f32 x ∨ x.toModel.unpack = .infinity .negative := by
  unfold IsInf_f32
  simp only [Float32.isFinite, Float32.Model.isFinite] at hf
  simp only [Float32.isNaN, Float32.Model.isNaN] at hn
  cases h : x.toModel.unpack with
  | infinity s => cases s <;> simp
  | _ => simp [h, UnpackedFloat.isFinite, UnpackedFloat.isNaN] at hf hn

/-- NaN is neither below nor above any number. -/
theorem not_lt_nan_f32 {a x : Float32} (hx : x.isNaN = true) : ¬ a < x ∧ ¬ x < a := by
  simp only [Float32.isNaN, Float32.Model.isNaN] at hx
  rw [compressor.lt_iff_unpack_f32, compressor.lt_iff_unpack_f32]
  cases h : x.toModel.unpack with
  | notANumber =>
    cases a.toModel.unpack <;> simp [UnpackedFloat.lt, UnpackedFloat.compare]
  | _ => simp [h, UnpackedFloat.isNaN] at hx

/-- `-∞` is below every finite number. -/
theorem negInf_lt_f32 {a x : Float32} (ha : a.isFinite = true)
    (hx : x.toModel.unpack = .infinity .negative) : x < a := by
  rw [isFinite_iff_f32] at ha
  rw [compressor.lt_iff_unpack_f32, hx]
  cases h : a.toModel.unpack <;>
    simp [h, UnpackedFloat.isFinite, UnpackedFloat.lt, UnpackedFloat.compare] at ha ⊢

/-- Nothing is below `-∞`. -/
theorem not_lt_negInf_f32 {a x : Float32} (hx : x.toModel.unpack = .infinity .negative) :
    ¬ a < x := by
  rw [compressor.lt_iff_unpack_f32, hx]
  cases a.toModel.unpack with
  | infinity s => cases s <;> simp [UnpackedFloat.lt, UnpackedFloat.compare]
  | _ => simp [UnpackedFloat.lt, UnpackedFloat.compare]

/-- A number above a finite one is `+∞` or finite, never NaN. -/
theorem of_lt_f32 {a b : Float32} (ha : a.isFinite = true) (h : a < b) :
    IsInf_f32 b ∨ (b.isFinite = true ∧ real_f32 a < real_f32 b) := by
  by_cases hb : b.isFinite = true
  · exact Or.inr ⟨hb, (special.lt_iff_real_f32 _ _ ha hb).mp h⟩
  · left
    change decide (a.toModel.unpack.lt b.toModel.unpack = true) = true at h
    rw [decide_eq_true_iff] at h
    rw [isFinite_iff_f32] at ha hb
    unfold IsInf_f32
    cases hu : b.toModel.unpack with
    | zero s => simp [hu, UnpackedFloat.isFinite] at hb
    | finite s m e hm => simp [hu, UnpackedFloat.isFinite] at hb
    | notANumber =>
      rw [hu] at h
      cases ha' : a.toModel.unpack <;> simp [ha', UnpackedFloat.lt, UnpackedFloat.compare] at h
    | infinity s =>
      cases s with
      | positive => rfl
      | negative =>
        rw [hu] at h
        cases ha' : a.toModel.unpack with
        | notANumber => simp [ha', UnpackedFloat.isFinite] at ha
        | infinity s => simp [ha', UnpackedFloat.isFinite] at ha
        | zero s => rw [ha'] at h; cases s <;> simp [UnpackedFloat.lt, UnpackedFloat.compare] at h
        | finite s m e hm =>
          rw [ha'] at h; cases s <;> simp [UnpackedFloat.lt, UnpackedFloat.compare] at h

end conjure_dsp_lib.limiter

end
