module

public import ConjureDSPLib.CastFloat
public import ConjureDSPLib.Limiter.BoundF64
public import ConjureDSPLib.Limiter.OpsF32

/-!
# The limiter on f32 audio: the output, the level rounded to f32, and the finite memory

About the functions of `ModelF32.lean`, which `SpecF32.lean` proves are what the Rust computes.
This file proves:

1. `limitOut_f32_abs_le`: **for a finite threshold `T ≥ 0`, a finite sample `x` and any level,
   infinite and NaN included, the output is finite and at most `T` in size**, and it is at most
   `|x|` in size and not of the other sign. `limitOut_f32_inf_sample`: `+∞` comes out as `T` and
   `-∞` as `-T`. `limitOut_f32_nan`: a NaN comes out as it is. So
   `limitOut_f32_abs_le_of_not_nan`: for any sample that is not NaN, the output is finite and at
   most `T` in size.
2. `narrowLevel_f32_finite`: the level the gain is computed from is always finite.
   `narrowLevel_f32_ge`: it is the level rounded to the nearest binary32 number, or more, up to the
   largest finite one.
3. `runMem_f32_finite`: **from a finite level and finite detector inputs, samples of any kind leave
   them finite**. `stepMem_f32_not_finite`: a sample that is not finite moves them as a sample of 0
   does.
-/

@[expose] public section

namespace conjure_dsp_lib.limiter

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open complex (zero_f64 one_f32 zero_f32 one_isFinite_f32 zero_isFinite_f32 real_f32_one
    real_f32_zero)
open compressor (finiteOr_f32 finiteOr_f32_finite finiteOr_f32_of_finite
  finiteOr_f32_of_not_finite)

/-- Binary32's largest finite value is at least 1. -/
theorem one_le_maxFinite_f32 : 1 ≤ maxFinite_f32 :=
  one_le_two.trans mid_side.two_le_maxFinite_f32

/-- The size of a finite sample is finite, with the absolute value of the sample. -/
theorem size_f32_real {x : Float32} (hx : x.isFinite = true) :
    (size_f32 x).isFinite = true ∧ real_f32 (size_f32 x) = |real_f32 x| := by
  unfold size_f32
  have h := special.lt_iff_real_f32 _ _ hx zero_isFinite_f32
  rw [real_f32_zero] at h
  split_ifs with h1
  · exact ⟨isFinite_neg_f32 x hx, by rw [real_neg_f32 x hx, abs_of_neg (h.mp h1)]⟩
  · exact ⟨hx, by rw [abs_of_nonneg (not_lt.mp (fun h2 => h1 (h.mpr h2)))]⟩

/-! ## The output -/

/-- **`T / l` for `l > T`**, with a finite `T ≥ 0`: finite, and between 0 and 1. -/
theorem div_range_f32 {T l : Float32} (hT : T.isFinite = true) (hT0 : 0 ≤ real_f32 T) (h : T < l) :
    (T / l).isFinite = true ∧ 0 ≤ real_f32 (T / l) ∧ real_f32 (T / l) ≤ 1 := by
  rcases of_lt_f32 hT h with hl | ⟨hlf, h1⟩
  · obtain ⟨h1, h2⟩ := real_div_inf_f32 hT hl
    exact ⟨h1, h2.ge, h2.trans_le zero_le_one⟩
  · have hl0 : 0 < real_f32 l := hT0.trans_lt h1
    have h0 : 0 ≤ real_f32 T / real_f32 l := div_nonneg hT0 hl0.le
    have h2 : real_f32 T / real_f32 l ≤ 1 := (div_le_one hl0).mpr h1.le
    have hf : (T / l).isFinite = true := by
      apply isFinite_div_f32 T l hT hlf hl0.ne'
      rw [abs_of_nonneg h0]
      exact h2.trans one_le_maxFinite_f32
    refine ⟨hf, ?_, ?_⟩
    · rw [real_div_f32 T l hT hlf hf]; exact special.roundAt_nonneg_f32 h0
    · have := Model.roundAt_mono FloatFormat.binary32 h2
      rwa [Model.roundAt_one, ← real_div_f32 T l hT hlf hf] at this

/-- **No output is above the threshold.** For a finite threshold `T ≥ 0`, a finite delayed sample
`x` and any level `e`, infinite ones and NaN included: the output is finite, at most `T` in size,
at most `|x|` in size, and not of the other sign than `x`. -/
theorem limitOut_f32_abs_le {T x : Float32} (e : Float32) (hT : T.isFinite = true)
    (hT0 : 0 ≤ real_f32 T) (hx : x.isFinite = true) :
    (limitOut_f32 T e x).isFinite = true ∧ |real_f32 (limitOut_f32 T e x)| ≤ real_f32 T ∧
      |real_f32 (limitOut_f32 T e x)| ≤ |real_f32 x| ∧
      0 ≤ real_f32 x * real_f32 (limitOut_f32 T e x) := by
  unfold limitOut_f32
  by_cases h : reach_f32 e x > T
  · obtain ⟨hgf, hg0, hg1⟩ := div_range_f32 hT hT0 h
    obtain ⟨hyf, hy⟩ := abs_mul_le_f32 hx hgf hg0 hg1
    have he : scaled_f32 T (reach_f32 e x) x = x * (T / reach_f32 e x) :=
      finiteOr_f32_of_finite _ _ hyf
    rw [ite_eq_left h, he]
    have hs : 0 ≤ real_f32 x * real_f32 (x * (T / reach_f32 e x)) := by
      rw [real_mul_f32 _ _ hx hgf hyf]
      rcases le_total 0 (real_f32 x) with h0 | h0
      · exact mul_nonneg h0 (special.roundAt_nonneg_f32 (mul_nonneg h0 hg0))
      · refine mul_nonneg_of_nonpos_of_nonpos h0 ?_
        have := Model.roundAt_mono FloatFormat.binary32 (mul_nonpos_of_nonpos_of_nonneg h0 hg0)
        rwa [Model.roundAt_zero] at this
    split_ifs with h1 h2
    · -- Rounded above `T`.
      have h3 := (special.lt_iff_real_f32 _ _ hT hyf).mp h1
      have h4 : 0 < real_f32 (x * (T / reach_f32 e x)) := hT0.trans_lt h3
      rw [abs_of_pos h4] at hy
      rw [abs_of_nonneg hT0]
      exact ⟨hT, le_rfl, h3.le.trans hy, mul_nonneg (nonneg_of_mul_nonneg_left hs h4) hT0⟩
    · -- Rounded below `-T`.
      have hnf := isFinite_neg_f32 T hT
      have h3 := (special.lt_iff_real_f32 _ _ hyf hnf).mp h2
      rw [real_neg_f32 T hT] at h3 ⊢
      have h4 : real_f32 (x * (T / reach_f32 e x)) < 0 := by linarith
      rw [abs_of_neg h4] at hy
      rw [abs_neg, abs_of_nonneg hT0]
      refine ⟨hnf, le_rfl, by linarith, mul_nonneg_of_nonpos_of_nonpos ?_ (by linarith)⟩
      exact nonpos_of_mul_nonneg_left hs h4
    · -- Between the two.
      have hnf := isFinite_neg_f32 T hT
      have h3 := not_lt.mp fun h3 => h1 ((special.lt_iff_real_f32 _ _ hT hyf).mpr h3)
      have h4 := not_lt.mp fun h4 => h2 ((special.lt_iff_real_f32 _ _ hyf hnf).mpr h4)
      rw [real_neg_f32 T hT] at h4
      exact ⟨hyf, abs_le.mpr ⟨h4, h3⟩, hy, hs⟩
  · rw [ite_eq_right h]
    -- Neither the level nor the sample is above `T`.
    obtain ⟨haf, ha⟩ := size_f32_real hx
    refine ⟨hx, ?_, le_rfl, mul_self_nonneg _⟩
    rw [← ha]
    have key : ∀ l : Float32, l.isFinite = true → ¬ T < l → real_f32 l ≤ real_f32 T :=
      fun l hl h3 => not_lt.mp fun h4 => h3 ((special.lt_iff_real_f32 _ _ hT hl).mpr h4)
    unfold reach_f32 at h
    split_ifs at h with h1
    · rcases of_lt_f32 haf h1 with h2 | ⟨h2, h3⟩
      · exact absurd (lt_inf_f32 hT h2) h
      · exact h3.le.trans (key _ h2 h)
    · exact key _ haf h

/-- **An infinite sample comes out at the threshold**: `+∞` as `T` and `-∞` as `-T`, for a finite
threshold and any level, infinite ones and NaN included. -/
theorem limitOut_f32_inf_sample {T x : Float32} (e : Float32) (hT : T.isFinite = true) :
    (IsInf_f32 x → limitOut_f32 T e x = T) ∧
      (x.toModel.unpack = .infinity .negative → limitOut_f32 T e x = -T) := by
  -- The larger of the level and `+∞` is above `T`.
  have hr : IsInf_f32 (size_f32 x) → reach_f32 e x > T := by
    intro h
    have h1 : reach_f32 e x = size_f32 x := ite_eq_right (not_inf_lt_f32 h)
    rw [h1]
    exact lt_inf_f32 hT h
  -- The product is not finite, so `x` itself is limited.
  have hs : x.isFinite = false → scaled_f32 T (reach_f32 e x) x = x := fun h =>
    finiteOr_f32_of_not_finite _ _ (isFinite_mul_eq_false_f32 _ _ (Or.inl h))
  constructor
  · intro h
    have h1 : size_f32 x = x := ite_eq_right (not_inf_lt_f32 h)
    unfold limitOut_f32
    rw [ite_eq_left (hr (h1.symm ▸ h)), hs h.not_finite, ite_eq_left (lt_inf_f32 hT h)]
  · intro h
    have h1 : size_f32 x = -x := ite_eq_left (negInf_lt_f32 zero_isFinite_f32 h)
    have h2 : IsInf_f32 (-x) := by
      unfold IsInf_f32
      rw [complex.unpack_neg_f32, h]
      rfl
    have h3 : x.isFinite = false := by
      rw [Bool.eq_false_iff]
      intro h4
      rw [isFinite_iff_f32, h] at h4
      exact absurd h4 (by simp [Float.Model.UnpackedFloat.isFinite])
    unfold limitOut_f32
    rw [ite_eq_left (hr (h1.symm ▸ h2)), hs h3, ite_eq_right (not_lt_negInf_f32 h),
      ite_eq_left (negInf_lt_f32 (isFinite_neg_f32 T hT) h)]

/-- A NaN sample comes out as it is, for any threshold and level. -/
theorem limitOut_f32_nan (T e : Float32) {x : Float32} (hx : x.isNaN = true) :
    limitOut_f32 T e x = x := by
  have h1 : size_f32 x = x := ite_eq_right (not_lt_nan_f32 hx).2
  have h2 : reach_f32 e x = x := by
    unfold reach_f32
    rw [h1, ite_eq_right (not_lt_nan_f32 hx).2]
  unfold limitOut_f32
  rw [h2, ite_eq_right (not_lt_nan_f32 hx).1]

/-- **No output is above the threshold**, for a finite threshold `T ≥ 0`, any level, and any sample
that is not NaN: the output is finite and at most `T` in size. -/
theorem limitOut_f32_abs_le_of_not_nan {T x : Float32} (e : Float32) (hT : T.isFinite = true)
    (hT0 : 0 ≤ real_f32 T) (hx : x.isNaN = false) :
    (limitOut_f32 T e x).isFinite = true ∧ |real_f32 (limitOut_f32 T e x)| ≤ real_f32 T := by
  cases hf : x.isFinite with
  | true => exact ⟨(limitOut_f32_abs_le e hT hT0 hf).1, (limitOut_f32_abs_le e hT hT0 hf).2.1⟩
  | false =>
    rcases inf_of_not_nan_f32 hf hx with h | h
    · rw [(limitOut_f32_inf_sample e hT).1 h]
      exact ⟨hT, (abs_of_nonneg hT0).le⟩
    · rw [(limitOut_f32_inf_sample e hT).2 h, real_neg_f32 T hT, abs_neg]
      exact ⟨isFinite_neg_f32 T hT, (abs_of_nonneg hT0).le⟩

/-! ## The level rounded to binary32 -/

/-- **The level the gain is computed from is always finite**, for any level, infinite ones and NaN
included. -/
theorem narrowLevel_f32_finite (e : Float) : (narrowLevel_f32 e).isFinite = true :=
  finiteOr_f32_finite _ _ compressor.real_max_f32.1

/-- **The level the gain is computed from**, for a finite level `e`: at least the smaller of `e` and
the largest finite binary32 number, rounded to binary32. -/
theorem narrowLevel_f32_ge {e : Float} (he : e.isFinite = true) :
    Model.roundAt FloatFormat.binary32 (min (real_f64 e) maxFinite_f32) ≤
      real_f32 (narrowLevel_f32 e) := by
  unfold narrowLevel_f32
  cases hf : (Aeneas.Std.Float.castToFloat32 e).isFinite with
  | true =>
    rw [finiteOr_f32_of_finite _ _ hf, castToFloat32_real_of_finite e he hf]
    exact Model.roundAt_mono _ (min_le_left _ _)
  | false =>
    rw [finiteOr_f32_of_not_finite _ _ hf]
    have h := complex.roundAt_real_f32 _ compressor.real_max_f32.1
    rw [compressor.real_max_f32.2] at h ⊢
    exact (Model.roundAt_mono _ (min_le_right _ _)).trans h.le

/-! ## What stays finite -/

/-- `+0` converted to binary64 is `+0`. -/
theorem castToFloat_zero : Aeneas.Std.Float32.castToFloat zero_f32 = zero_f64 := by decide

/-- The memory stays finite over any list of samples, infinite ones and NaN included, for any
settings, any length in use and any audio buffer. -/
theorem runMem_f32_finite (T : Float32) (a ar β : Float) (L : ℕ) (xs : List Float32)
    (m : MemoryF32) (he : m.e.isFinite = true) (hc : ∀ v ∈ m.c, v.isFinite = true) :
    (runMem_f32 T a ar β L m xs).2.e.isFinite = true ∧
      ∀ v ∈ (runMem_f32 T a ar β L m xs).2.c, v.isFinite = true := by
  have h := runMem_f64_finite zero_f64 a ar β L (xs.map Aeneas.Std.Float32.castToFloat) m.widen he
    hc
  rw [← runMem_f32_widen T] at h
  exact h

/-- **A sample that is not finite counts as 0**: it leaves the level, the position and the detector
inputs that a sample of 0 leaves. -/
theorem stepMem_f32_not_finite (T : Float32) (a ar β : Float) (L : ℕ) (m : MemoryF32) {x : Float32}
    (hx : x.isFinite = false) :
    (stepMem_f32 T a ar β L m x).2.e = (stepMem_f32 T a ar β L m zero_f32).2.e ∧
      (stepMem_f32 T a ar β L m x).2.position = (stepMem_f32 T a ar β L m zero_f32).2.position ∧
      (stepMem_f32 T a ar β L m x).2.c = (stepMem_f32 T a ar β L m zero_f32).2.c := by
  have h := stepMem_f64_not_finite zero_f64 a ar β L m.widen (castToFloat_not_finite x hx)
  rw [← castToFloat_zero, ← stepMem_f32_widen T, ← stepMem_f32_widen T] at h
  exact h

end conjure_dsp_lib.limiter

end
