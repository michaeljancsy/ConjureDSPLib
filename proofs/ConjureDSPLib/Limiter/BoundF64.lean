module

public import ConjureDSPLib.Limiter.OpsF64

/-!
# The limiter in f64: the output, the finite memory, and how close the level comes

About the functions of `ModelF64.lean`, which `SpecF64.lean` proves are what the Rust computes.
Write `u = 2^-53` and `η = 2^-1075`. This file proves:

1. `limitOut_f64_abs_le`: **for a finite threshold `T ≥ 0`, a finite sample `x` and any level,
   infinite and NaN included, the output is finite and at most `T` in size**, and it is at most
   `|x|` in size and not of the other sign. `limitOut_f64_inf_sample`: `+∞` comes out as `T` and
   `-∞` as `-T`. `limitOut_f64_nan`: a NaN comes out as it is. So
   `limitOut_f64_abs_le_of_not_nan`: for any sample that is not NaN, the output is finite and at
   most `T` in size.
2. What stays finite, for any settings: `input_f64_finite`, `clipControl_f64_finite`,
   `levelStep_f64_finite`, `windowMax_f64_mem`, and with them `stepMem_f64_finite`: **from a finite
   level and finite detector inputs, a sample of any kind leaves them finite**.
   `stepMem_f64_not_finite`: a sample that is not finite moves them as a sample of 0 does.
3. For one finite sample: `clipControl_f64_ge` (the clipping control gives at least the size of the
   sample, and at least what the look-ahead needs, less rounding errors), `levelStep_f64_ge` (the
   same for an update of the level), `windowMax_f64_ge` (no value is above the max filter's).
4. `InvF64`, what holds between samples, for the settings of `SettingsF64`: element
   `(p + i) mod L` of the buffers has `i` more updates to go, and by then the level will have
   reached its size, up to rounding. `InvF64.start`, `InvF64.step`: it holds at the start and is
   kept by every finite sample of moderate size. `InvF64.level_ge`: when a sample `x` comes out, the
   level is at least `(1 - ((4L + 4)·u + ρ))·|x| - (3L + 3)·η`.
-/

@[expose] public section

namespace conjure_dsp_lib.limiter

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open complex (one_f64 zero_f64 one_isFinite_f64 zero_isFinite_f64 real_f64_one real_f64_zero)
open compressor (finiteOr_f64 finiteOr_f64_finite finiteOr_f64_of_finite
  finiteOr_f64_of_not_finite)

/-- Binary64's largest finite value is at least 1. -/
theorem one_le_maxFinite_f64 : 1 ≤ maxFinite_f64 :=
  one_le_two.trans mid_side.two_le_maxFinite_f64

/-- The size of a finite sample is finite, with the absolute value of the sample. -/
theorem size_f64_real {x : Float} (hx : x.isFinite = true) :
    (size_f64 x).isFinite = true ∧ real_f64 (size_f64 x) = |real_f64 x| := by
  unfold size_f64
  have h := special.lt_iff_real_f64 _ _ hx zero_isFinite_f64
  rw [real_f64_zero] at h
  split_ifs with h1
  · exact ⟨isFinite_neg_f64 x hx, by rw [real_neg_f64 x hx, abs_of_neg (h.mp h1)]⟩
  · exact ⟨hx, by rw [abs_of_nonneg (not_lt.mp (fun h2 => h1 (h.mpr h2)))]⟩

/-! ## The output -/

/-- **`T / l` for `l > T`**, with a finite `T ≥ 0`: finite, and between 0 and 1. -/
theorem div_range_f64 {T l : Float} (hT : T.isFinite = true) (hT0 : 0 ≤ real_f64 T) (h : T < l) :
    (T / l).isFinite = true ∧ 0 ≤ real_f64 (T / l) ∧ real_f64 (T / l) ≤ 1 := by
  rcases of_lt_f64 hT h with hl | ⟨hlf, h1⟩
  · obtain ⟨h1, h2⟩ := real_div_inf_f64 hT hl
    exact ⟨h1, h2.ge, h2.trans_le zero_le_one⟩
  · have hl0 : 0 < real_f64 l := hT0.trans_lt h1
    have h0 : 0 ≤ real_f64 T / real_f64 l := div_nonneg hT0 hl0.le
    have h2 : real_f64 T / real_f64 l ≤ 1 := (div_le_one hl0).mpr h1.le
    have hf : (T / l).isFinite = true := by
      apply isFinite_div_f64 T l hT hlf hl0.ne'
      rw [abs_of_nonneg h0]
      exact h2.trans one_le_maxFinite_f64
    refine ⟨hf, ?_, ?_⟩
    · rw [real_div_f64 T l hT hlf hf]; exact special.roundAt_nonneg_f64 h0
    · have := Model.roundAt_mono FloatFormat.binary64 h2
      rwa [Model.roundAt_one, ← real_div_f64 T l hT hlf hf] at this

/-- **No output is above the threshold.** For a finite threshold `T ≥ 0`, a finite delayed sample
`x` and any level `e`, infinite ones and NaN included: the output is finite, at most `T` in size,
at most `|x|` in size, and not of the other sign than `x`. -/
theorem limitOut_f64_abs_le {T x : Float} (e : Float) (hT : T.isFinite = true)
    (hT0 : 0 ≤ real_f64 T) (hx : x.isFinite = true) :
    (limitOut_f64 T e x).isFinite = true ∧ |real_f64 (limitOut_f64 T e x)| ≤ real_f64 T ∧
      |real_f64 (limitOut_f64 T e x)| ≤ |real_f64 x| ∧
      0 ≤ real_f64 x * real_f64 (limitOut_f64 T e x) := by
  unfold limitOut_f64
  by_cases h : reach_f64 e x > T
  · obtain ⟨hgf, hg0, hg1⟩ := div_range_f64 hT hT0 h
    obtain ⟨hyf, hy⟩ := abs_mul_le_f64 hx hgf hg0 hg1
    have he : scaled_f64 T (reach_f64 e x) x = x * (T / reach_f64 e x) :=
      finiteOr_f64_of_finite _ _ hyf
    rw [ite_eq_left h, he]
    have hs : 0 ≤ real_f64 x * real_f64 (x * (T / reach_f64 e x)) := by
      rw [real_mul_f64 _ _ hx hgf hyf]
      rcases le_total 0 (real_f64 x) with h0 | h0
      · exact mul_nonneg h0 (special.roundAt_nonneg_f64 (mul_nonneg h0 hg0))
      · refine mul_nonneg_of_nonpos_of_nonpos h0 ?_
        have := Model.roundAt_mono FloatFormat.binary64 (mul_nonpos_of_nonpos_of_nonneg h0 hg0)
        rwa [Model.roundAt_zero] at this
    split_ifs with h1 h2
    · -- Rounded above `T`.
      have h3 := (special.lt_iff_real_f64 _ _ hT hyf).mp h1
      have h4 : 0 < real_f64 (x * (T / reach_f64 e x)) := hT0.trans_lt h3
      rw [abs_of_pos h4] at hy
      rw [abs_of_nonneg hT0]
      exact ⟨hT, le_rfl, h3.le.trans hy, mul_nonneg (nonneg_of_mul_nonneg_left hs h4) hT0⟩
    · -- Rounded below `-T`.
      have hnf := isFinite_neg_f64 T hT
      have h3 := (special.lt_iff_real_f64 _ _ hyf hnf).mp h2
      rw [real_neg_f64 T hT] at h3 ⊢
      have h4 : real_f64 (x * (T / reach_f64 e x)) < 0 := by linarith
      rw [abs_of_neg h4] at hy
      rw [abs_neg, abs_of_nonneg hT0]
      refine ⟨hnf, le_rfl, by linarith, mul_nonneg_of_nonpos_of_nonpos ?_ (by linarith)⟩
      exact nonpos_of_mul_nonneg_left hs h4
    · -- Between the two.
      have hnf := isFinite_neg_f64 T hT
      have h3 := not_lt.mp fun h3 => h1 ((special.lt_iff_real_f64 _ _ hT hyf).mpr h3)
      have h4 := not_lt.mp fun h4 => h2 ((special.lt_iff_real_f64 _ _ hyf hnf).mpr h4)
      rw [real_neg_f64 T hT] at h4
      exact ⟨hyf, abs_le.mpr ⟨h4, h3⟩, hy, hs⟩
  · rw [ite_eq_right h]
    -- Neither the level nor the sample is above `T`.
    obtain ⟨haf, ha⟩ := size_f64_real hx
    refine ⟨hx, ?_, le_rfl, mul_self_nonneg _⟩
    rw [← ha]
    have key : ∀ l : Float, l.isFinite = true → ¬ T < l → real_f64 l ≤ real_f64 T :=
      fun l hl h3 => not_lt.mp fun h4 => h3 ((special.lt_iff_real_f64 _ _ hT hl).mpr h4)
    unfold reach_f64 at h
    split_ifs at h with h1
    · rcases of_lt_f64 haf h1 with h2 | ⟨h2, h3⟩
      · exact absurd (lt_inf_f64 hT h2) h
      · exact h3.le.trans (key _ h2 h)
    · exact key _ haf h

/-- **An infinite sample comes out at the threshold**: `+∞` as `T` and `-∞` as `-T`, for a finite
threshold and any level, infinite ones and NaN included. -/
theorem limitOut_f64_inf_sample {T x : Float} (e : Float) (hT : T.isFinite = true) :
    (IsInf_f64 x → limitOut_f64 T e x = T) ∧
      (x.toModel.unpack = .infinity .negative → limitOut_f64 T e x = -T) := by
  -- The larger of the level and `+∞` is above `T`.
  have hr : IsInf_f64 (size_f64 x) → reach_f64 e x > T := by
    intro h
    have h1 : reach_f64 e x = size_f64 x := ite_eq_right (not_inf_lt_f64 h)
    rw [h1]
    exact lt_inf_f64 hT h
  -- The product is not finite, so `x` itself is limited.
  have hs : x.isFinite = false → scaled_f64 T (reach_f64 e x) x = x := fun h =>
    finiteOr_f64_of_not_finite _ _ (isFinite_mul_eq_false_f64 _ _ (Or.inl h))
  constructor
  · intro h
    have h1 : size_f64 x = x := ite_eq_right (not_inf_lt_f64 h)
    unfold limitOut_f64
    rw [ite_eq_left (hr (h1.symm ▸ h)), hs h.not_finite, ite_eq_left (lt_inf_f64 hT h)]
  · intro h
    have h1 : size_f64 x = -x := ite_eq_left (negInf_lt_f64 zero_isFinite_f64 h)
    have h2 : IsInf_f64 (-x) := by
      unfold IsInf_f64
      rw [complex.unpack_neg_f64, h]
      rfl
    have h3 : x.isFinite = false := by
      rw [Bool.eq_false_iff]
      intro h4
      rw [isFinite_iff_f64, h] at h4
      exact absurd h4 (by simp [Float.Model.UnpackedFloat.isFinite])
    unfold limitOut_f64
    rw [ite_eq_left (hr (h1.symm ▸ h2)), hs h3, ite_eq_right (not_lt_negInf_f64 h),
      ite_eq_left (negInf_lt_f64 (isFinite_neg_f64 T hT) h)]

/-- A NaN sample comes out as it is, for any threshold and level. -/
theorem limitOut_f64_nan (T e : Float) {x : Float} (hx : x.isNaN = true) :
    limitOut_f64 T e x = x := by
  have h1 : size_f64 x = x := ite_eq_right (not_lt_nan_f64 hx).2
  have h2 : reach_f64 e x = x := by
    unfold reach_f64
    rw [h1, ite_eq_right (not_lt_nan_f64 hx).2]
  unfold limitOut_f64
  rw [h2, ite_eq_right (not_lt_nan_f64 hx).1]

/-- **No output is above the threshold**, for a finite threshold `T ≥ 0`, any level, and any sample
that is not NaN: the output is finite and at most `T` in size. -/
theorem limitOut_f64_abs_le_of_not_nan {T x : Float} (e : Float) (hT : T.isFinite = true)
    (hT0 : 0 ≤ real_f64 T) (hx : x.isNaN = false) :
    (limitOut_f64 T e x).isFinite = true ∧ |real_f64 (limitOut_f64 T e x)| ≤ real_f64 T := by
  cases hf : x.isFinite with
  | true => exact ⟨(limitOut_f64_abs_le e hT hT0 hf).1, (limitOut_f64_abs_le e hT hT0 hf).2.1⟩
  | false =>
    rcases inf_of_not_nan_f64 hf hx with h | h
    · rw [(limitOut_f64_inf_sample e hT).1 h]
      exact ⟨hT, (abs_of_nonneg hT0).le⟩
    · rw [(limitOut_f64_inf_sample e hT).2 h, real_neg_f64 T hT, abs_neg]
      exact ⟨isFinite_neg_f64 T hT, (abs_of_nonneg hT0).le⟩

/-! ## What stays finite -/

/-- What the detector gets for a sample is finite and at least 0, for every sample; for a finite one
it is the size. -/
theorem input_f64_finite (x : Float) :
    (input_f64 x).isFinite = true ∧ 0 ≤ real_f64 (input_f64 x) ∧
      (x.isFinite = true → real_f64 (input_f64 x) = |real_f64 x|) := by
  refine ⟨finiteOr_f64_finite _ _ zero_isFinite_f64, ?_, fun hx => ?_⟩
  · refine compressor.finiteOr_f64_zero_nonneg _ fun h => ?_
    unfold size_f64 at h ⊢
    split_ifs at h ⊢ with h1
    · have hx : x.isFinite = true := by
        have := isFinite_neg_f64 _ h
        rwa [complex.neg_neg_f64] at this
      have h2 := (special.lt_iff_real_f64 _ _ hx zero_isFinite_f64).mp h1
      rw [real_f64_zero] at h2
      rw [real_neg_f64 x hx]
      linarith
    · have h2 := not_lt.mp fun h2 => h1 ((special.lt_iff_real_f64 _ _ h zero_isFinite_f64).mpr h2)
      rwa [real_f64_zero] at h2
  · obtain ⟨h1, h2⟩ := size_f64_real hx
    rw [input_f64, finiteOr_f64_of_finite _ _ h1, h2]

/-- A sample that is not finite counts as 0. -/
theorem input_f64_not_finite {x : Float} (hx : x.isFinite = false) :
    input_f64 x = input_f64 zero_f64 := by
  have h : (size_f64 x).isFinite = false := by
    unfold size_f64
    split_ifs
    · rw [Bool.eq_false_iff]
      intro h
      have := isFinite_neg_f64 _ h
      rw [complex.neg_neg_f64, hx] at this
      cases this
    · exact hx
  have h0 : size_f64 zero_f64 = zero_f64 := by decide
  rw [input_f64, input_f64, finiteOr_f64_of_not_finite _ _ h, h0,
    finiteOr_f64_of_finite _ _ zero_isFinite_f64]

/-- The clipping control gives a finite value of at least `ax`, for a finite `ax` and any level and
`β`. -/
theorem clipControl_f64_finite {ax : Float} (e β : Float) (hax : ax.isFinite = true) :
    (clipControl_f64 ax e β).isFinite = true ∧
      real_f64 ax ≤ real_f64 (clipControl_f64 ax e β) := by
  have h := finiteOr_f64_finite ((ax - β * e) / (one_f64 - β)) ax hax
  unfold clipControl_f64
  split_ifs with h1
  · exact ⟨h, ((special.lt_iff_real_f64 _ _ hax h).mp h1).le⟩
  · exact ⟨hax, le_rfl⟩

/-- An update of the level gives a finite value, for a finite level and maximum and any
coefficients. -/
theorem levelStep_f64_finite (a ar : Float) {xm e : Float} (hxm : xm.isFinite = true)
    (he : e.isFinite = true) : (levelStep_f64 a ar xm e).isFinite = true := by
  apply finiteOr_f64_finite
  split_ifs
  · exact he
  · exact hxm

/-- The max filter returns one of its values, whatever they are. -/
theorem windowMax_f64_mem (l : List Float) (hne : l ≠ []) : windowMax_f64 l ∈ l := by
  have key : ∀ (l : List Float) (v : Float),
      l.foldl (fun m w => if w > m then w else m) v ∈ v :: l := by
    intro l
    induction l with
    | nil => intro v; simp
    | cons z l ih =>
      intro v
      rw [List.foldl_cons]
      rcases List.mem_cons.mp (ih (if z > v then z else v)) with h | h
      · rw [h]; split_ifs <;> simp
      · simp [h]
  cases l with
  | nil => exact absurd rfl hne
  | cons v l => exact key l v

/-- No value is above the max filter's, for finite values. -/
theorem windowMax_f64_ge (l : List Float) (hl : ∀ w ∈ l, w.isFinite = true) :
    ∀ w ∈ l, real_f64 w ≤ real_f64 (windowMax_f64 l) := by
  have key : ∀ (l : List Float) (v : Float), v.isFinite = true → (∀ w ∈ l, w.isFinite = true) →
      ∀ w ∈ v :: l, real_f64 w ≤
        real_f64 (l.foldl (fun m w => if w > m then w else m) v) := by
    intro l
    induction l with
    | nil => intro v _ _ w hw; rw [List.mem_singleton.mp hw]; exact le_rfl
    | cons z l ih =>
      intro v hv hl w hw
      have hz := hl z (by simp)
      rw [List.foldl_cons]
      have hf : (if z > v then z else v).isFinite = true := by split_ifs <;> assumption
      have h1 := ih _ hf fun w hw => hl w (by simp [hw])
      have h2 : real_f64 z ≤ real_f64 (if z > v then z else v) ∧
          real_f64 v ≤ real_f64 (if z > v then z else v) := by
        have h3 := special.lt_iff_real_f64 _ _ hv hz
        split_ifs with h
        · exact ⟨le_rfl, (h3.mp h).le⟩
        · exact ⟨not_lt.mp fun h4 => h (h3.mpr h4), le_rfl⟩
      have h4 := h1 _ List.mem_cons_self
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · exact h2.2.trans h4
      · exact h2.1.trans h4
      · exact h1 w (by simp [hw])
  cases l with
  | nil => intro w hw; simp at hw
  | cons v l => exact key l v (hl v (by simp)) fun w hw => hl w (by simp [hw])

/-- **The memory stays finite.** From a finite level and a buffer of finite detector inputs, one
sample leaves a finite level and a buffer of finite detector inputs, for any settings, any length in
use, any audio buffer and any sample, infinite ones and NaN included. -/
theorem stepMem_f64_finite (T a ar β : Float) (L : ℕ) (m : MemoryF64) (x : Float)
    (he : m.e.isFinite = true) (hc : ∀ v ∈ m.c, v.isFinite = true) :
    (stepMem_f64 T a ar β L m x).2.e.isFinite = true ∧
      ∀ v ∈ (stepMem_f64 T a ar β L m x).2.c, v.isFinite = true := by
  have h1 := (clipControl_f64_finite m.e β (input_f64_finite x).1).1
  unfold stepMem_f64
  split_ifs with hL
  · exact ⟨levelStep_f64_finite a ar h1 he, hc⟩
  · have h2 : ∀ v ∈ m.c.set (m.position % L) (clipControl_f64 (input_f64 x) m.e β),
        v.isFinite = true := by
      intro v hv
      rcases List.mem_or_eq_of_mem_set hv with h | rfl
      · exact hc v h
      · exact h1
    refine ⟨levelStep_f64_finite a ar ?_ he, h2⟩
    by_cases h3 : (m.c.set (m.position % L) (clipControl_f64 (input_f64 x) m.e β)).take L = []
    · rw [h3]; exact zero_isFinite_f64
    · exact h2 _ (List.mem_of_mem_take (windowMax_f64_mem _ h3))

/-- The memory stays finite over any list of samples. -/
theorem runMem_f64_finite (T a ar β : Float) (L : ℕ) (xs : List Float) (m : MemoryF64)
    (he : m.e.isFinite = true) (hc : ∀ v ∈ m.c, v.isFinite = true) :
    (runMem_f64 T a ar β L m xs).2.e.isFinite = true ∧
      ∀ v ∈ (runMem_f64 T a ar β L m xs).2.c, v.isFinite = true := by
  induction xs generalizing m with
  | nil => exact ⟨he, hc⟩
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := stepMem_f64_finite T a ar β L m x he hc
    exact ih _ h1 h2

/-- **A sample that is not finite counts as 0**: it leaves the level, the position and the detector
inputs that a sample of 0 leaves. -/
theorem stepMem_f64_not_finite (T a ar β : Float) (L : ℕ) (m : MemoryF64) {x : Float}
    (hx : x.isFinite = false) :
    (stepMem_f64 T a ar β L m x).2.e = (stepMem_f64 T a ar β L m zero_f64).2.e ∧
      (stepMem_f64 T a ar β L m x).2.position = (stepMem_f64 T a ar β L m zero_f64).2.position ∧
      (stepMem_f64 T a ar β L m x).2.c = (stepMem_f64 T a ar β L m zero_f64).2.c := by
  unfold stepMem_f64
  rw [input_f64_not_finite hx]
  split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-! ## One finite sample -/

/-- The settings the level's bound holds for: `0 < a ≤ 1`, `0 ≤ ar ≤ a`, `0 ≤ β < 1`, all of them
finite, and `(1 - a)^L - β ≤ ρ·(1 - β)` with `0 ≤ ρ ≤ 1`, which says how far `β` may be below its
exact value. -/
structure SettingsF64 (a ar β : Float) (L : ℕ) (ρ : ℝ) : Prop where
  a_finite : a.isFinite = true
  a_pos : 0 < real_f64 a
  a_le_one : real_f64 a ≤ 1
  ar_finite : ar.isFinite = true
  ar_nonneg : 0 ≤ real_f64 ar
  ar_le : real_f64 ar ≤ real_f64 a
  beta_finite : β.isFinite = true
  beta_nonneg : 0 ≤ real_f64 β
  beta_lt_one : real_f64 β < 1
  rho_nonneg : 0 ≤ ρ
  rho_le_one : ρ ≤ 1
  rho : (1 - real_f64 a) ^ L - real_f64 β ≤ ρ * (1 - real_f64 β)

variable {T a ar β : Float} {L : ℕ} {ρ : ℝ}

/-- **The clipping control.** For a finite size `ax ≥ 0` of at most half the largest finite value
times `1 - β`, and a finite level `e ≥ 0`, the detector input `C` has
`(1 - β)·C + β·e ≥ (1 - 4u)·ax - 3η`. -/
theorem clipControl_f64_ge {ax e : Float} (hs : SettingsF64 a ar β L ρ)
    (hax : ax.isFinite = true) (hax0 : 0 ≤ real_f64 ax)
    (haxM : real_f64 ax ≤ (1 - real_f64 β) * (maxFinite_f64 / 2)) (he : e.isFinite = true)
    (he0 : 0 ≤ real_f64 e) :
    (1 - 4 * unitRoundoff_f64) * real_f64 ax - 3 * underflowErr_f64 ≤
      (1 - real_f64 β) * real_f64 (clipControl_f64 ax e β) + real_f64 β * real_f64 e := by
  have hu0 := unitRoundoff_f64_nonneg
  have hu1 := unitRoundoff_f64_le
  have hη := underflowErr_f64_nonneg
  have hβ1 := hs.beta_lt_one
  have hβ0 := hs.beta_nonneg
  obtain ⟨hPf, hP0, hPe⟩ := mul_le_f64 hs.beta_finite hβ0 hβ1.le he he0
  have hP := (mul_ge_f64 hs.beta_finite he hβ0 he0 hPf).2
  obtain ⟨hDf, -, -, hD2, hD, hDpos⟩ := one_sub_f64 hs.beta_finite hβ0 hβ1.le
  have hD0 := hDpos hβ1
  obtain ⟨-, hC⟩ := clipControl_f64_finite e β hax
  rcases le_or_gt (real_f64 ax) (real_f64 e) with hle | hlt
  · -- The level is already at least the size of the sample.
    nlinarith [mul_le_mul_of_nonneg_left hC (by linarith : 0 ≤ 1 - real_f64 β),
      mul_le_mul_of_nonneg_left hle hβ0, mul_nonneg hu0 hax0]
  · obtain ⟨hRf, hR0, hR⟩ := sub_ge_f64 hax hPf hP0 (hPe.trans hlt.le)
    -- The quotient does not overflow.
    have hRx : real_f64 (ax - β * e) ≤ real_f64 ax := by
      have h := Model.roundAt_mono FloatFormat.binary64 (sub_le_self (real_f64 ax) hP0)
      rwa [← real_sub_f64 _ _ hax hPf hRf, complex.roundAt_real_f64 ax hax] at h
    have hmax : 0 ≤ maxFinite_f64 := zero_le_one.trans one_le_maxFinite_f64
    have hq0 : 0 ≤ 1 - real_f64 β := by linarith
    have hQf : ((ax - β * e) / (one_f64 - β)).isFinite = true := by
      apply isFinite_div_f64 _ _ hRf hDf hD0.ne'
      rw [abs_of_nonneg (div_nonneg hR0 hD0.le), div_le_iff₀ hD0]
      have h1 : (1 - real_f64 β) * (1 / 2) ≤ real_f64 (one_f64 - β) :=
        (mul_le_mul_of_nonneg_left (by linarith) hq0).trans hD2
      nlinarith [mul_le_mul_of_nonneg_left h1 hmax]
    have hQ : real_f64 ((ax - β * e) / (one_f64 - β)) ≤ real_f64 (clipControl_f64 ax e β) := by
      unfold clipControl_f64
      rw [finiteOr_f64_of_finite _ _ hQf]
      split_ifs with h
      · exact le_rfl
      · exact not_lt.mp fun h2 => h ((special.lt_iff_real_f64 _ _ hax hQf).mpr h2)
    exact clip_control_rounded_ge hβ0 hβ1 he0 hax0 hu0 hu1 hη hP hR0 hR hD0 hD
      (div_ge_f64 hRf hDf hR0 hD0 hQf).1 hQ

/-- **The detector**, for a finite maximum `xm ≥ 0` and a finite level `e ≥ 0`: the new level is at
least `(1 - 4u)·(a·C + (1 - a)·e) - 3η` for every `C ≤ xm`, and at least 0. -/
theorem levelStep_f64_ge {xm e : Float} (hs : SettingsF64 a ar β L ρ)
    (hxm : xm.isFinite = true) (hxm0 : 0 ≤ real_f64 xm) (he : e.isFinite = true)
    (he0 : 0 ≤ real_f64 e) {C : ℝ} (hC : C ≤ real_f64 xm) :
    (1 - 4 * unitRoundoff_f64) * (real_f64 a * C + (1 - real_f64 a) * real_f64 e) -
      3 * underflowErr_f64 ≤ real_f64 (levelStep_f64 a ar xm e) := by
  have hu0 := unitRoundoff_f64_nonneg
  have hu1 := unitRoundoff_f64_le
  have hη := underflowErr_f64_nonneg
  have hlt := special.lt_iff_real_f64 _ _ hxm he
  have hk : (if xm < e then ar else a).isFinite = true ∧ 0 ≤ real_f64 (if xm < e then ar else a) ∧
      real_f64 (if xm < e then ar else a) ≤ real_f64 a := by
    split_ifs
    · exact ⟨hs.ar_finite, hs.ar_nonneg, hs.ar_le⟩
    · exact ⟨hs.a_finite, hs.a_pos.le, le_rfl⟩
  obtain ⟨hkf, hk0, hka⟩ := hk
  have hk1 := hka.trans hs.a_le_one
  -- The exact update with the coefficient in use is at least the one with `a`.
  have hrel : real_f64 a * C + (1 - real_f64 a) * real_f64 e ≤
      real_f64 (if xm < e then ar else a) * real_f64 xm +
        (1 - real_f64 (if xm < e then ar else a)) * real_f64 e := by
    have h1 := mul_le_mul_of_nonneg_left hC hs.a_pos.le
    split_ifs with h
    · have := level_ge hs.ar_le (hlt.mp h).le
      linarith
    · linarith
  -- The larger of the two is at least any mixture of them.
  have hlarger : real_f64 (if xm < e then ar else a) * real_f64 xm +
      (1 - real_f64 (if xm < e then ar else a)) * real_f64 e ≤
        real_f64 (if xm < e then e else xm) := by
    split_ifs at hk0 hk1 ⊢ with h
    · nlinarith [(hlt.mp h).le]
    · nlinarith [not_lt.mp fun h2 => h (hlt.mpr h2)]
  have hmix0 : 0 ≤ real_f64 (if xm < e then ar else a) * real_f64 xm +
      (1 - real_f64 (if xm < e then ar else a)) * real_f64 e :=
    add_nonneg (mul_nonneg hk0 hxm0) (mul_nonneg (by linarith) he0)
  unfold levelStep_f64
  generalize (if xm < e then e else xm) = z at hlarger ⊢
  generalize (if xm < e then ar else a) = k at hkf hk0 hk1 hrel hlarger hmix0 ⊢
  obtain ⟨hKf, hK0, -⟩ := mul_le_f64 hkf hk0 hk1 hxm hxm0
  obtain ⟨hJf, hJ0, hJ1, hJ, -, -⟩ := one_sub_f64 hkf hk0 hk1
  obtain ⟨hGf, hG0, -⟩ := mul_le_f64 hJf hJ0 hJ1 he he0
  have h2 := mul_le_mul_of_nonneg_left hrel (by linarith : 0 ≤ 1 - 4 * unitRoundoff_f64)
  cases hSf : (k * xm + (one_f64 - k) * e).isFinite with
  | false =>
    rw [finiteOr_f64_of_not_finite _ _ hSf]
    nlinarith [mul_nonneg hu0 hmix0]
  | true =>
    rw [finiteOr_f64_of_finite _ _ hSf]
    have h := level_rounded_ge hk0 hk1 hxm0 he0 hu0 hu1 hη
      (mul_ge_f64 hkf hxm hk0 hxm0 hKf).1 hJ (mul_ge_f64 hJf he hJ0 he0 hGf).1
      (add_ge_f64 hKf hGf hK0 hG0 hSf)
    linarith

/-- **The level stays at least 0.** For finite coefficients between 0 and 1, a finite maximum
`xm ≥ 0` and a finite level `e ≥ 0`, the new level is finite and at least 0. -/
theorem levelStep_f64_nonneg {a ar xm e : Float} (ha : a.isFinite = true) (ha0 : 0 ≤ real_f64 a)
    (ha1 : real_f64 a ≤ 1) (har : ar.isFinite = true) (har0 : 0 ≤ real_f64 ar)
    (har1 : real_f64 ar ≤ 1) (hxm : xm.isFinite = true) (hxm0 : 0 ≤ real_f64 xm)
    (he : e.isFinite = true) (he0 : 0 ≤ real_f64 e) :
    (levelStep_f64 a ar xm e).isFinite = true ∧ 0 ≤ real_f64 (levelStep_f64 a ar xm e) := by
  refine ⟨levelStep_f64_finite a ar hxm he, ?_⟩
  have hk : (if xm < e then ar else a).isFinite = true ∧ 0 ≤ real_f64 (if xm < e then ar else a) ∧
      real_f64 (if xm < e then ar else a) ≤ 1 := by
    split_ifs
    · exact ⟨har, har0, har1⟩
    · exact ⟨ha, ha0, ha1⟩
  have hz : 0 ≤ real_f64 (if xm < e then e else xm) := by split_ifs <;> assumption
  unfold levelStep_f64
  generalize (if xm < e then ar else a) = k at hk ⊢
  obtain ⟨hkf, hk0, hk1⟩ := hk
  obtain ⟨hKf, hK0, -⟩ := mul_le_f64 hkf hk0 hk1 hxm hxm0
  obtain ⟨hJf, hJ0, hJ1, -⟩ := one_sub_f64 hkf hk0 hk1
  obtain ⟨hGf, hG0, -⟩ := mul_le_f64 hJf hJ0 hJ1 he he0
  cases hf : (k * xm + (one_f64 - k) * e).isFinite with
  | false => rwa [finiteOr_f64_of_not_finite _ _ hf]
  | true =>
    rw [finiteOr_f64_of_finite _ _ hf, real_add_f64 _ _ hKf hGf hf]
    exact special.roundAt_nonneg_f64 (add_nonneg hK0 hG0)

/-! ## The invariant -/

/-- The factor the bound allows for: `(4L + 4)·u + ρ`. -/
noncomputable def loss_f64 (L : ℕ) (ρ : ℝ) : ℝ := (4 * L + 4) * unitRoundoff_f64 + ρ

/-- **What holds between samples**, with the first `L` elements of the buffers in use and
`p` the position. Element `(p + i) mod L` stays in the max filter for `i` more updates. The level
and the detector inputs are finite and at least 0, and the level will have reached every sample, up
to rounding, when that sample leaves the buffer. -/
structure InvF64 (a : Float) (L : ℕ) (ρ : ℝ) (m : MemoryF64) : Prop where
  audio_length : L ≤ m.audio.length
  c_length : L ≤ m.c.length
  e_finite : m.e.isFinite = true
  e_nonneg : 0 ≤ real_f64 m.e
  c : ∀ i < L, (m.c.getD ((m.position + i) % L) zero_f64).isFinite = true ∧
    0 ≤ real_f64 (m.c.getD ((m.position + i) % L) zero_f64)
  level : ∀ i < L, (1 - loss_f64 L ρ) *
      |real_f64 (m.audio.getD ((m.position + i) % L) zero_f64)| - (3 * L + 3) * underflowErr_f64 ≤
    guard (real_f64 a) (1 - 4 * unitRoundoff_f64) (3 * underflowErr_f64)
      (real_f64 (m.c.getD ((m.position + i) % L) zero_f64)) (real_f64 m.e) i

/-- **The invariant is kept by a sample**, for a finite input of at most half the largest finite
value times `1 - β` in size. -/
theorem InvF64.step (hs : SettingsF64 a ar β L ρ) (hL : 0 < L) {m : MemoryF64}
    (hm : InvF64 a L ρ m) {x : Float} (hx : x.isFinite = true)
    (hxM : |real_f64 x| ≤ (1 - real_f64 β) * (maxFinite_f64 / 2)) :
    InvF64 a L ρ (stepMem_f64 T a ar β L m x).2 := by
  have hu0 := unitRoundoff_f64_nonneg
  have hu1 := unitRoundoff_f64_le
  have hη := underflowErr_f64_nonneg
  obtain ⟨hAl, hCl, hef, he0, hC, hold⟩ := hm
  obtain ⟨haxf, hax0, hax⟩ := input_f64_finite x
  replace hax := hax hx
  have hw : m.position % L < L := Nat.mod_lt _ hL
  simp only [stepMem_f64, hL.ne', ↓reduceIte]
  -- The new detector input.
  obtain ⟨hcf, hcX⟩ := clipControl_f64_finite m.e β haxf
  have hcge := clipControl_f64_ge hs haxf hax0 (by rw [hax]; exact hxM) hef he0
  generalize hcdef : clipControl_f64 (input_f64 x) m.e β = c at hcf hcX hcge ⊢
  set A' := m.audio.set (m.position % L) x with hA'
  set C' := m.c.set (m.position % L) c with hC'
  have rA : ∀ i < L, A'.getD (((m.position + 1) % L + i) % L) zero_f64 =
      if i + 1 = L then x else m.audio.getD ((m.position + (i + 1)) % L) zero_f64 :=
    fun i hi => getD_next _ _ _ _ _ _ hAl hi
  have rC : ∀ i < L, C'.getD (((m.position + 1) % L + i) % L) zero_f64 =
      if i + 1 = L then c else m.c.getD ((m.position + (i + 1)) % L) zero_f64 :=
    fun i hi => getD_next _ _ _ _ _ _ hCl hi
  have hC'l : L ≤ C'.length := by rw [hC', List.length_set]; exact hCl
  have nC : ∀ i < L, (C'.getD (((m.position + 1) % L + i) % L) zero_f64).isFinite = true ∧
      0 ≤ real_f64 (C'.getD (((m.position + 1) % L + i) % L) zero_f64) := by
    intro i hi
    rw [rC i hi]
    split_ifs with h
    · exact ⟨hcf, hax0.trans hcX⟩
    · exact hC _ (by omega)
  -- The elements of the window are those of the ring.
  have hmem : ∀ i < L, C'.getD (((m.position + 1) % L + i) % L) zero_f64 ∈ C'.take L := by
    intro i hi
    have h1 : ((m.position + 1) % L + i) % L < L := Nat.mod_lt _ hL
    rw [List.getD_eq_getElem _ _ (by omega), List.mem_take_iff_getElem]
    exact ⟨_, by omega, rfl⟩
  have hring : ∀ w ∈ C'.take L, ∃ i < L,
      w = C'.getD (((m.position + 1) % L + i) % L) zero_f64 := by
    intro w hwm
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hwm
    have hjL : j < L := by omega
    refine ⟨(j + L - (m.position + 1) % L) % L, Nat.mod_lt _ hL, ?_⟩
    have h1 : (m.position + 1) % L < L := Nat.mod_lt _ hL
    rw [Nat.add_mod_mod, show (m.position + 1) % L + (j + L - (m.position + 1) % L) = j + L by
      omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjL, List.getD_eq_getElem]
  have hxmem := windowMax_f64_mem (C'.take L)
    (by
      intro h
      have := congrArg List.length h
      rw [List.length_take, List.length_nil] at this
      omega)
  have hxle := windowMax_f64_ge (C'.take L)
    (by intro w hwm; obtain ⟨i, hi, rfl⟩ := hring w hwm; exact (nC i hi).1)
  generalize windowMax_f64 (C'.take L) = xm at hxmem hxle ⊢
  obtain ⟨hxf, hx0⟩ : xm.isFinite = true ∧ 0 ≤ real_f64 xm := by
    obtain ⟨i, hi, rfl⟩ := hring xm hxmem; exact nC i hi
  refine ⟨by simpa [hA'] using hAl, hC'l, levelStep_f64_finite a ar hxf hef,
    (levelStep_f64_nonneg hs.a_finite hs.a_pos.le hs.a_le_one hs.ar_finite hs.ar_nonneg
      (hs.ar_le.trans hs.a_le_one) hxf hx0 hef he0).2, nC, fun i hi => ?_⟩
  have hcn := (nC i hi).2
  have hst := guard_step i hs.a_pos.le hs.a_le_one
    (by linarith : 0 ≤ 1 - 4 * unitRoundoff_f64) (by linarith)
    (by linarith : 0 ≤ 3 * underflowErr_f64) hcn
    (levelStep_f64_ge hs hxf hx0 hef he0 (hxle _ (hmem i hi)))
  refine le_trans ?_ hst
  rw [rA i hi, rC i hi]
  rw [rC i hi] at hcn
  split_ifs at hcn ⊢ with h
  · -- The new sample.
    rw [h]
    have hq0 : 0 ≤ 1 - real_f64 a := by linarith [hs.a_le_one]
    have hB0 : 0 ≤ (1 - real_f64 a) ^ L := pow_nonneg hq0 L
    have hB1 : (1 - real_f64 a) ^ L ≤ 1 := pow_le_one₀ hq0 (by linarith [hs.a_pos])
    have hZ : (1 - ρ) * ((1 - 4 * unitRoundoff_f64) * real_f64 (input_f64 x) -
        3 * underflowErr_f64) ≤
        (1 - (1 - real_f64 a) ^ L) * real_f64 c + (1 - real_f64 a) ^ L * real_f64 m.e := by
      rcases le_total (real_f64 m.e) (real_f64 c) with hec | hec
      · exact mix_ge hs.beta_nonneg hB0 hB1 he0 hec hs.rho_nonneg hs.rho_le_one hs.rho hcge
      · have h1 : real_f64 (input_f64 x) ≤
            (1 - (1 - real_f64 a) ^ L) * real_f64 c + (1 - real_f64 a) ^ L * real_f64 m.e := by
          nlinarith [mul_le_mul_of_nonneg_left hec hB0]
        have h2 : (1 - 4 * unitRoundoff_f64) * real_f64 (input_f64 x) ≤
            real_f64 (input_f64 x) := mul_le_of_le_one_left hax0 (by linarith)
        have h3 : (1 - ρ) * ((1 - 4 * unitRoundoff_f64) * real_f64 (input_f64 x)) ≤
            (1 - 4 * unitRoundoff_f64) * real_f64 (input_f64 x) :=
          mul_le_of_le_one_left (mul_nonneg (by linarith) hax0) (by linarith [hs.rho_nonneg])
        nlinarith [mul_nonneg (sub_nonneg.mpr hs.rho_le_one) hη]
    have hp := guard_push (v := 4 * unitRoundoff_f64) (h := 3 * underflowErr_f64) L
      (by linarith) (by linarith) hcn he0 hs.a_pos.le hs.a_le_one hax0 hs.rho_nonneg
      hs.rho_le_one (by linarith) (by linarith) (by linarith) hZ
    refine le_trans (le_of_eq ?_) hp
    rw [hax, loss_f64]
    ring
  · -- An older sample.
    exact hold (i + 1) (by omega)

/-- **The invariant holds at the start**: finite `e ≥ 0`, and the first `L` elements of each
buffer 0. -/
theorem InvF64.start (hs : SettingsF64 a ar β L ρ) (hL : 0 < L) {m : MemoryF64}
    (hef : m.e.isFinite = true) (he0 : 0 ≤ real_f64 m.e)
    (hAl : L ≤ m.audio.length) (hCl : L ≤ m.c.length)
    (hA : ∀ v ∈ m.audio.take L, v.isFinite = true ∧ real_f64 v = 0)
    (hC : ∀ v ∈ m.c.take L, v.isFinite = true ∧ real_f64 v = 0) : InvF64 a L ρ m := by
  have hη := underflowErr_f64_nonneg
  have get : ∀ (l : List Float), L ≤ l.length →
      (∀ v ∈ l.take L, v.isFinite = true ∧ real_f64 v = 0) → ∀ i < L,
      (l.getD ((m.position + i) % L) zero_f64).isFinite = true ∧
        real_f64 (l.getD ((m.position + i) % L) zero_f64) = 0 := by
    intro l hl h i _
    have h1 : (m.position + i) % L < L := Nat.mod_lt _ hL
    apply h
    rw [List.getD_eq_getElem _ _ (by omega), List.mem_take_iff_getElem]
    exact ⟨_, by omega, rfl⟩
  have gA := get _ hAl hA
  have gC := get _ hCl hC
  refine ⟨hAl, hCl, hef, he0, fun i hi => ⟨(gC i hi).1, (gC i hi).2.ge⟩, fun i hi => ?_⟩
  rw [(gA i hi).2, (gC i hi).2, abs_zero, mul_zero, guard, mul_zero, zero_add]
  have h1 : 0 ≤ (1 - 4 * unitRoundoff_f64) ^ i * ((1 - real_f64 a) ^ i * real_f64 m.e) :=
    mul_nonneg (pow_nonneg (by linarith [unitRoundoff_f64_le]) i)
      (mul_nonneg (pow_nonneg (by linarith [hs.a_le_one]) i) he0)
  have h2 : (i : ℝ) ≤ L := by exact_mod_cast hi.le
  nlinarith [mul_le_mul_of_nonneg_right h2 hη]

/-- **What the invariant says about the sample that comes out**: the level is at least
`(1 - ((4L + 4)·u + ρ))` times its size, less `(3L + 3)·η`. -/
theorem InvF64.level_ge (hL : 0 < L) {m : MemoryF64} (hm : InvF64 a L ρ m) :
    (1 - loss_f64 L ρ) * |real_f64 (m.audio.getD (m.position % L) zero_f64)| -
      (3 * L + 3) * underflowErr_f64 ≤ real_f64 m.e := by
  have h := hm.level 0 hL
  rwa [Nat.add_zero, guard_zero] at h

/-- The invariant is kept by a list of samples. -/
theorem InvF64.run (hs : SettingsF64 a ar β L ρ) (hL : 0 < L) (xs : List Float)
    (hx : ∀ x ∈ xs, x.isFinite = true ∧
      |real_f64 x| ≤ (1 - real_f64 β) * (maxFinite_f64 / 2)) {m : MemoryF64}
    (hm : InvF64 a L ρ m) : InvF64 a L ρ (runMem_f64 T a ar β L m xs).2 := by
  induction xs generalizing m with
  | nil => exact hm
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := hx x (by simp)
    exact ih (fun z hz => hx z (by simp [hz])) (hm.step hs hL h1 h2)

end conjure_dsp_lib.limiter

end
