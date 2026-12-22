module

public import ConjureDSPLib.Clip.SpecF32
public import ConjureDSPLib.Special.BesselF32
public import ConjureDSPLib.Delay.InterpInputF32

/-!
# The soft clippers in f32: limits, accuracy and symmetry

About `cubicOut_f32` and `algebraicOut_f32` (`SpecF32.lean`), which the Rust functions compute
exactly. This file proves:

1. `cubic_f32_of_one_le`, `cubic_f32_of_le_neg_one`: the cubic is exactly `2.0 / 3.0` for `v ≥ 1`
   and exactly `-(2.0 / 3.0)` for `v ≤ -1`, infinities included.
2. `cubic_f32_error`: for every finite `v`, the cubic is finite and within `(13/12)·2^-24` of the
   exact cubic (`cubic_real`) of `v`'s value.
3. `abs_cubic_f32_le`: for every `v` that is not NaN, the cubic is finite and at most
   `2.0 / 3.0` in size, `2.0 / 3.0` the computed quotient.
4. `cubic_f32_neg`: the cubic of `-v` is minus the cubic of `v`, bit for bit, for every `v` except
   the two zeros; `cubic_f32_zero`, `cubic_f32_negZero`: both zeros give `+0`.
   `algebraic_f32_neg`: the algebraic curve of `-v` is minus that of `v`, bit for bit, for every
   `v`.

Lean's float model has a single NaN, so for a NaN `v` 4 says only that both sides are NaN.
-/

@[expose] public section

open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Float.Model (UnpackedFloat)
open conjure_dsp_lib.complex (one_f32 zero_f32 eq_of_unpack_eq_f32 unpack_neg_f32 neg_neg_f32
  unpack_one_f32 unpack_zero_f32 one_isFinite_f32 real_f32_one real_f32_zero)
open conjure_dsp_lib.mid_side (genericFormat_real_f32 fracWidth_f32 minSubnormalExponent_f32
  eq_of_real_f32_eq)

namespace conjure_dsp_lib.clip

/-! ## The constants -/

/-- Two binary32 numbers with the same bits are the same number. -/
theorem eq_of_toBits_eq_f32 (x y : Float32) (h : x.toBits = y.toBits) : x = y := by
  rcases x with ⟨⟨a, ha⟩⟩
  rcases y with ⟨⟨b, hb⟩⟩
  cases h
  rfl

/-- The divisor 3 is finite. -/
theorem three_isFinite_f32 : (Float32.ofBits 0x40400000).isFinite = true := by decide

/-- The divisor 3 has the value 3. -/
theorem real_f32_three : real_f32 (Float32.ofBits 0x40400000) = 3 := by
  have h : Model.toDyadic? (toModel (ofFloat32 (Float32.ofBits 0x40400000) : Binary32)) =
      some ⟨false, 3 * 2 ^ 22, -22⟩ := by decide
  unfold real_f32 toReal
  rw [Model.toReal_eq, h]
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  norm_num

/-- `2.0 / 3.0` is the binary32 number with bits `0x3F2AAAAB`. -/
theorem two_thirds_f32_eq : two_thirds_f32 = Float32.ofBits 0x3F2AAAAB := by
  apply eq_of_toBits_eq_f32
  decide +kernel

/-- `2.0 / 3.0` is finite. -/
theorem two_thirds_isFinite_f32 : two_thirds_f32.isFinite = true := by
  rw [two_thirds_f32_eq]; decide

/-- `2.0 / 3.0` has the value `11184811·2^-24`. -/
theorem real_f32_two_thirds : real_f32 two_thirds_f32 = 11184811 * 2 ^ (-24 : ℤ) := by
  have h : Model.toDyadic? (toModel (ofFloat32 (Float32.ofBits 0x3F2AAAAB) : Binary32)) =
      some ⟨false, 11184811, -24⟩ := by decide
  rw [two_thirds_f32_eq]
  unfold real_f32 toReal
  rw [Model.toReal_eq, h]
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]

/-- `2.0 / 3.0` is `2/3 + 2^-24/3`. -/
theorem real_f32_two_thirds_eq : real_f32 two_thirds_f32 = 2 / 3 + 2 ^ (-24 : ℤ) / 3 := by
  rw [real_f32_two_thirds]; norm_num

/-- The constant -1 is minus the constant 1. -/
theorem neg_one_f32_eq : neg_one_f32 = -one_f32 := by
  apply eq_of_toBits_eq_f32
  decide +kernel

/-- 2 is at most binary32's largest finite value. -/
theorem two_le_maxFinite_f32 : (2 : ℝ) ≤ maxFinite_f32 := by
  rw [maxFinite_f32_eq]
  have h : (1 : ℝ) ≤ 2 ^ 104 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 104 = x at h ⊢
  linarith

/-! ## Comparing with ±1 -/

/-- `≤` on binary32 numbers is Lean's IEEE comparison of the unpacked values. -/
theorem le_iff_unpack_f32 (x y : Float32) :
    x ≤ y ↔ x.toModel.unpack.le y.toModel.unpack = true := by
  change decide (x.toModel.unpack.le y.toModel.unpack = true) = true ↔ _
  rw [decide_eq_true_iff]

/-- `-v ≤ -1` exactly when `1 ≤ v`. -/
theorem neg_le_neg_one_f32 (v : Float32) : -v ≤ neg_one_f32 ↔ one_f32 ≤ v := by
  rw [neg_one_f32_eq, le_iff_unpack_f32, le_iff_unpack_f32, unpack_neg_f32, unpack_neg_f32,
    unpacked_le_neg_neg]

/-- `1 ≤ -v` exactly when `v ≤ -1`. -/
theorem one_le_neg_f32 (v : Float32) : one_f32 ≤ -v ↔ v ≤ neg_one_f32 := by
  rw [← neg_le_neg_one_f32, neg_neg_f32]

/-- For a finite `v`, `1 ≤ v` exactly when its value is at least 1. -/
theorem one_le_iff_real_f32 (v : Float32) (hv : v.isFinite = true) :
    one_f32 ≤ v ↔ 1 ≤ real_f32 v := by
  rcases le_total 0 (real_f32 v) with h | h
  · rw [special.le_iff_real_f32 one_f32 v one_isFinite_f32 hv (by rw [real_f32_one]; norm_num) h,
      real_f32_one]
  · refine iff_of_false (fun hle => ?_) (by linarith)
    rw [real_f32_eq_unpack] at h
    rw [le_iff_unpack_f32, unpack_one_f32] at hle
    cases hu : v.toModel.unpack with
    | notANumber => rw [hu] at hle; exact absurd hle (by decide)
    | infinity s => simp [Float32.isFinite, Float32.Model.isFinite, hu, UnpackedFloat.isFinite] at hv
    | zero s => rw [hu] at hle; exact absurd hle (by cases s <;> decide)
    | finite s m e hm =>
      rw [hu] at hle h
      cases s with
      | negative => simp [UnpackedFloat.le, UnpackedFloat.compare] at hle
      | positive =>
        rw [Model.unpackedToReal_finite, Flocq.bpow_binaryRadix] at h
        have : (0 : ℝ) < m := by exact_mod_cast hm
        have : (0 : ℝ) < m * 2 ^ e := by positivity
        simp at h
        linarith

/-- For a finite `v`, `v ≤ -1` exactly when its value is at most -1. -/
theorem le_neg_one_iff_real_f32 (v : Float32) (hv : v.isFinite = true) :
    v ≤ neg_one_f32 ↔ real_f32 v ≤ -1 := by
  rw [← one_le_neg_f32, one_le_iff_real_f32 _ (isFinite_neg_f32 v hv), real_neg_f32 v hv]
  exact le_neg

/-- A number that is not finite and not NaN is at most -1 or at least 1. -/
theorem le_or_le_of_not_finite_f32 (v : Float32) (hv : v.isFinite = false) (hn : v.isNaN = false) :
    v ≤ neg_one_f32 ∨ one_f32 ≤ v := by
  rw [← one_le_neg_f32, le_iff_unpack_f32, le_iff_unpack_f32, unpack_neg_f32, unpack_one_f32]
  cases hu : v.toModel.unpack with
  | notANumber => simp [Float32.isNaN, Float32.Model.isNaN, hu, UnpackedFloat.isNaN] at hn
  | infinity s => cases s <;> decide
  | zero s => simp [Float32.isFinite, Float32.Model.isFinite, hu, UnpackedFloat.isFinite] at hv
  | finite s m e hm => simp [Float32.isFinite, Float32.Model.isFinite, hu, UnpackedFloat.isFinite] at hv

/-- No number is both at least 1 and at most -1. -/
theorem not_le_neg_one_of_one_le_f32 (v : Float32) (h : one_f32 ≤ v) : ¬ v ≤ neg_one_f32 := by
  rw [← one_le_neg_f32, le_iff_unpack_f32, unpack_neg_f32]
  rw [le_iff_unpack_f32] at h
  rw [unpack_one_f32] at h ⊢
  cases hu : v.toModel.unpack with
  | notANumber => decide
  | infinity s => rw [hu] at h; cases s <;> revert h <;> decide
  | zero s => cases s <;> decide
  | finite s m e hm =>
    rw [hu] at h
    cases s with
    | negative => simp [UnpackedFloat.le, UnpackedFloat.compare] at h
    | positive =>
      change ¬ (UnpackedFloat.le _ (.finite .negative m e hm) = true)
      simp [UnpackedFloat.le, UnpackedFloat.compare]

/-! ## The cubic -/

/-- **At and above 1** the cubic is exactly `2.0 / 3.0`, `+∞` included. -/
theorem cubic_f32_of_one_le (v : Float32) (h : one_f32 ≤ v) : cubicOut_f32 v = two_thirds_f32 := by
  unfold cubicOut_f32
  rw [ite_eq_right (not_le_neg_one_of_one_le_f32 v h), ite_eq_left h]

/-- **At and below -1** the cubic is exactly `-(2.0 / 3.0)`, `-∞` included. -/
theorem cubic_f32_of_le_neg_one (v : Float32) (h : v ≤ neg_one_f32) :
    cubicOut_f32 v = -two_thirds_f32 := by
  unfold cubicOut_f32
  rw [ite_eq_left h]

/-- Between -1 and 1 the cubic is finite, and its value is the exact cubic with each operation
rounded. -/
theorem cubic_f32_mid (v : Float32) (hv : v.isFinite = true) (h1 : -1 < real_f32 v)
    (h2 : real_f32 v < 1) :
    (cubicOut_f32 v).isFinite = true ∧
      real_f32 (cubicOut_f32 v) = cubicRound FloatFormat.binary32 (real_f32 v) := by
  have ha : |real_f32 v| ≤ 1 := abs_le.mpr ⟨h1.le, h2.le⟩
  have h2M := two_le_maxFinite_f32
  have hM : (1 : ℝ) ≤ maxFinite_f32 := one_le_two.trans h2M
  have hmul : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b h h' => by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have fs := isFinite_mul_f32 v v hv hv ((hmul _ _ ha ha).trans hM)
  have rs := real_mul_f32 v v hv hv fs
  have hs1 : |real_f32 (v * v)| ≤ 1 := by rw [rs]; exact abs_roundAt_le_one _ _ (hmul _ _ ha ha)
  have ft := isFinite_mul_f32 (v * v) v fs hv ((hmul _ _ hs1 ha).trans hM)
  have rt := real_mul_f32 (v * v) v fs hv ft
  have at' : |real_f32 (v * v * v)| ≤ 1 := by
    rw [rt]; exact abs_roundAt_le_one _ _ (hmul _ _ hs1 ha)
  have a3 : |real_f32 (v * v * v) / 3| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have fd := isFinite_div_f32 (v * v * v) _ ft three_isFinite_f32
    (by rw [real_f32_three]; norm_num) (by rw [real_f32_three]; exact a3.trans hM)
  have rd := real_div_f32 (v * v * v) _ ft three_isFinite_f32 fd
  rw [real_f32_three] at rd
  have ad : |real_f32 (v * v * v / Float32.ofBits 0x40400000)| ≤ 1 := by
    rw [rd]; exact abs_roundAt_le_one _ _ a3
  have fy := isFinite_sub_f32 v _ hv fd (((abs_sub _ _).trans (by linarith)).trans h2M)
  have ry := real_sub_f32 v _ hv fd fy
  have e : cubicOut_f32 v = v - v * v * v / Float32.ofBits 0x40400000 := by
    unfold cubicOut_f32
    rw [ite_eq_right (by rw [le_neg_one_iff_real_f32 v hv]; linarith),
      ite_eq_right (by rw [one_le_iff_real_f32 v hv]; linarith)]
  rw [e]
  exact ⟨fy, by rw [ry, rd, rt, rs]; rfl⟩

/-- **The computed cubic's accuracy, f32.** For every finite `v` the result is finite and within
`(13/12)·2^-24` of the exact cubic of `v`'s value. -/
theorem cubic_f32_error (v : Float32) (hv : v.isFinite = true) :
    (cubicOut_f32 v).isFinite = true ∧
      |real_f32 (cubicOut_f32 v) - cubic_real (real_f32 v)| ≤ 13 / 12 * 2 ^ (-24 : ℤ) := by
  by_cases h1 : real_f32 v ≤ -1
  · rw [cubic_f32_of_le_neg_one v ((le_neg_one_iff_real_f32 v hv).mpr h1),
      real_neg_f32 _ two_thirds_isFinite_f32, real_f32_two_thirds_eq, cubic_real, ite_eq_left h1]
    exact ⟨isFinite_neg_f32 _ two_thirds_isFinite_f32, by rw [abs_le]; norm_num⟩
  · by_cases h2 : 1 ≤ real_f32 v
    · rw [cubic_f32_of_one_le v ((one_le_iff_real_f32 v hv).mpr h2), real_f32_two_thirds_eq,
        cubic_real, ite_eq_right h1, ite_eq_left h2]
      exact ⟨two_thirds_isFinite_f32, by rw [abs_le]; norm_num⟩
    · have ha : |real_f32 v| ≤ 1 := abs_le.mpr ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩
      obtain ⟨hf, hr⟩ := cubic_f32_mid v hv (not_le.mp h1) (not_le.mp h2)
      refine ⟨hf, ?_⟩
      have := cubicRound_error FloatFormat.binary32 (real_f32 v)
        (by rw [fracWidth_f32, minSubnormalExponent_f32]; norm_num) (genericFormat_real_f32 v hv) ha
      rw [fracWidth_f32] at this
      rw [hr, cubic_real_of_abs_le _ ha]
      norm_num at this ⊢
      exact this

/-- **The computed cubic's limit, f32.** For every `v` that is not NaN the result is finite and at
most `2.0 / 3.0` in size, `2.0 / 3.0` the computed quotient. -/
theorem abs_cubic_f32_le (v : Float32) (hn : v.isNaN = false) :
    (cubicOut_f32 v).isFinite = true ∧
      |real_f32 (cubicOut_f32 v)| ≤ real_f32 two_thirds_f32 := by
  have hT : |real_f32 two_thirds_f32| ≤ real_f32 two_thirds_f32 := by
    rw [real_f32_two_thirds_eq, abs_le]; norm_num
  by_cases h1 : v ≤ neg_one_f32
  · rw [cubic_f32_of_le_neg_one v h1, real_neg_f32 _ two_thirds_isFinite_f32, abs_neg]
    exact ⟨isFinite_neg_f32 _ two_thirds_isFinite_f32, hT⟩
  by_cases h2 : one_f32 ≤ v
  · rw [cubic_f32_of_one_le v h2]
    exact ⟨two_thirds_isFinite_f32, hT⟩
  have hv : v.isFinite = true := by
    by_contra hf
    rcases le_or_le_of_not_finite_f32 v (by simpa using hf) hn with h | h
    · exact h1 h
    · exact h2 h
  obtain ⟨hf, he⟩ := cubic_f32_error v hv
  refine ⟨hf, ?_⟩
  have hb : |real_f32 (cubicOut_f32 v)| ≤ 2 / 3 + 13 / 12 * 2 ^ (-24 : ℤ) := by
    have := abs_cubic_real_le (real_f32 v)
    have := abs_sub_abs_le_abs_sub (real_f32 (cubicOut_f32 v)) (cubic_real (real_f32 v))
    linarith
  -- Below 1/2 there is nothing to show; from there on the values are whole multiples of `2^-24`.
  by_cases hh : |real_f32 (cubicOut_f32 v)| < 1 / 2
  · rw [real_f32_two_thirds_eq]
    norm_num at hh ⊢
    linarith
  · obtain ⟨k, hk⟩ := exists_int_mul_of_genericFormat FloatFormat.binary32 _ (-1)
      (genericFormat_real_f32 _ hf) (by norm_num at hh ⊢; exact hh)
    rw [fracWidth_f32, show (-1 : ℤ) - ((23 : ℕ) : ℤ) = -24 by norm_num] at hk
    have hU : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
    have hk' : |real_f32 (cubicOut_f32 v)| = (|k| : ℤ) * 2 ^ (-24 : ℤ) := by
      rw [hk, abs_mul, abs_of_pos hU, Int.cast_abs]
    have h3 := real_f32_two_thirds_eq
    rw [real_f32_two_thirds] at h3 ⊢
    rw [hk'] at hb ⊢
    have hlt : ((|k| : ℤ) : ℝ) < (11184812 : ℤ) := by
      push_cast
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.mp hc) hU.le
      push_cast at this hb
      linarith
    have hle : |k| ≤ 11184811 := by have := Int.cast_lt.mp hlt; omega
    have : ((|k| : ℤ) : ℝ) ≤ 11184811 := by exact_mod_cast hle
    exact mul_le_mul_of_nonneg_right this hU.le

/-- For a NaN `v` the cubic is NaN. -/
private theorem cubic_f32_unpack_of_nan (v : Float32) (h : v.toModel.unpack = .notANumber) :
    (cubicOut_f32 v).toModel.unpack = .notANumber := by
  have h1 : ¬ v ≤ neg_one_f32 := by
    rw [le_iff_unpack_f32, h]; simp [UnpackedFloat.le, UnpackedFloat.compare]
  have h2 : ¬ one_f32 ≤ v := by rw [le_iff_unpack_f32, h, unpack_one_f32]; decide
  unfold cubicOut_f32
  rw [ite_eq_right h1, ite_eq_right h2]
  change (Float32.Model.pack (UnpackedFloat.sub _ v.toModel.unpack _)).unpack = _
  rw [h, unpack_pack_f32]
  simp [UnpackedFloat.sub]

/-- **The computed cubic is odd, f32**: the cubic of `-v` is minus the cubic of `v`, bit for bit,
for every `v` except the two zeros. (The hypothesis says: if `v` is finite, its value is not 0.
Infinities and NaN are allowed.) -/
theorem cubic_f32_neg (v : Float32) (h0 : v.isFinite = true → real_f32 v ≠ 0) :
    cubicOut_f32 (-v) = -cubicOut_f32 v := by
  by_cases h1 : v ≤ neg_one_f32
  · rw [cubic_f32_of_le_neg_one v h1, cubic_f32_of_one_le _ ((one_le_neg_f32 v).mpr h1),
      neg_neg_f32]
  by_cases h2 : one_f32 ≤ v
  · rw [cubic_f32_of_one_le v h2, cubic_f32_of_le_neg_one _ ((neg_le_neg_one_f32 v).mpr h2)]
  by_cases hv : v.isFinite = true
  · have a1 : -1 < real_f32 v := not_le.mp (fun h => h1 ((le_neg_one_iff_real_f32 v hv).mpr h))
    have a2 : real_f32 v < 1 := not_le.mp (fun h => h2 ((one_le_iff_real_f32 v hv).mpr h))
    have hr := real_neg_f32 v hv
    obtain ⟨hf, he⟩ := cubic_f32_mid v hv a1 a2
    obtain ⟨-, he'⟩ := cubic_f32_mid (-v) (isFinite_neg_f32 v hv) (by linarith) (by linarith)
    have hne := cubicRound_ne_zero FloatFormat.binary32 (real_f32 v) (genericFormat_real_f32 v hv)
      (by rw [fracWidth_f32]; norm_num) (abs_le.mpr ⟨a1.le, a2.le⟩) (h0 hv)
    rw [hr, cubicRound_neg] at he'
    apply eq_of_real_f32_eq
    · rw [he', real_neg_f32 _ hf, he]
    · rw [he']; exact neg_ne_zero.mpr hne
  · have hn : v.toModel.unpack = .notANumber := by
      cases hu : v.toModel.unpack with
      | notANumber => rfl
      | infinity s =>
        rcases le_or_le_of_not_finite_f32 v (by simpa using hv)
          (by simp [Float32.isNaN, Float32.Model.isNaN, hu, UnpackedFloat.isNaN]) with h | h
        · exact absurd h h1
        · exact absurd h h2
      | zero s => simp [Float32.isFinite, Float32.Model.isFinite, hu, UnpackedFloat.isFinite] at hv
      | finite s m e hm =>
        simp [Float32.isFinite, Float32.Model.isFinite, hu, UnpackedFloat.isFinite] at hv
    apply eq_of_unpack_eq_f32
    rw [unpack_neg_f32, cubic_f32_unpack_of_nan v hn,
      cubic_f32_unpack_of_nan (-v) (by rw [unpack_neg_f32, hn]; rfl)]
    rfl

/-- The cubic of `+0` is `+0`. -/
theorem cubic_f32_zero : cubicOut_f32 zero_f32 = zero_f32 := by
  apply eq_of_toBits_eq_f32
  decide +kernel

/-- The cubic of `-0` is `+0`. -/
theorem cubic_f32_negZero : cubicOut_f32 (-zero_f32) = zero_f32 := by
  apply eq_of_toBits_eq_f32
  decide +kernel

/-! ## The algebraic curve -/

/-- Dividing a negated binary32 number negates the quotient, bit for bit. -/
theorem neg_div_f32 (x y : Float32) : -x / y = -(x / y) := by
  apply eq_of_unpack_eq_f32
  change (Float32.Model.pack (UnpackedFloat.div _ (-x).toModel.unpack y.toModel.unpack)).unpack = _
  rw [unpack_neg_f32, unpack_neg_f32, unpacked_neg_div, unpack_pack_f32, unpack_pack_neg,
    ← unpack_pack_f32]
  rfl

/-- When `1 + v·v` is `+∞`, `-v` is above 0 exactly when `v` is not. -/
theorem zero_lt_neg_iff_of_sq_f32 (v : Float32)
    (h : (one_f32 + v * v == Aeneas.Std.core.f32.F32.INFINITY) = true) :
    zero_f32 < -v ↔ ¬ zero_f32 < v := by
  have e : zero_f32 = (0 : Float32) := rfl
  rw [e, delay.zero_lt_f32_iff, delay.zero_lt_f32_iff, unpack_neg_f32]
  cases hu : v.toModel.unpack with
  | notANumber =>
    exfalso
    have h1 : (v * v).toModel.unpack = .notANumber := by
      change (Float32.Model.pack (UnpackedFloat.mul _ v.toModel.unpack v.toModel.unpack)).unpack = _
      rw [hu, unpack_pack_f32]; simp [UnpackedFloat.mul]
    have h2 : (one_f32 + v * v).toModel.unpack = .notANumber := by
      change (Float32.Model.pack (UnpackedFloat.add _ one_f32.toModel.unpack
        (v * v).toModel.unpack)).unpack = _
      rw [h1, unpack_one_f32, unpack_pack_f32]; simp [UnpackedFloat.add]
    change (UnpackedFloat.beq (one_f32 + v * v).toModel.unpack _) = true at h
    rw [h2] at h
    simp [UnpackedFloat.beq, UnpackedFloat.compare] at h
  | zero s =>
    exfalso
    have hz : v = zero_f32 ∨ v = -zero_f32 := by
      cases s
      · exact Or.inr (eq_of_unpack_eq_f32 _ _ (by rw [hu]; rfl))
      · exact Or.inl (eq_of_unpack_eq_f32 _ _ (by rw [hu]; rfl))
    rcases hz with rfl | rfl <;> revert h <;> decide +kernel
  | infinity s =>
    cases s
    · exact iff_of_true (Or.inr rfl) (by rintro (⟨_, _, _, h⟩ | h) <;> cases h)
    · exact iff_of_false (by rintro (⟨_, _, _, h⟩ | h) <;> cases h) (not_not.mpr (Or.inr rfl))
  | finite s m e hm =>
    cases s
    · exact iff_of_true (Or.inl ⟨m, e, hm, rfl⟩) (by rintro (⟨_, _, _, h⟩ | h) <;> cases h)
    · exact iff_of_false (by rintro (⟨_, _, _, h⟩ | h) <;> cases h)
        (not_not.mpr (Or.inl ⟨m, e, hm, rfl⟩))

/-- **The computed algebraic curve is odd, f32**: its value at `-v` is minus its value at `v`, bit
for bit, for every `v`. -/
theorem algebraic_f32_neg (v : Float32) : algebraicOut_f32 (-v) = -algebraicOut_f32 v := by
  unfold algebraicOut_f32
  rw [special.neg_mul_neg_f32]
  by_cases h : (one_f32 + v * v == Aeneas.Std.core.f32.F32.INFINITY) = true
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases h0 : zero_f32 < v
    · rw [ite_eq_right (by rw [zero_lt_neg_iff_of_sq_f32 v h]; exact not_not.mpr h0),
        ite_eq_left h0, neg_one_f32_eq]
    · rw [ite_eq_left ((zero_lt_neg_iff_of_sq_f32 v h).mpr h0), ite_eq_right h0, neg_one_f32_eq,
        neg_neg_f32]
  · rw [ite_eq_right h, ite_eq_right h, neg_div_f32]

end conjure_dsp_lib.clip

end
