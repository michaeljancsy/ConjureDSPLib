module

public import ConjureDSPLib.Clip.SpecF64
public import ConjureDSPLib.MidSide.BridgeF64
public import ConjureDSPLib.Special.BesselF64
public import ConjureDSPLib.Delay.InterpInputF64

/-!
# The soft clippers in f64: limits, accuracy and symmetry

About `cubicOut_f64` and `algebraicOut_f64` (`SpecF64.lean`), which the Rust functions compute
exactly. This file proves:

1. `cubic_f64_of_one_le`, `cubic_f64_of_le_neg_one`: the cubic is exactly `2.0 / 3.0` for `v ≥ 1`
   and exactly `-(2.0 / 3.0)` for `v ≤ -1`, infinities included.
2. `cubic_f64_error`: for every finite `v`, the cubic is finite and within `(13/12)·2^-53` of the
   exact cubic (`cubic_real`) of `v`'s value.
3. `abs_cubic_f64_le`: for every `v` that is not NaN, the cubic is finite and at most the computed
   quotient `2.0 / 3.0` in size.
4. `cubic_f64_neg`: the cubic of `-v` is minus the cubic of `v`, bit for bit, for every `v` except
   the two zeros; `cubic_f64_zero`, `cubic_f64_negZero`: both zeros give `+0`.
   `algebraic_f64_neg`: the algebraic curve of `-v` is minus that of `v`, bit for bit, for every
   `v`.

Lean's float model has a single NaN, so for a NaN `v` 4 says only that both sides are NaN.
-/

@[expose] public section

open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open Float.Model (UnpackedFloat)
open conjure_dsp_lib.complex (one_f64 zero_f64 eq_of_unpack_eq_f64 unpack_neg_f64 neg_neg_f64
  unpack_one_f64 unpack_zero_f64 one_isFinite_f64 real_f64_one real_f64_zero)
open conjure_dsp_lib.mid_side (genericFormat_real_f64 fracWidth_f64 minSubnormalExponent_f64
  eq_of_real_f64_eq two_le_maxFinite_f64)

namespace conjure_dsp_lib.clip

/-! ## The constants -/

/-- Two binary64 numbers with the same bits are the same number. -/
theorem eq_of_toBits_eq_f64 (x y : Float) (h : x.toBits = y.toBits) : x = y := by
  rcases x with ⟨⟨a, ha⟩⟩
  rcases y with ⟨⟨b, hb⟩⟩
  cases h
  rfl

/-- The divisor 3 is finite. -/
theorem three_isFinite_f64 : (Float.ofBits 0x4008000000000000).isFinite = true := by decide

/-- The divisor 3 has the value 3. -/
theorem real_f64_three : real_f64 (Float.ofBits 0x4008000000000000) = 3 := by
  have h : Model.toDyadic? (toModel (ofFloat (Float.ofBits 0x4008000000000000) : Binary64)) =
      some ⟨false, 3 * 2 ^ 51, -51⟩ := by decide
  unfold real_f64 toReal
  rw [Model.toReal_eq, h]
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  norm_num

/-- `2.0 / 3.0` is the binary64 number with bits `0x3FE5555555555555`. -/
theorem two_thirds_f64_eq : two_thirds_f64 = Float.ofBits 0x3FE5555555555555 := by
  apply eq_of_toBits_eq_f64
  decide +kernel

/-- `2.0 / 3.0` is finite. -/
theorem two_thirds_isFinite_f64 : two_thirds_f64.isFinite = true := by
  rw [two_thirds_f64_eq]; decide

/-- `2.0 / 3.0` has the value `6004799503160661·2^-53`. -/
theorem real_f64_two_thirds : real_f64 two_thirds_f64 = 6004799503160661 * 2 ^ (-53 : ℤ) := by
  have h : Model.toDyadic? (toModel (ofFloat (Float.ofBits 0x3FE5555555555555) : Binary64)) =
      some ⟨false, 6004799503160661, -53⟩ := by decide
  rw [two_thirds_f64_eq]
  unfold real_f64 toReal
  rw [Model.toReal_eq, h]
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]

/-- `2.0 / 3.0` is `2/3 - 2^-53/3`. -/
theorem real_f64_two_thirds_eq : real_f64 two_thirds_f64 = 2 / 3 - 2 ^ (-53 : ℤ) / 3 := by
  rw [real_f64_two_thirds]; norm_num

/-- `2.0 / 3.0` is not negative. -/
theorem two_thirds_nonneg_f64 : 0 ≤ real_f64 two_thirds_f64 := by
  rw [real_f64_two_thirds]; positivity

/-- For a finite `y`, the limited number is finite with exactly the limited value. -/
theorem cubicLimit_f64_real (y : Float) (hy : y.isFinite = true) :
    (cubicLimit_f64 y).isFinite = true ∧ real_f64 (cubicLimit_f64 y) =
      max (-real_f64 two_thirds_f64) (min (real_f64 two_thirds_f64) (real_f64 y)) := by
  have hT := two_thirds_isFinite_f64
  have hT' := isFinite_neg_f64 _ hT
  have h0 := two_thirds_nonneg_f64
  unfold cubicLimit_f64
  simp only [special.lt_iff_real_f64 _ _ hT hy, special.lt_iff_real_f64 _ _ hy hT',
    real_neg_f64 _ hT]
  split_ifs with h1 h2
  · exact ⟨hT, by rw [min_eq_left h1.le, max_eq_right (by linarith)]⟩
  · exact ⟨hT', by rw [real_neg_f64 _ hT, min_eq_right (by linarith), max_eq_left h2.le]⟩
  · exact ⟨hy, by rw [min_eq_right (not_lt.mp h1), max_eq_right (not_lt.mp h2)]⟩

/-- The constant -1 is minus the constant 1. -/
theorem neg_one_f64_eq : neg_one_f64 = -one_f64 := by
  apply eq_of_toBits_eq_f64
  decide +kernel

/-! ## Comparing with ±1 -/

/-- `≤` on binary64 numbers is Lean's IEEE comparison of the unpacked values. -/
theorem le_iff_unpack_f64 (x y : Float) :
    x ≤ y ↔ x.toModel.unpack.le y.toModel.unpack = true := by
  change decide (x.toModel.unpack.le y.toModel.unpack = true) = true ↔ _
  rw [decide_eq_true_iff]

/-- `-v ≤ -1` exactly when `1 ≤ v`. -/
theorem neg_le_neg_one_f64 (v : Float) : -v ≤ neg_one_f64 ↔ one_f64 ≤ v := by
  rw [neg_one_f64_eq, le_iff_unpack_f64, le_iff_unpack_f64, unpack_neg_f64, unpack_neg_f64,
    unpacked_le_neg_neg]

/-- `1 ≤ -v` exactly when `v ≤ -1`. -/
theorem one_le_neg_f64 (v : Float) : one_f64 ≤ -v ↔ v ≤ neg_one_f64 := by
  rw [← neg_le_neg_one_f64, neg_neg_f64]

/-- For a finite `v`, `1 ≤ v` exactly when its value is at least 1. -/
theorem one_le_iff_real_f64 (v : Float) (hv : v.isFinite = true) :
    one_f64 ≤ v ↔ 1 ≤ real_f64 v := by
  rcases le_total 0 (real_f64 v) with h | h
  · rw [special.le_iff_real_f64 one_f64 v one_isFinite_f64 hv (by rw [real_f64_one]; norm_num) h,
      real_f64_one]
  · refine iff_of_false (fun hle => ?_) (by linarith)
    rw [real_f64_eq_unpack] at h
    rw [le_iff_unpack_f64, unpack_one_f64] at hle
    cases hu : v.toModel.unpack with
    | notANumber => rw [hu] at hle; exact absurd hle (by decide)
    | infinity s => simp [Float.isFinite, Float.Model.isFinite, hu, UnpackedFloat.isFinite] at hv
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
theorem le_neg_one_iff_real_f64 (v : Float) (hv : v.isFinite = true) :
    v ≤ neg_one_f64 ↔ real_f64 v ≤ -1 := by
  rw [← one_le_neg_f64, one_le_iff_real_f64 _ (isFinite_neg_f64 v hv), real_neg_f64 v hv]
  exact le_neg

/-- A number that is not finite and not NaN is at most -1 or at least 1. -/
theorem le_or_le_of_not_finite_f64 (v : Float) (hv : v.isFinite = false) (hn : v.isNaN = false) :
    v ≤ neg_one_f64 ∨ one_f64 ≤ v := by
  rw [← one_le_neg_f64, le_iff_unpack_f64, le_iff_unpack_f64, unpack_neg_f64, unpack_one_f64]
  cases hu : v.toModel.unpack with
  | notANumber => simp [Float.isNaN, Float.Model.isNaN, hu, UnpackedFloat.isNaN] at hn
  | infinity s => cases s <;> decide
  | zero s => simp [Float.isFinite, Float.Model.isFinite, hu, UnpackedFloat.isFinite] at hv
  | finite s m e hm => simp [Float.isFinite, Float.Model.isFinite, hu, UnpackedFloat.isFinite] at hv

/-- No number is both at least 1 and at most -1. -/
theorem not_le_neg_one_of_one_le_f64 (v : Float) (h : one_f64 ≤ v) : ¬ v ≤ neg_one_f64 := by
  rw [← one_le_neg_f64, le_iff_unpack_f64, unpack_neg_f64]
  rw [le_iff_unpack_f64] at h
  rw [unpack_one_f64] at h ⊢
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
theorem cubic_f64_of_one_le (v : Float) (h : one_f64 ≤ v) : cubicOut_f64 v = two_thirds_f64 := by
  unfold cubicOut_f64
  rw [ite_eq_right (not_le_neg_one_of_one_le_f64 v h), ite_eq_left h]

/-- **At and below -1** the cubic is exactly `-(2.0 / 3.0)`, `-∞` included. -/
theorem cubic_f64_of_le_neg_one (v : Float) (h : v ≤ neg_one_f64) :
    cubicOut_f64 v = -two_thirds_f64 := by
  unfold cubicOut_f64
  rw [ite_eq_left h]

/-- Between -1 and 1 the cubic is finite, and its value is the exact cubic with each operation
rounded, limited to `2.0 / 3.0` in size. -/
theorem cubic_f64_mid (v : Float) (hv : v.isFinite = true) (h1 : -1 < real_f64 v)
    (h2 : real_f64 v < 1) :
    (cubicOut_f64 v).isFinite = true ∧
      real_f64 (cubicOut_f64 v) = max (-real_f64 two_thirds_f64) (min (real_f64 two_thirds_f64)
        (cubicRound FloatFormat.binary64 (real_f64 v))) := by
  have ha : |real_f64 v| ≤ 1 := abs_le.mpr ⟨h1.le, h2.le⟩
  have h2M := two_le_maxFinite_f64
  have hM : (1 : ℝ) ≤ maxFinite_f64 := one_le_two.trans h2M
  have hmul : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b h h' => by
    rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
  have fs := isFinite_mul_f64 v v hv hv ((hmul _ _ ha ha).trans hM)
  have rs := real_mul_f64 v v hv hv fs
  have hs1 : |real_f64 (v * v)| ≤ 1 := by rw [rs]; exact abs_roundAt_le_one _ _ (hmul _ _ ha ha)
  have ft := isFinite_mul_f64 (v * v) v fs hv ((hmul _ _ hs1 ha).trans hM)
  have rt := real_mul_f64 (v * v) v fs hv ft
  have at' : |real_f64 (v * v * v)| ≤ 1 := by
    rw [rt]; exact abs_roundAt_le_one _ _ (hmul _ _ hs1 ha)
  have a3 : |real_f64 (v * v * v) / 3| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
  have fd := isFinite_div_f64 (v * v * v) _ ft three_isFinite_f64
    (by rw [real_f64_three]; norm_num) (by rw [real_f64_three]; exact a3.trans hM)
  have rd := real_div_f64 (v * v * v) _ ft three_isFinite_f64 fd
  rw [real_f64_three] at rd
  have ad : |real_f64 (v * v * v / Float.ofBits 0x4008000000000000)| ≤ 1 := by
    rw [rd]; exact abs_roundAt_le_one _ _ a3
  have fy := isFinite_sub_f64 v _ hv fd (((abs_sub _ _).trans (by linarith)).trans h2M)
  have ry := real_sub_f64 v _ hv fd fy
  have e : cubicOut_f64 v = cubicLimit_f64 (v - v * v * v / Float.ofBits 0x4008000000000000) := by
    unfold cubicOut_f64
    rw [ite_eq_right (by rw [le_neg_one_iff_real_f64 v hv]; linarith),
      ite_eq_right (by rw [one_le_iff_real_f64 v hv]; linarith)]
  obtain ⟨fl, rl⟩ := cubicLimit_f64_real _ fy
  rw [e]
  exact ⟨fl, by rw [rl, ry, rd, rt, rs]; rfl⟩

/-- Limiting `y` to `[-T, T]` keeps it within `B` of an `f` of size at most `T + B`. -/
private theorem abs_limit_sub_le {y f T B : ℝ} (hT : 0 ≤ T) (h : |y - f| ≤ B) (hf : |f| ≤ T + B) :
    |max (-T) (min T y) - f| ≤ B := by
  rw [abs_le] at *
  rcases le_total y T with a | a
  · rw [min_eq_right a]
    rcases le_total (-T) y with b | b
    · rw [max_eq_right b]; exact h
    · rw [max_eq_left b]; constructor <;> linarith
  · rw [min_eq_left a, max_eq_right (by linarith)]; constructor <;> linarith

/-- Limiting `-y` to `[-T, T]` gives minus the limited `y`. -/
private theorem limit_neg {y T : ℝ} (hT : 0 ≤ T) :
    max (-T) (min T (-y)) = -max (-T) (min T y) := by
  rcases le_total y T with a | a
  · rw [min_eq_right a]
    rcases le_total (-T) y with b | b
    · rw [max_eq_right b, min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [max_eq_left b, min_eq_left (by linarith), max_eq_right (by linarith), neg_neg]
  · rw [min_eq_left a, max_eq_right (by linarith : -T ≤ T), min_eq_right (by linarith),
      max_eq_left (by linarith)]

/-- **The computed cubic's accuracy, f64.** For every finite `v` the result is finite and within
`(13/12)·2^-53` of the exact cubic of `v`'s value. -/
theorem cubic_f64_error (v : Float) (hv : v.isFinite = true) :
    (cubicOut_f64 v).isFinite = true ∧
      |real_f64 (cubicOut_f64 v) - cubic_real (real_f64 v)| ≤ 13 / 12 * 2 ^ (-53 : ℤ) := by
  by_cases h1 : real_f64 v ≤ -1
  · rw [cubic_f64_of_le_neg_one v ((le_neg_one_iff_real_f64 v hv).mpr h1),
      real_neg_f64 _ two_thirds_isFinite_f64, real_f64_two_thirds_eq, cubic_real, ite_eq_left h1]
    exact ⟨isFinite_neg_f64 _ two_thirds_isFinite_f64, by rw [abs_le]; norm_num⟩
  · by_cases h2 : 1 ≤ real_f64 v
    · rw [cubic_f64_of_one_le v ((one_le_iff_real_f64 v hv).mpr h2), real_f64_two_thirds_eq,
        cubic_real, ite_eq_right h1, ite_eq_left h2]
      exact ⟨two_thirds_isFinite_f64, by rw [abs_le]; norm_num⟩
    · have ha : |real_f64 v| ≤ 1 := abs_le.mpr ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩
      obtain ⟨hf, hr⟩ := cubic_f64_mid v hv (not_le.mp h1) (not_le.mp h2)
      refine ⟨hf, ?_⟩
      have := cubicRound_error FloatFormat.binary64 (real_f64 v)
        (by rw [fracWidth_f64, minSubnormalExponent_f64]; norm_num) (genericFormat_real_f64 v hv) ha
      rw [fracWidth_f64] at this
      rw [hr, cubic_real_of_abs_le _ ha]
      have hf2 := cubic_real_of_abs_le _ ha ▸ abs_cubic_real_le (real_f64 v)
      -- Limiting moves the result towards the exact cubic, which is at most 2/3 in size.
      refine abs_limit_sub_le two_thirds_nonneg_f64 (by norm_num at this ⊢; exact this) ?_
      refine hf2.trans ?_
      rw [real_f64_two_thirds_eq]; norm_num

/-- **The computed cubic's limit, f64.** For every `v` that is not NaN the result is finite and at
most the computed quotient `2.0 / 3.0` in size. -/
theorem abs_cubic_f64_le (v : Float) (hn : v.isNaN = false) :
    (cubicOut_f64 v).isFinite = true ∧ |real_f64 (cubicOut_f64 v)| ≤ real_f64 two_thirds_f64 := by
  have hT : |real_f64 two_thirds_f64| ≤ real_f64 two_thirds_f64 := by
    rw [abs_of_nonneg two_thirds_nonneg_f64]
  by_cases h1 : v ≤ neg_one_f64
  · rw [cubic_f64_of_le_neg_one v h1, real_neg_f64 _ two_thirds_isFinite_f64, abs_neg]
    exact ⟨isFinite_neg_f64 _ two_thirds_isFinite_f64, hT⟩
  by_cases h2 : one_f64 ≤ v
  · rw [cubic_f64_of_one_le v h2]
    exact ⟨two_thirds_isFinite_f64, hT⟩
  have hv : v.isFinite = true := by
    by_contra hf
    rcases le_or_le_of_not_finite_f64 v (by simpa using hf) hn with h | h
    · exact h1 h
    · exact h2 h
  obtain ⟨hf, hr⟩ := cubic_f64_mid v hv
    (not_le.mp (fun h => h1 ((le_neg_one_iff_real_f64 v hv).mpr h)))
    (not_le.mp (fun h => h2 ((one_le_iff_real_f64 v hv).mpr h)))
  have := two_thirds_nonneg_f64
  rw [hr]
  exact ⟨hf, abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩

/-- For a NaN `v` the cubic is NaN. -/
private theorem cubic_f64_unpack_of_nan (v : Float) (h : v.toModel.unpack = .notANumber) :
    (cubicOut_f64 v).toModel.unpack = .notANumber := by
  have h1 : ¬ v ≤ neg_one_f64 := by
    rw [le_iff_unpack_f64, h]; simp [UnpackedFloat.le, UnpackedFloat.compare]
  have h2 : ¬ one_f64 ≤ v := by rw [le_iff_unpack_f64, h, unpack_one_f64]; decide
  unfold cubicOut_f64
  rw [ite_eq_right h1, ite_eq_right h2]
  have hy : (v - v * v * v / Float.ofBits 0x4008000000000000).toModel.unpack = .notANumber := by
    change (Float.Model.pack (UnpackedFloat.sub _ v.toModel.unpack _)).unpack = _
    rw [h, unpack_pack_f64]
    simp [UnpackedFloat.sub]
  change (cubicLimit_f64 (v - v * v * v / Float.ofBits 0x4008000000000000)).toModel.unpack = _
  have hlt : ∀ x y : Float, x < y → x.toModel.unpack.lt y.toModel.unpack = true := fun x y h =>
    of_decide_eq_true h
  unfold cubicLimit_f64
  rw [ite_eq_right (fun h => by
      have := hlt _ _ h; rw [hy, two_thirds_f64_eq] at this; revert this; decide),
    ite_eq_right (fun h => by
      have := hlt _ _ h; rw [hy] at this; simp [UnpackedFloat.lt, UnpackedFloat.compare] at this)]
  exact hy

/-- **The computed cubic is odd, f64**: the cubic of `-v` is minus the cubic of `v`, bit for bit,
for every `v` except the two zeros. (The hypothesis says: if `v` is finite, its value is not 0.
Infinities and NaN are allowed.) -/
theorem cubic_f64_neg (v : Float) (h0 : v.isFinite = true → real_f64 v ≠ 0) :
    cubicOut_f64 (-v) = -cubicOut_f64 v := by
  by_cases h1 : v ≤ neg_one_f64
  · rw [cubic_f64_of_le_neg_one v h1, cubic_f64_of_one_le _ ((one_le_neg_f64 v).mpr h1),
      neg_neg_f64]
  by_cases h2 : one_f64 ≤ v
  · rw [cubic_f64_of_one_le v h2, cubic_f64_of_le_neg_one _ ((neg_le_neg_one_f64 v).mpr h2)]
  by_cases hv : v.isFinite = true
  · have a1 : -1 < real_f64 v := not_le.mp (fun h => h1 ((le_neg_one_iff_real_f64 v hv).mpr h))
    have a2 : real_f64 v < 1 := not_le.mp (fun h => h2 ((one_le_iff_real_f64 v hv).mpr h))
    have hr := real_neg_f64 v hv
    obtain ⟨hf, he⟩ := cubic_f64_mid v hv a1 a2
    obtain ⟨-, he'⟩ := cubic_f64_mid (-v) (isFinite_neg_f64 v hv) (by linarith) (by linarith)
    have hne := cubicRound_ne_zero FloatFormat.binary64 (real_f64 v) (genericFormat_real_f64 v hv)
      (by rw [fracWidth_f64]; norm_num) (abs_le.mpr ⟨a1.le, a2.le⟩) (h0 hv)
    have hT : 0 < real_f64 two_thirds_f64 := by rw [real_f64_two_thirds]; positivity
    have hlim : max (-real_f64 two_thirds_f64) (min (real_f64 two_thirds_f64)
        (-cubicRound FloatFormat.binary64 (real_f64 v))) = -real_f64 (cubicOut_f64 v) := by
      rw [he, limit_neg hT.le]
    have hne' : real_f64 (cubicOut_f64 v) ≠ 0 := by
      rw [he]
      rcases lt_or_gt_of_ne hne with h | h
      · exact (max_lt (by linarith) ((min_le_right _ _).trans_lt h)).ne
      · exact (lt_max_of_lt_right (lt_min hT h)).ne'
    rw [hr, cubicRound_neg, hlim] at he'
    apply eq_of_real_f64_eq
    · rw [he', real_neg_f64 _ hf]
    · rw [he']; exact neg_ne_zero.mpr hne'
  · have hn : v.toModel.unpack = .notANumber := by
      cases hu : v.toModel.unpack with
      | notANumber => rfl
      | infinity s =>
        rcases le_or_le_of_not_finite_f64 v (by simpa using hv)
          (by simp [Float.isNaN, Float.Model.isNaN, hu, UnpackedFloat.isNaN]) with h | h
        · exact absurd h h1
        · exact absurd h h2
      | zero s => simp [Float.isFinite, Float.Model.isFinite, hu, UnpackedFloat.isFinite] at hv
      | finite s m e hm =>
        simp [Float.isFinite, Float.Model.isFinite, hu, UnpackedFloat.isFinite] at hv
    apply eq_of_unpack_eq_f64
    rw [unpack_neg_f64, cubic_f64_unpack_of_nan v hn,
      cubic_f64_unpack_of_nan (-v) (by rw [unpack_neg_f64, hn]; rfl)]
    rfl

/-- The cubic of `+0` is `+0`. -/
theorem cubic_f64_zero : cubicOut_f64 zero_f64 = zero_f64 := by
  apply eq_of_toBits_eq_f64
  decide +kernel

/-- The cubic of `-0` is `+0`. -/
theorem cubic_f64_negZero : cubicOut_f64 (-zero_f64) = zero_f64 := by
  apply eq_of_toBits_eq_f64
  decide +kernel

/-! ## The algebraic curve -/

/-- Dividing a negated binary64 number negates the quotient, bit for bit. -/
theorem neg_div_f64 (x y : Float) : -x / y = -(x / y) := by
  apply eq_of_unpack_eq_f64
  change (Float.Model.pack (UnpackedFloat.div _ (-x).toModel.unpack y.toModel.unpack)).unpack = _
  rw [unpack_neg_f64, unpack_neg_f64, unpacked_neg_div, unpack_pack_f64, unpack_pack_neg,
    ← unpack_pack_f64]
  rfl

/-- When `1 + v·v` is `+∞`, `-v` is above 0 exactly when `v` is not. -/
theorem zero_lt_neg_iff_of_sq_f64 (v : Float)
    (h : (one_f64 + v * v == Aeneas.Std.core.f64.F64.INFINITY) = true) :
    zero_f64 < -v ↔ ¬ zero_f64 < v := by
  have e : zero_f64 = (0 : Float) := rfl
  rw [e, delay.zero_lt_f64_iff, delay.zero_lt_f64_iff, unpack_neg_f64]
  cases hu : v.toModel.unpack with
  | notANumber =>
    exfalso
    have h1 : (v * v).toModel.unpack = .notANumber := by
      change (Float.Model.pack (UnpackedFloat.mul _ v.toModel.unpack v.toModel.unpack)).unpack = _
      rw [hu, unpack_pack_f64]; simp [UnpackedFloat.mul]
    have h2 : (one_f64 + v * v).toModel.unpack = .notANumber := by
      change (Float.Model.pack (UnpackedFloat.add _ one_f64.toModel.unpack
        (v * v).toModel.unpack)).unpack = _
      rw [h1, unpack_one_f64, unpack_pack_f64]; simp [UnpackedFloat.add]
    change (UnpackedFloat.beq (one_f64 + v * v).toModel.unpack _) = true at h
    rw [h2] at h
    simp [UnpackedFloat.beq, UnpackedFloat.compare] at h
  | zero s =>
    exfalso
    have hz : v = zero_f64 ∨ v = -zero_f64 := by
      cases s
      · exact Or.inr (eq_of_unpack_eq_f64 _ _ (by rw [hu]; rfl))
      · exact Or.inl (eq_of_unpack_eq_f64 _ _ (by rw [hu]; rfl))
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

/-- **The computed algebraic curve is odd, f64**: its value at `-v` is minus its value at `v`, bit
for bit, for every `v`. -/
theorem algebraic_f64_neg (v : Float) : algebraicOut_f64 (-v) = -algebraicOut_f64 v := by
  unfold algebraicOut_f64
  rw [special.neg_mul_neg_f64]
  by_cases h : (one_f64 + v * v == Aeneas.Std.core.f64.F64.INFINITY) = true
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases h0 : zero_f64 < v
    · rw [ite_eq_right (by rw [zero_lt_neg_iff_of_sq_f64 v h]; exact not_not.mpr h0),
        ite_eq_left h0, neg_one_f64_eq]
    · rw [ite_eq_left ((zero_lt_neg_iff_of_sq_f64 v h).mpr h0), ite_eq_right h0, neg_one_f64_eq,
        neg_neg_f64]
  · rw [ite_eq_right h, ite_eq_right h, neg_div_f64]

end conjure_dsp_lib.clip

end
