module

public import ConjureDSPLib.OutputStage.SpecF32
public import ConjureDSPLib.OutputStage.Exact
public import ConjureDSPLib.Smoother.BridgeF32
public import ConjureDSPLib.FmaFacts

/-!
# The output stage in f32: exact values of the gains

About `panGains_f32` and `process_f32` of `SpecF32.lean`. This file proves:

1. `clampPan_f32_real`: for a finite `p`, the clamped position is finite with exactly the clamped
   value; `clampPan_f32_of_one_le`, `clampPan_f32_of_le_neg_one`: it is `1` for `p ≥ 1` and `-1` for
   `p ≤ -1`, infinities included.
2. The balance gains: exactly `(1, 1)` at `±0` (`balance_f32_center`) and for a NaN
   (`balance_f32_nan`), `(0, 1)` for `p ≥ 1` (`balance_f32_right`), `(1, 0)` for `p ≤ -1`
   (`balance_f32_left`); in `[0, 1]` for every `p` that is not NaN (`balance_f32_range`);
   monotone in `p` (`balance_f32_mono`); and with no rounding for `1/2 ≤ |p| ≤ 1`
   (`balance_f32_exact_right`, `balance_f32_exact_left`).
3. The constant-power gains at the ends: `constantPower_f32_left`, `constantPower_f32_right`.
4. `process_f32_polarity`, `process_f32_transparent`: at rest, with gain `1` and a balance position
   of `±0`, a channel of polarity `1` comes out unchanged and one of polarity `-1` negated.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open Float.Model (UnpackedFloat)
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.complex (one_f32 zero_f32 one_mul_f32 unpack_neg_f32 one_isFinite_f32
  zero_isFinite_f32 real_f32_one real_f32_zero unpack_one_f32 unpack_zero_f32)
open conjure_dsp_lib.prototype (negOne_f32 real_f32_negOne)

namespace conjure_dsp_lib.output_stage

/-! ## Comparisons -/

/-- `<` on binary32 numbers is Lean's IEEE comparison of the unpacked values. -/
theorem lt_iff_unpack_f32 (x y : Float32) :
    x < y ↔ x.toModel.unpack.lt y.toModel.unpack = true := by
  change decide (x.toModel.unpack.lt y.toModel.unpack = true) = true ↔ _
  rw [decide_eq_true_iff]

/-- `≤` on binary32 numbers is Lean's IEEE comparison of the unpacked values. -/
theorem le_iff_unpack_f32 (x y : Float32) :
    x ≤ y ↔ x.toModel.unpack.le y.toModel.unpack = true := by
  change decide (x.toModel.unpack.le y.toModel.unpack = true) = true ↔ _
  rw [decide_eq_true_iff]

/-- For finite binary32 numbers, `<` is the order of their values. -/
theorem lt_iff_real_f32 (x y : Float32) (hx : x.isFinite = true) (hy : y.isFinite = true) :
    x < y ↔ real_f32 x < real_f32 y := by
  rw [lt_iff_unpack_f32, real_f32_eq_unpack, real_f32_eq_unpack]
  exact unpacked_lt_iff_real _ _ _ _
    (special.unpack_canonical Float.Model.Format.binary32 x.toModel.toBits.toBitVec hx)
    (special.unpack_canonical Float.Model.Format.binary32 y.toModel.toBits.toBitVec hy)

/-- For finite binary32 numbers, `≤` is the order of their values. -/
theorem le_iff_real_f32 (x y : Float32) (hx : x.isFinite = true) (hy : y.isFinite = true) :
    x ≤ y ↔ real_f32 x ≤ real_f32 y := by
  rw [le_iff_unpack_f32, real_f32_eq_unpack, real_f32_eq_unpack]
  exact unpacked_le_iff_real _ _ _ _
    (special.unpack_canonical Float.Model.Format.binary32 x.toModel.toBits.toBitVec hx)
    (special.unpack_canonical Float.Model.Format.binary32 y.toModel.toBits.toBitVec hy)

/-- A binary32 number is finite, NaN, `+∞` or `-∞`. -/
theorem float_cases_f32 (p : Float32) : p.isFinite = true ∨
    p.isNaN = true ∨ p.toModel.unpack = .infinity .positive ∨
    p.toModel.unpack = .infinity .negative := by
  cases h : p.toModel.unpack with
  | notANumber => simp [Float32.isNaN, Float32.Model.isNaN, h, UnpackedFloat.isNaN]
  | infinity s => cases s <;> simp
  | zero s => left; simp [Float32.isFinite, Float32.Model.isFinite, h, UnpackedFloat.isFinite]
  | finite s m e hm =>
    left; simp [Float32.isFinite, Float32.Model.isFinite, h, UnpackedFloat.isFinite]

/-- `p ≤ q` (which is false for a NaN) makes neither a NaN. -/
theorem isNaN_false_of_le_f32 (p q : Float32) (h : p ≤ q) : p.isNaN = false ∧ q.isNaN = false := by
  rw [le_iff_unpack_f32] at h
  constructor
  · cases hu : p.toModel.unpack <;>
      simp_all [Float32.isNaN, Float32.Model.isNaN, UnpackedFloat.isNaN, UnpackedFloat.le,
        UnpackedFloat.compare]
  · cases hu : q.toModel.unpack <;> cases hv : p.toModel.unpack <;>
      simp_all [Float32.isNaN, Float32.Model.isNaN, UnpackedFloat.isNaN, UnpackedFloat.le,
        UnpackedFloat.compare]

/-- The constant `-1` is finite. -/
theorem negOne_isFinite_f32 : negOne_f32.isFinite = true := by decide

/-- `-1` unpacks to the finite negative value `-2^23 · 2^-23`. -/
theorem unpack_negOne_f32 :
    negOne_f32.toModel.unpack = .finite .negative (2 ^ 23) (-23) (by decide) := by rfl

/-! ## The clamped position -/

/-- For a finite position, the clamped one is finite with exactly the clamped value. -/
theorem clampPan_f32_real (p : Float32) (hp : p.isFinite = true) :
    (clampPan_f32 p).isFinite = true ∧ real_f32 (clampPan_f32 p) = clampPan_real (real_f32 p) := by
  unfold clampPan_f32 clampPan_real
  simp only [lt_iff_real_f32 _ _ one_isFinite_f32 hp, lt_iff_real_f32 _ _ hp negOne_isFinite_f32,
    real_f32_one, real_f32_negOne]
  split_ifs with h1 h2
  · refine ⟨one_isFinite_f32, ?_⟩
    rw [real_f32_one, min_eq_left h1.le, max_eq_right (by norm_num)]
  · refine ⟨negOne_isFinite_f32, ?_⟩
    rw [real_f32_negOne, min_eq_right (by linarith), max_eq_left h2.le]
  · exact ⟨hp, by rw [min_eq_right (not_lt.mp h1), max_eq_right (not_lt.mp h2)]⟩

/-- A finite position with a value in `[-1, 1]` is its own clamped position. -/
theorem clampPan_f32_of_mem (p : Float32) (hp : p.isFinite = true) (h1 : -1 ≤ real_f32 p)
    (h2 : real_f32 p ≤ 1) : clampPan_f32 p = p := by
  unfold clampPan_f32
  simp only [lt_iff_real_f32 _ _ one_isFinite_f32 hp, lt_iff_real_f32 _ _ hp negOne_isFinite_f32,
    real_f32_one, real_f32_negOne, not_lt.mpr h1, not_lt.mpr h2, ite_false]

/-- For `p ≥ 1`, `+∞` included, the clamped position is exactly `1`. -/
theorem clampPan_f32_of_one_le (p : Float32) (h : one_f32 ≤ p) : clampPan_f32 p = one_f32 := by
  rcases float_cases_f32 p with hf | hn | hu | hu
  · have h' := (le_iff_real_f32 _ _ one_isFinite_f32 hf).mp h
    obtain ⟨-, hr⟩ := clampPan_f32_real p hf
    refine mid_side.eq_of_real_f32_eq _ _ ?_ ?_ <;>
      rw [hr, clampPan_real, min_eq_left (real_f32_one ▸ h'), max_eq_right (by norm_num)]
    · rw [real_f32_one]
    · norm_num
  · rw [(isNaN_false_of_le_f32 _ _ h).2] at hn; exact absurd hn (by decide)
  · have : one_f32 < p := by rw [lt_iff_unpack_f32, hu, unpack_one_f32]; rfl
    simp [clampPan_f32, this]
  · rw [le_iff_unpack_f32, hu, unpack_one_f32] at h; exact absurd h (by decide)

/-- For `p ≤ -1`, `-∞` included, the clamped position is exactly `-1`. -/
theorem clampPan_f32_of_le_neg_one (p : Float32) (h : p ≤ negOne_f32) :
    clampPan_f32 p = negOne_f32 := by
  rcases float_cases_f32 p with hf | hn | hu | hu
  · have h' := (le_iff_real_f32 _ _ hf negOne_isFinite_f32).mp h
    rw [real_f32_negOne] at h'
    obtain ⟨-, hr⟩ := clampPan_f32_real p hf
    refine mid_side.eq_of_real_f32_eq _ _ ?_ ?_ <;>
      rw [hr, clampPan_real, min_eq_right (by linarith), max_eq_left h']
    · rw [real_f32_negOne]
    · norm_num
  · rw [(isNaN_false_of_le_f32 _ _ h).1] at hn; exact absurd hn (by decide)
  · rw [le_iff_unpack_f32, hu, unpack_negOne_f32] at h; exact absurd h (by decide)
  · have h1 : ¬ one_f32 < p := by rw [lt_iff_unpack_f32, hu, unpack_one_f32]; decide
    have h2 : p < negOne_f32 := by rw [lt_iff_unpack_f32, hu, unpack_negOne_f32]; rfl
    simp [clampPan_f32, h1, h2]

/-- For every `p` that is not NaN, the clamped position is finite with a value in `[-1, 1]`. -/
theorem clampPan_f32_range (p : Float32) (hp : p.isNaN = false) :
    (clampPan_f32 p).isFinite = true ∧ -1 ≤ real_f32 (clampPan_f32 p) ∧
      real_f32 (clampPan_f32 p) ≤ 1 := by
  rcases float_cases_f32 p with hf | hn | hu | hu
  · obtain ⟨h1, h2⟩ := clampPan_f32_real p hf
    rw [h2]
    exact ⟨h1, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · rw [hn] at hp; exact absurd hp (by decide)
  · rw [clampPan_f32_of_one_le p (by rw [le_iff_unpack_f32, hu, unpack_one_f32]; rfl),
      real_f32_one]
    exact ⟨one_isFinite_f32, by norm_num, le_rfl⟩
  · rw [clampPan_f32_of_le_neg_one p (by rw [le_iff_unpack_f32, hu, unpack_negOne_f32]; rfl),
      real_f32_negOne]
    exact ⟨negOne_isFinite_f32, le_rfl, by norm_num⟩

/-- Clamping keeps the order: `p ≤ q` gives clamped values in the same order. -/
theorem clampPan_f32_mono (p q : Float32) (h : p ≤ q) :
    real_f32 (clampPan_f32 p) ≤ real_f32 (clampPan_f32 q) := by
  obtain ⟨hp, hq⟩ := isNaN_false_of_le_f32 p q h
  obtain ⟨-, hp1, hp2⟩ := clampPan_f32_range p hp
  obtain ⟨-, hq1, hq2⟩ := clampPan_f32_range q hq
  rcases float_cases_f32 p with hpf | hn | hu | hu
  · rcases float_cases_f32 q with hqf | hn | hv | hv
    · rw [(clampPan_f32_real p hpf).2, (clampPan_f32_real q hqf).2]
      exact max_le_max le_rfl (min_le_min le_rfl ((le_iff_real_f32 _ _ hpf hqf).mp h))
    · rw [hn] at hq; exact absurd hq (by decide)
    · rw [clampPan_f32_of_one_le q (by rw [le_iff_unpack_f32, hv, unpack_one_f32]; rfl),
        real_f32_one]
      exact hp2
    · exfalso
      rw [le_iff_unpack_f32, hv] at h
      cases hu : p.toModel.unpack with
      | infinity s =>
        simp [Float32.isFinite, Float32.Model.isFinite, hu, UnpackedFloat.isFinite] at hpf
      | notANumber =>
        simp [Float32.isFinite, Float32.Model.isFinite, hu, UnpackedFloat.isFinite] at hpf
      | zero s => rw [hu] at h; simp [UnpackedFloat.le, UnpackedFloat.compare] at h
      | finite s m e hm => rw [hu] at h; simp [UnpackedFloat.le, UnpackedFloat.compare] at h
  · rw [hn] at hp; exact absurd hp (by decide)
  · have hq' : one_f32 ≤ q := by
      rw [le_iff_unpack_f32, hu] at h
      rw [le_iff_unpack_f32, unpack_one_f32]
      cases hv : q.toModel.unpack with
      | infinity s => rw [hv] at h; cases s <;> revert h <;> decide
      | notANumber => rw [hv] at h; revert h; decide
      | zero s => rw [hv] at h; simp [UnpackedFloat.le, UnpackedFloat.compare] at h
      | finite s m e hm => rw [hv] at h; simp [UnpackedFloat.le, UnpackedFloat.compare] at h
    rw [clampPan_f32_of_one_le q hq', real_f32_one]
    exact hp2
  · rw [clampPan_f32_of_le_neg_one p (by rw [le_iff_unpack_f32, hu, unpack_negOne_f32]; rfl),
      real_f32_negOne]
    exact hq1

/-! ## The balance gains -/

/-- **Balance at the center**: at `p = +0` and `p = -0` both gains are exactly `1`. -/
theorem balance_f32_center : panGains_f32 .Balance zero_f32 = (one_f32, one_f32) ∧
    panGains_f32 .Balance (-zero_f32) = (one_f32, one_f32) := by
  constructor <;> decide

/-- **Balance at full right**: for `p ≥ 1`, `+∞` included, the gains are exactly `(0, 1)`. -/
theorem balance_f32_right (p : Float32) (h : one_f32 ≤ p) :
    panGains_f32 .Balance p = (zero_f32, one_f32) := by
  simp only [panGains_f32, balanceGains_f32, clampPan_f32_of_one_le p h]
  decide

/-- **Balance at full left**: for `p ≤ -1`, `-∞` included, the gains are exactly `(1, 0)`. -/
theorem balance_f32_left (p : Float32) (h : p ≤ negOne_f32) :
    panGains_f32 .Balance p = (one_f32, zero_f32) := by
  simp only [panGains_f32, balanceGains_f32, clampPan_f32_of_le_neg_one p h]
  decide

/-- **Balance at a NaN position**: both gains are exactly `1`. -/
theorem balance_f32_nan (p : Float32) (h : p.isNaN = true) :
    panGains_f32 .Balance p = (one_f32, one_f32) := by
  have hu : p.toModel.unpack = .notANumber := by
    cases hu : p.toModel.unpack <;>
      simp_all [Float32.isNaN, Float32.Model.isNaN, UnpackedFloat.isNaN]
  have hl : ∀ x : Float32, ¬ x < p := fun x => by
    rw [lt_iff_unpack_f32, hu]; cases x.toModel.unpack <;> simp [UnpackedFloat.lt,
      UnpackedFloat.compare]
  have hr : ∀ x : Float32, ¬ p < x := fun x => by
    rw [lt_iff_unpack_f32, hu]; simp [UnpackedFloat.lt, UnpackedFloat.compare]
  simp [panGains_f32, balanceGains_f32, clampPan_f32, hl, hr]

/-- The value of the left balance gain: `1 - max 0 C` rounded once, `C` the clamped position. -/
theorem balance_f32_fst (p : Float32) (hp : p.isNaN = false) :
    (panGains_f32 .Balance p).1.isFinite = true ∧ real_f32 (panGains_f32 .Balance p).1 =
      Model.roundAt FloatFormat.binary32 (1 - max 0 (real_f32 (clampPan_f32 p))) := by
  obtain ⟨hf, h1, h2⟩ := clampPan_f32_range p hp
  simp only [panGains_f32, balanceGains_f32]
  simp only [lt_iff_real_f32 _ _ zero_isFinite_f32 hf, real_f32_zero]
  split_ifs with h
  · have hs := isFinite_sub_f32 _ _ one_isFinite_f32 hf (by
      refine le_trans ?_ (real_f32_one ▸ (le_abs_self _).trans
        (abs_real_le_maxFinite_f32 _ one_isFinite_f32))
      rw [real_f32_one, abs_le]; constructor <;> linarith)
    refine ⟨hs, ?_⟩
    rw [real_sub_f32 _ _ one_isFinite_f32 hf hs, real_f32_one, max_eq_right h.le]
  · refine ⟨one_isFinite_f32, ?_⟩
    rw [max_eq_left (not_lt.mp h), sub_zero, Model.roundAt_one, real_f32_one]

/-- The value of the right balance gain: `1 + min 0 C` rounded once, `C` the clamped position. -/
theorem balance_f32_snd (p : Float32) (hp : p.isNaN = false) :
    (panGains_f32 .Balance p).2.isFinite = true ∧ real_f32 (panGains_f32 .Balance p).2 =
      Model.roundAt FloatFormat.binary32 (1 + min 0 (real_f32 (clampPan_f32 p))) := by
  obtain ⟨hf, h1, h2⟩ := clampPan_f32_range p hp
  simp only [panGains_f32, balanceGains_f32]
  simp only [lt_iff_real_f32 _ _ hf zero_isFinite_f32, real_f32_zero]
  split_ifs with h
  · have hs := isFinite_add_f32 _ _ one_isFinite_f32 hf (by
      refine le_trans ?_ (real_f32_one ▸ (le_abs_self _).trans
        (abs_real_le_maxFinite_f32 _ one_isFinite_f32))
      rw [real_f32_one, abs_le]; constructor <;> linarith)
    refine ⟨hs, ?_⟩
    rw [real_add_f32 _ _ one_isFinite_f32 hf hs, real_f32_one, min_eq_right h.le]
  · refine ⟨one_isFinite_f32, ?_⟩
    rw [min_eq_left (not_lt.mp h), add_zero, Model.roundAt_one, real_f32_one]

/-- **Balance range.** For every `p` that is not NaN, infinities included, both gains are finite
with values in `[0, 1]`. -/
theorem balance_f32_range (p : Float32) (hp : p.isNaN = false) :
    ((panGains_f32 .Balance p).1.isFinite = true ∧ 0 ≤ real_f32 (panGains_f32 .Balance p).1 ∧
      real_f32 (panGains_f32 .Balance p).1 ≤ 1) ∧
    ((panGains_f32 .Balance p).2.isFinite = true ∧ 0 ≤ real_f32 (panGains_f32 .Balance p).2 ∧
      real_f32 (panGains_f32 .Balance p).2 ≤ 1) := by
  obtain ⟨-, h1, h2⟩ := clampPan_f32_range p hp
  have key : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ Model.roundAt FloatFormat.binary32 z ∧
      Model.roundAt FloatFormat.binary32 z ≤ 1 := fun z h0 h1 =>
    ⟨by simpa using Model.roundAt_mono FloatFormat.binary32 h0,
      by simpa only [Model.roundAt_one] using Model.roundAt_mono FloatFormat.binary32 h1⟩
  obtain ⟨hl, el⟩ := balance_f32_fst p hp
  obtain ⟨hr, er⟩ := balance_f32_snd p hp
  rw [el, er]
  exact ⟨⟨hl, key _ (by linarith [max_le (by norm_num : (0 : ℝ) ≤ 1) h2])
      (by linarith [le_max_left 0 (real_f32 (clampPan_f32 p))])⟩,
    ⟨hr, key _ (by linarith [le_min (by norm_num : (-1 : ℝ) ≤ 0) h1])
      (by linarith [min_le_left 0 (real_f32 (clampPan_f32 p))])⟩⟩

/-- **Balance direction.** For `p ≤ q` (as floats, so neither is NaN; infinities included), the left
gain at `q` is at most the one at `p`, and the right gain at `p` at most the one at `q`. -/
theorem balance_f32_mono (p q : Float32) (h : p ≤ q) :
    real_f32 (panGains_f32 .Balance q).1 ≤ real_f32 (panGains_f32 .Balance p).1 ∧
      real_f32 (panGains_f32 .Balance p).2 ≤ real_f32 (panGains_f32 .Balance q).2 := by
  obtain ⟨hp, hq⟩ := isNaN_false_of_le_f32 p q h
  have hc := clampPan_f32_mono p q h
  rw [(balance_f32_fst p hp).2, (balance_f32_fst q hq).2, (balance_f32_snd p hp).2,
    (balance_f32_snd q hq).2]
  exact ⟨Model.roundAt_mono _ (by linarith [max_le_max (le_refl (0 : ℝ)) hc]),
    Model.roundAt_mono _ (by linarith [min_le_min (le_refl (0 : ℝ)) hc])⟩

/-- **No rounding on the right half.** For a finite `p` of value `P` with `1/2 ≤ P ≤ 1`, the left
gain is finite with value exactly `1 - P`, and the right gain is `1`. -/
theorem balance_f32_exact_right (p : Float32) (hp : p.isFinite = true) (h1 : 1 / 2 ≤ real_f32 p)
    (h2 : real_f32 p ≤ 1) :
    (panGains_f32 .Balance p).1.isFinite = true ∧
      real_f32 (panGains_f32 .Balance p).1 = 1 - real_f32 p ∧
      (panGains_f32 .Balance p).2 = one_f32 := by
  have hc := clampPan_f32_of_mem p hp (by linarith) h2
  have h0 : zero_f32 < p := by
    rw [lt_iff_real_f32 _ _ zero_isFinite_f32 hp, real_f32_zero]; linarith
  have h0' : ¬ p < zero_f32 := by
    rw [lt_iff_real_f32 _ _ hp zero_isFinite_f32, real_f32_zero]; linarith
  simp only [panGains_f32, balanceGains_f32, hc, h0, h0', ite_true, ite_false, and_true]
  exact ⟨smoother.isFinite_one_sub_f32 p hp (by rw [abs_le]; constructor <;> linarith),
    smoother.coeff_f32_exact p hp h1 (by linarith)⟩

/-- **No rounding on the left half.** For a finite `p` of value `P` with `-1 ≤ P ≤ -1/2`, the right
gain is finite with value exactly `1 + P`, which is `1 - |P|`, and the left gain is `1`. -/
theorem balance_f32_exact_left (p : Float32) (hp : p.isFinite = true) (h1 : -1 ≤ real_f32 p)
    (h2 : real_f32 p ≤ -(1 / 2)) :
    (panGains_f32 .Balance p).2.isFinite = true ∧
      real_f32 (panGains_f32 .Balance p).2 = 1 + real_f32 p ∧
      (panGains_f32 .Balance p).1 = one_f32 := by
  have hc := clampPan_f32_of_mem p hp h1 (by linarith)
  have h0 : ¬ zero_f32 < p := by
    rw [lt_iff_real_f32 _ _ zero_isFinite_f32 hp, real_f32_zero]; linarith
  have hn := (isNaN_false_of_le_f32 p p ((le_iff_real_f32 p p hp hp).mpr le_rfl)).1
  obtain ⟨hf, he⟩ := balance_f32_snd p hn
  have hg := mid_side.genericFormat_real_f32 (-p) (isFinite_neg_f32 p hp)
  rw [real_neg_f32 p hp] at hg
  have hg1 := mid_side.genericFormat_real_f32 one_f32 one_isFinite_f32
  rw [real_f32_one] at hg1
  refine ⟨hf, ?_, by simp only [panGains_f32, balanceGains_f32, hc, h0, ite_false]⟩
  rw [he, hc, min_eq_right (by linarith), show 1 + real_f32 p = 1 - -real_f32 p by ring]
  exact Model.roundAt_sub_eq_of_sterbenz _ hg1 hg (by linarith) (by linarith)

/-! ## The constant-power gains at the ends -/

/-- **Constant power at full left**: for `p ≤ -1`, `-∞` included, the gains are exactly `(1, 0)`. -/
theorem constantPower_f32_left (p : Float32) (h : p ≤ negOne_f32) :
    panGains_f32 .ConstantPower p = (one_f32, zero_f32) := by
  simp only [panGains_f32, constantPowerGains_f32, clampPan_f32_of_le_neg_one p h,
    show negOne_f32 ≤ negOne_f32 by decide, ite_true]

/-- **Constant power at full right**: for `p ≥ 1`, `+∞` included, the gains are exactly
`(0, 1)`. -/
theorem constantPower_f32_right (p : Float32) (h : one_f32 ≤ p) :
    panGains_f32 .ConstantPower p = (zero_f32, one_f32) := by
  simp only [panGains_f32, constantPowerGains_f32, clampPan_f32_of_one_le p h,
    show ¬ one_f32 ≤ negOne_f32 by decide, show one_f32 ≤ one_f32 by decide, ite_true, ite_false]

/-! ## At rest -/

/-- `-1.0 * x = -x` in binary32, for every `x`, infinities and both zeros included. -/
theorem neg_one_mul_f32 (x : Float32) : negOne_f32 * x = -x := by
  by_cases h : x.isFinite = true ∧ real_f32 x ≠ 0
  · obtain ⟨hx, h0⟩ := h
    have hb : |real_f32 negOne_f32 * real_f32 x| ≤ maxFinite_f32 := by
      rw [real_f32_negOne, neg_one_mul, abs_neg]; exact abs_real_le_maxFinite_f32 x hx
    have hf := isFinite_mul_f32 _ _ negOne_isFinite_f32 hx hb
    have hr : real_f32 (negOne_f32 * x) = -real_f32 x := by
      rw [real_mul_f32 _ _ negOne_isFinite_f32 hx hf, real_f32_negOne, neg_one_mul,
        ← real_neg_f32 x hx, complex.roundAt_real_f32 _ (isFinite_neg_f32 x hx)]
    exact mid_side.eq_of_real_f32_eq _ _ (hr.trans (real_neg_f32 x hx).symm)
      (by rw [hr]; exact neg_ne_zero.mpr h0)
  · change Float32.ofModel (Float32.Model.pack (UnpackedFloat.mul _ negOne_f32.toModel.unpack
      x.toModel.unpack)) = Float32.ofModel (Float32.Model.pack x.toModel.unpack.neg)
    congr 2
    rw [unpack_negOne_f32]
    cases hx : x.toModel.unpack with
    | infinity s => cases s <;> rfl
    | notANumber => rfl
    | zero s => cases s <;> rfl
    | finite s m e hm =>
      exfalso
      have hf : x.isFinite = true := by
        simp [Float32.isFinite, Float32.Model.isFinite, hx, UnpackedFloat.isFinite]
      have h0 : real_f32 x = 0 := by by_contra h0; exact h ⟨hf, h0⟩
      obtain ⟨s', hs'⟩ := delay.unpack_zero_of_real_eq_zero_f32 x hf h0
      rw [hx] at hs'; cases hs'

/-- **At rest, unchanged or negated.** With no glide in progress, the balance law, the gain at `1`
and the position at `+0` or `-0`, `process_f32` never fails and leaves the state exactly as it was.
A channel whose polarity is `1` comes out unchanged, and one whose polarity is `-1` with each of its
first `min(l.length, r.length)` samples replaced by exactly its negation (Lean's `=`, which counts
all NaNs as equal). -/
theorem process_f32_polarity (s : OutputStateF32) (l r : Slice Float32) (hlaw : s.law = .Balance)
    (hg0 : s.gain.remaining.val = 0) (hp0 : s.pan.remaining.val = 0)
    (hl0 : s.sign_left.remaining.val = 0) (hr0 : s.sign_right.remaining.val = 0)
    (hg : s.gain.value = one_f32) (hp : s.pan.value = zero_f32 ∨ s.pan.value = -zero_f32) :
    process_f32 s l r ⦃ fun res => res.1 = s ∧
      (s.sign_left.value = one_f32 → res.2.1 = l) ∧
      (s.sign_right.value = one_f32 → res.2.2 = r) ∧
      (s.sign_left.value = negOne_f32 → res.2.1.val =
        l.val.mapIdx fun j x => if j < min l.val.length r.val.length then -x else x) ∧
      (s.sign_right.value = negOne_f32 → res.2.2.val =
        r.val.mapIdx fun j x => if j < min l.val.length r.val.length then -x else x) ⦄ := by
  have hpg : panGains_f32 .Balance s.pan.value = (one_f32, one_f32) := by
    rcases hp with h | h <;> rw [h]
    · exact balance_f32_center.1
    · exact balance_f32_center.2
  have hw : ∀ k, weightsAt_f32 s k = (s.sign_left.value, s.sign_right.value) := fun k => by
    simp only [weightsAt_f32, linear_smoother.valueAfter_f32, hg0, hp0, hl0, hr0, ite_true,
      weights_f32, hlaw, hpg, hg, one_mul_f32]
  have hone : ∀ (n : ℕ) (xs : List Float32),
      (xs.mapIdx fun j x => if j < n then one_f32 * x else x) = xs := fun n xs =>
    List.ext_getElem (by simp) (by simp [one_mul_f32])
  apply WP.spec_mono (process_f32_spec s l r)
  rintro res ⟨hs, hl, hr⟩
  simp only [hw, scaled] at hl hr
  refine ⟨hs.unique ⟨rfl, .of_rest hg0 _, .of_rest hp0 _, .of_rest hl0 _, .of_rest hr0 _⟩,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [Slice.eq_iff, hl, h, hone]
  · rw [Slice.eq_iff, hr, h, hone]
  · simp only [hl, h, neg_one_mul_f32]
  · simp only [hr, h, neg_one_mul_f32]

/-- **Transparent at rest.** With no glide in progress, the balance law, gain and both polarities at
`1` and the position at `+0` or `-0`, `process_f32` never fails and returns the state and both
slices exactly as they were (Lean's `=`, which counts all NaNs as equal). -/
theorem process_f32_transparent (s : OutputStateF32) (l r : Slice Float32) (hlaw : s.law = .Balance)
    (hg0 : s.gain.remaining.val = 0) (hp0 : s.pan.remaining.val = 0)
    (hl0 : s.sign_left.remaining.val = 0) (hr0 : s.sign_right.remaining.val = 0)
    (hg : s.gain.value = one_f32) (hp : s.pan.value = zero_f32 ∨ s.pan.value = -zero_f32)
    (hl : s.sign_left.value = one_f32) (hr : s.sign_right.value = one_f32) :
    process_f32 s l r = ok (s, l, r) := by
  obtain ⟨⟨t, a, b⟩, h, h1, h2, h3, -⟩ := delay.exists_ok_of_spec
    (process_f32_polarity s l r hlaw hg0 hp0 hl0 hr0 hg hp)
  rw [h]
  simp only at h1 h2 h3
  rw [h1, h2 hl, h3 hr]

end conjure_dsp_lib.output_stage

end
