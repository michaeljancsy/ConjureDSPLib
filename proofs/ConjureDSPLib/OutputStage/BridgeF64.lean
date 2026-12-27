module

public import ConjureDSPLib.OutputStage.SpecF64
public import ConjureDSPLib.OutputStage.Exact
public import ConjureDSPLib.Smoother.BridgeF64
public import ConjureDSPLib.FmaFacts
public import ConjureDSPLib.Clip.BridgeF64
public import ConjureDSPLib.Compressor.BridgeF64

/-!
# The output stage in f64: exact values of the gains

About `panGains_f64`, `blendGains_f64` and `process_f64` of `SpecF64.lean`. This file proves:

1. `clampPan_f64_real`: for a finite `p`, the clamped position is finite with exactly the clamped
   value; `clampPan_f64_of_one_le`, `clampPan_f64_of_le_neg_one`: it is `1` for `p ≥ 1` and `-1` for
   `p ≤ -1`, infinities included.
2. The balance gains: exactly `(1, 1)` at `±0` (`balance_f64_center`) and for a NaN
   (`balance_f64_nan`), `(0, 1)` for `p ≥ 1` (`balance_f64_right`), `(1, 0)` for `p ≤ -1`
   (`balance_f64_left`); in `[0, 1]` for every `p` that is not NaN (`balance_f64_range`);
   monotone in `p` (`balance_f64_mono`); and with no rounding for `1/2 ≤ |p| ≤ 1`
   (`balance_f64_exact_right`, `balance_f64_exact_left`).
3. The constant-power gains: at the ends `constantPower_f64_left`, `constantPower_f64_right`; for
   every `p` that is not NaN, `constantPower_f64_range` (finite and in `[0, 1]`, given that libm's
   `sin` is) and `constantPower_f64_neg` (the gains at `-p` are those at `p` exchanged).
4. `blendGains_f64_range`: the gains of a blend of the two laws are finite and in `[0, 1]` for every
   blend and position that are not NaN, under the same assumption.
5. `process_f64_polarity`, `process_f64_transparent`: at rest, with gain `1` and a balance position
   of `±0`, a channel of polarity `1` comes out unchanged and one of polarity `-1` negated.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open Float.Model (UnpackedFloat)
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.complex (one_f64 zero_f64 one_mul_f64 unpack_neg_f64 one_isFinite_f64
  zero_isFinite_f64 real_f64_one real_f64_zero unpack_one_f64 unpack_zero_f64)
open conjure_dsp_lib.prototype (negOne_f64 real_f64_negOne)
open conjure_dsp_lib.special (lt_iff_real_f64)
open conjure_dsp_lib.clip (le_iff_unpack_f64)
open conjure_dsp_lib.compressor (lt_iff_unpack_f64 isFinite_unpack_f64)

namespace conjure_dsp_lib.output_stage

/-! ## Comparisons -/

/-- For finite binary64 numbers of any sign, `≤` is the order of their values. -/
theorem le_iff_real_f64 (x y : Float) (hx : x.isFinite = true) (hy : y.isFinite = true) :
    x ≤ y ↔ real_f64 x ≤ real_f64 y := by
  have hn : ∀ z : Float, z.isFinite = true → z.toModel.unpack.isNaN = false := fun z hz => by
    have hz' := isFinite_unpack_f64 z hz
    revert hz'
    cases z.toModel.unpack <;> simp [UnpackedFloat.isFinite, UnpackedFloat.isNaN]
  rw [← not_lt, ← lt_iff_real_f64 y x hy hx, lt_iff_unpack_f64, le_iff_unpack_f64,
    special.unpacked_lt_eq_not_le _ _ (hn y hy) (hn x hx)]
  simp

/-- A binary64 number is finite, NaN, `+∞` or `-∞`. -/
theorem float_cases_f64 (p : Float) : p.isFinite = true ∨
    p.isNaN = true ∨ p.toModel.unpack = .infinity .positive ∨
    p.toModel.unpack = .infinity .negative := by
  cases h : p.toModel.unpack with
  | notANumber => simp [Float.isNaN, Float.Model.isNaN, h, UnpackedFloat.isNaN]
  | infinity s => cases s <;> simp
  | zero s => left; simp [Float.isFinite, Float.Model.isFinite, h, UnpackedFloat.isFinite]
  | finite s m e hm =>
    left; simp [Float.isFinite, Float.Model.isFinite, h, UnpackedFloat.isFinite]

/-- `p ≤ q` (which is false for a NaN) makes neither a NaN. -/
theorem isNaN_false_of_le_f64 (p q : Float) (h : p ≤ q) : p.isNaN = false ∧ q.isNaN = false := by
  rw [le_iff_unpack_f64] at h
  constructor
  · cases hu : p.toModel.unpack <;>
      simp_all [Float.isNaN, Float.Model.isNaN, UnpackedFloat.isNaN, UnpackedFloat.le,
        UnpackedFloat.compare]
  · cases hu : q.toModel.unpack <;> cases hv : p.toModel.unpack <;>
      simp_all [Float.isNaN, Float.Model.isNaN, UnpackedFloat.isNaN, UnpackedFloat.le,
        UnpackedFloat.compare]

/-- The constant `-1` is finite. -/
theorem negOne_isFinite_f64 : negOne_f64.isFinite = true := by decide

/-- `-1` unpacks to the finite negative value `-2^52 · 2^-52`. -/
theorem unpack_negOne_f64 :
    negOne_f64.toModel.unpack = .finite .negative (2 ^ 52) (-52) (by decide) := by rfl

/-! ## The clamped position -/

/-- For a finite position, the clamped one is finite with exactly the clamped value. -/
theorem clampPan_f64_real (p : Float) (hp : p.isFinite = true) :
    (clampPan_f64 p).isFinite = true ∧ real_f64 (clampPan_f64 p) = clampPan_real (real_f64 p) := by
  unfold clampPan_f64 clampPan_real
  simp only [lt_iff_real_f64 _ _ one_isFinite_f64 hp, lt_iff_real_f64 _ _ hp negOne_isFinite_f64,
    real_f64_one, real_f64_negOne]
  split_ifs with h1 h2
  · refine ⟨one_isFinite_f64, ?_⟩
    rw [real_f64_one, min_eq_left h1.le, max_eq_right (by norm_num)]
  · refine ⟨negOne_isFinite_f64, ?_⟩
    rw [real_f64_negOne, min_eq_right (by linarith), max_eq_left h2.le]
  · exact ⟨hp, by rw [min_eq_right (not_lt.mp h1), max_eq_right (not_lt.mp h2)]⟩

/-- A finite position with a value in `[-1, 1]` is its own clamped position. -/
theorem clampPan_f64_of_mem (p : Float) (hp : p.isFinite = true) (h1 : -1 ≤ real_f64 p)
    (h2 : real_f64 p ≤ 1) : clampPan_f64 p = p := by
  unfold clampPan_f64
  simp only [lt_iff_real_f64 _ _ one_isFinite_f64 hp, lt_iff_real_f64 _ _ hp negOne_isFinite_f64,
    real_f64_one, real_f64_negOne, not_lt.mpr h1, not_lt.mpr h2, ite_false]

/-- For `p ≥ 1`, `+∞` included, the clamped position is exactly `1`. -/
theorem clampPan_f64_of_one_le (p : Float) (h : one_f64 ≤ p) : clampPan_f64 p = one_f64 := by
  rcases float_cases_f64 p with hf | hn | hu | hu
  · have h' := (le_iff_real_f64 _ _ one_isFinite_f64 hf).mp h
    obtain ⟨-, hr⟩ := clampPan_f64_real p hf
    refine mid_side.eq_of_real_f64_eq _ _ ?_ ?_ <;>
      rw [hr, clampPan_real, min_eq_left (real_f64_one ▸ h'), max_eq_right (by norm_num)]
    · rw [real_f64_one]
    · norm_num
  · rw [(isNaN_false_of_le_f64 _ _ h).2] at hn; exact absurd hn (by decide)
  · have : one_f64 < p := by rw [lt_iff_unpack_f64, hu, unpack_one_f64]; rfl
    simp [clampPan_f64, this]
  · rw [le_iff_unpack_f64, hu, unpack_one_f64] at h; exact absurd h (by decide)

/-- For `p ≤ -1`, `-∞` included, the clamped position is exactly `-1`. -/
theorem clampPan_f64_of_le_neg_one (p : Float) (h : p ≤ negOne_f64) :
    clampPan_f64 p = negOne_f64 := by
  rcases float_cases_f64 p with hf | hn | hu | hu
  · have h' := (le_iff_real_f64 _ _ hf negOne_isFinite_f64).mp h
    rw [real_f64_negOne] at h'
    obtain ⟨-, hr⟩ := clampPan_f64_real p hf
    refine mid_side.eq_of_real_f64_eq _ _ ?_ ?_ <;>
      rw [hr, clampPan_real, min_eq_right (by linarith), max_eq_left h']
    · rw [real_f64_negOne]
    · norm_num
  · rw [(isNaN_false_of_le_f64 _ _ h).1] at hn; exact absurd hn (by decide)
  · rw [le_iff_unpack_f64, hu, unpack_negOne_f64] at h; exact absurd h (by decide)
  · have h1 : ¬ one_f64 < p := by rw [lt_iff_unpack_f64, hu, unpack_one_f64]; decide
    have h2 : p < negOne_f64 := by rw [lt_iff_unpack_f64, hu, unpack_negOne_f64]; rfl
    simp [clampPan_f64, h1, h2]

/-- For every `p` that is not NaN, the clamped position is finite with a value in `[-1, 1]`. -/
theorem clampPan_f64_range (p : Float) (hp : p.isNaN = false) :
    (clampPan_f64 p).isFinite = true ∧ -1 ≤ real_f64 (clampPan_f64 p) ∧
      real_f64 (clampPan_f64 p) ≤ 1 := by
  rcases float_cases_f64 p with hf | hn | hu | hu
  · obtain ⟨h1, h2⟩ := clampPan_f64_real p hf
    rw [h2]
    exact ⟨h1, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · rw [hn] at hp; exact absurd hp (by decide)
  · rw [clampPan_f64_of_one_le p (by rw [le_iff_unpack_f64, hu, unpack_one_f64]; rfl),
      real_f64_one]
    exact ⟨one_isFinite_f64, by norm_num, le_rfl⟩
  · rw [clampPan_f64_of_le_neg_one p (by rw [le_iff_unpack_f64, hu, unpack_negOne_f64]; rfl),
      real_f64_negOne]
    exact ⟨negOne_isFinite_f64, le_rfl, by norm_num⟩

/-- Clamping keeps the order: `p ≤ q` gives clamped values in the same order. -/
theorem clampPan_f64_mono (p q : Float) (h : p ≤ q) :
    real_f64 (clampPan_f64 p) ≤ real_f64 (clampPan_f64 q) := by
  obtain ⟨hp, hq⟩ := isNaN_false_of_le_f64 p q h
  obtain ⟨-, hp1, hp2⟩ := clampPan_f64_range p hp
  obtain ⟨-, hq1, hq2⟩ := clampPan_f64_range q hq
  rcases float_cases_f64 p with hpf | hn | hu | hu
  · rcases float_cases_f64 q with hqf | hn | hv | hv
    · rw [(clampPan_f64_real p hpf).2, (clampPan_f64_real q hqf).2]
      exact max_le_max le_rfl (min_le_min le_rfl ((le_iff_real_f64 _ _ hpf hqf).mp h))
    · rw [hn] at hq; exact absurd hq (by decide)
    · rw [clampPan_f64_of_one_le q (by rw [le_iff_unpack_f64, hv, unpack_one_f64]; rfl),
        real_f64_one]
      exact hp2
    · exfalso
      rw [le_iff_unpack_f64, hv] at h
      cases hu : p.toModel.unpack with
      | infinity s =>
        simp [Float.isFinite, Float.Model.isFinite, hu, UnpackedFloat.isFinite] at hpf
      | notANumber =>
        simp [Float.isFinite, Float.Model.isFinite, hu, UnpackedFloat.isFinite] at hpf
      | zero s => rw [hu] at h; simp [UnpackedFloat.le, UnpackedFloat.compare] at h
      | finite s m e hm => rw [hu] at h; simp [UnpackedFloat.le, UnpackedFloat.compare] at h
  · rw [hn] at hp; exact absurd hp (by decide)
  · have hq' : one_f64 ≤ q := by
      rw [le_iff_unpack_f64, hu] at h
      rw [le_iff_unpack_f64, unpack_one_f64]
      cases hv : q.toModel.unpack with
      | infinity s => rw [hv] at h; cases s <;> revert h <;> decide
      | notANumber => rw [hv] at h; revert h; decide
      | zero s => rw [hv] at h; simp [UnpackedFloat.le, UnpackedFloat.compare] at h
      | finite s m e hm => rw [hv] at h; simp [UnpackedFloat.le, UnpackedFloat.compare] at h
    rw [clampPan_f64_of_one_le q hq', real_f64_one]
    exact hp2
  · rw [clampPan_f64_of_le_neg_one p (by rw [le_iff_unpack_f64, hu, unpack_negOne_f64]; rfl),
      real_f64_negOne]
    exact hq1

/-! ## The balance gains -/

/-- **Balance at the center**: at `p = +0` and `p = -0` both gains are exactly `1`. -/
theorem balance_f64_center : panGains_f64 .Balance zero_f64 = (one_f64, one_f64) ∧
    panGains_f64 .Balance (-zero_f64) = (one_f64, one_f64) := by
  constructor <;> decide

/-- **Balance at full right**: for `p ≥ 1`, `+∞` included, the gains are exactly `(0, 1)`. -/
theorem balance_f64_right (p : Float) (h : one_f64 ≤ p) :
    panGains_f64 .Balance p = (zero_f64, one_f64) := by
  simp only [panGains_f64, balanceGains_f64, clampPan_f64_of_one_le p h]
  decide

/-- **Balance at full left**: for `p ≤ -1`, `-∞` included, the gains are exactly `(1, 0)`. -/
theorem balance_f64_left (p : Float) (h : p ≤ negOne_f64) :
    panGains_f64 .Balance p = (one_f64, zero_f64) := by
  simp only [panGains_f64, balanceGains_f64, clampPan_f64_of_le_neg_one p h]
  decide

/-- **Balance at a NaN position**: both gains are exactly `1`. -/
theorem balance_f64_nan (p : Float) (h : p.isNaN = true) :
    panGains_f64 .Balance p = (one_f64, one_f64) := by
  have hu : p.toModel.unpack = .notANumber := by
    cases hu : p.toModel.unpack <;>
      simp_all [Float.isNaN, Float.Model.isNaN, UnpackedFloat.isNaN]
  have hl : ∀ x : Float, ¬ x < p := fun x => by
    rw [lt_iff_unpack_f64, hu]; cases x.toModel.unpack <;> simp [UnpackedFloat.lt,
      UnpackedFloat.compare]
  have hr : ∀ x : Float, ¬ p < x := fun x => by
    rw [lt_iff_unpack_f64, hu]; simp [UnpackedFloat.lt, UnpackedFloat.compare]
  simp [panGains_f64, balanceGains_f64, clampPan_f64, hl, hr]

/-- The value of the left balance gain: `1 - max 0 C` rounded once, `C` the clamped position. -/
theorem balance_f64_fst (p : Float) (hp : p.isNaN = false) :
    (panGains_f64 .Balance p).1.isFinite = true ∧ real_f64 (panGains_f64 .Balance p).1 =
      Model.roundAt FloatFormat.binary64 (1 - max 0 (real_f64 (clampPan_f64 p))) := by
  obtain ⟨hf, h1, h2⟩ := clampPan_f64_range p hp
  simp only [panGains_f64, balanceGains_f64]
  simp only [lt_iff_real_f64 _ _ zero_isFinite_f64 hf, real_f64_zero]
  split_ifs with h
  · have hs := isFinite_sub_f64 _ _ one_isFinite_f64 hf (by
      refine le_trans ?_ (real_f64_one ▸ (le_abs_self _).trans
        (abs_real_le_maxFinite_f64 _ one_isFinite_f64))
      rw [real_f64_one, abs_le]; constructor <;> linarith)
    refine ⟨hs, ?_⟩
    rw [real_sub_f64 _ _ one_isFinite_f64 hf hs, real_f64_one, max_eq_right h.le]
  · refine ⟨one_isFinite_f64, ?_⟩
    rw [max_eq_left (not_lt.mp h), sub_zero, Model.roundAt_one, real_f64_one]

/-- The value of the right balance gain: `1 + min 0 C` rounded once, `C` the clamped position. -/
theorem balance_f64_snd (p : Float) (hp : p.isNaN = false) :
    (panGains_f64 .Balance p).2.isFinite = true ∧ real_f64 (panGains_f64 .Balance p).2 =
      Model.roundAt FloatFormat.binary64 (1 + min 0 (real_f64 (clampPan_f64 p))) := by
  obtain ⟨hf, h1, h2⟩ := clampPan_f64_range p hp
  simp only [panGains_f64, balanceGains_f64]
  simp only [lt_iff_real_f64 _ _ hf zero_isFinite_f64, real_f64_zero]
  split_ifs with h
  · have hs := isFinite_add_f64 _ _ one_isFinite_f64 hf (by
      refine le_trans ?_ (real_f64_one ▸ (le_abs_self _).trans
        (abs_real_le_maxFinite_f64 _ one_isFinite_f64))
      rw [real_f64_one, abs_le]; constructor <;> linarith)
    refine ⟨hs, ?_⟩
    rw [real_add_f64 _ _ one_isFinite_f64 hf hs, real_f64_one, min_eq_right h.le]
  · refine ⟨one_isFinite_f64, ?_⟩
    rw [min_eq_left (not_lt.mp h), add_zero, Model.roundAt_one, real_f64_one]

/-- **Balance range.** For every `p` that is not NaN, infinities included, both gains are finite
with values in `[0, 1]`. -/
theorem balance_f64_range (p : Float) (hp : p.isNaN = false) :
    ((panGains_f64 .Balance p).1.isFinite = true ∧ 0 ≤ real_f64 (panGains_f64 .Balance p).1 ∧
      real_f64 (panGains_f64 .Balance p).1 ≤ 1) ∧
    ((panGains_f64 .Balance p).2.isFinite = true ∧ 0 ≤ real_f64 (panGains_f64 .Balance p).2 ∧
      real_f64 (panGains_f64 .Balance p).2 ≤ 1) := by
  obtain ⟨-, h1, h2⟩ := clampPan_f64_range p hp
  have key : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → 0 ≤ Model.roundAt FloatFormat.binary64 z ∧
      Model.roundAt FloatFormat.binary64 z ≤ 1 := fun z h0 h1 =>
    ⟨by simpa using Model.roundAt_mono FloatFormat.binary64 h0,
      by simpa only [Model.roundAt_one] using Model.roundAt_mono FloatFormat.binary64 h1⟩
  obtain ⟨hl, el⟩ := balance_f64_fst p hp
  obtain ⟨hr, er⟩ := balance_f64_snd p hp
  rw [el, er]
  exact ⟨⟨hl, key _ (by linarith [max_le (by norm_num : (0 : ℝ) ≤ 1) h2])
      (by linarith [le_max_left 0 (real_f64 (clampPan_f64 p))])⟩,
    ⟨hr, key _ (by linarith [le_min (by norm_num : (-1 : ℝ) ≤ 0) h1])
      (by linarith [min_le_left 0 (real_f64 (clampPan_f64 p))])⟩⟩

/-- **Balance direction.** For `p ≤ q` (as floats, so neither is NaN; infinities included), the left
gain at `q` is at most the one at `p`, and the right gain at `p` at most the one at `q`. -/
theorem balance_f64_mono (p q : Float) (h : p ≤ q) :
    real_f64 (panGains_f64 .Balance q).1 ≤ real_f64 (panGains_f64 .Balance p).1 ∧
      real_f64 (panGains_f64 .Balance p).2 ≤ real_f64 (panGains_f64 .Balance q).2 := by
  obtain ⟨hp, hq⟩ := isNaN_false_of_le_f64 p q h
  have hc := clampPan_f64_mono p q h
  rw [(balance_f64_fst p hp).2, (balance_f64_fst q hq).2, (balance_f64_snd p hp).2,
    (balance_f64_snd q hq).2]
  exact ⟨Model.roundAt_mono _ (by linarith [max_le_max (le_refl (0 : ℝ)) hc]),
    Model.roundAt_mono _ (by linarith [min_le_min (le_refl (0 : ℝ)) hc])⟩

/-- **No rounding on the right half.** For a finite `p` of value `P` with `1/2 ≤ P ≤ 1`, the left
gain is finite with value exactly `1 - P`, and the right gain is `1`. -/
theorem balance_f64_exact_right (p : Float) (hp : p.isFinite = true) (h1 : 1 / 2 ≤ real_f64 p)
    (h2 : real_f64 p ≤ 1) :
    (panGains_f64 .Balance p).1.isFinite = true ∧
      real_f64 (panGains_f64 .Balance p).1 = 1 - real_f64 p ∧
      (panGains_f64 .Balance p).2 = one_f64 := by
  have hc := clampPan_f64_of_mem p hp (by linarith) h2
  have h0 : zero_f64 < p := by
    rw [lt_iff_real_f64 _ _ zero_isFinite_f64 hp, real_f64_zero]; linarith
  have h0' : ¬ p < zero_f64 := by
    rw [lt_iff_real_f64 _ _ hp zero_isFinite_f64, real_f64_zero]; linarith
  simp only [panGains_f64, balanceGains_f64, hc, h0, h0', ite_true, ite_false, and_true]
  exact ⟨smoother.isFinite_one_sub_f64 p hp (by rw [abs_le]; constructor <;> linarith),
    smoother.coeff_f64_exact p hp h1 (by linarith)⟩

/-- **No rounding on the left half.** For a finite `p` of value `P` with `-1 ≤ P ≤ -1/2`, the right
gain is finite with value exactly `1 + P`, which is `1 - |P|`, and the left gain is `1`. -/
theorem balance_f64_exact_left (p : Float) (hp : p.isFinite = true) (h1 : -1 ≤ real_f64 p)
    (h2 : real_f64 p ≤ -(1 / 2)) :
    (panGains_f64 .Balance p).2.isFinite = true ∧
      real_f64 (panGains_f64 .Balance p).2 = 1 + real_f64 p ∧
      (panGains_f64 .Balance p).1 = one_f64 := by
  have hc := clampPan_f64_of_mem p hp h1 (by linarith)
  have h0 : ¬ zero_f64 < p := by
    rw [lt_iff_real_f64 _ _ zero_isFinite_f64 hp, real_f64_zero]; linarith
  have hn := (isNaN_false_of_le_f64 p p ((le_iff_real_f64 p p hp hp).mpr le_rfl)).1
  obtain ⟨hf, he⟩ := balance_f64_snd p hn
  have hg := mid_side.genericFormat_real_f64 (-p) (isFinite_neg_f64 p hp)
  rw [real_neg_f64 p hp] at hg
  have hg1 := mid_side.genericFormat_real_f64 one_f64 one_isFinite_f64
  rw [real_f64_one] at hg1
  refine ⟨hf, ?_, by simp only [panGains_f64, balanceGains_f64, hc, h0, ite_false]⟩
  rw [he, hc, min_eq_right (by linarith), show 1 + real_f64 p = 1 - -real_f64 p by ring]
  exact Model.roundAt_sub_eq_of_sterbenz _ hg1 hg (by linarith) (by linarith)

/-! ## The constant-power gains at the ends -/

/-- **Constant power at full left**: for `p ≤ -1`, `-∞` included, the gains are exactly `(1, 0)`. -/
theorem constantPower_f64_left (p : Float) (h : p ≤ negOne_f64) :
    panGains_f64 .ConstantPower p = (one_f64, zero_f64) := by
  simp only [panGains_f64, constantPowerGains_f64, clampPan_f64_of_le_neg_one p h,
    show negOne_f64 ≤ negOne_f64 by decide, ite_true]

/-- **Constant power at full right**: for `p ≥ 1`, `+∞` included, the gains are exactly
`(0, 1)`. -/
theorem constantPower_f64_right (p : Float) (h : one_f64 ≤ p) :
    panGains_f64 .ConstantPower p = (zero_f64, one_f64) := by
  simp only [panGains_f64, constantPowerGains_f64, clampPan_f64_of_one_le p h,
    show ¬ one_f64 ≤ negOne_f64 by decide, show one_f64 ≤ one_f64 by decide, ite_true, ite_false]

/-! ## The constant-power gains -/

/-- 2 is a binary64 number: rounding leaves it unchanged. -/
theorem roundAt_two_f64 : Model.roundAt FloatFormat.binary64 2 = 2 := by
  have := mid_side.genericFormat_int_mul_zpow FloatFormat.binary64 2 0
    (by rw [mid_side.fracWidth_f64]; norm_num) (by rw [mid_side.minSubnormalExponent_f64]; norm_num)
  norm_num at this
  exact Model.roundAt_of_genericFormat _ this

/-- `FRAC_PI_4` is finite, with a value between 0 and 1. -/
theorem fracPi4_f64 : core.f64.consts.FRAC_PI_4.isFinite = true ∧
    0 ≤ real_f64 core.f64.consts.FRAC_PI_4 ∧ real_f64 core.f64.consts.FRAC_PI_4 ≤ 1 := by
  have h : real_f64 core.f64.consts.FRAC_PI_4 = 7074237752028440 / 2 ^ 53 := by
    rw [special.real_f64_of_unpack (m := 7074237752028440) (e := -53) (h := by norm_num) rfl]
    norm_num
  rw [h]
  exact ⟨by decide, by norm_num, by norm_num⟩

/-- A finite number `x` with a value from 0 to 2, times `FRAC_PI_4`, is finite, with a value from
0 to 2. -/
theorem mul_fracPi4_f64 (x : Float) (hx : x.isFinite = true) (h0 : 0 ≤ real_f64 x)
    (h2 : real_f64 x ≤ 2) : (x * core.f64.consts.FRAC_PI_4).isFinite = true ∧
      0 ≤ real_f64 (x * core.f64.consts.FRAC_PI_4) ∧
      real_f64 (x * core.f64.consts.FRAC_PI_4) ≤ 2 := by
  obtain ⟨hf, k0, k1⟩ := fracPi4_f64
  have hb : real_f64 x * real_f64 core.f64.consts.FRAC_PI_4 ≤ 2 := by nlinarith
  have hn := mul_nonneg h0 k0
  have hm := isFinite_mul_f64 x _ hx hf
    (by rw [abs_of_nonneg hn]; exact hb.trans mid_side.two_le_maxFinite_f64)
  rw [real_mul_f64 _ _ hx hf hm]
  refine ⟨hm, special.roundAt_nonneg_f64 hn, ?_⟩
  have := Model.roundAt_mono FloatFormat.binary64 hb
  rwa [roundAt_two_f64] at this

/-- **The arguments of libm's `sin`**: for every `p` that is not NaN both angles are finite, with
values from 0 to 2. -/
theorem panAngles_f64_mem (p : Float) (hp : p.isNaN = false) :
    ((panAngles_f64 p).1.isFinite = true ∧ 0 ≤ real_f64 (panAngles_f64 p).1 ∧
      real_f64 (panAngles_f64 p).1 ≤ 2) ∧
    ((panAngles_f64 p).2.isFinite = true ∧ 0 ≤ real_f64 (panAngles_f64 p).2 ∧
      real_f64 (panAngles_f64 p).2 ≤ 2) := by
  obtain ⟨hf, h1, h2⟩ := clampPan_f64_range p hp
  have h2M := mid_side.two_le_maxFinite_f64
  have key : ∀ z : ℝ, 0 ≤ z → z ≤ 2 → 0 ≤ Model.roundAt FloatFormat.binary64 z ∧
      Model.roundAt FloatFormat.binary64 z ≤ 2 := fun z h0 h2 =>
    ⟨special.roundAt_nonneg_f64 h0, by
      have := Model.roundAt_mono FloatFormat.binary64 h2
      rwa [roundAt_two_f64] at this⟩
  constructor
  · have hs := isFinite_sub_f64 one_f64 _ one_isFinite_f64 hf
      (by rw [real_f64_one, abs_of_nonneg (by linarith)]; linarith)
    have hr := real_sub_f64 _ _ one_isFinite_f64 hf hs
    rw [real_f64_one] at hr
    obtain ⟨k0, k2⟩ := key (1 - real_f64 (clampPan_f64 p)) (by linarith) (by linarith)
    exact mul_fracPi4_f64 _ hs (by rw [hr]; exact k0) (by rw [hr]; exact k2)
  · have hs := isFinite_add_f64 one_f64 _ one_isFinite_f64 hf
      (by rw [real_f64_one, abs_of_nonneg (by linarith)]; linarith)
    have hr := real_add_f64 _ _ one_isFinite_f64 hf hs
    rw [real_f64_one] at hr
    obtain ⟨k0, k2⟩ := key (1 + real_f64 (clampPan_f64 p)) (by linarith) (by linarith)
    exact mul_fracPi4_f64 _ hs (by rw [hr]; exact k0) (by rw [hr]; exact k2)

/-- **The constant-power gains are never negative.** For every `p` that is not NaN both gains are
finite and in `[0, 1]`, if libm's `sin` is on every finite number from 0 to 2. -/
theorem constantPower_f64_range (p : Float) (hp : p.isNaN = false)
    (hsin : ∀ x : Float, x.isFinite = true → 0 ≤ real_f64 x → real_f64 x ≤ 2 →
      (libm.sinModel_f64 x).isFinite = true ∧ 0 ≤ real_f64 (libm.sinModel_f64 x) ∧
        real_f64 (libm.sinModel_f64 x) ≤ 1) :
    ((panGains_f64 .ConstantPower p).1.isFinite = true ∧
      0 ≤ real_f64 (panGains_f64 .ConstantPower p).1 ∧
      real_f64 (panGains_f64 .ConstantPower p).1 ≤ 1) ∧
    ((panGains_f64 .ConstantPower p).2.isFinite = true ∧
      0 ≤ real_f64 (panGains_f64 .ConstantPower p).2 ∧
      real_f64 (panGains_f64 .ConstantPower p).2 ≤ 1) := by
  obtain ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩ := panAngles_f64_mem p hp
  have h0 : zero_f64.isFinite = true ∧ 0 ≤ real_f64 zero_f64 ∧ real_f64 zero_f64 ≤ 1 := by
    rw [real_f64_zero]; exact ⟨zero_isFinite_f64, le_rfl, by norm_num⟩
  have h1 : one_f64.isFinite = true ∧ 0 ≤ real_f64 one_f64 ∧ real_f64 one_f64 ≤ 1 := by
    rw [real_f64_one]; exact ⟨one_isFinite_f64, by norm_num, le_rfl⟩
  simp only [panGains_f64, constantPowerGains_f64]
  split_ifs
  · exact ⟨h1, h0⟩
  · exact ⟨h0, h1⟩
  · exact ⟨hsin _ a1 a2 a3, hsin _ b1 b2 b3⟩

/-! ## Blending the laws -/

/-- `1 + 2^-54` rounds to `1`, by computing the binary64 sum. -/
theorem roundAt_one_add_f64 :
    Model.roundAt FloatFormat.binary64
      (1 + 2 ^ (-((FloatFormat.binary64.fracWidth + 1 : ℕ) : ℤ)) / 2) = 1 := by
  have ht : (Float.ofBits 4363988038922010624).isFinite = true := by decide
  have hv : real_f64 (Float.ofBits 4363988038922010624) = 2 ^ 52 / 2 ^ 106 := by
    rw [special.real_f64_of_unpack (m := 2 ^ 52) (e := -106) (h := by norm_num) rfl]
    norm_num
  have hs : one_f64 + Float.ofBits 4363988038922010624 = one_f64 := by decide
  have h := real_add_f64 one_f64 (Float.ofBits 4363988038922010624) one_isFinite_f64 ht
    (by rw [hs]; exact one_isFinite_f64)
  rw [hs, real_f64_one, hv] at h
  refine Eq.trans ?_ h.symm
  congr 1
  norm_num [FloatFormat.binary64]

/-- **The blended gains stay in range.** For every `p` and `blend` that are not NaN, infinities
included, both gains are finite and in `[0, 1]`, if libm's `sin` is on every finite number from 0
to 2. -/
theorem blendGains_f64_range (blend p : Float) (hb : blend.isNaN = false) (hp : p.isNaN = false)
    (hsin : ∀ x : Float, x.isFinite = true → 0 ≤ real_f64 x → real_f64 x ≤ 2 →
      (libm.sinModel_f64 x).isFinite = true ∧ 0 ≤ real_f64 (libm.sinModel_f64 x) ∧
        real_f64 (libm.sinModel_f64 x) ≤ 1) :
    ((blendGains_f64 blend p).1.isFinite = true ∧ 0 ≤ real_f64 (blendGains_f64 blend p).1 ∧
      real_f64 (blendGains_f64 blend p).1 ≤ 1) ∧
    ((blendGains_f64 blend p).2.isFinite = true ∧ 0 ≤ real_f64 (blendGains_f64 blend p).2 ∧
      real_f64 (blendGains_f64 blend p).2 ≤ 1) := by
  have hB := balance_f64_range p hp
  have hC := constantPower_f64_range p hp hsin
  unfold blendGains_f64
  by_cases h1 : blend ≤ zero_f64
  · rw [ite_eq_left h1]; exact hB
  rw [ite_eq_right h1]
  by_cases h2 : one_f64 ≤ blend
  · rw [ite_eq_left h2]; exact hC
  rw [ite_eq_right h2]
  -- The blend is finite and strictly between 0 and 1.
  have hm : blend.isFinite = true := by
    rcases float_cases_f64 blend with h | h | h | h
    · exact h
    · rw [hb] at h; cases h
    · exact absurd ((le_iff_unpack_f64 _ _).2 (by rw [h, unpack_one_f64]; rfl)) h2
    · exact absurd ((le_iff_unpack_f64 _ _).2 (by rw [h, unpack_zero_f64]; rfl)) h1
  have hm0 : 0 ≤ real_f64 blend := by
    rw [le_iff_real_f64 _ _ hm zero_isFinite_f64, real_f64_zero] at h1; linarith
  have hm1 : real_f64 blend ≤ 1 := by
    rw [le_iff_real_f64 _ _ one_isFinite_f64 hm, real_f64_one] at h2; linarith
  have key : ∀ x y : Float, x.isFinite = true ∧ 0 ≤ real_f64 x ∧ real_f64 x ≤ 1 →
      y.isFinite = true ∧ 0 ≤ real_f64 y ∧ real_f64 y ≤ 1 →
      (x + blend * (y - x)).isFinite = true ∧ 0 ≤ real_f64 (x + blend * (y - x)) ∧
        real_f64 (x + blend * (y - x)) ≤ 1 := by
    rintro x y ⟨hx, x0, x1⟩ ⟨hy, y0, y1⟩
    have hmax := maxFinite_f64_ge
    have hB1 : (4 : ℝ) ≤ 2 ^ 1020 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ 1020 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    generalize (2 : ℝ) ^ 1020 = B at hB1 hmax
    have a1 : |real_f64 y - real_f64 x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have hd := isFinite_sub_f64 y x hy hx (by linarith)
    have ed := real_sub_f64 y x hy hx hd
    have a2 : |real_f64 (y - x)| ≤ 1 := by rw [ed]; exact clip.abs_roundAt_le_one _ _ a1
    have a3 : |real_f64 blend * real_f64 (y - x)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hm0]; exact (mul_le_of_le_one_left (abs_nonneg _) hm1).trans a2
    have he := isFinite_mul_f64 blend (y - x) hm hd (by linarith)
    have ee := real_mul_f64 blend (y - x) hm hd he
    have a4 : |real_f64 (blend * (y - x))| ≤ 1 := by
      rw [ee]; exact clip.abs_roundAt_le_one _ _ a3
    have hf := isFinite_add_f64 x (blend * (y - x)) hx he (by
      have := abs_add_le (real_f64 x) (real_f64 (blend * (y - x)))
      rw [abs_of_nonneg x0] at this; linarith)
    refine ⟨hf, ?_⟩
    rw [real_add_f64 _ _ hx he hf]
    exact blend_unit_real FloatFormat.binary64 _ _ _ _ _ x0 x1 y0 y1 hm0 hm1
      (complex.roundAt_real_f64 x hx) ed (complex.roundAt_real_f64 _ hd) ee (by decide)
      roundAt_one_add_f64.le
  exact ⟨key _ _ hB.1 hC.1, key _ _ hB.2 hC.2⟩

/-- Subtracting a negated number is adding it, bit for bit. -/
theorem sub_neg_f64 (x y : Float) : x - -y = x + y := by
  change Float.ofModel (Float.Model.pack (UnpackedFloat.sub _ x.toModel.unpack
    (-y).toModel.unpack)) = Float.ofModel (Float.Model.pack (UnpackedFloat.add _
    x.toModel.unpack y.toModel.unpack))
  rw [unpack_neg_f64, unpacked_sub_neg]

/-- Adding a negated number is subtracting it, bit for bit. -/
theorem add_neg_f64 (x y : Float) : x + -y = x - y := by
  rw [← sub_neg_f64, complex.neg_neg_f64]

/-- **The constant-power law is symmetric**, bit for bit: for every `p` that is not NaN the gains
at `-p` are those at `p` exchanged. -/
theorem constantPower_f64_neg (p : Float) (hp : p.isNaN = false) :
    panGains_f64 .ConstantPower (-p) = (panGains_f64 .ConstantPower p).swap := by
  have hn : negOne_f64 = -one_f64 := by decide
  have ha : -p ≤ negOne_f64 ↔ one_f64 ≤ p := clip.neg_le_neg_one_f64 p
  have hb : one_f64 ≤ -p ↔ p ≤ negOne_f64 := clip.one_le_neg_f64 p
  by_cases h1 : p ≤ negOne_f64
  · rw [constantPower_f64_left p h1, constantPower_f64_right _ (hb.mpr h1)]; rfl
  by_cases h2 : one_f64 ≤ p
  · rw [constantPower_f64_right p h2, constantPower_f64_left _ (ha.mpr h2)]; rfl
  have hf : p.isFinite = true := by
    by_contra hf
    rcases clip.le_or_le_of_not_finite_f64 p (by simpa using hf) hp with h | h
    · exact h1 h
    · exact h2 h
  have l1 : -1 < real_f64 p := by
    rw [le_iff_real_f64 _ _ hf negOne_isFinite_f64, real_f64_negOne] at h1; exact not_le.mp h1
  have l2 : real_f64 p < 1 := by
    rw [le_iff_real_f64 _ _ one_isFinite_f64 hf, real_f64_one] at h2; exact not_le.mp h2
  have hc := clampPan_f64_of_mem p hf l1.le l2.le
  have hc' : clampPan_f64 (-p) = -p := clampPan_f64_of_mem _ (isFinite_neg_f64 p hf)
    (by rw [real_neg_f64 p hf]; linarith) (by rw [real_neg_f64 p hf]; linarith)
  simp only [panGains_f64, constantPowerGains_f64, panAngles_f64, hc, hc', h1, h2, ha, hb,
    ite_false, sub_neg_f64, add_neg_f64, Prod.swap]

/-! ## At rest -/

/-- `-1.0 * x = -x` in binary64, for every `x`, infinities and both zeros included. -/
theorem neg_one_mul_f64 (x : Float) : negOne_f64 * x = -x := by
  by_cases h : x.isFinite = true ∧ real_f64 x ≠ 0
  · obtain ⟨hx, h0⟩ := h
    have hb : |real_f64 negOne_f64 * real_f64 x| ≤ maxFinite_f64 := by
      rw [real_f64_negOne, neg_one_mul, abs_neg]; exact abs_real_le_maxFinite_f64 x hx
    have hf := isFinite_mul_f64 _ _ negOne_isFinite_f64 hx hb
    have hr : real_f64 (negOne_f64 * x) = -real_f64 x := by
      rw [real_mul_f64 _ _ negOne_isFinite_f64 hx hf, real_f64_negOne, neg_one_mul,
        ← real_neg_f64 x hx, complex.roundAt_real_f64 _ (isFinite_neg_f64 x hx)]
    exact mid_side.eq_of_real_f64_eq _ _ (hr.trans (real_neg_f64 x hx).symm)
      (by rw [hr]; exact neg_ne_zero.mpr h0)
  · change Float.ofModel (Float.Model.pack (UnpackedFloat.mul _ negOne_f64.toModel.unpack
      x.toModel.unpack)) = Float.ofModel (Float.Model.pack x.toModel.unpack.neg)
    congr 2
    rw [unpack_negOne_f64]
    cases hx : x.toModel.unpack with
    | infinity s => cases s <;> rfl
    | notANumber => rfl
    | zero s => cases s <;> rfl
    | finite s m e hm =>
      exfalso
      have hf : x.isFinite = true := by
        simp [Float.isFinite, Float.Model.isFinite, hx, UnpackedFloat.isFinite]
      have h0 : real_f64 x = 0 := by by_contra h0; exact h ⟨hf, h0⟩
      obtain ⟨s', hs'⟩ := delay.unpack_zero_of_real_eq_zero_f64 x hf h0
      rw [hx] at hs'; cases hs'

/-- **At rest, unchanged or negated.** With no glide in progress, the blend at `0` (the balance
law), the gain at `1` and the position at `+0` or `-0`, `process_f64` never fails and leaves the
state exactly as it was. A channel whose polarity is `1` comes out unchanged, and one whose polarity
is `-1` with each of its first `min(l.length, r.length)` samples replaced by exactly its negation
(Lean's `=`, which counts all NaNs as equal). -/
theorem process_f64_polarity (s : OutputStateF64) (l r : Slice Float)
    (hb0 : s.blend.remaining.val = 0) (hb : s.blend.value = zero_f64)
    (hg0 : s.gain.remaining.val = 0) (hp0 : s.pan.remaining.val = 0)
    (hl0 : s.sign_left.remaining.val = 0) (hr0 : s.sign_right.remaining.val = 0)
    (hg : s.gain.value = one_f64) (hp : s.pan.value = zero_f64 ∨ s.pan.value = -zero_f64) :
    process_f64 s l r ⦃ fun res => res.1 = s ∧
      (s.sign_left.value = one_f64 → res.2.1 = l) ∧
      (s.sign_right.value = one_f64 → res.2.2 = r) ∧
      (s.sign_left.value = negOne_f64 → res.2.1.val =
        l.val.mapIdx fun j x => if j < min l.val.length r.val.length then -x else x) ∧
      (s.sign_right.value = negOne_f64 → res.2.2.val =
        r.val.mapIdx fun j x => if j < min l.val.length r.val.length then -x else x) ⦄ := by
  have hpg : panGains_f64 .Balance s.pan.value = (one_f64, one_f64) := by
    rcases hp with h | h <;> rw [h]
    · exact balance_f64_center.1
    · exact balance_f64_center.2
  have hw : ∀ k, weightsAt_f64 s k = (s.sign_left.value, s.sign_right.value) := fun k => by
    simp only [weightsAt_f64, linear_smoother.valueAfter_f64, hb0, hg0, hp0, hl0, hr0,
      ite_true, weights_f64, hb, blendGains_f64_zero, hpg, hg, one_mul_f64]
  have hone : ∀ (n : ℕ) (xs : List Float),
      (xs.mapIdx fun j x => if j < n then one_f64 * x else x) = xs := fun n xs =>
    List.ext_getElem (by simp) (by simp [one_mul_f64])
  apply WP.spec_mono (process_f64_spec s l r)
  rintro res ⟨hs, hl, hr⟩
  simp only [hw, scaled] at hl hr
  refine ⟨hs.unique ⟨.of_rest hb0 _, .of_rest hg0 _, .of_rest hp0 _, .of_rest hl0 _,
      .of_rest hr0 _⟩,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [Slice.eq_iff, hl, h, hone]
  · rw [Slice.eq_iff, hr, h, hone]
  · simp only [hl, h, neg_one_mul_f64]
  · simp only [hr, h, neg_one_mul_f64]

/-- **Transparent at rest.** With no glide in progress, the blend at `0` (the balance law), gain and
both polarities at `1` and the position at `+0` or `-0`, `process_f64` never fails and returns the
state and both slices exactly as they were (Lean's `=`, which counts all NaNs as equal). -/
theorem process_f64_transparent (s : OutputStateF64) (l r : Slice Float)
    (hb0 : s.blend.remaining.val = 0) (hb : s.blend.value = zero_f64)
    (hg0 : s.gain.remaining.val = 0) (hp0 : s.pan.remaining.val = 0)
    (hl0 : s.sign_left.remaining.val = 0) (hr0 : s.sign_right.remaining.val = 0)
    (hg : s.gain.value = one_f64) (hp : s.pan.value = zero_f64 ∨ s.pan.value = -zero_f64)
    (hl : s.sign_left.value = one_f64) (hr : s.sign_right.value = one_f64) :
    process_f64 s l r = ok (s, l, r) := by
  obtain ⟨⟨t, a, b⟩, h, h1, h2, h3, -⟩ := delay.exists_ok_of_spec
    (process_f64_polarity s l r hb0 hb hg0 hp0 hl0 hr0 hg hp)
  rw [h]
  simp only at h1 h2 h3
  rw [h1, h2 hl, h3 hr]

end conjure_dsp_lib.output_stage

end
