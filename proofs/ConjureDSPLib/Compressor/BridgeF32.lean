module

public import ConjureDSPLib.Compressor.SpecF32
public import ConjureDSPLib.Compressor.Basic
public import ConjureDSPLib.Smoother.BridgeF32
public import ConjureDSPLib.Special.BesselF32

/-!
# The compressor in f32: exact facts and the detector's error bound

About the formulas of `SpecF32.lean`, which are what the Rust code computes. This file proves:

1. Below the knee, for every input level, infinite ones and NaN included: `gainComputer_f32_below`
   (the curve returns its input) and `gainReduction_f32_below` (the gain reduction is exactly 0).
   `below_of_negInf_f32`: `-∞` is below the knee for a finite threshold and knee width.
   `gainReduction_f32_silence`: so the gain reduction of silence is 0, given that libm's `log10f`
   returns `-∞` for it.
2. `gainComputer_f32_limiter`: with the ratio `+∞`, above the knee, the curve returns exactly the
   threshold.
3. `lt_iff_real_f32`: for finite floats, `<` is the order of their values.
4. `onePole_f32_error`: one one-pole step is within `poleErr` of exact arithmetic.
   `detectorStep_f32_nonneg`, `branchingStep_f32_nonneg`: one step of either detector keeps a
   state at least 0, and `le_peak_f32`: `y1` is at least the input.
5. `detectorRun_f32_error`: over a run of any length, the decoupled detector is within
   `detectorErr` of the same detector in exact arithmetic; `detectorRun_f32_error_example`: a
   numerical example.
-/

@[expose] public section

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open Float.Model (UnpackedFloat Format)

namespace conjure_dsp_lib.compressor

/-! ## The static curve: exact facts -/

/-- **Below the knee the curve returns its input**, for every input level, infinite ones and NaN
included, whenever the code's test `2 * (x_g - T) < -W` holds. -/
theorem gainComputer_f32_below (x_g T R W : Float32) (h : 2 * (x_g - T) < -W) :
    gainComputer_f32 x_g T R W = x_g := by
  simp only [gainComputer_f32, h, ↓reduceIte]

/-- **Below the knee the gain reduction is exactly 0**, for every input level, infinite ones and
NaN included, whenever the code's test `2 * (x_g - T) < -W` holds. -/
theorem gainReduction_f32_below (x_g T R W : Float32) (h : 2 * (x_g - T) < -W) :
    gainReduction_f32 x_g T R W = 0 := by
  simp only [gainReduction_f32, h, ↓reduceIte]

/-- A float is finite exactly when its unpacked form is. -/
theorem isFinite_unpack_f32 (x : Float32) (hx : x.isFinite = true) :
    x.toModel.unpack.isFinite = true := by
  simpa only [Float32.isFinite, Float32.Model.isFinite] using hx

/-- `x < y` for floats is Lean's comparison of their unpacked forms. -/
theorem lt_iff_unpack_f32 (x y : Float32) :
    x < y ↔ x.toModel.unpack.lt y.toModel.unpack = true := by
  show decide (x.toModel.unpack.lt y.toModel.unpack = true) = true ↔ _
  rw [decide_eq_true_iff]

/-- `-∞` minus a finite number is `-∞`. -/
theorem negInf_sub_f32 (x y : Float32) (hx : x.toModel.unpack = .infinity .negative)
    (hy : y.isFinite = true) : (x - y).toModel.unpack = .infinity .negative := by
  have hy' := isFinite_unpack_f32 y hy
  show (Float32.Model.pack (UnpackedFloat.sub Format.binary32 x.toModel.unpack
    y.toModel.unpack)).unpack = _
  rw [unpack_pack_f32, hx]
  cases hu : y.toModel.unpack <;> simp [hu, UnpackedFloat.isFinite] at hy' <;>
    simp only [UnpackedFloat.sub] <;> rfl

/-- `-∞` times a positive finite number (the first factor) is `-∞`. -/
theorem pos_mul_negInf_f32 (c x : Float32) (m : ℕ) (e : ℤ) (hm : 0 < m)
    (hc : c.toModel.unpack = .finite .positive m e hm)
    (hx : x.toModel.unpack = .infinity .negative) :
    (c * x).toModel.unpack = .infinity .negative := by
  show (Float32.Model.pack (UnpackedFloat.mul Format.binary32 c.toModel.unpack
    x.toModel.unpack)).unpack = _
  rw [unpack_pack_f32, hx, hc]
  simp only [UnpackedFloat.mul]
  rfl

/-- **`-∞` is below the knee** for a finite threshold and a finite knee width: the code's first
test holds. -/
theorem below_of_negInf_f32 (x_g T W : Float32) (hx : x_g.toModel.unpack = .infinity .negative)
    (hT : T.isFinite = true) (hW : W.isFinite = true) : 2 * (x_g - T) < -W := by
  have h2 := pos_mul_negInf_f32 2 (x_g - T) (2 ^ 23) (-22) (by decide) rfl
    (negInf_sub_f32 x_g T hx hT)
  have hW' := isFinite_unpack_f32 _ (isFinite_neg_f32 W hW)
  rw [lt_iff_unpack_f32, h2]
  cases hu : (-W).toModel.unpack with
  | finite s m e hm => cases s <;> rfl
  | zero s => cases s <;> rfl
  | _ => simp [hu, UnpackedFloat.isFinite] at hW'

/-- **Silence is not reduced.** For a finite threshold and a finite knee width, the gain
reduction of a side-chain sample `x` is 0 whenever libm's `log10f` returns `-∞` for the size of `x`,
as it should for 0. -/
theorem gainReduction_f32_silence (x T R W : Float32) (hT : T.isFinite = true)
    (hW : W.isFinite = true)
    (hlog : (libm.log10Model_f32 (if x < 0 then -x else x)).toModel.unpack =
      .infinity .negative) :
    gainReduction_f32 (levelDb_f32 x) T R W = 0 :=
  gainReduction_f32_below _ _ _ _ (below_of_negInf_f32 _ T W
    (pos_mul_negInf_f32 20 _ (5 * 2 ^ 21) (-19) (by decide) rfl hlog) hT hW)

/-- A finite number divided by an infinite one is a zero. -/
theorem div_inf_f32 (d R : Float32) (hd : d.isFinite = true)
    (hR : R.toModel.unpack = .infinity .positive) :
    ∃ s, (d / R).toModel.unpack = .zero s := by
  have hd' := isFinite_unpack_f32 d hd
  show ∃ s, (Float32.Model.pack (UnpackedFloat.div Format.binary32 d.toModel.unpack
    R.toModel.unpack)).unpack = .zero s
  rw [unpack_pack_f32, hR]
  cases hu : d.toModel.unpack with
  | finite s m e hm =>
    simp only [UnpackedFloat.div]
    cases s
    · exact ⟨.negative, rfl⟩
    · exact ⟨.positive, rfl⟩
  | zero s =>
    simp only [UnpackedFloat.div]
    cases s
    · exact ⟨.negative, rfl⟩
    · exact ⟨.positive, rfl⟩
  | _ => simp [hu, UnpackedFloat.isFinite] at hd'

/-- **An infinite ratio holds the output at the threshold.** With the ratio `+∞`, above the knee
(the code's first test fails and its second holds), with `x_g - T` finite as computed, the curve
returns exactly the threshold, unless the threshold is `-0` (bits `0x80000000`). -/
theorem gainComputer_f32_limiter (x_g T R W : Float32) (hR : R.toModel.unpack = .infinity .positive)
    (hd : (x_g - T).isFinite = true) (hT : T.toBits ≠ 0x80000000)
    (h1 : ¬ 2 * (x_g - T) < -W) (h2 : W < 2 * (x_g - T)) : gainComputer_f32 x_g T R W = T := by
  simp only [gainComputer_f32, h1, h2, ↓reduceIte]
  obtain ⟨s, hs⟩ := div_inf_f32 _ R hd hR
  exact add_zero_of_ne_negZero_f32 T _ s hs hT

/-! ## The detectors: signs -/

/-- For finite binary32 numbers, the IEEE comparison `a < b` holds exactly when the value of `a`
is below that of `b`. -/
theorem lt_iff_real_f32 (a b : Float32) (ha : a.isFinite = true) (hb : b.isFinite = true) :
    a < b ↔ real_f32 a < real_f32 b := by
  have hca := special.unpack_canonical Format.binary32 a.toModel.toBits.toBitVec ha
  have hcb := special.unpack_canonical Format.binary32 b.toModel.toBits.toBitVec hb
  rw [lt_iff_unpack_f32, real_f32_eq_unpack, real_f32_eq_unpack]
  exact unpacked_lt_iff _ _ _ _ hca hcb

/-- The stored `1 - α`, for a finite `α` with a value in `[0, 1]`: finite, with a value in
`[0, 1]`. -/
theorem one_sub_mem_f32 (α : Float32) (hα : α.isFinite = true) (h0 : 0 ≤ real_f32 α)
    (h1 : real_f32 α ≤ 1) :
    (1 - α).isFinite = true ∧ 0 ≤ real_f32 (1 - α) ∧ real_f32 (1 - α) ≤ 1 := by
  have hf := smoother.isFinite_one_sub_f32_of_abs_le_one α hα (abs_le.mpr ⟨by linarith, h1⟩)
  have e := real_sub_f32 1 α smoother.one_isFinite_f32 hα hf
  rw [smoother.real_f32_one] at e
  refine ⟨hf, ?_, ?_⟩
  · rw [e]; exact special.roundAt_nonneg_f32 (by linarith)
  · rw [e]
    have := Model.roundAt_mono FloatFormat.binary32 (by linarith : 1 - real_f32 α ≤ 1)
    rwa [Model.roundAt_one] at this

/-- `2^127` is at most the largest finite binary32 value, and `u` and `η` are as small as the
error argument needs. -/
theorem sizes_f32 : (8 : ℝ) * 2 ^ 124 ≤ maxFinite_f32 ∧ 0 ≤ unitRoundoff_f32 ∧
    unitRoundoff_f32 ≤ 1 / 16 ∧ 0 ≤ underflowErr_f32 ∧
    underflowErr_f32 ≤ unitRoundoff_f32 / 2 := by
  refine ⟨maxFinite_f32_ge, (Model.unitRoundoffAt_pos _).le, unitRoundoff_f32_le,
    underflowErr_f32_nonneg, ?_⟩
  rw [underflowErr_f32_eq, unitRoundoff_f32_eq,
    show ((2 : ℝ) ^ (-24 : ℤ)) / 2 = 2 ^ (-25 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- **One one-pole step.** For a finite `α` with a value in `[0, 1]`, and `y`, `x` finite with
values at most `B ≤ 2^124` in size, `α * y + (1 - α) * x` is finite, and within
`poleErr u η B = 4·(u·B + η)` of the exact step. -/
theorem onePole_f32_error (α y x : Float32) (B : ℝ) (hα : α.isFinite = true)
    (hy : y.isFinite = true) (hx : x.isFinite = true) (h0 : 0 ≤ real_f32 α)
    (h1 : real_f32 α ≤ 1) (hyB : |real_f32 y| ≤ B) (hxB : |real_f32 x| ≤ B)
    (hB : B ≤ 2 ^ 124) :
    (onePole_f32 α y x).isFinite = true ∧
      |real_f32 (onePole_f32 α y x) - onePole_real (real_f32 α) (real_f32 y) (real_f32 x)| ≤
        poleErr unitRoundoff_f32 underflowErr_f32 B := by
  obtain ⟨hmax, hu0, hu1, hη0, hηu⟩ := sizes_f32
  obtain ⟨hcf, hc0, hc1⟩ := one_sub_mem_f32 α hα h0 h1
  have hP1 : (1 : ℝ) ≤ 2 ^ 124 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 124 = P at hmax hB hP1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hyB
  have b1 : |real_f32 α * real_f32 y| ≤ B := by
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans hyB
  have b2 : |real_f32 (1 - α) * real_f32 x| ≤ B := by
    rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans hxB
  have fp := isFinite_mul_f32 α y hα hy (by linarith)
  have fq := isFinite_mul_f32 (1 - α) x hcf hx (by linarith)
  have ep := abs_real_mul_sub_le_f32 α y hα hy fp
  have eq := abs_real_mul_sub_le_f32 (1 - α) x hcf hx fq
  have bp := mid_side.abs_le_of_round_f32 _ _ ep
  have bq := mid_side.abs_le_of_round_f32 _ _ eq
  have fz : (α * y + (1 - α) * x).isFinite = true :=
    isFinite_add_f32 _ _ fp fq ((abs_add_le _ _).trans (by linarith))
  refine ⟨fz, ?_⟩
  exact poleErr_of_roundings h0 h1 hu0 hu1 hη0 hηu hyB hxB hc0
    (smoother.coeff_f32_error α hα hcf) ep eq (abs_real_add_sub_le_f32 _ _ fp fq fz)

/-- A one-pole step with a finite result keeps the sign: for finite numbers with `α` in `[0, 1]`
and `y`, `x` at least 0, the result is at least 0. -/
theorem onePole_f32_nonneg (α y x : Float32) (hα : α.isFinite = true) (hy : y.isFinite = true)
    (hx : x.isFinite = true) (h0 : 0 ≤ real_f32 α) (h1 : real_f32 α ≤ 1)
    (hy0 : 0 ≤ real_f32 y) (hx0 : 0 ≤ real_f32 x)
    (hf : (onePole_f32 α y x).isFinite = true) : 0 ≤ real_f32 (onePole_f32 α y x) := by
  obtain ⟨hcf, hc0, hc1⟩ := one_sub_mem_f32 α hα h0 h1
  have fp : (α * y).isFinite = true := by
    refine isFinite_mul_f32 α y hα hy ?_
    rw [abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (abs_real_le_maxFinite_f32 y hy)
  have fq : ((1 - α) * x).isFinite = true := by
    refine isFinite_mul_f32 (1 - α) x hcf hx ?_
    rw [abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans (abs_real_le_maxFinite_f32 x hx)
  unfold onePole_f32 at hf ⊢
  rw [real_add_f32 _ _ fp fq hf]
  refine special.roundAt_nonneg_f32 (add_nonneg ?_ ?_)
  · rw [real_mul_f32 _ _ hα hy fp]; exact special.roundAt_nonneg_f32 (mul_nonneg h0 hy0)
  · rw [real_mul_f32 _ _ hcf hx fq]; exact special.roundAt_nonneg_f32 (mul_nonneg hc0 hx0)

/-- The peak stage's value is the larger of the two it chooses from, for finite numbers. -/
theorem real_peak_f32 (αR y1 x : Float32) (hx : x.isFinite = true)
    (hf : (onePole_f32 αR y1 x).isFinite = true) :
    (peak_f32 αR y1 x).isFinite = true ∧
      real_f32 (peak_f32 αR y1 x) = max (real_f32 x) (real_f32 (onePole_f32 αR y1 x)) := by
  unfold peak_f32
  split_ifs with h
  · rw [lt_iff_real_f32 _ _ hf hx] at h
    exact ⟨hx, (max_eq_left h.le).symm⟩
  · rw [lt_iff_real_f32 _ _ hf hx, not_lt] at h
    exact ⟨hf, (max_eq_right h).symm⟩

/-- **`y1` is at least the input**, exactly, for finite numbers and no overflow. -/
theorem le_peak_f32 (αR y1 x : Float32) (hx : x.isFinite = true)
    (hf : (onePole_f32 αR y1 x).isFinite = true) :
    real_f32 x ≤ real_f32 (peak_f32 αR y1 x) := by
  rw [(real_peak_f32 αR y1 x hx hf).2]; exact le_max_left _ _

/-- `poleErr` at `2^123` is at most `2^123`. -/
theorem poleErr_f32_le : poleErr unitRoundoff_f32 underflowErr_f32 (2 ^ 123) ≤ 2 ^ 123 := by
  have hP1 : (1 : ℝ) ≤ 2 ^ 123 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 123 = P at hP1
  have hu : unitRoundoff_f32 ≤ 1 / 32 := complex.unitRoundoff_f32_le_32
  have hη : underflowErr_f32 ≤ unitRoundoff_f32 / 2 := sizes_f32.2.2.2.2
  unfold poleErr
  nlinarith

/-- **The decoupled detector keeps its state at least 0** (eq. 17). For finite coefficients with
values in `[0, 1]`, and a finite state and input with values in `[0, 2^123]`, the new state is
finite, both its parts are at least 0, and `y1` is at least the input. -/
theorem detectorStep_f32_nonneg (αA αR : Float32) (s : StateF32) (x : Float32)
    (hA : αA.isFinite = true) (hR : αR.isFinite = true) (h1 : s.y1.isFinite = true)
    (hl : s.y_l.isFinite = true) (hx : x.isFinite = true)
    (hA0 : 0 ≤ real_f32 αA) (hA1 : real_f32 αA ≤ 1) (hR0 : 0 ≤ real_f32 αR)
    (hR1 : real_f32 αR ≤ 1) (h10 : 0 ≤ real_f32 s.y1) (h1B : real_f32 s.y1 ≤ 2 ^ 123)
    (hl0 : 0 ≤ real_f32 s.y_l) (hlB : real_f32 s.y_l ≤ 2 ^ 123)
    (hx0 : 0 ≤ real_f32 x) (hxB : real_f32 x ≤ 2 ^ 123) :
    (detectorStep_f32 αA αR s x).y1.isFinite = true ∧
      (detectorStep_f32 αA αR s x).y_l.isFinite = true ∧
      0 ≤ real_f32 (detectorStep_f32 αA αR s x).y1 ∧
      0 ≤ real_f32 (detectorStep_f32 αA αR s x).y_l ∧
      real_f32 x ≤ real_f32 (detectorStep_f32 αA αR s x).y1 := by
  have hpow : (2 : ℝ) ^ 124 = 2 * 2 ^ 123 := by rw [← pow_succ']
  have hpos : (0 : ℝ) ≤ 2 ^ 123 := by positivity
  have hd := poleErr_f32_le
  obtain ⟨ft, et⟩ := onePole_f32_error αR s.y1 x (2 ^ 123) hR h1 hx hR0 hR1
    (by rwa [abs_of_nonneg h10]) (by rwa [abs_of_nonneg hx0])
    (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hm := onePole_real_mem hR0 hR1 (Set.mem_Icc.mpr ⟨h10, h1B⟩) (Set.mem_Icc.mpr ⟨hx0, hxB⟩)
  obtain ⟨fp, ep⟩ := real_peak_f32 αR s.y1 x hx ft
  have hp0 : 0 ≤ real_f32 (peak_f32 αR s.y1 x) := by rw [ep]; exact hx0.trans (le_max_left _ _)
  have hpB : real_f32 (peak_f32 αR s.y1 x) ≤ 2 ^ 124 := by
    rw [ep, hpow]
    have h3 := (abs_le.mp et).2
    have h4 := hm.2
    clear hpow
    generalize (2 : ℝ) ^ 123 = P at *
    exact max_le (by linarith) (by linarith)
  obtain ⟨fl, -⟩ := onePole_f32_error αA s.y_l (peak_f32 αR s.y1 x) (2 ^ 124) hA hl fp hA0 hA1
    (by rw [abs_of_nonneg hl0, hpow]; clear hpow; generalize (2 : ℝ) ^ 123 = P at *; linarith)
    (by rwa [abs_of_nonneg hp0]) le_rfl
  exact ⟨fp, fl, hp0, onePole_f32_nonneg αA _ _ hA hl fp hA0 hA1 hl0 hp0 fl,
    le_peak_f32 αR s.y1 x hx ft⟩

/-- **The branching detector keeps its state at least 0** (eq. 16). For finite coefficients with
values in `[0, 1]`, and a finite `y_l` and input with values in `[0, 2^124]`, the new `y_l` is
finite and at least 0. -/
theorem branchingStep_f32_nonneg (αA αR : Float32) (s : StateF32) (x : Float32)
    (hA : αA.isFinite = true) (hR : αR.isFinite = true)
    (hl : s.y_l.isFinite = true) (hx : x.isFinite = true)
    (hA0 : 0 ≤ real_f32 αA) (hA1 : real_f32 αA ≤ 1) (hR0 : 0 ≤ real_f32 αR)
    (hR1 : real_f32 αR ≤ 1) (hl0 : 0 ≤ real_f32 s.y_l) (hlB : real_f32 s.y_l ≤ 2 ^ 124)
    (hx0 : 0 ≤ real_f32 x) (hxB : real_f32 x ≤ 2 ^ 124) :
    (branchingStep_f32 αA αR s x).y_l.isFinite = true ∧
      0 ≤ real_f32 (branchingStep_f32 αA αR s x).y_l := by
  have key : ∀ α : Float32, α.isFinite = true → 0 ≤ real_f32 α → real_f32 α ≤ 1 →
      (onePole_f32 α s.y_l x).isFinite = true ∧ 0 ≤ real_f32 (onePole_f32 α s.y_l x) := by
    intro α hα h0 h1
    obtain ⟨f, -⟩ := onePole_f32_error α s.y_l x (2 ^ 124) hα hl hx h0 h1
      (by rwa [abs_of_nonneg hl0]) (by rwa [abs_of_nonneg hx0]) le_rfl
    exact ⟨f, onePole_f32_nonneg α _ _ hα hl hx h0 h1 hl0 hx0 f⟩
  unfold branchingStep_f32
  dsimp only
  split_ifs
  · exact key αA hA hA0 hA1
  · exact key αR hR hR0 hR1

/-! ## The error bound over a run -/

/-- The error bound for a run, from a computed state that is already within the bound of the exact
one: the induction behind `detectorRun_f32_error`. -/
theorem detectorRun_f32_error_aux (αA αR : Float32) (X B : ℝ)
    (hA : αA.isFinite = true) (hR : αR.isFinite = true)
    (hA0 : 0 ≤ real_f32 αA) (hA1 : real_f32 αA < 1) (hR0 : 0 ≤ real_f32 αR)
    (hR1 : real_f32 αR < 1) (hB0 : 0 ≤ B)
    (hXB : X + detectorErr (real_f32 αA) (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B ≤ B)
    (hB : B ≤ 2 ^ 124) (xs : List Float32) (s : StateF32) (t : ℝ × ℝ)
    (hxs : ∀ x ∈ xs, x.isFinite = true ∧ |real_f32 x| ≤ X)
    (h1 : s.y1.isFinite = true) (hl : s.y_l.isFinite = true) (ht1 : |t.1| ≤ X) (ht2 : |t.2| ≤ X)
    (he1 : |real_f32 s.y1 - t.1| ≤ peakErr (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B)
    (he2 : |real_f32 s.y_l - t.2| ≤
      detectorErr (real_f32 αA) (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B) :
    ((detectorRun_f32 αA αR s xs).1.y1.isFinite = true ∧
      (detectorRun_f32 αA αR s xs).1.y_l.isFinite = true ∧
      |real_f32 (detectorRun_f32 αA αR s xs).1.y1 -
        (detectorRun_real (real_f32 αA) (real_f32 αR) t (xs.map real_f32)).1.1| ≤
          peakErr (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B ∧
      |real_f32 (detectorRun_f32 αA αR s xs).1.y_l -
        (detectorRun_real (real_f32 αA) (real_f32 αR) t (xs.map real_f32)).1.2| ≤
          detectorErr (real_f32 αA) (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B) ∧
    List.Forall₂ (fun y z => y.isFinite = true ∧ |real_f32 y - z| ≤
        detectorErr (real_f32 αA) (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B)
      (detectorRun_f32 αA αR s xs).2
      (detectorRun_real (real_f32 αA) (real_f32 αR) t (xs.map real_f32)).2 := by
  obtain ⟨-, hu0, -, hη0, -⟩ := sizes_f32
  have hδ0 : 0 ≤ poleErr unitRoundoff_f32 underflowErr_f32 B := by unfold poleErr; positivity
  have hP0 : 0 ≤ peakErr (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B :=
    div_nonneg hδ0 (by linarith)
  have hPE : peakErr (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B ≤
      detectorErr (real_f32 αA) (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B :=
    le_add_of_nonneg_left (div_nonneg hδ0 (by linarith))
  -- A computed value within the bound of an exact one of size at most `X` is at most `B`.
  have size : ∀ {v w : ℝ}, |w| ≤ X → |v - w| ≤
      detectorErr (real_f32 αA) (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B → |v| ≤ B := by
    intro v w hw hv
    have := abs_sub_abs_le_abs_sub v w
    linarith
  induction xs generalizing s t with
  | nil => exact ⟨⟨h1, hl, he1, he2⟩, List.Forall₂.nil⟩
  | cons x xs ih =>
    obtain ⟨hx, hxX⟩ := hxs x List.mem_cons_self
    have hxB : |real_f32 x| ≤ B := by linarith [hP0.trans hPE]
    obtain ⟨ft, et⟩ := onePole_f32_error αR s.y1 x B hR h1 hx hR0 hR1.le
      (size ht1 (he1.trans hPE)) hxB hB
    obtain ⟨fp, ep⟩ := real_peak_f32 αR s.y1 x hx ft
    have k1 := peakErr_step hR0 hR1 he1 et
    rw [← ep] at k1
    obtain ⟨m1, m2⟩ := detectorStep_real_mem hA0 hA1.le hR0 hR1.le
      (Set.mem_Icc.mpr (abs_le.mp ht1)) (Set.mem_Icc.mpr (abs_le.mp ht2))
      (Set.mem_Icc.mpr (abs_le.mp hxX))
    have m1' := abs_le.mpr (Set.mem_Icc.mp m1)
    have m2' := abs_le.mpr (Set.mem_Icc.mp m2)
    obtain ⟨fl, el⟩ := onePole_f32_error αA s.y_l (peak_f32 αR s.y1 x) B hA hl fp hA0 hA1.le
      (size ht2 he2) (size m1' (k1.trans hPE)) hB
    have k2 := detectorErr_step hA0 hA1 k1 he2 el
    obtain ⟨r1, r2⟩ := ih (detectorStep_f32 αA αR s x)
      (detectorStep_real (real_f32 αA) (real_f32 αR) t (real_f32 x))
      (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) fp fl m1' m2' k1 k2
    exact ⟨r1, List.Forall₂.cons ⟨fl, k2⟩ r2⟩

/-- **The detector's error bound, f32.** Let `αA`, `αR` be finite with values in `[0, 1)`, and let
the starting state and every input be finite, with values at most `X` in size. If, for some `B`
with `0 ≤ B ≤ 2^124`, `X + E ≤ B`, where
`E = detectorErr αA αR u η B = 4·(u·B + η)·(1/(1 - αA) + 1/(1 - αR))`, then for a run of any length
every output `y_l`, and the final `y_l`, is finite and within `E` of the same value of the detector
run in exact arithmetic on the stored coefficients, starting state and inputs; the final `y1` is
finite and within `4·(u·B + η)/(1 - αR)` of its exact value. Here `u = 2^-24` and
`η = 2^-150`. -/
theorem detectorRun_f32_error (αA αR : Float32) (s : StateF32) (xs : List Float32) (X B : ℝ)
    (hA : αA.isFinite = true) (hR : αR.isFinite = true)
    (hA0 : 0 ≤ real_f32 αA) (hA1 : real_f32 αA < 1) (hR0 : 0 ≤ real_f32 αR)
    (hR1 : real_f32 αR < 1) (h1 : s.y1.isFinite = true) (hl : s.y_l.isFinite = true)
    (h1X : |real_f32 s.y1| ≤ X) (hlX : |real_f32 s.y_l| ≤ X)
    (hxs : ∀ x ∈ xs, x.isFinite = true ∧ |real_f32 x| ≤ X) (hB0 : 0 ≤ B)
    (hXB : X + detectorErr (real_f32 αA) (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B ≤ B)
    (hB : B ≤ 2 ^ 124) :
    ((detectorRun_f32 αA αR s xs).1.y1.isFinite = true ∧
      (detectorRun_f32 αA αR s xs).1.y_l.isFinite = true ∧
      |real_f32 (detectorRun_f32 αA αR s xs).1.y1 -
        (detectorRun_real (real_f32 αA) (real_f32 αR) (real_f32 s.y1, real_f32 s.y_l)
          (xs.map real_f32)).1.1| ≤ peakErr (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B ∧
      |real_f32 (detectorRun_f32 αA αR s xs).1.y_l -
        (detectorRun_real (real_f32 αA) (real_f32 αR) (real_f32 s.y1, real_f32 s.y_l)
          (xs.map real_f32)).1.2| ≤
          detectorErr (real_f32 αA) (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B) ∧
    List.Forall₂ (fun y z => y.isFinite = true ∧ |real_f32 y - z| ≤
        detectorErr (real_f32 αA) (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B)
      (detectorRun_f32 αA αR s xs).2
      (detectorRun_real (real_f32 αA) (real_f32 αR) (real_f32 s.y1, real_f32 s.y_l)
        (xs.map real_f32)).2 := by
  obtain ⟨-, hu0, -, hη0, -⟩ := sizes_f32
  have hδ0 : 0 ≤ poleErr unitRoundoff_f32 underflowErr_f32 B := by unfold poleErr; positivity
  have hP0 : 0 ≤ peakErr (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B :=
    div_nonneg hδ0 (by linarith)
  have hE0 : 0 ≤ detectorErr (real_f32 αA) (real_f32 αR) unitRoundoff_f32 underflowErr_f32 B :=
    add_nonneg (div_nonneg hδ0 (by linarith)) hP0
  exact detectorRun_f32_error_aux αA αR X B hA hR hA0 hA1 hR0 hR1 hB0 hXB hB xs s _ hxs h1 hl
    h1X hlX (by simpa using hP0) (by simpa using hE0)

/-- **A numerical example, f32.** For coefficients with values in `[0, 0.9999]`, the conditions of
`detectorRun_f32_error` on `B` hold with `X = 100` and `B = 101`, and its bound is at most `0.5`:
for gain reductions and a starting state at most 100 dB in size, every output is within `0.5` dB
of exact arithmetic. -/
theorem detectorRun_f32_error_example (αA αR : ℝ) (hA : αA ≤ 0.9999) (hR : αR ≤ 0.9999) :
    detectorErr αA αR unitRoundoff_f32 underflowErr_f32 101 ≤ 0.5 ∧
      100 + detectorErr αA αR unitRoundoff_f32 underflowErr_f32 101 ≤ 101 ∧
      (101 : ℝ) ≤ 2 ^ 124 := by
  obtain ⟨-, hu0, -, hη0, -⟩ := sizes_f32
  have h := detectorErr_le hA hR (by norm_num) hu0 hη0 (by norm_num : (0 : ℝ) ≤ 101)
  have hb : 8 * (unitRoundoff_f32 * 101 + underflowErr_f32) / (1 - 0.9999) ≤ 0.5 := by
    have h2 : underflowErr_f32 ≤ 2 ^ (-60 : ℤ) := by
      rw [underflowErr_f32_eq]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [unitRoundoff_f32_eq, div_le_iff₀ (by norm_num)]
    norm_num at h2 ⊢
    linarith
  refine ⟨h.trans hb, by linarith, ?_⟩
  calc (101 : ℝ) ≤ 2 ^ 7 := by norm_num
    _ ≤ 2 ^ 124 := pow_le_pow_right₀ (by norm_num) (by norm_num)

end conjure_dsp_lib.compressor

end
