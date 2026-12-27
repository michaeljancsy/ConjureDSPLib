module

public import ConjureDSPLib.CastFloat
public import ConjureDSPLib.Compressor.SpecF32
public import ConjureDSPLib.Compressor.BridgeF64
public import ConjureDSPLib.Clip.BridgeF32
public import ConjureDSPLib.Special.Basic

/-!
# The compressor on f32 audio: exact facts and the detector's error bound

About the formulas of `SpecF32.lean`, which are what the Rust code computes. This file proves:

1. Below the knee, for every input level, infinite ones and NaN included: `gainComputer_f32_below`
   (the curve returns its input) and `gainReduction_f32_below` (the gain reduction is exactly 0).
   `below_of_negInf_f32`: `-∞` is below the knee for a finite threshold and knee width.
   `gainReduction_f32_silence`: so the gain reduction of silence is 0, given that libm's `log10f`
   returns `-∞` for it.
2. `gainComputer_f32_limiter`: with the ratio `+∞`, above the knee, the curve returns exactly the
   threshold.
3. `finiteOr_f32_of_finite`, `finiteOr_f32_of_not_finite`: the test for finite numbers is right.
   `process_f32_state_finite`, `process_sidechain_f32_state_finite`: the compressor leaves a finite
   state. `gainStep_f32_not_finite`: a gain reduction that is not finite moves the detector as one
   of 0 does.
4. `levelRun_f32_error`: over a run of any length, each smoothed gain reduction, as rounded to
   binary32 for the gain, is within `E + (u·(X + E) + η)` of the same detector in exact arithmetic,
   with `E` the binary64 detector's `detectorErr` and binary32's `u` and `η`;
   `levelRun_f32_error_example`: a numerical example.
-/

@[expose] public section

open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open Float.Model (UnpackedFloat Format)

namespace conjure_dsp_lib.compressor

/-! ## The static curve: exact facts -/

/-- **Below the knee the curve returns its input**, for every input level, infinite ones and NaN
included, whenever the code's test `2 * (x_g - T) < -W` holds. -/
theorem gainComputer_f32_below (T R W x_g : Float32) (h : 2 * (x_g - T) < -W) :
    gainComputer_f32 T R W x_g = x_g := by
  simp only [gainComputer_f32, h, ↓reduceIte]

/-- **Below the knee the gain reduction is exactly 0**, for every input level, infinite ones and
NaN included, whenever the code's test `2 * (x_g - T) < -W` holds. -/
theorem gainReduction_f32_below (T R W x_g : Float32) (h : 2 * (x_g - T) < -W) :
    gainReduction_f32 T R W x_g = 0 := by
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
    gainReduction_f32 T R W (levelDb_f32 x) = 0 :=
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
theorem gainComputer_f32_limiter (T R W x_g : Float32) (hR : R.toModel.unpack = .infinity .positive)
    (hd : (x_g - T).isFinite = true) (hT : T.toBits ≠ 0x80000000)
    (h1 : ¬ 2 * (x_g - T) < -W) (h2 : W < 2 * (x_g - T)) : gainComputer_f32 T R W x_g = T := by
  simp only [gainComputer_f32, h1, h2, ↓reduceIte]
  obtain ⟨s, hs⟩ := div_inf_f32 _ R hd hR
  exact add_zero_of_ne_negZero_f32 T _ s hs hT

/-! ## The test for finite numbers -/

/-- The value of `f32::MAX`. -/
theorem real_max_f32 : Aeneas.Std.core.f32.F32.MAX.isFinite = true ∧
    real_f32 Aeneas.Std.core.f32.F32.MAX = maxFinite_f32 := by
  refine ⟨by decide, ?_⟩
  rw [special.real_f32_of_unpack (m := 2 ^ 24 - 1) (e := 104) (h := by decide) rfl,
    maxFinite_f32_eq]
  norm_num

/-- **A finite number passes the test.** -/
theorem finiteOr_f32_of_finite (v w : Float32) (hv : v.isFinite = true) : finiteOr_f32 v w = v := by
  have hn : ∀ z : Float32, z.isFinite = true → z.toModel.unpack.isNaN = false := fun z hz => by
    have hz' := isFinite_unpack_f32 z hz
    revert hz'
    cases z.toModel.unpack <;> simp [UnpackedFloat.isFinite, UnpackedFloat.isNaN]
  have le : ∀ x y : Float32, x.isFinite = true → y.isFinite = true → real_f32 x ≤ real_f32 y →
      x ≤ y := fun x y hx hy h => by
    rw [← not_lt, ← special.lt_iff_real_f32 y x hy hx, lt_iff_unpack_f32,
      special.unpacked_lt_eq_not_le _ _ (hn y hy) (hn x hx)] at h
    rw [clip.le_iff_unpack_f32]
    simpa using h
  obtain ⟨hm, hr⟩ := real_max_f32
  have hb := abs_le.mp (abs_real_le_maxFinite_f32 v hv)
  have h1 := le _ v (isFinite_neg_f32 _ hm) hv (by rw [real_neg_f32 _ hm, hr]; exact hb.1)
  have h2 := le v _ hv hm (by rw [hr]; exact hb.2)
  simp only [finiteOr_f32, h1, h2, ↓reduceIte]

/-- **An infinite number or a NaN fails the test.** -/
theorem finiteOr_f32_of_not_finite (v w : Float32) (hv : v.isFinite = false) :
    finiteOr_f32 v w = w := by
  unfold finiteOr_f32
  split_ifs with h1 h2
  · exfalso
    have e1 : (-Aeneas.Std.core.f32.F32.MAX).toModel.unpack =
        .finite .negative (2 ^ 24 - 1) 104 (by decide) := rfl
    have e2 : Aeneas.Std.core.f32.F32.MAX.toModel.unpack =
        .finite .positive (2 ^ 24 - 1) 104 (by decide) := rfl
    rw [clip.le_iff_unpack_f32, e1] at h1
    rw [clip.le_iff_unpack_f32, e2] at h2
    simp only [Float32.isFinite, Float32.Model.isFinite] at hv
    cases hu : v.toModel.unpack with
    | infinity s =>
      rw [hu] at h1 h2
      cases s <;> simp [UnpackedFloat.le, UnpackedFloat.compare] at h1 h2
    | notANumber => rw [hu] at h1; simp [UnpackedFloat.le, UnpackedFloat.compare] at h1
    | zero s => simp [hu, UnpackedFloat.isFinite] at hv
    | finite s m e hm => simp [hu, UnpackedFloat.isFinite] at hv
  · rfl
  · rfl

/-- With a finite number to fall back on, the result is finite. -/
theorem finiteOr_f32_finite (v w : Float32) (hw : w.isFinite = true) :
    (finiteOr_f32 v w).isFinite = true := by
  cases hv : v.isFinite with
  | true => rwa [finiteOr_f32_of_finite v w hv]
  | false => rwa [finiteOr_f32_of_not_finite v w hv]

/-- A gain reduction that is not finite moves the detector as one of 0 does. -/
theorem gainStep_f32_not_finite (p : ParamsF32) (s : StateF64) (side : Float32)
    (h : (reduction_f32 p side).isFinite = false) :
    (gainStep_f32 p s side).2 = detectorStep_f64 p.alpha_a p.alpha_r s 0 :=
  detectorStep_f64_not_finite _ _ _ _ (castToFloat_not_finite _ h)

/-- A run of the compressor from a finite state, or of at least one sample from any state, leaves a
finite state. -/
theorem filt_f32_finite (p : ParamsF32) (s : StateF64) (side audio : List Float32)
    (h : (s.y1.isFinite = true ∧ s.y_l.isFinite = true) ∨ (side ≠ [] ∧ audio ≠ [])) :
    (filt_f32 p s side audio).1.y1.isFinite = true ∧
      (filt_f32 p s side audio).1.y_l.isFinite = true := by
  induction side generalizing s audio with
  | nil => rw [filt_f32_nil_left]; exact h.resolve_right fun h => h.1 rfl
  | cons x side ih =>
    cases audio with
    | nil => rw [filt_f32_nil_right]; exact h.resolve_right fun h => h.2 rfl
    | cons a audio => exact ih _ _ (Or.inl (detectorStep_f64_finite _ _ _ _))

open Aeneas Aeneas.Std Result in
/-- **The compressor's state is finite after every block**, for any settings and any samples,
infinite ones and NaN included, from a finite state, or from any state if the block is not empty. -/
theorem process_f32_state_finite (p : ParamsF32) (s : StateF64) (audio : Slice Float32)
    (h : (s.y1.isFinite = true ∧ s.y_l.isFinite = true) ∨ 0 < audio.length) :
    process_f32 p s audio ⦃ fun r => r.1.y1.isFinite = true ∧ r.1.y_l.isFinite = true ⦄ := by
  apply WP.spec_mono (process_f32_spec p s audio)
  rintro r ⟨-, h1⟩
  rw [h1]
  have hne : 0 < audio.length → audio.val ≠ [] := List.ne_nil_of_length_pos
  exact filt_f32_finite p s _ _ (h.imp id fun h => ⟨hne h, hne h⟩)

open Aeneas Aeneas.Std Result in
/-- **The compressor's state is finite after every block**, for any settings, audio and side chain,
infinite samples and NaN included, from a finite state, or from any state if neither slice is
empty. -/
theorem process_sidechain_f32_state_finite (p : ParamsF32) (s : StateF64)
    (side audio : Slice Float32) (h : (s.y1.isFinite = true ∧ s.y_l.isFinite = true) ∨
      (0 < side.length ∧ 0 < audio.length)) :
    process_sidechain_f32 p s side audio ⦃ fun r =>
      r.1.y1.isFinite = true ∧ r.1.y_l.isFinite = true ⦄ := by
  apply WP.spec_mono (process_sidechain_f32_spec p s side audio)
  rintro r ⟨-, h1⟩
  rw [h1]
  exact filt_f32_finite p s _ _
    (h.imp id fun h => ⟨List.ne_nil_of_length_pos h.1, List.ne_nil_of_length_pos h.2⟩)

/-! ## The detector's error bound -/

/-- Every output of the exact detector is at most `X` in size if the starting state and the inputs
are. -/
theorem detectorRun_real_abs_le {αA αR X : ℝ} (hA0 : 0 ≤ αA) (hA1 : αA ≤ 1) (hR0 : 0 ≤ αR)
    (hR1 : αR ≤ 1) (xs : List ℝ) (t : ℝ × ℝ) (hxs : ∀ x ∈ xs, |x| ≤ X) (h1 : |t.1| ≤ X)
    (h2 : |t.2| ≤ X) : ∀ z ∈ (detectorRun_real αA αR t xs).2, |z| ≤ X := by
  induction xs generalizing t with
  | nil => simp [detectorRun_real]
  | cons x xs ih =>
    obtain ⟨m1, m2⟩ := detectorStep_real_mem hA0 hA1 hR0 hR1 (Set.mem_Icc.mpr (abs_le.mp h1))
      (Set.mem_Icc.mpr (abs_le.mp h2)) (Set.mem_Icc.mpr (abs_le.mp (hxs x (by simp))))
    have m2' := abs_le.mpr (Set.mem_Icc.mp m2)
    intro z hz
    simp only [detectorRun_real, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact m2'
    · exact ih _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        (abs_le.mpr (Set.mem_Icc.mp m1)) m2' z hz

/-- **The detector's error bound for f32 audio.** Let the binary64 coefficients `αA`, `αR` be finite
with values in `[0, 1)`, and let the starting state and every binary32 gain reduction in `xs` be
finite, with values at most `X` in size. If, for some `B` with `0 ≤ B` at most the largest finite
binary32 value, `X + E ≤ B`, where `E = 4·(u₆₄·B + η₆₄)·(1/(1 - αA) + 1/(1 - αR))` with binary64's
constants, then for a run of any length every smoothed value, as rounded to binary32, is finite and
within `E + (u·(X + E) + η)` of the detector run in exact arithmetic on the stored coefficients,
starting state and gain reductions. Here `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. -/
theorem levelRun_f32_error (αA αR : Float) (s : StateF64) (xs : List Float32) (X B : ℝ)
    (hA : αA.isFinite = true) (hR : αR.isFinite = true)
    (hA0 : 0 ≤ real_f64 αA) (hA1 : real_f64 αA < 1) (hR0 : 0 ≤ real_f64 αR)
    (hR1 : real_f64 αR < 1) (h1 : s.y1.isFinite = true) (hl : s.y_l.isFinite = true)
    (h1X : |real_f64 s.y1| ≤ X) (hlX : |real_f64 s.y_l| ≤ X)
    (hxs : ∀ x ∈ xs, x.isFinite = true ∧ |real_f32 x| ≤ X) (hB0 : 0 ≤ B)
    (hXB : X + detectorErr (real_f64 αA) (real_f64 αR) unitRoundoff_f64 underflowErr_f64 B ≤ B)
    (hB : B ≤ maxFinite_f32) :
    let E := detectorErr (real_f64 αA) (real_f64 αR) unitRoundoff_f64 underflowErr_f64 B
    List.Forall₂ (fun y z => y.isFinite = true ∧
        |real_f32 y - z| ≤ E + (unitRoundoff_f32 * (X + E) + underflowErr_f32))
      ((detectorRun_f64 αA αR s (xs.map Aeneas.Std.Float32.castToFloat)).2.map
        Aeneas.Std.Float.castToFloat32)
      (detectorRun_real (real_f64 αA) (real_f64 αR) (real_f64 s.y1, real_f64 s.y_l)
        (xs.map real_f32)).2 := by
  intro E
  obtain ⟨hw, hin⟩ := widen_inputs hxs
  have hB' : B ≤ 2 ^ 1020 := by
    refine hB.trans ?_
    rw [maxFinite_f32_eq]
    calc ((2 : ℝ) ^ 24 - 1) * 2 ^ 104 ≤ 2 ^ 128 := by norm_num
      _ ≤ 2 ^ 1020 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h := (detectorRun_f64_error αA αR s _ X B hA hR hA0 hA1 hR0 hR1 h1 hl h1X hlX hin hB0 hXB
    hB').2
  rw [hw] at h
  have hz := detectorRun_real_abs_le hA0 hA1.le hR0 hR1.le (xs.map real_f32)
    (real_f64 s.y1, real_f64 s.y_l) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (hxs y hy).2) h1X hlX
  obtain ⟨hf, hr⟩ := (List.forall₂_and_left _ _).mp h
  have hn := narrow_errors hr hf hz (hXB.trans hB)
  have hu : 0 ≤ unitRoundoff_f32 := (Model.unitRoundoffAt_pos _).le
  -- Every exact output is at most `X` in size.
  have key : ∀ (ys : List Float32) (zs : List ℝ), (∀ z ∈ zs, |z| ≤ X) →
      List.Forall₂ (fun y e => y.isFinite = true ∧
        |real_f32 y - e| ≤ E + (unitRoundoff_f32 * (|e| + E) + underflowErr_f32)) ys zs →
      List.Forall₂ (fun y z => y.isFinite = true ∧
        |real_f32 y - z| ≤ E + (unitRoundoff_f32 * (X + E) + underflowErr_f32)) ys zs := by
    intro ys zs hz h
    induction h with
    | nil => exact List.Forall₂.nil
    | @cons y z _ _ h _ ih =>
      refine List.Forall₂.cons ⟨h.1, h.2.trans ?_⟩
        (ih fun z hz' => hz z (List.mem_cons_of_mem _ hz'))
      have := mul_le_mul_of_nonneg_left (hz z (by simp)) hu
      linarith
  exact key _ _ hz hn

/-- **A numerical example for f32 audio.** For coefficients with values at most `0.9999999` (a time
constant of up to 208 s at 48 kHz), the conditions of `levelRun_f32_error` on `B` hold with
`X = 100` and `B = 101`, and its bound is at most `7e-6`: for gain reductions and a starting state
at most 100 dB in size, every smoothed value is within `7e-6` dB of exact arithmetic. -/
theorem levelRun_f32_error_example (αA αR : ℝ) (hA : αA ≤ 0.9999999) (hR : αR ≤ 0.9999999) :
    let E := detectorErr αA αR unitRoundoff_f64 underflowErr_f64 101
    E + (unitRoundoff_f32 * (100 + E) + underflowErr_f32) ≤ 7e-6 ∧ 100 + E ≤ 101 ∧
      (101 : ℝ) ≤ maxFinite_f32 := by
  intro E
  obtain ⟨-, hu0, -, hη0, -⟩ := sizes_f64
  have h : E ≤ _ := detectorErr_le hA hR (by norm_num) hu0 hη0 (by norm_num : (0 : ℝ) ≤ 101)
  have hb : 8 * (unitRoundoff_f64 * 101 + underflowErr_f64) / (1 - 0.9999999) ≤ 1e-6 := by
    have h2 : underflowErr_f64 ≤ 2 ^ (-60 : ℤ) :=
      underflowErr_f64_le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    rw [unitRoundoff_f64_eq, div_le_iff₀ (by norm_num)]
    norm_num at h2 ⊢
    linarith
  have hE : E ≤ 1e-6 := h.trans hb
  refine ⟨?_, by linarith, by rw [maxFinite_f32_eq]; norm_num⟩
  rw [unitRoundoff_f32_eq, underflowErr_f32_eq]
  norm_num at hE ⊢
  linarith

end conjure_dsp_lib.compressor

end
