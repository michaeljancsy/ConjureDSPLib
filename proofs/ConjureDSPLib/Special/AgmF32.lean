module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Special.Agm
public import ConjureDSPLib.Complex.RootsF32
public import ConjureDSPLib.Limiter.OpsF32
public import ConjureDSPLib.MidSide.BridgeF32

/-!
# The arithmetic-geometric mean and the elliptic integral K in f32

About `agm_f32`, `ellipk_kp_f32` and `ellipk_f32` from `src/special.rs`, as Aeneas translated them
(into `ConjureDSPLib/Code/Funs.lean`), with libm's `sqrt` the unknown function
`libm.sqrtModel_f32`. This file proves:

1. What the code computes, for every argument: `agm_f32_eq` (the Rust function never fails and
   returns `agmVal_f32 a b`: the zero test, the swap, and the loop `agmLoop_f32`, at most 32
   steps), `ellipk_kp_f32_eq`, `ellipk_f32_eq`. `agmVal_f32_eq_seq`: the loop's result is the
   first number of the pair after `agmSteps_f32 a b ≤ 32` steps.
2. Exact facts in binary32: `agm_f32_comm` (`a` and `b` can be swapped, for every `a`, `b`),
   `agm_f32_self` (`M(a, a) = a`), `ellipk_kp_f32_one`, `ellipk_kp_f32_zero`,
   `ellipk_kp_f32_negZero`, and, given libm's `sqrt` of one argument, `ellipk_f32_zero`,
   `ellipk_f32_one`, `ellipk_f32_neg_one`.
3. Accuracy, given that libm's `sqrt` is correctly rounded (`complex.SqrtRounded_f32`), with
   `u = 2⁻²⁴` and `n` the number of steps: `agm_f32_error` (relative to `agm_real`),
   `ellipk_kp_f32_error` and `ellipk_f32_error` (relative to `π/(2·M(1, k'))`), and the sizes of
   those bounds for every `n ≤ 32`: `agm_f32_error_le`, `ellipk_kp_f32_error_le`,
   `ellipk_f32_error_le`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.complex (zero_f32 one_f32)
open conjure_dsp_lib.mid_side (half_f32)

namespace conjure_dsp_lib.special

/-! ## What the code computes -/

/-- The loop's stopping test, in binary32: `a - b ≤ ε·a` with `ε = f32::EPSILON = 2⁻²³`. -/
def AgmStops_f32 (a b : Float32) : Prop := a - b ≤ core.f32.F32.EPSILON * a

instance (a b : Float32) : Decidable (AgmStops_f32 a b) := by unfold AgmStops_f32; infer_instance

/-- Above this product, exactly `2^120`, the code scales both numbers down first. -/
def productMax_f32 : Float32 := Float32.ofBits 2071986176

/-- Below this product, exactly `2^(-120)`, the code scales both numbers up first. -/
def productMin_f32 : Float32 := Float32.ofBits 58720256

/-- Exactly `2^90`. -/
def scaleUp_f32 : Float32 := Float32.ofBits 1820327936

/-- Exactly `2^(-90)`. -/
def scaleDown_f32 : Float32 := Float32.ofBits 310378496

/-- **What the code computes for `√(a·b)`**, in binary32: `sqrt(a·b)`, except that when the product
is above `2^120` or below `2^(-120)` both numbers are first multiplied by `2^(∓90)` and the root
by `2^(±90)`. -/
def geometricMean_f32 (a b : Float32) : Float32 :=
  if productMax_f32 < a * b then
    libm.sqrtModel_f32 (a * scaleDown_f32 * (b * scaleDown_f32)) * scaleUp_f32
  else if a * b < productMin_f32 then
    libm.sqrtModel_f32 (a * scaleUp_f32 * (b * scaleUp_f32)) * scaleDown_f32
  else libm.sqrtModel_f32 (a * b)

/-- The two numbers can be swapped. -/
theorem geometricMean_f32_comm (a b : Float32) : geometricMean_f32 a b = geometricMean_f32 b a := by
  unfold geometricMean_f32
  rw [complex.mul_comm_f32 a b, complex.mul_comm_f32 (a * scaleDown_f32),
    complex.mul_comm_f32 (a * scaleUp_f32)]

/-- The translated code computes `geometricMean_f32`, and never fails. -/
theorem geometric_mean_f32_eq (a b : Float32) :
    special.geometric_mean_f32 a b = ok (geometricMean_f32 a b) := by
  unfold special.geometric_mean_f32 special.PRODUCT_MAX_F32 special.PRODUCT_MIN_F32
    special.SCALE_UP_F32 special.SCALE_DOWN_F32 geometricMean_f32
  simp only [libm.math.sqrt.sqrtf, bind_ok]
  change (if productMax_f32 < a * b then _ else if a * b < productMin_f32 then _ else _) = _
  split_ifs <;> rfl

/-- **The loop as the code runs it**, in binary32, from step `i`: stop and return `a` when
`i ≥ 32` or `a - b ≤ ε·a`; otherwise go on with `0.5·a + 0.5·b` and `geometricMean_f32 a b`. -/
def agmLoop_f32 (a b : Float32) (i : ℕ) : Float32 :=
  if i < 32 then
    if AgmStops_f32 a b then a
    else agmLoop_f32 (half_f32 * a + half_f32 * b) (geometricMean_f32 a b) (i + 1)
  else a
termination_by 32 - i

/-- **What `agm_f32` returns**: `+0` if `a` or `b` compares equal to 0; otherwise the loop, started
with the larger number first. -/
def agmVal_f32 (a b : Float32) : Float32 :=
  if a == zero_f32 || b == zero_f32 then zero_f32
  else if a < b then agmLoop_f32 b a 0 else agmLoop_f32 a b 0

/-- **What `ellipk_kp_f32` returns**: `FRAC_PI_2 / agm(1, kp)`. -/
def ellipkKpVal_f32 (kp : Float32) : Float32 := core.f32.consts.FRAC_PI_2 / agmVal_f32 one_f32 kp

/-- **What `ellipk_f32` returns**: `ellipk_kp(sqrt((1 - k)·(1 + k)))`. -/
def ellipkVal_f32 (k : Float32) : Float32 :=
  ellipkKpVal_f32 (libm.sqrtModel_f32 ((one_f32 - k) * (one_f32 + k)))

/-- The loop of the translated code computes `agmLoop_f32`, and never fails. -/
theorem agm_f32_loop_eq (a b : Float32) (i : Std.Usize) (hi : i.val ≤ 32) :
    special.agm_f32_loop a b i = ok (agmLoop_f32 a b i.val) := by
  have h : special.agm_f32_loop a b i ⦃ fun r => r = agmLoop_f32 a b i.val ⦄ := by
    unfold special.agm_f32_loop
    apply loop.spec_decr_nat (fun x => 32 - x.2.2.val)
      (fun x => x.2.2.val ≤ 32 ∧ agmLoop_f32 x.1 x.2.1 x.2.2.val = agmLoop_f32 a b i.val)
    · rintro ⟨a1, b1, i1⟩ ⟨hi1, hinv⟩
      simp only at hi1 hinv
      simp only [special.agm_f32_loop.body, geometric_mean_f32_eq]
      step*
      · -- The test passed: the loop returns `a`.
        rename_i h32 hstop
        have h32' : i1.val < 32 := by scalar_tac
        have hstop' : AgmStops_f32 a1 b1 := hstop
        rw [← hinv, agmLoop_f32]
        simp only [h32', hstop', ↓reduceIte]
      · -- One more step.
        rename_i i1' h32 hstop
        have h32' : i1'.val < 32 := by scalar_tac
        have hstop' : ¬ AgmStops_f32 a1 b1 := hstop
        refine ⟨by omega, ?_, by omega⟩
        rw [← hinv, agmLoop_f32.eq_1 a1 b1 i1'.val]
        simp only [h32', hstop', ↓reduceIte, i1_post]
        rfl
      · -- After step 32: the loop returns `a`.
        rename_i h32
        have h32' : ¬ i1.val < 32 := by scalar_tac
        rw [← hinv, agmLoop_f32]
        simp only [h32', ↓reduceIte]
    · exact ⟨hi, rfl⟩
  exact eq_ok_of_spec h

/-- **`agm_f32` never fails and returns `agmVal_f32 a b`**: the zero test, the swap, and at most 32
steps of the loop `agmLoop_f32`. -/
theorem agm_f32_eq (a b : Float32) : special.agm_f32 a b = ok (agmVal_f32 a b) := by
  unfold special.agm_f32 agmVal_f32
  cases ha : (a == zero_f32) <;> cases hb : (b == zero_f32) <;>
    by_cases hlt : a < b <;>
    simp_all [zero_f32, agm_f32_loop_eq]

/-- **`ellipk_kp_f32` never fails and returns `FRAC_PI_2 / agm(1, kp)`**. -/
theorem ellipk_kp_f32_eq (kp : Float32) : special.ellipk_kp_f32 kp = ok (ellipkKpVal_f32 kp) := by
  unfold special.ellipk_kp_f32
  have := agm_f32_eq one_f32 kp
  unfold one_f32 at this
  rw [this, bind_ok]
  rfl

/-- **`ellipk_f32` never fails and returns `ellipk_kp(sqrt((1 - k)·(1 + k)))`**. -/
theorem ellipk_f32_eq (k : Float32) : special.ellipk_f32 k = ok (ellipkVal_f32 k) := by
  unfold special.ellipk_f32
  simp only [libm.math.sqrt.sqrtf, bind_ok, ellipk_kp_f32_eq]
  rfl

/-! ## The sequence of pairs -/

/-- One computed step: `(0.5·a + 0.5·b, geometricMean_f32 a b)` in binary32. -/
def agmStep_f32 (p : Float32 × Float32) : Float32 × Float32 :=
  (half_f32 * p.1 + half_f32 * p.2, geometricMean_f32 p.1 p.2)

/-- The pair after `n` computed steps. -/
def agmSeq_f32 (p : Float32 × Float32) : ℕ → Float32 × Float32
  | 0 => p
  | n + 1 => agmStep_f32 (agmSeq_f32 p n)

/-- The pair the loop starts from: the larger number first. -/
def agmStart_f32 (a b : Float32) : Float32 × Float32 := if a < b then (b, a) else (a, b)

/-- The loop started from `p` ends after step `n`: `n ≥ 32`, or the test holds. -/
def AgmEnds_f32 (p : Float32 × Float32) (n : ℕ) : Prop :=
  32 ≤ n ∨ AgmStops_f32 (agmSeq_f32 p n).1 (agmSeq_f32 p n).2

instance (p : Float32 × Float32) : DecidablePred (AgmEnds_f32 p) := fun n => by
  unfold AgmEnds_f32; infer_instance

/-- **The number of steps** the loop of `agm_f32 a b` takes (at most 32). -/
def agmSteps_f32 (a b : Float32) : ℕ :=
  Nat.find (⟨32, Or.inl le_rfl⟩ : ∃ n, AgmEnds_f32 (agmStart_f32 a b) n)

theorem agmSteps_f32_le (a b : Float32) : agmSteps_f32 a b ≤ 32 := Nat.find_min' _ (Or.inl le_rfl)

/-- From step `j` on, with no end before `m` and an end at `m`, the loop returns the first number
of pair `m`. -/
theorem agmLoop_f32_eq_seq (p : Float32 × Float32) (m : ℕ) (hm32 : m ≤ 32) (hm : AgmEnds_f32 p m)
    (hlt : ∀ j < m, ¬ AgmEnds_f32 p j) (j : ℕ) (hj : j ≤ m) :
    agmLoop_f32 (agmSeq_f32 p j).1 (agmSeq_f32 p j).2 j = (agmSeq_f32 p m).1 := by
  induction h : m - j generalizing j with
  | zero =>
    obtain rfl : j = m := by omega
    rw [agmLoop_f32]
    rcases hm with h32 | hs
    · simp [show ¬ j < 32 by omega]
    · by_cases h32 : j < 32 <;> simp [h32, hs]
  | succ n ih =>
    have hns := hlt j (by omega)
    simp only [AgmEnds_f32, not_or] at hns
    rw [agmLoop_f32]
    simp only [show j < 32 by omega, hns.2, ↓reduceIte]
    exact ih (j + 1) (by omega) (by omega)

/-- **The result is the first number of the last pair**, unless an argument is a zero. -/
theorem agmVal_f32_eq_seq (a b : Float32) (ha : (a == zero_f32) = false)
    (hb : (b == zero_f32) = false) :
    agmVal_f32 a b = (agmSeq_f32 (agmStart_f32 a b) (agmSteps_f32 a b)).1 := by
  have h := agmLoop_f32_eq_seq (agmStart_f32 a b) (agmSteps_f32 a b) (agmSteps_f32_le a b)
    (Nat.find_spec _) (fun _ hj => Nat.find_min _ hj) 0 (Nat.zero_le _)
  rw [← h]
  unfold agmVal_f32 agmStart_f32
  simp only [ha, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

/-! ## Exact facts -/

/-- With a NaN in the pair the stopping test fails. -/
theorem not_agmStops_f32_of_isNaN (a b : Float32)
    (h : a.toModel.unpack.isNaN = true ∨ b.toModel.unpack.isNaN = true) :
    ¬ AgmStops_f32 a b := by
  have h1 := unpacked_sub_isNaN Float.Model.Format.binary32 _ _ h
  have h2 : (a - b).toModel.unpack.isNaN = true := by
    change (Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.sub
      Float.Model.Format.binary32 a.toModel.unpack b.toModel.unpack))).toModel.unpack.isNaN = true
    revert h1
    generalize Float.Model.UnpackedFloat.sub Float.Model.Format.binary32
      a.toModel.unpack b.toModel.unpack = v
    intro h1
    cases v <;> first | rfl | simp [Float.Model.UnpackedFloat.isNaN] at h1
  unfold AgmStops_f32
  change ¬ ((a - b).toModel.unpack.le (core.f32.F32.EPSILON * a).toModel.unpack = true)
  rw [unpacked_not_le_of_isNaN _ _ h2]
  simp

/-- When the test fails for both orders of the pair, the order makes no difference. -/
theorem agmLoop_f32_comm (a b : Float32) (h1 : ¬ AgmStops_f32 a b) (h2 : ¬ AgmStops_f32 b a) :
    agmLoop_f32 a b 0 = agmLoop_f32 b a 0 := by
  rw [agmLoop_f32, agmLoop_f32.eq_1 b a]
  simp only [h1, h2, ↓reduceIte, show 0 < 32 by norm_num]
  rw [complex.add_comm_f32 (half_f32 * a) (half_f32 * b), geometricMean_f32_comm a b]

theorem agmVal_f32_comm (a b : Float32) : agmVal_f32 a b = agmVal_f32 b a := by
  unfold agmVal_f32
  rw [Bool.or_comm]
  cases hz : (b == zero_f32 || a == zero_f32)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : ∀ x y : Float32, x < y ↔ x.toModel.unpack.lt y.toModel.unpack = true :=
      fun _ _ => Iff.rfl
    by_cases h1 : a < b
    · have h2 : ¬ b < a := by rw [hlt, unpacked_not_lt_of_lt _ _ ((hlt a b).mp h1)]; simp
      simp only [h1, h2, ↓reduceIte]
    · by_cases h2 : b < a
      · simp only [h1, h2, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
        rw [Bool.or_eq_false_iff] at hz
        rcases unpacked_eq_of_not_lt a.toModel.unpack b.toModel.unpack
            (by simpa [hlt] using h1) (by simpa [hlt] using h2) hz.1 with h | h | h
        · rw [complex.eq_of_unpack_eq_f32 a b h]
        · exact agmLoop_f32_comm a b (not_agmStops_f32_of_isNaN _ _ (Or.inl h))
            (not_agmStops_f32_of_isNaN _ _ (Or.inr h))
        · exact agmLoop_f32_comm a b (not_agmStops_f32_of_isNaN _ _ (Or.inr h))
            (not_agmStops_f32_of_isNaN _ _ (Or.inl h))
  · rfl

/-- **`agm_f32(a, b)` and `agm_f32(b, a)` are the same binary32 number**, for every `a` and `b`
(NaN, infinities and both zeros included). -/
theorem agm_f32_comm (a b : Float32) : special.agm_f32 a b = special.agm_f32 b a := by
  rw [agm_f32_eq, agm_f32_eq, agmVal_f32_comm]

/-- `ε = f32::EPSILON` is finite. -/
theorem isFinite_eps_f32 : core.f32.F32.EPSILON.isFinite = true := by decide

/-- `ε = f32::EPSILON` is exactly `2⁻²³`. -/
theorem real_eps_f32 : real_f32 core.f32.F32.EPSILON = 2 ^ (-23 : ℤ) := by
  rw [real_f32_of_unpack (m := 2 ^ 23) (e := -46) (h := by norm_num) rfl]; norm_num

/-- `ε·a` for a finite `a` of value `A > 0`: finite, at least 0, at most `(1 + u)·2⁻²³·A + η`. -/
theorem eps_mul_f32 (a : Float32) (ha : a.isFinite = true) (ha0 : 0 < real_f32 a) :
    (core.f32.F32.EPSILON * a).isFinite = true ∧ 0 ≤ real_f32 (core.f32.F32.EPSILON * a) ∧
      real_f32 (core.f32.F32.EPSILON * a) ≤
        (1 + unitRoundoff_f32) * (2 ^ (-23 : ℤ) * real_f32 a) + underflowErr_f32 := by
  have he : (0 : ℝ) < 2 ^ (-23 : ℤ) := by positivity
  have hf : (core.f32.F32.EPSILON * a).isFinite = true := by
    apply isFinite_mul_f32 _ _ isFinite_eps_f32 ha
    rw [real_eps_f32, abs_mul, abs_of_pos he]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans
      (abs_real_le_maxFinite_f32 a ha)
  have h := abs_real_mul_sub_le_f32 _ _ isFinite_eps_f32 ha hf
  rw [real_eps_f32, abs_of_nonneg (mul_nonneg he.le ha0.le)] at h
  refine ⟨hf, ?_, by linarith [(abs_le.mp h).2]⟩
  rw [real_mul_f32 _ _ isFinite_eps_f32 ha hf, real_eps_f32]
  exact Model.roundAt_nonneg _ (mul_nonneg he.le ha0.le)

/-- A finite number of positive value compares unequal to 0. -/
theorem beq_zero_false_f32 (a : Float32) (ha : a.isFinite = true) (ha0 : 0 < real_f32 a) :
    (a == zero_f32) = false := by
  simpa [bne] using complex.bne_zero_f32 a ha ha0.ne'

/-- **`agm_f32(a, a)` is `a`**, for a finite `a` of positive value. -/
theorem agmVal_f32_self (a : Float32) (ha : a.isFinite = true) (ha0 : 0 < real_f32 a) :
    agmVal_f32 a a = a := by
  have hz := beq_zero_false_f32 a ha ha0
  have hdf : (a - a).isFinite = true := by
    apply isFinite_sub_f32 _ _ ha ha
    rw [sub_self, abs_zero]; exact complex.maxFinite_f32_pos.le
  have hd0 : real_f32 (a - a) = 0 := by rw [real_sub_f32 _ _ ha ha hdf, sub_self]; simp
  obtain ⟨hef, he0, -⟩ := eps_mul_f32 a ha ha0
  have hstop : AgmStops_f32 a a := by
    unfold AgmStops_f32
    rw [le_iff_real_f32 _ _ hdf hef hd0.ge he0, hd0]; exact he0
  unfold agmVal_f32
  simp only [hz, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ite_self]
  rw [agmLoop_f32]
  simp [hstop]

/-- **`agm_f32(a, a)` returns exactly `a`**, for a finite `a` of positive value. -/
theorem agm_f32_self (a : Float32) (ha : a.isFinite = true) (ha0 : 0 < real_f32 a) :
    special.agm_f32 a a = ok a := by
  rw [agm_f32_eq, agmVal_f32_self a ha ha0]

theorem ellipkKpVal_f32_one : ellipkKpVal_f32 one_f32 = core.f32.consts.FRAC_PI_2 := by
  unfold ellipkKpVal_f32
  rw [agmVal_f32_self _ complex.one_isFinite_f32 (by rw [complex.real_f32_one]; norm_num)]
  decide

/-- **`ellipk_kp_f32(1.0)`, which is `K(0)`, returns exactly `FRAC_PI_2`.** -/
theorem ellipk_kp_f32_one :
    special.ellipk_kp_f32 one_f32 = ok core.f32.consts.FRAC_PI_2 := by
  rw [ellipk_kp_f32_eq, ellipkKpVal_f32_one]

/-- For a `kp` that compares equal to 0 the result is `FRAC_PI_2 / +0 = +∞`. -/
theorem ellipkKpVal_f32_of_zero (kp : Float32) (h : (kp == zero_f32) = true) :
    ellipkKpVal_f32 kp = Float32.ofBits 0x7F800000 := by
  unfold ellipkKpVal_f32 agmVal_f32
  rw [h, Bool.or_true]
  exact (by decide : core.f32.consts.FRAC_PI_2 / zero_f32 = Float32.ofBits 0x7F800000)

/-- **`ellipk_kp_f32(0.0)` returns `+∞`** (the bits `0x7F800000`). -/
theorem ellipk_kp_f32_zero :
    special.ellipk_kp_f32 0 = ok (Float32.ofBits 0x7F800000) := by
  rw [ellipk_kp_f32_eq, ellipkKpVal_f32_of_zero _ (by decide)]

/-- **`ellipk_kp_f32(-0.0)` returns `+∞`.** -/
theorem ellipk_kp_f32_negZero :
    special.ellipk_kp_f32 (-0) = ok (Float32.ofBits 0x7F800000) := by
  rw [ellipk_kp_f32_eq, ellipkKpVal_f32_of_zero _ (by decide)]

/-- **`ellipk_f32(0.0)` returns exactly `FRAC_PI_2`**, if libm's `sqrt(1.0)` is `1.0`. -/
theorem ellipk_f32_zero (h : libm.sqrtModel_f32 one_f32 = one_f32) :
    special.ellipk_f32 0 = ok core.f32.consts.FRAC_PI_2 := by
  rw [ellipk_f32_eq, ellipkVal_f32, show (one_f32 - 0) * (one_f32 + 0) = one_f32 by decide, h,
    ellipkKpVal_f32_one]

/-- **`ellipk_f32(1.0)` returns `+∞`**, if libm's `sqrt(0.0)` is `0.0`. -/
theorem ellipk_f32_one (h : libm.sqrtModel_f32 zero_f32 = zero_f32) :
    special.ellipk_f32 one_f32 = ok (Float32.ofBits 0x7F800000) := by
  rw [ellipk_f32_eq, ellipkVal_f32,
    show (one_f32 - one_f32) * (one_f32 + one_f32) = zero_f32 by decide, h,
    ellipkKpVal_f32_of_zero _ (by decide)]

/-- **`ellipk_f32(-1.0)` returns `+∞`**, if libm's `sqrt(0.0)` is `0.0`. -/
theorem ellipk_f32_neg_one (h : libm.sqrtModel_f32 zero_f32 = zero_f32) :
    special.ellipk_f32 (-one_f32) = ok (Float32.ofBits 0x7F800000) := by
  rw [ellipk_f32_eq, ellipkVal_f32,
    show (one_f32 - -one_f32) * (one_f32 + -one_f32) = zero_f32 by decide, h,
    ellipkKpVal_f32_of_zero _ (by decide)]

/-! ## One computed step -/

/-- The unit roundoff of binary32 is within the range the real-number argument needs. -/
theorem agm_unitRoundoff_f32 :
    0 ≤ unitRoundoff_f32 ∧ 2 ^ (-60 : ℤ) ≤ unitRoundoff_f32 ∧
      unitRoundoff_f32 ≤ 2 ^ (-24 : ℤ) := by
  rw [unitRoundoff_f32_eq]
  exact ⟨by positivity, zpow_le_zpow_right₀ (by norm_num) (by norm_num),
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)⟩

/-- Rounding a number of size at least `2⁻¹²⁶` (binary32's smallest normal number) has relative
error at most `u = 2⁻²⁴`. -/
theorem abs_roundAt_sub_le_f32 {z : ℝ} (hz : 2 ^ (-126 : ℤ) ≤ |z|) :
    |Model.roundAt FloatFormat.binary32 z - z| ≤ unitRoundoff_f32 * |z| := by
  have hmin : Model.minNormalAt FloatFormat.binary32 = 2 ^ (-126 : ℤ) := by
    unfold Model.minNormalAt
    rw [Formats.Flocq.bpow_binaryRadix]
    rfl
  have h := (Model.mixedError_roundAt_of_minNormalAt_le FloatFormat.binary32
    (t := z) (by rw [hmin]; exact hz)).bound
  rwa [add_zero] at h

-- The constants below are powers of 2; let `norm_num` evaluate them.
set_option exponentiation.threshold 2100

/-- A finite number of value above 0 is `m·2^e` with whole numbers `m < 2^24` and `e ≥ -149`. -/
theorem exists_mant_f32 (x : Float32) (hx : x.isFinite = true) (hx0 : 0 < real_f32 x) :
    ∃ (m : ℕ) (e : ℤ), m < 2 ^ 24 ∧ -149 ≤ e ∧ real_f32 x = m * 2 ^ e := by
  have hc := unpack_canonical Float.Model.Format.binary32 x.toModel.toBits.toBitVec hx
  rw [real_f32_eq_unpack] at hx0 ⊢
  change Canonical 23 (-149) x.toModel.unpack at hc
  cases hu : x.toModel.unpack with
  | zero s => rw [hu, Model.unpackedToReal_zero] at hx0; exact absurd hx0 (lt_irrefl _)
  | notANumber => rw [hu] at hc; exact absurd hc (by simp [Canonical])
  | infinity s => rw [hu] at hc; exact absurd hc (by simp [Canonical])
  | finite s m e hm =>
    rw [hu] at hx0 hc
    cases s with
    | negative => exact absurd hx0 (not_lt.mpr (unpackedToReal_finite_neg m e hm).le)
    | positive => exact ⟨m, e, hc.1, hc.2.1, by rw [unpackedToReal_finite_pos]⟩

/-- The smallest positive value is `2^(-149)`. -/
theorem minPos_le_f32 (x : Float32) (hx : x.isFinite = true) (hx0 : 0 < real_f32 x) :
    2 ^ (-149 : ℤ) ≤ real_f32 x := by
  obtain ⟨m, e, -, he, hX⟩ := exists_mant_f32 x hx hx0
  rw [hX] at hx0 ⊢
  have hp : (0 : ℝ) < 2 ^ e := by positivity
  have hm : 0 < (m : ℝ) := pos_of_mul_pos_left hx0 hp.le
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 0 < m by exact_mod_cast hm)
  calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ ≤ m * 2 ^ e := le_mul_of_one_le_left hp.le hm1

/-- **Multiplying by a power of two is exact**, when the result is at least the smallest normal
number `2^(-126)` and at most the largest finite one. -/
theorem mul_two_zpow_f32 (x c : Float32) (k : ℤ) (hx : x.isFinite = true) (hx0 : 0 < real_f32 x)
    (hc : c.isFinite = true) (hck : real_f32 c = 2 ^ k) (h1 : 2 ^ (-126 : ℤ) ≤ real_f32 x * 2 ^ k)
    (h2 : real_f32 x * 2 ^ k ≤ maxFinite_f32) :
    (x * c).isFinite = true ∧ real_f32 (x * c) = real_f32 x * 2 ^ k := by
  have hpos : 0 < real_f32 x * 2 ^ k := by positivity
  have hf : (x * c).isFinite = true := by
    apply isFinite_mul_f32 _ _ hx hc
    rw [hck, abs_of_pos hpos]; exact h2
  refine ⟨hf, ?_⟩
  obtain ⟨m, e, hm, he, hX⟩ := exists_mant_f32 x hx hx0
  have hm' : (m : ℝ) < 2 ^ 24 := by exact_mod_cast hm
  have hz : real_f32 x * 2 ^ k = ((m : ℤ) : ℝ) * 2 ^ (e + k) := by
    rw [hX, zpow_add₀ (by norm_num)]; push_cast; ring
  have hek : -149 ≤ e + k := by
    by_contra hcon
    have h3 : (2 : ℝ) ^ (e + k) ≤ 2 ^ (-150 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h4 : real_f32 x * 2 ^ k < 2 ^ 24 * 2 ^ (-150 : ℤ) := by
      rw [hz, Int.cast_natCast]
      exact mul_lt_mul hm' h3 (by positivity) (by positivity)
    have h5 : (2 : ℝ) ^ 24 * 2 ^ (-150 : ℤ) = 2 ^ (-126 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    linarith
  rw [real_mul_f32 _ _ hx hc hf, hck, hz]
  exact Model.roundAt_of_genericFormat _ (mid_side.genericFormat_int_mul_zpow
    FloatFormat.binary32 m (e + k) (by rw [Nat.abs_cast]; exact_mod_cast hm.le) hek)

/-- Half of a finite number above 0 is finite, and off by at most `2^(-150)`: exact, or rounded
once below the normal range. -/
theorem half_mul_f32 (x : Float32) (hx : x.isFinite = true) (hx0 : 0 < real_f32 x) :
    (half_f32 * x).isFinite = true ∧
      |real_f32 (half_f32 * x) - real_f32 x / 2| ≤ 2 ^ (-150 : ℤ) := by
  have hhf := mid_side.half_isFinite_f32
  have hh := mid_side.real_f32_half
  have hmx := abs_real_le_maxFinite_f32 x hx
  rw [abs_of_pos hx0] at hmx
  have hf : (half_f32 * x).isFinite = true := by
    apply isFinite_mul_f32 _ _ hhf hx
    rw [hh, abs_of_pos (by linarith)]; linarith
  refine ⟨hf, ?_⟩
  rw [real_mul_f32 _ _ hhf hx hf, hh]
  obtain ⟨m, e, hm, he, hX⟩ := exists_mant_f32 x hx hx0
  have hq : (0 : ℝ) < 2 ^ (-150 : ℤ) := by positivity
  have hfmt : ∀ (j : ℕ) (f : ℤ), j ≤ 2 ^ 24 → -149 ≤ f →
      Model.roundAt FloatFormat.binary32 ((j : ℝ) * 2 ^ f) = (j : ℝ) * 2 ^ f := by
    intro j f hj hf'
    have := Model.roundAt_of_genericFormat _ (mid_side.genericFormat_int_mul_zpow
      FloatFormat.binary32 (j : ℤ) f (by rw [Nat.abs_cast]; exact_mod_cast hj) hf')
    rwa [Int.cast_natCast] at this
  rcases he.eq_or_lt with rfl | he'
  · -- A multiple of the smallest positive number: between two neighbouring multiples.
    have e1 : (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by
      rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    have r1 := hfmt (m / 2) (-149) (by omega) le_rfl
    have r2 := hfmt ((m + 1) / 2) (-149) (by omega) le_rfl
    have hs : ((m / 2 : ℕ) : ℝ) + (((m + 1) / 2 : ℕ) : ℝ) = m := by
      exact_mod_cast (by omega : m / 2 + (m + 1) / 2 = m)
    have hd : (((m + 1) / 2 : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : (m + 1) / 2 ≤ m / 2 + 1)
    have hd0 : ((m / 2 : ℕ) : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m / 2 ≤ (m + 1) / 2)
    rw [e1] at r1 r2 hX
    generalize (2 : ℝ) ^ (-150 : ℤ) = q at *
    generalize ((m / 2 : ℕ) : ℝ) = a at *
    generalize (((m + 1) / 2 : ℕ) : ℝ) = b at *
    have hmq : (m : ℝ) * q = a * q + b * q := by rw [← hs]; ring
    have k1 : b * q ≤ a * q + q := by nlinarith
    have k2 : a * q ≤ b * q := mul_le_mul_of_nonneg_right hd0 hq.le
    have hz : 1 / 2 * real_f32 x = m * q := by rw [hX]; ring
    have m1 := Model.roundAt_mono FloatFormat.binary32
      (show a * (2 * q) ≤ 1 / 2 * real_f32 x by linarith)
    have m2 := Model.roundAt_mono FloatFormat.binary32
      (show 1 / 2 * real_f32 x ≤ b * (2 * q) by linarith)
    rw [r1] at m1
    rw [r2] at m2
    rw [abs_le]; constructor <;> linarith
  · -- Otherwise the half is exact.
    have hz : 1 / 2 * real_f32 x = (m : ℝ) * 2 ^ (e - 1) := by
      rw [hX, zpow_sub_one₀ (by norm_num)]; ring
    rw [hz, hfmt m (e - 1) hm.le (by omega), ← hz,
      show 1 / 2 * real_f32 x - real_f32 x / 2 = 0 by ring, abs_zero]
    exact hq.le

/-- **The computed arithmetic mean.** For finite `x`, `y` of positive values `X`, `Y` at most
`17/16·2^127`, with a mean of at least `2^(-125)`: `0.5·x + 0.5·y` is finite and within `(1 ± u)²`
of `(X + Y)/2`. -/
theorem halfSum_f32_approx (x y : Float32) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hx0 : 0 < real_f32 x) (hy0 : 0 < real_f32 y) (hxX : real_f32 x ≤ 17 / 16 * 2 ^ 127)
    (hyX : real_f32 y ≤ 17 / 16 * 2 ^ 127) (hS : 2 ^ (-125 : ℤ) ≤ (real_f32 x + real_f32 y) / 2) :
    (half_f32 * x + half_f32 * y).isFinite = true ∧
      Approx unitRoundoff_f32 (real_f32 (half_f32 * x + half_f32 * y))
        ((real_f32 x + real_f32 y) / 2) 2 := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f32
  have hu' : unitRoundoff_f32 ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hmax := maxFinite_f32_ge_mul
  have hX0 : (0 : ℝ) < 2 ^ 127 := by positivity
  obtain ⟨f1, e1⟩ := half_mul_f32 x hx hx0
  obtain ⟨f2, e2⟩ := half_mul_f32 y hy hy0
  have hη : (2 : ℝ) ^ (-150 : ℤ) + 2 ^ (-150 : ℤ) = unitRoundoff_f32 * 2 ^ (-125 : ℤ) := by
    rw [unitRoundoff_f32_eq, ← two_mul, ← zpow_one_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    norm_num
  have hm2 : (2 : ℝ) ^ (-125 : ℤ) = 2 * 2 ^ (-126 : ℤ) := by
    rw [show (-125 : ℤ) = -126 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have hm0 : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
  have hrnd : ∀ z : ℝ, 2 ^ (-126 : ℤ) ≤ |z| → _ := fun z hz => abs_roundAt_sub_le_f32 hz
  rw [hm2] at hS hη
  clear hm2
  generalize (2 : ℝ) ^ (-126 : ℤ) = q at *
  generalize (2 : ℝ) ^ (-150 : ℤ) = η at *
  generalize (2 : ℝ) ^ 127 = C at *
  set a := real_f32 (half_f32 * x)
  set b := real_f32 (half_f32 * y)
  set M := (real_f32 x + real_f32 y) / 2 with hM
  have hM0 : 0 < M := by linarith
  have ht : |a + b - M| ≤ unitRoundoff_f32 * |M| := by
    rw [abs_of_pos hM0]
    have h1 := abs_le.mp e1
    have h2 := abs_le.mp e2
    have h3 := mul_le_mul_of_nonneg_left hS hu
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have a1 := approx_round hM0.le ht
  obtain ⟨b1, b2⟩ := a1
  rw [pow_one] at b1 b2
  have hl : 1 / 2 * M ≤ (1 - unitRoundoff_f32) * M :=
    mul_le_mul_of_nonneg_right (by linarith) hM0.le
  have hr : (1 + unitRoundoff_f32) * M ≤ 17 / 16 * M :=
    mul_le_mul_of_nonneg_right (by linarith) hM0.le
  have hab : 0 < a + b := by linarith
  have hf : (half_f32 * x + half_f32 * y).isFinite = true := by
    apply isFinite_add_f32 _ _ f1 f2
    rw [abs_of_pos hab]; linarith
  have h := hrnd (a + b) (by rw [abs_of_pos hab]; linarith)
  rw [← real_add_f32 _ _ f1 f2 hf] at h
  exact ⟨hf, approx_trans hu (by linarith) (approx_round hab.le h) (approx_round hM0.le ht)⟩

/-- `sqrt(x·y)` for finite `x`, `y` of positive values `X`, `Y`, with `X·Y` in the normal range:
finite and within `(1 ± u)²` of `√(X·Y)`. -/
theorem sqrt_mul_f32_approx (hsqrt : complex.SqrtRounded_f32) (x y : Float32)
    (hx : x.isFinite = true) (hy : y.isFinite = true) (hx0 : 0 < real_f32 x)
    (hy0 : 0 < real_f32 y) (h1 : 2 ^ (-126 : ℤ) ≤ real_f32 x * real_f32 y)
    (h2 : real_f32 x * real_f32 y ≤ maxFinite_f32) :
    (libm.sqrtModel_f32 (x * y)).isFinite = true ∧
      Approx unitRoundoff_f32 (real_f32 (libm.sqrtModel_f32 (x * y)))
        √(real_f32 x * real_f32 y) 2 := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f32
  have hu' : unitRoundoff_f32 ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hu1' : unitRoundoff_f32 ≤ 1 := by linarith
  have hxy : 0 < real_f32 x * real_f32 y := mul_pos hx0 hy0
  have hm0 : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
  have hm1 : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 16 := by
    calc (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ (-4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 16 := by norm_num
  have hpf : (x * y).isFinite = true := by
    apply isFinite_mul_f32 _ _ hx hy
    rw [abs_of_pos hxy]; exact h2
  have hp := abs_roundAt_sub_le_f32 (z := real_f32 x * real_f32 y)
    (by rw [abs_of_pos hxy]; exact h1)
  rw [← real_mul_f32 _ _ hx hy hpf] at hp
  have hpa := approx_round hxy.le hp
  have hp1 := hpa.1
  rw [pow_one] at hp1
  have hrnd : ∀ z : ℝ, 2 ^ (-126 : ℤ) ≤ |z| → _ := fun z hz => abs_roundAt_sub_le_f32 hz
  generalize (2 : ℝ) ^ (-126 : ℤ) = q at *
  have hp0 : q / 2 ≤ real_f32 (x * y) := by
    have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - unitRoundoff_f32 by linarith) hxy.le
    linarith
  obtain ⟨hyf, hyv⟩ := hsqrt (x * y) hpf (by linarith)
  have hsq : q ≤ √(real_f32 (x * y)) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hy' := hrnd √(real_f32 (x * y)) (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsq)
  rw [← hyv] at hy'
  exact ⟨hyf, approx_trans hu hu1' (approx_round (Real.sqrt_nonneg _) hy')
    (approx_sqrt hu hu1' (approx_mono (n' := 2 * 1) hu hu1' hxy.le (by norm_num) hpa))⟩

/-- The same through a scaling by `2^k`: with `c = 2^k` and `d = 2^(-k)`, `sqrt((x·c)·(y·c))·d` is
finite and within `(1 ± u)²` of `√(X·Y)`, when every number it forms is in the normal range. -/
theorem scaled_sqrt_f32_approx (hsqrt : complex.SqrtRounded_f32) (x y c d : Float32) (k : ℤ)
    (hx : x.isFinite = true) (hy : y.isFinite = true) (hx0 : 0 < real_f32 x)
    (hy0 : 0 < real_f32 y) (hcf : c.isFinite = true) (hc : real_f32 c = 2 ^ k)
    (hdf : d.isFinite = true) (hd : real_f32 d = 2 ^ (-k))
    (x1 : 2 ^ (-126 : ℤ) ≤ real_f32 x * 2 ^ k) (x2 : real_f32 x * 2 ^ k ≤ maxFinite_f32)
    (y1 : 2 ^ (-126 : ℤ) ≤ real_f32 y * 2 ^ k) (y2 : real_f32 y * 2 ^ k ≤ maxFinite_f32)
    (p1 : 2 ^ (-126 : ℤ) ≤ real_f32 x * 2 ^ k * (real_f32 y * 2 ^ k))
    (p2 : real_f32 x * 2 ^ k * (real_f32 y * 2 ^ k) ≤ maxFinite_f32)
    (g1 : 2 ^ (-125 : ℤ) ≤ √(real_f32 x * real_f32 y))
    (g2 : √(real_f32 x * real_f32 y) ≤ 17 / 16 * 2 ^ 127) :
    (libm.sqrtModel_f32 (x * c * (y * c)) * d).isFinite = true ∧
      Approx unitRoundoff_f32 (real_f32 (libm.sqrtModel_f32 (x * c * (y * c)) * d))
        √(real_f32 x * real_f32 y) 2 := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f32
  have hu' : unitRoundoff_f32 ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hmax := maxFinite_f32_ge_mul
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hk' : (0 : ℝ) < 2 ^ (-k) := by positivity
  have hkk : (2 : ℝ) ^ k * 2 ^ (-k) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  obtain ⟨xf, xe⟩ := mul_two_zpow_f32 x c k hx hx0 hcf hc x1 x2
  obtain ⟨yf, ye⟩ := mul_two_zpow_f32 y c k hy hy0 hcf hc y1 y2
  obtain ⟨sf, sa⟩ := sqrt_mul_f32_approx hsqrt (x * c) (y * c) xf yf (by rw [xe]; positivity)
    (by rw [ye]; positivity) (by rw [xe, ye]; exact p1) (by rw [xe, ye]; exact p2)
  rw [xe, ye, show real_f32 x * 2 ^ k * (real_f32 y * 2 ^ k) =
    (2 ^ k) ^ 2 * (real_f32 x * real_f32 y) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hk.le] at sa
  have hm2 : (2 : ℝ) ^ (-125 : ℤ) = 2 * 2 ^ (-126 : ℤ) := by
    rw [show (-125 : ℤ) = -126 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  have hm0 : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
  set g := √(real_f32 x * real_f32 y)
  have hg0 : 0 < g := by linarith
  have va : Approx unitRoundoff_f32 (real_f32 (libm.sqrtModel_f32 (x * c * (y * c))) * 2 ^ (-k))
      g 2 := by
    constructor
    · calc (1 - unitRoundoff_f32) ^ 2 * g
          = (1 - unitRoundoff_f32) ^ 2 * (2 ^ k * g) * 2 ^ (-k) := by
            linear_combination (-((1 - unitRoundoff_f32) ^ 2 * g)) * hkk
        _ ≤ _ := mul_le_mul_of_nonneg_right sa.1 hk'.le
    · calc _ ≤ (1 + unitRoundoff_f32) ^ 2 * (2 ^ k * g) * 2 ^ (-k) :=
            mul_le_mul_of_nonneg_right sa.2 hk'.le
        _ = _ := by linear_combination ((1 + unitRoundoff_f32) ^ 2 * g) * hkk
  have hl : 1 / 2 * g ≤ (1 - unitRoundoff_f32) ^ 2 * g :=
    mul_le_mul_of_nonneg_right (by nlinarith) hg0.le
  have hr : (1 + unitRoundoff_f32) ^ 2 * g ≤ 17 / 16 * g :=
    mul_le_mul_of_nonneg_right (by nlinarith) hg0.le
  have hv0 : 0 < real_f32 (libm.sqrtModel_f32 (x * c * (y * c))) := by
    refine lt_of_lt_of_le ?_ sa.1
    have : 0 < 1 - unitRoundoff_f32 := by linarith
    positivity
  have hX0 : (0 : ℝ) < 2 ^ 127 := by positivity
  obtain ⟨wf, we⟩ := mul_two_zpow_f32 _ d (-k) sf hv0 hdf hd (by linarith [va.1])
    (by linarith [va.2])
  exact ⟨wf, by rw [we]; exact va⟩

theorem productMax_f32_isFinite : productMax_f32.isFinite = true := by decide
theorem productMin_f32_isFinite : productMin_f32.isFinite = true := by decide
theorem scaleUp_f32_isFinite : scaleUp_f32.isFinite = true := by decide
theorem scaleDown_f32_isFinite : scaleDown_f32.isFinite = true := by decide

/-- The limits and scales are exact powers of two. -/
theorem real_productMax_f32 : real_f32 productMax_f32 = 2 ^ (120 : ℤ) := by
  unfold productMax_f32
  rw [real_f32_of_unpack (m := 2 ^ 23) (e := 120 - 23) (h := by norm_num) rfl]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num

theorem real_productMin_f32 : real_f32 productMin_f32 = 2 ^ (-120 : ℤ) := by
  unfold productMin_f32
  rw [real_f32_of_unpack (m := 2 ^ 23) (e := -120 - 23) (h := by norm_num) rfl]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num

theorem real_scaleUp_f32 : real_f32 scaleUp_f32 = 2 ^ (90 : ℤ) := by
  unfold scaleUp_f32
  rw [real_f32_of_unpack (m := 2 ^ 23) (e := 90 - 23) (h := by norm_num) rfl]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num

theorem real_scaleDown_f32 : real_f32 scaleDown_f32 = 2 ^ (-90 : ℤ) := by
  unfold scaleDown_f32
  rw [real_f32_of_unpack (m := 2 ^ 23) (e := -90 - 23) (h := by norm_num) rfl]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num

/-- **The computed geometric mean.** For finite `x`, `y` of positive values `X`, `Y` at most
`17/16·2^127`, with `X·Y ≥ 2^(-250)`: `geometricMean_f32 x y` is finite and within `(1 ± u)²` of
`√(X·Y)`, also where `X·Y` itself is past the largest finite number or below the smallest. -/
theorem geometricMean_f32_approx (hsqrt : complex.SqrtRounded_f32) (x y : Float32)
    (hx : x.isFinite = true) (hy : y.isFinite = true) (hx0 : 0 < real_f32 x)
    (hy0 : 0 < real_f32 y) (hxX : real_f32 x ≤ 17 / 16 * 2 ^ 127)
    (hyX : real_f32 y ≤ 17 / 16 * 2 ^ 127) (hP : 2 ^ (-250 : ℤ) ≤ real_f32 x * real_f32 y) :
    (geometricMean_f32 x y).isFinite = true ∧
      Approx unitRoundoff_f32 (real_f32 (geometricMean_f32 x y)) √(real_f32 x * real_f32 y) 2 := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f32
  have hu' : unitRoundoff_f32 ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hmax := maxFinite_f32_ge_mul
  -- `w a` is `2^a`, kept as a name so that the arithmetic below never evaluates it.
  obtain ⟨w, hw⟩ : ∃ w : ℤ → ℝ, ∀ a, w a = 2 ^ a := ⟨_, fun _ => rfl⟩
  have hXz : (2 : ℝ) ^ 127 = w 127 := by rw [hw]; exact (zpow_natCast (2 : ℝ) 127).symm
  have z : ∀ a b : ℤ, a ≤ b → w a ≤ w b := fun a b h => by
    rw [hw, hw]; exact zpow_le_zpow_right₀ (by norm_num) h
  have za : ∀ a b : ℤ, w (a + b) = w a * w b := fun a b => by
    rw [hw, hw, hw]; exact zpow_add₀ (by norm_num) a b
  have zs : ∀ a : ℤ, w (a - 1) = w a / 2 := fun a => by
    rw [hw, hw, zpow_sub_one₀ (by norm_num)]; ring
  have w0 : w 0 = 1 := by rw [hw, zpow_zero]
  have w1 : w 1 = 2 := by rw [hw, zpow_one]
  have w2 : w 2 = 4 := by rw [hw]; norm_num
  have w4 : w 4 = 16 := by rw [hw]; norm_num
  have zp : ∀ a : ℤ, 0 < w a := fun a => by rw [hw]; positivity
  have hxy : 0 < real_f32 x * real_f32 y := mul_pos hx0 hy0
  have hη := underflowErr_f32_eq
  have g1 : (2 : ℝ) ^ (-125 : ℤ) ≤ √(real_f32 x * real_f32 y) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq, ← zpow_add₀ (by norm_num)]; exact hP
  have g2 : √(real_f32 x * real_f32 y) ≤ 17 / 16 * 2 ^ 127 := by
    rw [Real.sqrt_le_left (by positivity), sq]
    exact mul_le_mul hxX hyX hy0.le (by positivity)
  -- The product: finite or `+∞`, and close to `X·Y` when finite.
  have hfi : limiter.IsInf_f32 (x * y) ∨ (x * y).isFinite = true :=
    (limiter.mul_nonNeg_f32 hx hx0 (Or.inr ⟨hy, hy0.le⟩)).imp id fun h => h.1
  have herr : (x * y).isFinite = true →
      15 / 16 * (real_f32 x * real_f32 y) - w (-150) ≤ real_f32 (x * y) ∧
        real_f32 (x * y) ≤ 17 / 16 * (real_f32 x * real_f32 y) + w (-150) := by
    intro hf
    have h := abs_real_mul_sub_le_f32 _ _ hx hy hf
    rw [abs_of_pos hxy, hη, ← hw] at h
    have h' := abs_le.mp h
    have := mul_le_mul_of_nonneg_right (show unitRoundoff_f32 ≤ 1 / 16 by linarith) hxy.le
    constructor <;> linarith [h'.1, h'.2]
  have hx1 := minPos_le_f32 x hx hx0
  have hy1 := minPos_le_f32 y hy hy0
  rw [← hw] at hx1 hy1 hP
  set X := real_f32 x
  set Y := real_f32 y
  rw [hXz] at hxX hyX hmax
  have hXn : (17 : ℝ) / 16 * w (127) ≤ w (128) := by
    rw [show (128 : ℤ) = 127 + 1 by norm_num, za, w1]; linarith [zp 127]
  have hX' := hxX.trans hXn
  have hY' := hyX.trans hXn
  unfold geometricMean_f32
  split_ifs with h1 h2
  · -- Above `2^120`, `+∞` included: `X·Y ≥ 2^119`.
    have hA : w (119) ≤ X * Y := by
      by_contra hcon
      push Not at hcon
      have hf : (x * y).isFinite = true := by
        apply isFinite_mul_f32 _ _ hx hy
        rw [abs_of_pos hxy]
        linarith [z 119 127 (by norm_num), zp 127]
      have h3 := (lt_iff_real_f32 _ _ productMax_f32_isFinite hf).mp h1
      rw [real_productMax_f32, ← hw, show (120 : ℤ) = 119 + 1 by norm_num, za, w1] at h3
      have h5 : w (-150) ≤ w 119 / 2 := by rw [← zs]; exact z _ _ (by norm_num)
      linarith [(herr hf).2]
    -- So neither number is below `2^119/2^128`.
    have hlow : ∀ s t : ℝ, 0 < s → t ≤ w (128) → w (119) ≤ s * t →
        w (-126) ≤ s * w (-90) := by
      intro s t hs ht hst
      have h4 : w (119) ≤ s * w (128) :=
        hst.trans (mul_le_mul_of_nonneg_left ht hs.le)
      refine le_of_mul_le_mul_right ?_ (zp 128)
      calc w (-126) * w (128) = w (-126 + 128) := (za _ _).symm
        _ ≤ w (119 + -90) := z _ _ (by norm_num)
        _ = w (119) * w (-90) := za _ _
        _ ≤ s * w (128) * w (-90) := mul_le_mul_of_nonneg_right h4 (zp _).le
        _ = _ := by ring
    have hK1 : w (-90) ≤ 1 := by
      have := z (-90) 0 (by norm_num); rwa [w0] at this
    have hxm := le_trans (le_abs_self _) (abs_real_le_maxFinite_f32 x hx)
    have hym := le_trans (le_abs_self _) (abs_real_le_maxFinite_f32 y hy)
    have hsc : X * w (-90) * (Y * w (-90)) =
        X * Y * (w (-90) * w (-90)) := by ring
    refine scaled_sqrt_f32_approx hsqrt x y _ _ (-90) hx hy hx0 hy0 scaleDown_f32_isFinite
      real_scaleDown_f32 scaleUp_f32_isFinite (by rw [real_scaleUp_f32]; norm_num)
      (by rw [← hw, ← hw]; exact hlow X Y hx0 hY' hA)
      (by rw [← hw]; exact (mul_le_of_le_one_right hx0.le hK1).trans hxm)
      (by rw [← hw, ← hw]; exact hlow Y X hy0 hX' (by rwa [mul_comm]))
      (by rw [← hw]; exact (mul_le_of_le_one_right hy0.le hK1).trans hym)
      ?_ ?_ g1 g2
    · rw [← hw, ← hw, hsc]
      calc w (-126) ≤ w (119 + (-90 + -90)) := z _ _ (by norm_num)
        _ = w (119) * (w (-90) * w (-90)) := by rw [za, za]
        _ ≤ _ := mul_le_mul_of_nonneg_right hA (mul_pos (zp _) (zp _)).le
    · rw [← hw, hsc]
      calc X * Y * (w (-90) * w (-90))
          ≤ w (128) * w (128) * (w (-90) * w (-90)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hX' hY' hy0.le (zp _).le)
              (mul_pos (zp _) (zp _)).le
        _ = w (128 + 128 + (-90 + -90)) := by rw [za, za, za]
        _ ≤ w (127) := z _ _ (by norm_num)
        _ ≤ _ := by linarith [zp 127]
  · -- Below `2^(-120)`: `X·Y ≤ 2^(-119)`.
    have hf : (x * y).isFinite = true :=
      hfi.resolve_left fun h => limiter.not_inf_lt_f32 h h2
    have hA : X * Y ≤ w (-119) := by
      by_contra hcon
      push Not at hcon
      have h3 := (lt_iff_real_f32 _ _ hf productMin_f32_isFinite).mp h2
      rw [real_productMin_f32, ← hw] at h3
      rw [show (-119 : ℤ) = -120 + 1 by norm_num, za, w1] at hcon
      have h5 : w (-150) ≤ w (-120) / 2 := by rw [← zs]; exact z _ _ (by norm_num)
      linarith [(herr hf).1]
    -- Neither number is above `2^(-119)/2^(-149)`.
    have hup : ∀ s t : ℝ, 0 < t → w (-149) ≤ s → s * t ≤ w (-119) →
        t * w (90) ≤ maxFinite_f32 := by
      intro s t ht hs hst
      have h4 : w (-149) * t ≤ w (-119) :=
        (mul_le_mul_of_nonneg_right hs ht.le).trans hst
      have h5 : t * w (90) ≤ w (127) := by
        refine le_of_mul_le_mul_left ?_ (zp (-149))
        calc w (-149) * (t * w (90))
            = w (-149) * t * w (90) := by ring
          _ ≤ w (-119) * w (90) := mul_le_mul_of_nonneg_right h4 (zp _).le
          _ = w (-119 + 90) := (za _ _).symm
          _ ≤ w (-149 + 127) := z _ _ (by norm_num)
          _ = _ := za _ _
      linarith [zp 127]
    have hlow : ∀ s : ℝ, w (-149) ≤ s →
        w (-126) ≤ s * w (90) := by
      intro s hs
      calc w (-126) ≤ w (-149 + 90) := z _ _ (by norm_num)
        _ = w (-149) * w (90) := za _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hs (zp _).le
    have hsc : X * w (90) * (Y * w (90)) =
        X * Y * (w (90) * w (90)) := by ring
    refine scaled_sqrt_f32_approx hsqrt x y _ _ 90 hx hy hx0 hy0 scaleUp_f32_isFinite
      real_scaleUp_f32 scaleDown_f32_isFinite real_scaleDown_f32
      (by rw [← hw, ← hw]; exact hlow X hx1)
      (by rw [← hw]; exact hup Y X hx0 hy1 (by rwa [mul_comm]))
      (by rw [← hw, ← hw]; exact hlow Y hy1) (by rw [← hw]; exact hup X Y hy0 hx1 hA)
      ?_ ?_ g1 g2
    · rw [← hw, ← hw, hsc]
      calc w (-126) ≤ w (-250 + (90 + 90)) := z _ _ (by norm_num)
        _ = w (-250) * (w (90) * w (90)) := by rw [za, za]
        _ ≤ _ := mul_le_mul_of_nonneg_right hP (mul_pos (zp _) (zp _)).le
    · rw [← hw, hsc]
      calc X * Y * (w (90) * w (90))
          ≤ w (-119) * (w (90) * w (90)) :=
            mul_le_mul_of_nonneg_right hA (mul_pos (zp _) (zp _)).le
        _ = w (-119 + (90 + 90)) := by rw [za, za]
        _ ≤ w (127) := z _ _ (by norm_num)
        _ ≤ _ := by linarith [zp 127]
  · -- In between, `X·Y` is in the normal range.
    have hf : (x * y).isFinite = true :=
      hfi.resolve_left fun h => h1 (limiter.lt_inf_f32 productMax_f32_isFinite h)
    rw [lt_iff_real_f32 _ _ productMax_f32_isFinite hf, real_productMax_f32, ← hw, not_lt] at h1
    rw [lt_iff_real_f32 _ _ hf productMin_f32_isFinite, real_productMin_f32, ← hw, not_lt] at h2
    refine sqrt_mul_f32_approx hsqrt x y hx hy hx0 hy0 ?_ ?_
    · by_contra hcon
      rw [← hw, not_le] at hcon
      have h4 := z (-126 + 2) (-120) (by norm_num)
      rw [za, w2] at h4
      linarith [(herr hf).2, z (-150) (-126) (by norm_num), zp (-126)]
    · by_contra hcon
      push Not at hcon
      have h4 := z 120 (127 - 1) (by norm_num)
      rw [zs] at h4
      linarith [(herr hf).1, z (-150) 0 (by norm_num), z 4 127 (by norm_num), zp 127]

/-- **One computed step in range.** For finite `x`, `y` of positive values `X`, `Y`, both at most
`17/16·2^127`, with `X·Y ≥ 2^(-250)`: `0.5·x + 0.5·y` and `geometricMean_f32 x y` are finite, with
values within `(1 ± u)²` of `(X + Y)/2` and `√(X·Y)`. -/
theorem agmStep_f32_approx (hsqrt : complex.SqrtRounded_f32) (x y : Float32)
    (hx : x.isFinite = true) (hy : y.isFinite = true) (hx0 : 0 < real_f32 x)
    (hy0 : 0 < real_f32 y) (hxX : real_f32 x ≤ 17 / 16 * 2 ^ 127)
    (hyX : real_f32 y ≤ 17 / 16 * 2 ^ 127) (hP : 2 ^ (-250 : ℤ) ≤ real_f32 x * real_f32 y) :
    (half_f32 * x + half_f32 * y).isFinite = true ∧ (geometricMean_f32 x y).isFinite = true ∧
      Approx unitRoundoff_f32 (real_f32 (half_f32 * x + half_f32 * y))
        ((real_f32 x + real_f32 y) / 2) 2 ∧
      Approx unitRoundoff_f32 (real_f32 (geometricMean_f32 x y)) √(real_f32 x * real_f32 y) 2 := by
  have hS : 2 ^ (-125 : ℤ) ≤ (real_f32 x + real_f32 y) / 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e : ((2 : ℝ) ^ (-125 : ℤ)) ^ 2 = 2 ^ (-250 : ℤ) := by
      rw [sq, ← zpow_add₀ (by norm_num)]; norm_num
    rw [e]
    generalize (2 : ℝ) ^ (-250 : ℤ) = r at *
    nlinarith [sq_nonneg (real_f32 x - real_f32 y)]
  obtain ⟨h1, h2⟩ := halfSum_f32_approx x y hx hy hx0 hy0 hxX hyX hS
  obtain ⟨h3, h4⟩ := geometricMean_f32_approx hsqrt x y hx hy hx0 hy0 hxX hyX hP
  exact ⟨h1, h3, h2, h4⟩


/-! ## The error bound of the mean -/

/-- **The first 32 pairs.** From finite `x`, `y` of values `0 < Y ≤ X ≤ 2^127` with
`X·Y ≥ 2⁻²⁴⁹`: every pair up to 32 is finite and satisfies the invariant `AgmInv`. -/
theorem agmSeq_f32_inv (hsqrt : complex.SqrtRounded_f32) (x y : Float32)
    (hx : x.isFinite = true) (hy : y.isFinite = true) (hy0 : 0 < real_f32 y)
    (hyx : real_f32 y ≤ real_f32 x) (hX : real_f32 x ≤ 2 ^ 127)
    (hP : 2 ^ (-249 : ℤ) ≤ real_f32 x * real_f32 y) (n : ℕ) (hn : n ≤ 32) :
    (agmSeq_f32 (x, y) n).1.isFinite = true ∧ (agmSeq_f32 (x, y) n).2.isFinite = true ∧
      AgmInv unitRoundoff_f32 (agm_real (real_f32 x) (real_f32 y)) (2 ^ 127) (2 ^ (-249 : ℤ)) n
        (real_f32 (agmSeq_f32 (x, y) n).1) (real_f32 (agmSeq_f32 (x, y) n).2) := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f32
  induction n with
  | zero => exact ⟨hx, hy, agmInv_zero hu hy0 hyx hX hP⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    obtain ⟨r1, r2, r3⟩ := agmInv_range hu hu1 (by omega) (by positivity) (by positivity) h3
    have e : (2 : ℝ) ^ (-249 : ℤ) / 2 = 2 ^ (-250 : ℤ) := by
      rw [show (-249 : ℤ) = -250 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    rw [e] at r3
    obtain ⟨s1, s2, s3, s4⟩ := agmStep_f32_approx hsqrt _ _ h1 h2 h3.fst_pos h3.snd_pos r1 r2 r3
    exact ⟨s1, s2, agmInv_succ hu unitRoundoff_f32_le h3 s3 s4⟩

/-- **The stopping test puts the pair close together**: if `x - y ≤ ε·x` in binary32, for finite
`x`, `y` of positive values `X`, `Y` with `X ≥ 2⁻¹²⁶`, then `X ≤ (1 + 6u)·Y`. -/
theorem le_of_agmStops_f32 (x y : Float32) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hx0 : 2 ^ (-126 : ℤ) ≤ real_f32 x) (hy0 : 0 < real_f32 y) (h : AgmStops_f32 x y) :
    real_f32 x ≤ (1 + 6 * unitRoundoff_f32) * real_f32 y := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f32
  have hu' : unitRoundoff_f32 ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hx00 : 0 < real_f32 x := lt_of_lt_of_le (by positivity) hx0
  rcases le_or_gt (real_f32 x) (real_f32 y) with hle | hlt
  · nlinarith [mul_nonneg hu hy0.le]
  obtain ⟨hef, he0, he1⟩ := eps_mul_f32 x hx hx00
  have hdf : (x - y).isFinite = true := by
    apply isFinite_sub_f32 _ _ hx hy
    rw [abs_of_pos (by linarith)]
    linarith [abs_real_le_maxFinite_f32 x hx, le_abs_self (real_f32 x)]
  have hd := abs_real_sub_sub_le_f32 _ _ hx hy hdf
  rw [abs_of_pos (show 0 < real_f32 x - real_f32 y by linarith)] at hd
  have hd0 : 0 ≤ real_f32 (x - y) := by
    rw [real_sub_f32 _ _ hx hy hdf]; exact Model.roundAt_nonneg _ (by linarith)
  have hle := (le_iff_real_f32 _ _ hdf hef hd0 he0).mp h
  have hη : underflowErr_f32 ≤ unitRoundoff_f32 * real_f32 x := by
    calc underflowErr_f32 = 2 ^ (-24 : ℤ) * 2 ^ (-126 : ℤ) := by
          rw [underflowErr_f32_eq, ← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := by rw [unitRoundoff_f32_eq]; exact mul_le_mul_of_nonneg_left hx0 (by positivity)
  have h23 : (2 : ℝ) ^ (-23 : ℤ) = 2 * unitRoundoff_f32 := by
    rw [unitRoundoff_f32_eq, show (-23 : ℤ) = -24 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    ring
  rw [h23] at he1
  have hd1 := (abs_le.mp hd).1
  -- `X - Y ≤ u·(X - Y) + 2u·(1 + u)·X + 2η ≤ 5.1·u·X`.
  have h5 : real_f32 x - real_f32 y ≤ 5.1 * (unitRoundoff_f32 * real_f32 x) := by
    nlinarith [mul_nonneg hu hx00.le, mul_nonneg hu hy0.le]
  nlinarith [mul_nonneg hu hx00.le, mul_nonneg hu hy0.le]

/-- **The first number of the last pair** is within `(1 ± u)^(2m+6)` of `M(X, Y)`: from finite
`x`, `y` of values `0 < Y ≤ X ≤ 2^127` with `X·Y ≥ 2⁻²⁴⁹`, for any `m ≤ 32` at which the loop
ends. -/
theorem agmSeq_f32_approx (hsqrt : complex.SqrtRounded_f32) (x y : Float32)
    (hx : x.isFinite = true) (hy : y.isFinite = true) (hy0 : 0 < real_f32 y)
    (hyx : real_f32 y ≤ real_f32 x) (hX : real_f32 x ≤ 2 ^ 127)
    (hP : 2 ^ (-249 : ℤ) ≤ real_f32 x * real_f32 y) (m : ℕ) (hm : m ≤ 32)
    (hend : AgmEnds_f32 (x, y) m) :
    (agmSeq_f32 (x, y) m).1.isFinite = true ∧
      Approx unitRoundoff_f32 (real_f32 (agmSeq_f32 (x, y) m).1)
        (agm_real (real_f32 x) (real_f32 y)) (2 * m + 6) := by
  obtain ⟨hu, hu0, hu1⟩ := agm_unitRoundoff_f32
  have hu16 : unitRoundoff_f32 ≤ 1 / 16 := unitRoundoff_f32_le
  have hinv := agmSeq_f32_inv hsqrt x y hx hy hy0 hyx hX hP
  have hrange : ∀ n ≤ 32, _ := fun n hn =>
    agmInv_range hu hu1 hn (by positivity) (by positivity) (hinv n hn).2.2
  have e : (2 : ℝ) ^ (-249 : ℤ) / 2 = 2 ^ (-250 : ℤ) := by
    rw [show (-249 : ℤ) = -250 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  obtain ⟨h1, h2, h3⟩ := hinv m hm
  -- The last pair is within the factor `1 + 6u`.
  have hnear : Near (1 + 6 * unitRoundoff_f32) (real_f32 (agmSeq_f32 (x, y) m).1)
      (real_f32 (agmSeq_f32 (x, y) m).2) := by
    rcases hend with h32 | hstop
    · obtain rfl : m = 32 := by omega
      refine near_thirty_two hu0 hu1 (fun n => real_f32 (agmSeq_f32 (x, y) n).1)
        (fun n => real_f32 (agmSeq_f32 (x, y) n).2)
        (fun n hn => ⟨(hinv n hn).2.2.fst_pos, (hinv n hn).2.2.snd_pos⟩) ?_ (fun n hn => ?_)
      · -- At the start: `X² ≤ 2^254 ≤ 2^4097·X·Y`.
        have hx0 : 0 < real_f32 x := hy0.trans_le hyx
        have hR : (1 : ℝ) ≤ 2 * 2 ^ 2 ^ 12 :=
          one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ one_le_two)
        have hR2 : (2 : ℝ) ^ 127 * 2 ^ 127 ≤ 2 * 2 ^ 2 ^ 12 * 2 ^ (-249 : ℤ) := by
          rw [← pow_add, ← zpow_natCast, ← zpow_natCast (2 : ℝ) (2 ^ 12),
            ← zpow_one_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        refine ⟨?_, hyx.trans (le_mul_of_one_le_left hx0.le hR)⟩
        change real_f32 x ≤ 2 * 2 ^ 2 ^ 12 * real_f32 y
        have hXX := mul_le_mul hX hX hx0.le (by positivity : (0 : ℝ) ≤ 2 ^ 127)
        have hPP := mul_le_mul_of_nonneg_left hP (zero_le_one.trans hR)
        refine le_of_mul_le_mul_left ?_ hx0
        calc real_f32 x * real_f32 x ≤ 2 * 2 ^ 2 ^ 12 * (real_f32 x * real_f32 y) :=
              hXX.trans (hR2.trans hPP)
          _ = _ := mul_left_comm _ _ _
      · obtain ⟨g1, g2, g3⟩ := hinv n (by omega)
        obtain ⟨r1, r2, r3⟩ := hrange n (by omega)
        rw [e] at r3
        exact (agmStep_f32_approx hsqrt _ _ g1 g2 g3.fst_pos g3.snd_pos r1 r2 r3).2.2
    · refine ⟨le_of_agmStops_f32 _ _ h1 h2 ?_ h3.snd_pos hstop, h3.snd_le_fst.trans ?_⟩
      · -- `x² ≥ x·y/(1 + 5u) ≥ 2^(-251)`, so `x ≥ 2^(-126)`.
        obtain ⟨-, -, r3⟩ := hrange m hm
        rw [e] at r3
        have hm1 : (2 : ℝ) ^ (-126 : ℤ) * 2 ^ (-126 : ℤ) = 2 ^ (-250 : ℤ) / 4 := by
          rw [← zpow_add₀ (by norm_num), show (-126 + -126 : ℤ) = -250 + -2 by norm_num,
            zpow_add₀ (by norm_num)]
          norm_num
        have hp := h3.fst_pos
        have h5 := h3.snd_le_fst
        have hm0 : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
        have hpr : (0 : ℝ) < 2 ^ (-250 : ℤ) := by positivity
        generalize (2 : ℝ) ^ (-126 : ℤ) = q at *
        generalize (2 : ℝ) ^ (-250 : ℤ) = r at *
        by_contra hlt
        push Not at hlt
        have a1 := mul_le_mul_of_nonneg_left h5 hp.le
        have a2 := mul_le_mul hlt.le hlt.le hp.le hm0.le
        rw [hm1] at a2
        nlinarith [mul_nonneg hp.le hp.le]
      · exact mul_le_mul_of_nonneg_right (by linarith) h3.fst_pos.le
  have h6 := approx_of_near hu hu16 h3.fst_pos hnear
  have := approx_trans hu (by linarith) h6 h3.mean
  exact ⟨h1, by rwa [show 6 + 2 * m = 2 * m + 6 by ring] at this⟩

/-- The value `agm_f32` returns is finite and within `(1 ± u)^(2n+6)` of `M(A, B)`, `n` the number
of steps. -/
theorem agmVal_f32_approx (hsqrt : complex.SqrtRounded_f32) (a b : Float32)
    (ha : a.isFinite = true) (hb : b.isFinite = true) (ha0 : 0 < real_f32 a)
    (hb0 : 0 < real_f32 b) (hA : real_f32 a ≤ 2 ^ 127) (hB : real_f32 b ≤ 2 ^ 127)
    (hP : 2 ^ (-249 : ℤ) ≤ real_f32 a * real_f32 b) :
    (agmVal_f32 a b).isFinite = true ∧
      Approx unitRoundoff_f32 (real_f32 (agmVal_f32 a b)) (agm_real (real_f32 a) (real_f32 b))
        (2 * agmSteps_f32 a b + 6) := by
  rw [agmVal_f32_eq_seq a b (beq_zero_false_f32 a ha ha0) (beq_zero_false_f32 b hb hb0)]
  have hend : AgmEnds_f32 (agmStart_f32 a b) (agmSteps_f32 a b) := Nat.find_spec _
  have hn := agmSteps_f32_le a b
  generalize agmSteps_f32 a b = n at hend hn ⊢
  have hlt := lt_iff_real_f32 a b ha hb
  unfold agmStart_f32 at hend ⊢
  split_ifs at hend ⊢ with h
  · rw [agm_real_comm]
    exact agmSeq_f32_approx hsqrt b a hb ha ha0 (hlt.mp h).le hB (by rwa [mul_comm]) n hn hend
  · exact agmSeq_f32_approx hsqrt a b ha hb hb0 (not_lt.mp (hlt.not.mp h)) hA hP n hn hend

/-- **The error bound of `agm_f32`.** For finite `a`, `b` of values `A`, `B` in `(0, 2^127]` with
`A·B ≥ 2⁻²⁴⁹`, if libm's `sqrt` is correctly rounded (`complex.SqrtRounded_f32`): `agm_f32`
returns a finite number, after `n = agmSteps_f32 a b ≤ 32` steps, within
`((1 + u)^(2n+6) - 1)·M(A, B)` of `M(A, B)`, with `u = 2⁻²⁴`. -/
theorem agm_f32_error (hsqrt : complex.SqrtRounded_f32) (a b : Float32)
    (ha : a.isFinite = true) (hb : b.isFinite = true) (ha0 : 0 < real_f32 a)
    (hb0 : 0 < real_f32 b) (hA : real_f32 a ≤ 2 ^ 127) (hB : real_f32 b ≤ 2 ^ 127)
    (hP : 2 ^ (-249 : ℤ) ≤ real_f32 a * real_f32 b) :
    (agmVal_f32 a b).isFinite = true ∧ agmSteps_f32 a b ≤ 32 ∧
      |real_f32 (agmVal_f32 a b) - agm_real (real_f32 a) (real_f32 b)| ≤
        ((1 + 2 ^ (-24 : ℤ)) ^ (2 * agmSteps_f32 a b + 6) - 1) *
          agm_real (real_f32 a) (real_f32 b) := by
  obtain ⟨hf, h⟩ := agmVal_f32_approx hsqrt a b ha hb ha0 hb0 hA hB hP
  refine ⟨hf, agmSteps_f32_le a b, ?_⟩
  rw [← unitRoundoff_f32_eq]
  exact abs_sub_le_of_approx agm_unitRoundoff_f32.1 (by linarith [unitRoundoff_f32_le])
    (agm_real_nonneg _ _) h

/-- **The bound in numbers**: `(1 + u)^(2n+6) - 1 ≤ 4.2·10⁻⁶` for every `n ≤ 32`. -/
theorem agm_f32_error_le (n : ℕ) (hn : n ≤ 32) :
    (1 + 2 ^ (-24 : ℤ) : ℝ) ^ (2 * n + 6) - 1 ≤ 4.2e-6 := by
  have h1 := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + 2 ^ (-24 : ℤ) by norm_num)
    (show 2 * n + 6 ≤ 70 by omega)
  have h2 := one_add_pow_le (show (0 : ℝ) ≤ 2 ^ (-24 : ℤ) by positivity) 70 (by norm_num)
  have h3 : (1 : ℝ) / (1 - (70 : ℕ) * 2 ^ (-24 : ℤ)) ≤ 1 + 4.2e-6 := by norm_num
  exact sub_le_iff_le_add'.mpr (h1.trans (h2.trans h3))

/-! ## The error bound of `K` -/

/-- `FRAC_PI_2` is finite. -/
theorem isFinite_fracPi2_f32 : core.f32.consts.FRAC_PI_2.isFinite = true := by decide

/-- The value of `FRAC_PI_2` is within `(1 ± u)` of `π/2`. -/
theorem approx_fracPi2_f32 :
    Approx unitRoundoff_f32 (real_f32 core.f32.consts.FRAC_PI_2) (Real.pi / 2) 1 := by
  have h : real_f32 core.f32.consts.FRAC_PI_2 = 13176795 / 2 ^ 23 := by
    rw [real_f32_of_unpack (m := 13176795) (e := -23) (h := by norm_num) rfl]; norm_num
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [h, unitRoundoff_f32_eq]
  constructor <;> rw [pow_one] <;> norm_num at h1 h2 ⊢ <;> linarith

/-- A quotient `FRAC_PI_2 / g`, for a finite `g` of value within `(1 ± u)^m` of `G`,
`2 ≤ m ≤ 80`, `2^(-125) ≤ G ≤ 5/4·2^126`: finite, and within `((1 + u)²/(1 - u)^m - 1)·π/(2G)`
of `π/(2G)`. -/
theorem fracPi2_div_f32 (g : Float32) (hg : g.isFinite = true) (G : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hm80 : m ≤ 80) (hG : 2 ^ (-125 : ℤ) ≤ G) (hG' : G ≤ 5 / 4 * 2 ^ 126)
    (h : Approx unitRoundoff_f32 (real_f32 g) G m) :
    (core.f32.consts.FRAC_PI_2 / g).isFinite = true ∧
      |real_f32 (core.f32.consts.FRAC_PI_2 / g) - Real.pi / (2 * G)| ≤
        ((1 + 2 ^ (-24 : ℤ)) ^ 2 / (1 - 2 ^ (-24 : ℤ)) ^ m - 1) * (Real.pi / (2 * G)) := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f32
  have hu' : unitRoundoff_f32 ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hmr : (m : ℝ) ≤ 80 := by exact_mod_cast hm80
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmu : (m : ℝ) * unitRoundoff_f32 ≤ 1 / 100000 := by nlinarith
  -- `g` is within `15/16` and `17/16` of `G`, `FRAC_PI_2` is between 1 and 2.
  have hg1 : 15 / 16 * G ≤ real_f32 g := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hG0.le) h.1
    linarith [one_sub_pow_ge (show unitRoundoff_f32 ≤ 2 by linarith) m]
  have hg2 : real_f32 g ≤ 17 / 16 * G := by
    refine h.2.trans (mul_le_mul_of_nonneg_right ?_ hG0.le)
    refine (one_add_pow_le hu m (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have hg0 : 0 < real_f32 g := by linarith
  have hc := approx_fracPi2_f32
  have hc1 : 3 / 2 ≤ real_f32 core.f32.consts.FRAC_PI_2 := by
    have := hc.1; rw [pow_one] at this; nlinarith [Real.pi_gt_d2]
  have hc2 : real_f32 core.f32.consts.FRAC_PI_2 ≤ 17 / 10 := by
    have := hc.2; rw [pow_one] at this; nlinarith [Real.pi_lt_d2]
  have hq0 := div_pos (by linarith : 0 < real_f32 core.f32.consts.FRAC_PI_2) hg0
  have hqf : (core.f32.consts.FRAC_PI_2 / g).isFinite = true := by
    apply isFinite_div_f32 _ _ isFinite_fracPi2_f32 hg hg0.ne'
    rw [abs_of_pos hq0]
    -- The quotient is at most `(17/10)/(15/16)·2^125 ≤ 2^126`.
    have e : (2 : ℝ) ^ (-125 : ℤ) * 2 ^ 124 = 1 / 2 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    refine le_trans ?_ maxFinite_f32_ge
    rw [div_le_iff₀ hg0]
    have hC : (0 : ℝ) < 2 ^ 124 := by positivity
    generalize (2 : ℝ) ^ 124 = C at *
    generalize (2 : ℝ) ^ (-125 : ℤ) = q at *
    nlinarith [mul_le_mul_of_nonneg_right (hG.trans (show G ≤ 16 / 15 * real_f32 g by linarith))
      hC.le]
  have hr := abs_roundAt_sub_le_f32 (z := real_f32 core.f32.consts.FRAC_PI_2 / real_f32 g) (by
    rw [abs_of_pos hq0, le_div_iff₀ hg0]
    have e : (2 : ℝ) ^ (-126 : ℤ) * 2 ^ 126 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have hq : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-126 : ℤ) = q at *
    generalize (2 : ℝ) ^ 126 = C at *
    -- `(17/16)·(5/4) ≤ 3/2`.
    have h1 := mul_le_mul_of_nonneg_left
      (hg2.trans (show 17 / 16 * G ≤ 17 / 16 * (5 / 4 * C) by linarith)) hq.le
    linarith [show q * (17 / 16 * (5 / 4 * C)) = 85 / 64 * (q * C) by ring])
  rw [← real_div_f32 _ _ isFinite_fracPi2_f32 hg hqf] at hr
  have hfin := abs_div_sub_le hu (by linarith) (by positivity) hG0 hm hc h hr
  rw [div_div, unitRoundoff_f32_eq] at hfin
  exact ⟨hqf, hfin⟩

/-- `M(1, x)` for `2^(-149) ≤ x ≤ 2^127`, which every finite `x` above 0 up to `2^127` satisfies:
at least `√x` and at most `(1 + x)/2`. -/
theorem agm_one_range_f32 {x : ℝ} (h1 : 2 ^ (-149 : ℤ) ≤ x) (h2 : x ≤ 2 ^ 127) :
    2 ^ (-125 : ℤ) ≤ agm_real 1 x ∧ agm_real 1 x ≤ 5 / 4 * 2 ^ 126 := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
  have hg : √(1 * x) ≤ (1 + x) / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg (1 - x)]
  rw [← agm_real_step zero_le_one hx.le]
  constructor
  · have h3 : (2 : ℝ) ^ (-125 : ℤ) ≤ √(1 * x) := by
      apply Real.le_sqrt_of_sq_le
      rw [one_mul, sq, ← zpow_add₀ (by norm_num)]
      exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h1
    rw [← agm_real_self (show (0 : ℝ) ≤ 2 ^ (-125 : ℤ) by positivity)]
    exact agm_real_mono (h3.trans hg) h3
  · have h4 : (1 + x) / 2 ≤ 5 / 4 * 2 ^ 126 := by
      have e : (2 : ℝ) ^ 127 = 2 * 2 ^ 126 := by
        rw [show (127 : ℕ) = 126 + 1 by norm_num, pow_succ]; ring
      have h5 : (2 : ℝ) ≤ 2 ^ 126 := le_self_pow₀ (by norm_num) (by norm_num)
      rw [e] at h2; linarith
    rw [← agm_real_self (show (0 : ℝ) ≤ 5 / 4 * 2 ^ 126 by positivity)]
    exact agm_real_mono h4 (hg.trans h4)

/-- **The error bound of `ellipk_kp_f32`.** For a finite `kp` of value `k'` with
`0 < k' ≤ 2^127`, if libm's `sqrt` is correctly rounded (`complex.SqrtRounded_f32`):
`ellipk_kp_f32` returns a finite number within `((1 + u)²/(1 - u)^(2n+6) - 1)·K` of
`K = π/(2·M(1, k'))`, with `n = agmSteps_f32 1 kp ≤ 32` and `u = 2⁻²⁴`. -/
theorem ellipk_kp_f32_error (hsqrt : complex.SqrtRounded_f32) (kp : Float32)
    (hk : kp.isFinite = true) (hk0 : 0 < real_f32 kp)
    (hk1 : real_f32 kp ≤ 2 ^ 127) :
    (ellipkKpVal_f32 kp).isFinite = true ∧ agmSteps_f32 one_f32 kp ≤ 32 ∧
      |real_f32 (ellipkKpVal_f32 kp) - Real.pi / (2 * agm_real 1 (real_f32 kp))| ≤
        ((1 + 2 ^ (-24 : ℤ)) ^ 2 / (1 - 2 ^ (-24 : ℤ)) ^ (2 * agmSteps_f32 one_f32 kp + 6) - 1) *
          (Real.pi / (2 * agm_real 1 (real_f32 kp))) := by
  have hn := agmSteps_f32_le one_f32 kp
  have hk2 := minPos_le_f32 kp hk hk0
  obtain ⟨hf, h⟩ := agmVal_f32_approx hsqrt one_f32 kp complex.one_isFinite_f32 hk
    (by rw [complex.real_f32_one]; norm_num) hk0
    (by rw [complex.real_f32_one]; exact one_le_pow₀ (by norm_num)) hk1
    (by rw [complex.real_f32_one, one_mul]
        exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hk2)
  rw [complex.real_f32_one] at h
  obtain ⟨r1, r2⟩ := agm_one_range_f32 hk2 hk1
  obtain ⟨h1, h2⟩ := fracPi2_div_f32 _ hf _ _ (by omega) (by omega) r1 r2 h
  exact ⟨h1, hn, h2⟩

/-- **The bound in numbers**: `(1 + u)²/(1 - u)^(2n+6) - 1 ≤ 4.3·10⁻⁶` for every `n ≤ 32`. -/
theorem ellipk_kp_f32_error_le (n : ℕ) (hn : n ≤ 32) :
    (1 + 2 ^ (-24 : ℤ) : ℝ) ^ 2 / (1 - 2 ^ (-24 : ℤ)) ^ (2 * n + 6) - 1 ≤ 4.3e-6 := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : ℤ) := by positivity
  have h1 : (1 - 2 ^ (-24 : ℤ) : ℝ) ^ 70 ≤ (1 - 2 ^ (-24 : ℤ)) ^ (2 * n + 6) :=
    pow_le_pow_of_le_one (by norm_num) (by linarith) (by omega)
  have h2 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (1 + 2 ^ (-24 : ℤ)) ^ 2 by positivity)
    (pow_pos (show (0 : ℝ) < 1 - 2 ^ (-24 : ℤ) by norm_num) 70) h1
  have h3 := div_bound_le hu 70 (by norm_num)
  have h4 : (((70 : ℕ) : ℝ) + 2) * 2 ^ (-24 : ℤ) / (1 - (((70 : ℕ) : ℝ) + 2) * 2 ^ (-24 : ℤ)) ≤
      4.3e-6 := by norm_num
  linarith

/-- A finite binary32 number of value below 1 has a value of at most `1 - 2⁻²⁴`. -/
theorem le_of_lt_one_f32 (x : Float32) (hx : x.isFinite = true) (h : real_f32 x < 1) :
    real_f32 x ≤ 1 - 2 ^ (-24 : ℤ) := by
  have h0 : (0 : ℝ) ≤ 1 - 2 ^ (-24 : ℤ) := by norm_num
  have hc := unpack_canonical Float.Model.Format.binary32 x.toModel.toBits.toBitVec hx
  rw [real_f32_eq_unpack] at h ⊢
  change Canonical 23 _ x.toModel.unpack at hc
  cases hu : x.toModel.unpack with
  | zero s => rw [Model.unpackedToReal_zero]; exact h0
  | notANumber => rw [hu] at hc; exact absurd hc (by simp [Canonical])
  | infinity s => rw [hu] at hc; exact absurd hc (by simp [Canonical])
  | finite s m e hm =>
    rw [hu] at h hc
    cases s with
    | negative => exact (unpackedToReal_finite_neg m e hm).le.trans h0
    | positive =>
      rw [unpackedToReal_finite_pos] at h ⊢
      have hm24 : (m : ℝ) < 2 ^ 24 := by exact_mod_cast hc.1
      rcases le_or_gt (-24) e with he | he
      · -- A multiple of `2⁻²⁴`.
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, e = -24 + j := ⟨(e + 24).toNat, by omega⟩
        have e1 : (m : ℝ) * 2 ^ (-24 + (j : ℤ)) = ((m * 2 ^ j : ℕ) : ℝ) * 2 ^ (-24 : ℤ) := by
          rw [zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
        have e2 : (2 : ℝ) ^ 24 * 2 ^ (-24 : ℤ) = 1 := by norm_num
        have hz : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
        rw [e1] at h ⊢
        generalize (2 : ℝ) ^ (-24 : ℤ) = q at *
        have h' : ((m * 2 ^ j : ℕ) : ℝ) < 2 ^ 24 := by
          by_contra hcon
          push Not at hcon
          linarith [mul_le_mul_of_nonneg_right hcon hz.le]
        have h'' : ((m * 2 ^ j : ℕ) : ℝ) + 1 ≤ 2 ^ 24 := by
          have : m * 2 ^ j < 2 ^ 24 := by exact_mod_cast h'
          exact_mod_cast this
        linarith [mul_le_mul_of_nonneg_right h'' hz.le]
      · -- Below `2^24·2⁻²⁵ = 1/2`.
        have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-25 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h2 : (m : ℝ) * 2 ^ e ≤ 2 ^ 24 * 2 ^ (-25 : ℤ) :=
          mul_le_mul hm24.le h1 (by positivity) (by positivity)
        exact h2.trans (by norm_num)

/-- **The complementary modulus the code forms**: for a finite `k` of value `K` with `|K| < 1`, if
libm's `sqrt` is correctly rounded, `sqrt((1 - k)·(1 + k))` is finite and within `(1 ± u)³` of
`√(1 - K²)`, which is at least `2⁻¹³`. -/
theorem compModulus_f32_approx (hsqrt : complex.SqrtRounded_f32) (k : Float32)
    (hk : k.isFinite = true) (hk1 : |real_f32 k| < 1) :
    (libm.sqrtModel_f32 ((one_f32 - k) * (one_f32 + k))).isFinite = true ∧
      2 ^ (-13 : ℤ) ≤ √(1 - real_f32 k ^ 2) ∧
      Approx unitRoundoff_f32 (real_f32 (libm.sqrtModel_f32 ((one_f32 - k) * (one_f32 + k))))
        √(1 - real_f32 k ^ 2) 3 := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f32
  have hu' : unitRoundoff_f32 ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hmax : (16 : ℝ) ≤ maxFinite_f32 := by
    refine le_trans ?_ maxFinite_f32_ge
    calc (16 : ℝ) = 8 * 2 := by norm_num
      _ ≤ 8 * 2 ^ 124 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by norm_num)) (by norm_num)
  have hrnd : ∀ z : ℝ, 2 ^ (-126 : ℤ) ≤ |z| → _ := fun z hz => abs_roundAt_sub_le_f32 hz
  have hof := complex.one_isFinite_f32
  have ho := complex.real_f32_one
  obtain ⟨hl, hr⟩ := abs_lt.mp hk1
  -- `|K| ≤ 1 - 2⁻²⁴`.
  have hK : real_f32 k ≤ 1 - 2 ^ (-24 : ℤ) := le_of_lt_one_f32 k hk hr
  have hK' : -real_f32 k ≤ 1 - 2 ^ (-24 : ℤ) := by
    rw [← real_neg_f32 k hk]
    exact le_of_lt_one_f32 _ (isFinite_neg_f32 k hk) (by rw [real_neg_f32 k hk]; linarith)
  have hq0 : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
  have hqm : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ (-24 : ℤ) / 2 := by
    calc (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ (-25 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hq2 : (2 : ℝ) ^ (-13 : ℤ) * 2 ^ (-13 : ℤ) = 2 ^ (-24 : ℤ) / 4 := by norm_num
  have hq4 : (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ (-13 : ℤ) / 2 := by
    calc (2 : ℝ) ^ (-126 : ℤ) ≤ 2 ^ (-14 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hq5 : (0 : ℝ) < 2 ^ (-13 : ℤ) := by positivity
  set K := real_f32 k
  generalize (2 : ℝ) ^ (-126 : ℤ) = m at *
  generalize (2 : ℝ) ^ (-24 : ℤ) = q at *
  generalize (2 : ℝ) ^ (-13 : ℤ) = r at *
  have hprod : q ≤ 1 - K ^ 2 := by
    rcases le_total 0 K with h0 | h0 <;> nlinarith
  -- The two factors.
  have h1f : (one_f32 - k).isFinite = true := by
    apply isFinite_sub_f32 _ _ hof hk; rw [ho, abs_le]; constructor <;> linarith
  have h2f : (one_f32 + k).isFinite = true := by
    apply isFinite_add_f32 _ _ hof hk; rw [ho, abs_le]; constructor <;> linarith
  have h1 := hrnd (1 - K) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← ho, ← real_sub_f32 _ _ hof hk h1f, ho] at h1
  have h2 := hrnd (1 + K) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← ho, ← real_add_f32 _ _ hof hk h2f, ho] at h2
  have a1 := approx_round (by linarith) h1
  have a2 := approx_round (by linarith) h2
  -- The product.
  have hAB : 0 ≤ (1 - K) * (1 + K) := mul_nonneg (by linarith) (by linarith)
  have b1 := a1.1
  have b2 := a2.1
  have b3 := a1.2
  have b4 := a2.2
  rw [pow_one] at b1 b2 b3 b4
  set A := real_f32 (one_f32 - k)
  set B := real_f32 (one_f32 + k)
  have hA0 : 0 < A := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) b1
  have hB0 : 0 < B := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) b2
  have hABlo : m ≤ A * B := by
    have h := mul_le_mul b1 b2 (mul_nonneg (by linarith) (by linarith)) hA0.le
    have e : (1 - unitRoundoff_f32) * (1 - K) * ((1 - unitRoundoff_f32) * (1 + K)) =
        (1 - unitRoundoff_f32) ^ 2 * (1 - K ^ 2) := by ring
    rw [e] at h
    have hl : 1 / 2 ≤ (1 - unitRoundoff_f32) ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ 1 - K ^ 2 by linarith)]
  have hA3 : A ≤ 3 := b3.trans (by nlinarith)
  have hB3 : B ≤ 3 := b4.trans (by nlinarith)
  have hpf : ((one_f32 - k) * (one_f32 + k)).isFinite = true := by
    apply isFinite_mul_f32 _ _ h1f h2f
    rw [abs_of_pos (mul_pos hA0 hB0)]
    exact (mul_le_mul hA3 hB3 hB0.le (by norm_num)).trans (by linarith)
  have hp := hrnd (A * B) (by rwa [abs_of_pos (mul_pos hA0 hB0)])
  rw [← real_mul_f32 _ _ h1f h2f hpf] at hp
  have hp' := approx_mul hu (by linarith) (by linarith) (by linarith) a1 a2 hp
  rw [show (1 - K) * (1 + K) = 1 - K ^ 2 by ring] at hp'
  -- The square root.
  have hu1' : unitRoundoff_f32 ≤ 1 := by linarith
  have hs := approx_sqrt hu hu1' (approx_mono hu hu1' (by linarith) (by norm_num : 3 ≤ 2 * 2) hp')
  have hp0 : 0 ≤ real_f32 ((one_f32 - k) * (one_f32 + k)) :=
    approx_nonneg hu1' (by linarith) hp'
  obtain ⟨hsf, hsv⟩ := hsqrt _ hpf hp0
  have hS : r ≤ √(1 - K ^ 2) := Real.le_sqrt_of_sq_le (by rw [sq, hq2]; linarith)
  have hs1 : m ≤ √(real_f32 ((one_f32 - k) * (one_f32 + k))) := by
    have hl : 1 / 2 ≤ (1 - unitRoundoff_f32) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hl (show 0 ≤ √(1 - K ^ 2) by linarith)
    linarith [hs.1]
  have hr := hrnd √(real_f32 ((one_f32 - k) * (one_f32 + k)))
    (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
  rw [← hsv] at hr
  exact ⟨hsf, hS, approx_trans hu hu1' (approx_round (Real.sqrt_nonneg _) hr) hs⟩

/-- **The error bound of `ellipk_f32`.** For a finite `k` of value `K` with `|K| < 1`, if libm's
`sqrt` is correctly rounded (`complex.SqrtRounded_f32`): `ellipk_f32` returns a finite number
within `((1 + u)²/(1 - u)^(2n+9) - 1)·E` of `E = π/(2·M(1, √(1 - K²)))`, with `n ≤ 32` the number
of steps `agm_f32` takes and `u = 2⁻²⁴`. -/
theorem ellipk_f32_error (hsqrt : complex.SqrtRounded_f32) (k : Float32)
    (hk : k.isFinite = true) (hk1 : |real_f32 k| < 1) :
    let n := agmSteps_f32 one_f32 (libm.sqrtModel_f32 ((one_f32 - k) * (one_f32 + k)))
    (ellipkVal_f32 k).isFinite = true ∧ n ≤ 32 ∧
      |real_f32 (ellipkVal_f32 k) - Real.pi / (2 * agm_real 1 √(1 - real_f32 k ^ 2))| ≤
        ((1 + 2 ^ (-24 : ℤ)) ^ 2 / (1 - 2 ^ (-24 : ℤ)) ^ (2 * n + 9) - 1) *
          (Real.pi / (2 * agm_real 1 √(1 - real_f32 k ^ 2))) := by
  intro n
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f32
  have hu' : unitRoundoff_f32 ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hu1' : unitRoundoff_f32 ≤ 1 := by linarith
  obtain ⟨hcf, hc0, hc⟩ := compModulus_f32_approx hsqrt k hk hk1
  unfold ellipkVal_f32 ellipkKpVal_f32
  set kp := libm.sqrtModel_f32 ((one_f32 - k) * (one_f32 + k))
  have hn : agmSteps_f32 one_f32 kp ≤ 32 := agmSteps_f32_le _ _
  have hS1 : √(1 - real_f32 k ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [sq_nonneg (real_f32 k)]
  have hq0 : (0 : ℝ) < 2 ^ (-13 : ℤ) := by positivity
  have hq1 : (2 : ℝ) ^ (-125 : ℤ) ≤ 2 ^ (-13 : ℤ) / 2 := by
    calc (2 : ℝ) ^ (-125 : ℤ) ≤ 2 ^ (-14 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hS0 := Real.sqrt_nonneg (1 - real_f32 k ^ 2)
  have hq2 : (2 : ℝ) ≤ 2 ^ 127 := le_self_pow₀ (by norm_num) (by norm_num)
  set S := √(1 - real_f32 k ^ 2)
  have hl : 1 / 2 ≤ (1 - unitRoundoff_f32) ^ 3 := by
    have := one_sub_pow_ge (show unitRoundoff_f32 ≤ 2 by linarith) 3
    push_cast at this; linarith
  have hr : (1 + unitRoundoff_f32) ^ 3 ≤ 2 := by
    refine (one_add_pow_le hu 3 (by push_cast; linarith)).trans ?_
    push_cast; rw [div_le_iff₀ (by linarith)]; linarith
  have hkp1 : S / 2 ≤ real_f32 kp := by
    linarith [hc.1, mul_le_mul_of_nonneg_right hl hS0]
  have hkp2 : real_f32 kp ≤ 2 := by
    linarith [hc.2, mul_le_mul_of_nonneg_right hr hS0]
  have hkp0 : 2 ^ (-125 : ℤ) ≤ real_f32 kp :=
    hq1.trans ((div_le_div_of_nonneg_right hc0 (by norm_num)).trans hkp1)
  obtain ⟨hf, h⟩ := agmVal_f32_approx hsqrt one_f32 kp complex.one_isFinite_f32 hcf
    (by rw [complex.real_f32_one]; norm_num) (lt_of_lt_of_le (by positivity) hkp0)
    (by rw [complex.real_f32_one]; exact one_le_pow₀ (by norm_num)) (hkp2.trans hq2)
    (by rw [complex.real_f32_one, one_mul]
        exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hkp0)
  rw [complex.real_f32_one] at h
  have h1 : Approx unitRoundoff_f32 1 1 3 := approx_mono hu hu1' (by norm_num) (Nat.zero_le _)
    (approx_refl _ _)
  have h' := approx_trans hu hu1' h (approx_agm_real hu hu1' h1 hc)
  obtain ⟨r1, r2⟩ := agm_one_range_f32
    ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans hc0)
    (hS1.trans (one_le_pow₀ (by norm_num)))
  obtain ⟨h2, h3⟩ := fracPi2_div_f32 _ hf _ _ (by omega) (by omega) r1 r2 h'
  exact ⟨h2, hn, h3⟩

/-- **The bound in numbers**: `(1 + u)²/(1 - u)^(2n+9) - 1 ≤ 4.5·10⁻⁶` for every `n ≤ 32`. -/
theorem ellipk_f32_error_le (n : ℕ) (hn : n ≤ 32) :
    (1 + 2 ^ (-24 : ℤ) : ℝ) ^ 2 / (1 - 2 ^ (-24 : ℤ)) ^ (2 * n + 9) - 1 ≤ 4.5e-6 := by
  have hu : (0 : ℝ) ≤ 2 ^ (-24 : ℤ) := by positivity
  have h1 : (1 - 2 ^ (-24 : ℤ) : ℝ) ^ 73 ≤ (1 - 2 ^ (-24 : ℤ)) ^ (2 * n + 9) :=
    pow_le_pow_of_le_one (by norm_num) (by linarith) (by omega)
  have h2 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (1 + 2 ^ (-24 : ℤ)) ^ 2 by positivity)
    (pow_pos (show (0 : ℝ) < 1 - 2 ^ (-24 : ℤ) by norm_num) 73) h1
  have h3 := div_bound_le hu 73 (by norm_num)
  have h4 : (((73 : ℕ) : ℝ) + 2) * 2 ^ (-24 : ℤ) / (1 - (((73 : ℕ) : ℝ) + 2) * 2 ^ (-24 : ℤ)) ≤
      4.5e-6 := by norm_num
  linarith

end conjure_dsp_lib.special

end
