module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Special.Agm
public import ConjureDSPLib.Complex.RootsF64
public import ConjureDSPLib.MidSide.BridgeF64

/-!
# The arithmetic-geometric mean and the elliptic integral K in f64

About `agm_f64`, `ellipk_kp_f64` and `ellipk_f64` from `src/special.rs`, as Aeneas translated them
(into `ConjureDSPLib/Code/Funs.lean`), with libm's `sqrt` the unknown function
`libm.sqrtModel_f64`. This file proves:

1. What the code computes, for every argument: `agm_f64_eq` (the Rust function never fails and
   returns `agmVal_f64 a b`: the zero test, the swap, and the loop `agmLoop_f64`, at most 32
   steps), `ellipk_kp_f64_eq`, `ellipk_f64_eq`. `agmVal_f64_eq_seq`: the loop's result is the
   first number of the pair after `agmSteps_f64 a b ≤ 32` steps.
2. Exact facts in binary64: `agm_f64_comm` (`a` and `b` can be swapped, for every `a`, `b`),
   `agm_f64_self` (`M(a, a) = a`), `ellipk_kp_f64_one`, `ellipk_kp_f64_zero`,
   `ellipk_kp_f64_negZero`, and, given libm's `sqrt` of one argument, `ellipk_f64_zero`,
   `ellipk_f64_one`, `ellipk_f64_neg_one`.
3. Accuracy, given that libm's `sqrt` is correctly rounded (`complex.SqrtRounded_f64`), with
   `u = 2⁻⁵³` and `n` the number of steps: `agm_f64_error` (relative to `agm_real`),
   `ellipk_kp_f64_error` and `ellipk_f64_error` (relative to `π/(2·M(1, k'))`), and the sizes of
   those bounds for every `n ≤ 32`: `agm_f64_error_le`, `ellipk_kp_f64_error_le`,
   `ellipk_f64_error_le`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.complex (zero_f64 one_f64)
open conjure_dsp_lib.mid_side (half_f64)

namespace conjure_dsp_lib.special

/-! ## What the code computes -/

/-- The loop's stopping test, in binary64: `a - b ≤ ε·a` with `ε = f64::EPSILON = 2⁻⁵²`. -/
def AgmStops_f64 (a b : Float) : Prop := a - b ≤ core.f64.F64.EPSILON * a

instance (a b : Float) : Decidable (AgmStops_f64 a b) := by unfold AgmStops_f64; infer_instance

/-- **The loop as the code runs it**, in binary64, from step `i`: stop and return `a` when
`i ≥ 32` or `a - b ≤ ε·a`; otherwise go on with `0.5·(a + b)` and `sqrt(a·b)`. -/
def agmLoop_f64 (a b : Float) (i : ℕ) : Float :=
  if i < 32 then
    if AgmStops_f64 a b then a
    else agmLoop_f64 (half_f64 * (a + b)) (libm.sqrtModel_f64 (a * b)) (i + 1)
  else a
termination_by 32 - i

/-- **What `agm_f64` returns**: `+0` if `a` or `b` compares equal to 0; otherwise the loop, started
with the larger number first. -/
def agmVal_f64 (a b : Float) : Float :=
  if a == zero_f64 || b == zero_f64 then zero_f64
  else if a < b then agmLoop_f64 b a 0 else agmLoop_f64 a b 0

/-- **What `ellipk_kp_f64` returns**: `FRAC_PI_2 / agm(1, kp)`. -/
def ellipkKpVal_f64 (kp : Float) : Float := core.f64.consts.FRAC_PI_2 / agmVal_f64 one_f64 kp

/-- **What `ellipk_f64` returns**: `ellipk_kp(sqrt((1 - k)·(1 + k)))`. -/
def ellipkVal_f64 (k : Float) : Float :=
  ellipkKpVal_f64 (libm.sqrtModel_f64 ((one_f64 - k) * (one_f64 + k)))

/-- The loop of the translated code computes `agmLoop_f64`, and never fails. -/
theorem agm_f64_loop_eq (a b : Float) (i : Std.Usize) (hi : i.val ≤ 32) :
    special.agm_f64_loop a b i = ok (agmLoop_f64 a b i.val) := by
  have h : special.agm_f64_loop a b i ⦃ fun r => r = agmLoop_f64 a b i.val ⦄ := by
    unfold special.agm_f64_loop
    apply loop.spec_decr_nat (fun x => 32 - x.2.2.val)
      (fun x => x.2.2.val ≤ 32 ∧ agmLoop_f64 x.1 x.2.1 x.2.2.val = agmLoop_f64 a b i.val)
    · rintro ⟨a1, b1, i1⟩ ⟨hi1, hinv⟩
      simp only at hi1 hinv
      simp only [special.agm_f64_loop.body, libm.math.sqrt.sqrt]
      step*
      · -- The test passed: the loop returns `a`.
        rename_i h32 hstop
        have h32' : i1.val < 32 := by scalar_tac
        have hstop' : AgmStops_f64 a1 b1 := hstop
        rw [← hinv, agmLoop_f64]
        simp only [h32', hstop', ↓reduceIte]
      · -- One more step.
        rename_i i1' h32 hstop
        have h32' : i1'.val < 32 := by scalar_tac
        have hstop' : ¬ AgmStops_f64 a1 b1 := hstop
        refine ⟨by omega, ?_, by omega⟩
        rw [← hinv, agmLoop_f64.eq_1 a1 b1 i1'.val]
        simp only [h32', hstop', ↓reduceIte, i1_post]
        rfl
      · -- After step 32: the loop returns `a`.
        rename_i h32
        have h32' : ¬ i1.val < 32 := by scalar_tac
        rw [← hinv, agmLoop_f64]
        simp only [h32', ↓reduceIte]
    · exact ⟨hi, rfl⟩
  exact eq_ok_of_spec h

/-- **`agm_f64` never fails and returns `agmVal_f64 a b`**: the zero test, the swap, and at most 32
steps of the loop `agmLoop_f64`. -/
theorem agm_f64_eq (a b : Float) : special.agm_f64 a b = ok (agmVal_f64 a b) := by
  unfold special.agm_f64 agmVal_f64
  cases ha : (a == zero_f64) <;> cases hb : (b == zero_f64) <;>
    by_cases hlt : a < b <;>
    simp_all [zero_f64, agm_f64_loop_eq]

/-- **`ellipk_kp_f64` never fails and returns `FRAC_PI_2 / agm(1, kp)`**. -/
theorem ellipk_kp_f64_eq (kp : Float) : special.ellipk_kp_f64 kp = ok (ellipkKpVal_f64 kp) := by
  unfold special.ellipk_kp_f64
  have := agm_f64_eq one_f64 kp
  unfold one_f64 at this
  rw [this, bind_ok]
  rfl

/-- **`ellipk_f64` never fails and returns `ellipk_kp(sqrt((1 - k)·(1 + k)))`**. -/
theorem ellipk_f64_eq (k : Float) : special.ellipk_f64 k = ok (ellipkVal_f64 k) := by
  unfold special.ellipk_f64
  simp only [libm.math.sqrt.sqrt, bind_ok, ellipk_kp_f64_eq]
  rfl

/-! ## The sequence of pairs -/

/-- One computed step: `(0.5·(a + b), sqrt(a·b))` in binary64. -/
def agmStep_f64 (p : Float × Float) : Float × Float :=
  (half_f64 * (p.1 + p.2), libm.sqrtModel_f64 (p.1 * p.2))

/-- The pair after `n` computed steps. -/
def agmSeq_f64 (p : Float × Float) : ℕ → Float × Float
  | 0 => p
  | n + 1 => agmStep_f64 (agmSeq_f64 p n)

/-- The pair the loop starts from: the larger number first. -/
def agmStart_f64 (a b : Float) : Float × Float := if a < b then (b, a) else (a, b)

/-- The loop started from `p` ends after step `n`: `n ≥ 32`, or the test holds. -/
def AgmEnds_f64 (p : Float × Float) (n : ℕ) : Prop :=
  32 ≤ n ∨ AgmStops_f64 (agmSeq_f64 p n).1 (agmSeq_f64 p n).2

instance (p : Float × Float) : DecidablePred (AgmEnds_f64 p) := fun n => by
  unfold AgmEnds_f64; infer_instance

/-- **The number of steps** the loop of `agm_f64 a b` takes (at most 32). -/
def agmSteps_f64 (a b : Float) : ℕ :=
  Nat.find (⟨32, Or.inl le_rfl⟩ : ∃ n, AgmEnds_f64 (agmStart_f64 a b) n)

theorem agmSteps_f64_le (a b : Float) : agmSteps_f64 a b ≤ 32 := Nat.find_min' _ (Or.inl le_rfl)

/-- From step `j` on, with no end before `m` and an end at `m`, the loop returns the first number
of pair `m`. -/
theorem agmLoop_f64_eq_seq (p : Float × Float) (m : ℕ) (hm32 : m ≤ 32) (hm : AgmEnds_f64 p m)
    (hlt : ∀ j < m, ¬ AgmEnds_f64 p j) (j : ℕ) (hj : j ≤ m) :
    agmLoop_f64 (agmSeq_f64 p j).1 (agmSeq_f64 p j).2 j = (agmSeq_f64 p m).1 := by
  induction h : m - j generalizing j with
  | zero =>
    obtain rfl : j = m := by omega
    rw [agmLoop_f64]
    rcases hm with h32 | hs
    · simp [show ¬ j < 32 by omega]
    · by_cases h32 : j < 32 <;> simp [h32, hs]
  | succ n ih =>
    have hns := hlt j (by omega)
    simp only [AgmEnds_f64, not_or] at hns
    rw [agmLoop_f64]
    simp only [show j < 32 by omega, hns.2, ↓reduceIte]
    exact ih (j + 1) (by omega) (by omega)

/-- **The result is the first number of the last pair**, unless an argument is a zero. -/
theorem agmVal_f64_eq_seq (a b : Float) (ha : (a == zero_f64) = false)
    (hb : (b == zero_f64) = false) :
    agmVal_f64 a b = (agmSeq_f64 (agmStart_f64 a b) (agmSteps_f64 a b)).1 := by
  have h := agmLoop_f64_eq_seq (agmStart_f64 a b) (agmSteps_f64 a b) (agmSteps_f64_le a b)
    (Nat.find_spec _) (fun _ hj => Nat.find_min _ hj) 0 (Nat.zero_le _)
  rw [← h]
  unfold agmVal_f64 agmStart_f64
  simp only [ha, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

/-! ## Exact facts -/

/-- With a NaN in the pair the stopping test fails. -/
theorem not_agmStops_f64_of_isNaN (a b : Float)
    (h : a.toModel.unpack.isNaN = true ∨ b.toModel.unpack.isNaN = true) :
    ¬ AgmStops_f64 a b := by
  have h1 := unpacked_sub_isNaN Float.Model.Format.binary64 _ _ h
  have h2 : (a - b).toModel.unpack.isNaN = true := by
    change (Float.Model.pack (Float.Model.UnpackedFloat.sub Float.Model.Format.binary64
      a.toModel.unpack b.toModel.unpack)).unpack.isNaN = true
    revert h1
    generalize Float.Model.UnpackedFloat.sub Float.Model.Format.binary64
      a.toModel.unpack b.toModel.unpack = v
    intro h1
    cases v <;> first | rfl | simp [Float.Model.UnpackedFloat.isNaN] at h1
  unfold AgmStops_f64
  change ¬ ((a - b).toModel.unpack.le (core.f64.F64.EPSILON * a).toModel.unpack = true)
  rw [unpacked_not_le_of_isNaN _ _ h2]
  simp

/-- When the test fails for both orders of the pair, the order makes no difference. -/
theorem agmLoop_f64_comm (a b : Float) (h1 : ¬ AgmStops_f64 a b) (h2 : ¬ AgmStops_f64 b a) :
    agmLoop_f64 a b 0 = agmLoop_f64 b a 0 := by
  rw [agmLoop_f64, agmLoop_f64.eq_1 b a]
  simp only [h1, h2, ↓reduceIte, show 0 < 32 by norm_num]
  rw [complex.add_comm_f64 a b, complex.mul_comm_f64 a b]

theorem agmVal_f64_comm (a b : Float) : agmVal_f64 a b = agmVal_f64 b a := by
  unfold agmVal_f64
  rw [Bool.or_comm]
  cases hz : (b == zero_f64 || a == zero_f64)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt : ∀ x y : Float, x < y ↔ x.toModel.unpack.lt y.toModel.unpack = true :=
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
        · rw [complex.eq_of_unpack_eq_f64 a b h]
        · exact agmLoop_f64_comm a b (not_agmStops_f64_of_isNaN _ _ (Or.inl h))
            (not_agmStops_f64_of_isNaN _ _ (Or.inr h))
        · exact agmLoop_f64_comm a b (not_agmStops_f64_of_isNaN _ _ (Or.inr h))
            (not_agmStops_f64_of_isNaN _ _ (Or.inl h))
  · rfl

/-- **`agm_f64(a, b)` and `agm_f64(b, a)` are the same binary64 number**, for every `a` and `b`
(NaN, infinities and both zeros included). -/
theorem agm_f64_comm (a b : Float) : special.agm_f64 a b = special.agm_f64 b a := by
  rw [agm_f64_eq, agm_f64_eq, agmVal_f64_comm]

/-- `ε = f64::EPSILON` is finite. -/
theorem isFinite_eps_f64 : core.f64.F64.EPSILON.isFinite = true := by decide

/-- `ε = f64::EPSILON` is exactly `2⁻⁵²`. -/
theorem real_eps_f64 : real_f64 core.f64.F64.EPSILON = 2 ^ (-52 : ℤ) := by
  rw [real_f64_of_unpack (m := 2 ^ 52) (e := -104) (h := by norm_num) rfl]; norm_num

/-- `ε·a` for a finite `a` of value `A > 0`: finite, at least 0, at most `(1 + u)·2⁻⁵²·A + η`. -/
theorem eps_mul_f64 (a : Float) (ha : a.isFinite = true) (ha0 : 0 < real_f64 a) :
    (core.f64.F64.EPSILON * a).isFinite = true ∧ 0 ≤ real_f64 (core.f64.F64.EPSILON * a) ∧
      real_f64 (core.f64.F64.EPSILON * a) ≤
        (1 + unitRoundoff_f64) * (2 ^ (-52 : ℤ) * real_f64 a) + underflowErr_f64 := by
  have he : (0 : ℝ) < 2 ^ (-52 : ℤ) := by positivity
  have hf : (core.f64.F64.EPSILON * a).isFinite = true := by
    apply isFinite_mul_f64 _ _ isFinite_eps_f64 ha
    rw [real_eps_f64, abs_mul, abs_of_pos he]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans
      (abs_real_le_maxFinite_f64 a ha)
  have h := abs_real_mul_sub_le_f64 _ _ isFinite_eps_f64 ha hf
  rw [real_eps_f64, abs_of_nonneg (mul_nonneg he.le ha0.le)] at h
  refine ⟨hf, ?_, by linarith [(abs_le.mp h).2]⟩
  rw [real_mul_f64 _ _ isFinite_eps_f64 ha hf, real_eps_f64]
  exact Model.roundAt_nonneg _ (mul_nonneg he.le ha0.le)

/-- A finite number of positive value compares unequal to 0. -/
theorem beq_zero_false_f64 (a : Float) (ha : a.isFinite = true) (ha0 : 0 < real_f64 a) :
    (a == zero_f64) = false := by
  simpa [bne] using complex.bne_zero_f64 a ha ha0.ne'

/-- **`agm_f64(a, a)` is `a`**, for a finite `a` of positive value. -/
theorem agmVal_f64_self (a : Float) (ha : a.isFinite = true) (ha0 : 0 < real_f64 a) :
    agmVal_f64 a a = a := by
  have hz := beq_zero_false_f64 a ha ha0
  have hdf : (a - a).isFinite = true := by
    apply isFinite_sub_f64 _ _ ha ha
    rw [sub_self, abs_zero]; exact complex.maxFinite_f64_pos.le
  have hd0 : real_f64 (a - a) = 0 := by rw [real_sub_f64 _ _ ha ha hdf, sub_self]; simp
  obtain ⟨hef, he0, -⟩ := eps_mul_f64 a ha ha0
  have hstop : AgmStops_f64 a a := by
    unfold AgmStops_f64
    rw [le_iff_real_f64 _ _ hdf hef hd0.ge he0, hd0]; exact he0
  unfold agmVal_f64
  simp only [hz, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ite_self]
  rw [agmLoop_f64]
  simp [hstop]

/-- **`agm_f64(a, a)` returns exactly `a`**, for a finite `a` of positive value. -/
theorem agm_f64_self (a : Float) (ha : a.isFinite = true) (ha0 : 0 < real_f64 a) :
    special.agm_f64 a a = ok a := by
  rw [agm_f64_eq, agmVal_f64_self a ha ha0]

theorem ellipkKpVal_f64_one : ellipkKpVal_f64 one_f64 = core.f64.consts.FRAC_PI_2 := by
  unfold ellipkKpVal_f64
  rw [agmVal_f64_self _ complex.one_isFinite_f64 (by rw [complex.real_f64_one]; norm_num)]
  decide

/-- **`ellipk_kp_f64(1.0)`, which is `K(0)`, returns exactly `FRAC_PI_2`.** -/
theorem ellipk_kp_f64_one :
    special.ellipk_kp_f64 one_f64 = ok core.f64.consts.FRAC_PI_2 := by
  rw [ellipk_kp_f64_eq, ellipkKpVal_f64_one]

/-- For a `kp` that compares equal to 0 the result is `FRAC_PI_2 / +0 = +∞`. -/
theorem ellipkKpVal_f64_of_zero (kp : Float) (h : (kp == zero_f64) = true) :
    ellipkKpVal_f64 kp = Float.ofBits 0x7FF0000000000000 := by
  unfold ellipkKpVal_f64 agmVal_f64
  rw [h, Bool.or_true]
  exact (by decide : core.f64.consts.FRAC_PI_2 / zero_f64 = Float.ofBits 0x7FF0000000000000)

/-- **`ellipk_kp_f64(0.0)` returns `+∞`** (the bits `0x7FF0000000000000`). -/
theorem ellipk_kp_f64_zero :
    special.ellipk_kp_f64 0 = ok (Float.ofBits 0x7FF0000000000000) := by
  rw [ellipk_kp_f64_eq, ellipkKpVal_f64_of_zero _ (by decide)]

/-- **`ellipk_kp_f64(-0.0)` returns `+∞`.** -/
theorem ellipk_kp_f64_negZero :
    special.ellipk_kp_f64 (-0) = ok (Float.ofBits 0x7FF0000000000000) := by
  rw [ellipk_kp_f64_eq, ellipkKpVal_f64_of_zero _ (by decide)]

/-- **`ellipk_f64(0.0)` returns exactly `FRAC_PI_2`**, if libm's `sqrt(1.0)` is `1.0`. -/
theorem ellipk_f64_zero (h : libm.sqrtModel_f64 one_f64 = one_f64) :
    special.ellipk_f64 0 = ok core.f64.consts.FRAC_PI_2 := by
  rw [ellipk_f64_eq, ellipkVal_f64, show (one_f64 - 0) * (one_f64 + 0) = one_f64 by decide, h,
    ellipkKpVal_f64_one]

/-- **`ellipk_f64(1.0)` returns `+∞`**, if libm's `sqrt(0.0)` is `0.0`. -/
theorem ellipk_f64_one (h : libm.sqrtModel_f64 zero_f64 = zero_f64) :
    special.ellipk_f64 one_f64 = ok (Float.ofBits 0x7FF0000000000000) := by
  rw [ellipk_f64_eq, ellipkVal_f64,
    show (one_f64 - one_f64) * (one_f64 + one_f64) = zero_f64 by decide, h,
    ellipkKpVal_f64_of_zero _ (by decide)]

/-- **`ellipk_f64(-1.0)` returns `+∞`**, if libm's `sqrt(0.0)` is `0.0`. -/
theorem ellipk_f64_neg_one (h : libm.sqrtModel_f64 zero_f64 = zero_f64) :
    special.ellipk_f64 (-one_f64) = ok (Float.ofBits 0x7FF0000000000000) := by
  rw [ellipk_f64_eq, ellipkVal_f64,
    show (one_f64 - -one_f64) * (one_f64 + -one_f64) = zero_f64 by decide, h,
    ellipkKpVal_f64_of_zero _ (by decide)]

/-! ## One computed step -/

/-- The unit roundoff of binary64 is within the range the real-number argument needs. -/
theorem agm_unitRoundoff_f64 :
    0 ≤ unitRoundoff_f64 ∧ 2 ^ (-60 : ℤ) ≤ unitRoundoff_f64 ∧
      unitRoundoff_f64 ≤ 2 ^ (-24 : ℤ) := by
  rw [unitRoundoff_f64_eq]
  exact ⟨by positivity, zpow_le_zpow_right₀ (by norm_num) (by norm_num),
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)⟩

/-- Rounding a number of size at least `2⁻¹⁰²²` (binary64's smallest normal number) has relative
error at most `u = 2⁻⁵³`. -/
theorem abs_roundAt_sub_le_f64 {z : ℝ} (hz : 2 ^ (-1022 : ℤ) ≤ |z|) :
    |Model.roundAt FloatFormat.binary64 z - z| ≤ unitRoundoff_f64 * |z| := by
  have hmin : Model.minNormalAt FloatFormat.binary64 = 2 ^ (-1022 : ℤ) := by
    unfold Model.minNormalAt
    rw [Formats.Flocq.bpow_binaryRadix]
    rfl
  have h := (Model.mixedError_roundAt_of_minNormalAt_le FloatFormat.binary64
    (t := z) (by rw [hmin]; exact hz)).bound
  rwa [add_zero] at h

/-- **One computed step in range.** For finite `x`, `y` of positive values `X`, `Y`, both at most
`17/16·2^511`, with `X·Y ≥ 2⁻¹⁰²²`: `0.5·(x + y)` and `sqrt(x·y)` are finite, with values within
`(1 ± u)²` of `(X + Y)/2` and `√(X·Y)`. -/
theorem agmStep_f64_approx (hsqrt : complex.SqrtRounded_f64) (x y : Float)
    (hx : x.isFinite = true) (hy : y.isFinite = true) (hx0 : 0 < real_f64 x)
    (hy0 : 0 < real_f64 y) (hxX : real_f64 x ≤ 17 / 16 * 2 ^ 511)
    (hyX : real_f64 y ≤ 17 / 16 * 2 ^ 511) (hP : 2 ^ (-1022 : ℤ) ≤ real_f64 x * real_f64 y) :
    (half_f64 * (x + y)).isFinite = true ∧ (libm.sqrtModel_f64 (x * y)).isFinite = true ∧
      Approx unitRoundoff_f64 (real_f64 (half_f64 * (x + y))) ((real_f64 x + real_f64 y) / 2) 2 ∧
      Approx unitRoundoff_f64 (real_f64 (libm.sqrtModel_f64 (x * y)))
        √(real_f64 x * real_f64 y) 2 := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f64
  have hu2 : unitRoundoff_f64 ≤ 1 / 16 := unitRoundoff_f64_le
  have hmax := maxFinite_f64_ge
  have e511 : (2 : ℝ) ^ 1022 = 2 ^ 511 * 2 ^ 511 := by rw [← pow_add]
  have e1020 : (2 : ℝ) ^ 1022 = 4 * 2 ^ 1020 := by rw [pow_add 2 2 1020]; norm_num
  have hBC : (2 : ℝ) ^ 511 * 2 ^ 511 = 4 * 2 ^ 1020 := e511.symm.trans e1020
  clear e511 e1020
  have h1 : (2 : ℝ) ≤ 2 ^ 511 := le_self_pow₀ (by norm_num) (by norm_num)
  have hrnd : ∀ z : ℝ, 2 ^ (-1022 : ℤ) ≤ |z| → _ := fun z hz => abs_roundAt_sub_le_f64 hz
  have hm0 : (0 : ℝ) < 2 ^ (-1022 : ℤ) := by positivity
  have hm1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 16 := by
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 / 16 := by norm_num
  set X := real_f64 x
  set Y := real_f64 y
  set u := unitRoundoff_f64
  generalize (2 : ℝ) ^ 511 = B at *
  generalize (2 : ℝ) ^ 1020 = C at *
  generalize (2 : ℝ) ^ (-1022 : ℤ) = m at *
  have hXY : X * Y ≤ 17 / 16 * B * (17 / 16 * B) := mul_le_mul hxX hyX hy0.le (by linarith)
  -- The sum is at least `4·m`: otherwise `X·Y < 4·m² ≤ m`.
  have hSm : 4 * m ≤ X + Y := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg (X - Y)]
  have hsf : (x + y).isFinite = true := by
    apply isFinite_add_f64 _ _ hx hy
    rw [abs_of_pos (add_pos hx0 hy0)]; nlinarith
  have hs := hrnd (X + Y) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← real_add_f64 _ _ hx hy hsf] at hs
  obtain ⟨hs1, hs2⟩ := approx_round (by linarith) hs
  rw [pow_one] at hs1 hs2
  -- The half of the sum.
  have hhf := mid_side.half_isFinite_f64
  have hh := mid_side.real_f64_half
  have hs3 : 2 * m ≤ real_f64 (x + y) := by nlinarith
  have hs4 : real_f64 (x + y) ≤ 17 / 8 * (X + Y) := by nlinarith
  have hxf : (half_f64 * (x + y)).isFinite = true := by
    apply isFinite_mul_f64 _ _ hhf hsf
    rw [hh, abs_of_pos (by linarith)]
    have := abs_real_le_maxFinite_f64 _ hsf
    linarith [le_abs_self (real_f64 (x + y))]
  have hx' := hrnd (real_f64 half_f64 * real_f64 (x + y))
    (by rw [hh, abs_of_pos (by linarith)]; linarith)
  rw [← real_mul_f64 _ _ hhf hsf hxf, hh] at hx'
  -- The product.
  have hpf : (x * y).isFinite = true := by
    apply isFinite_mul_f64 _ _ hx hy
    rw [abs_of_pos (mul_pos hx0 hy0)]; nlinarith
  have hp := hrnd (X * Y) (by rw [abs_of_pos (mul_pos hx0 hy0)]; exact hP)
  rw [← real_mul_f64 _ _ hx hy hpf] at hp
  obtain ⟨hp1, -⟩ := approx_round (mul_pos hx0 hy0).le hp
  rw [pow_one] at hp1
  -- Its square root.
  have hp0 : m / 2 ≤ real_f64 (x * y) := by nlinarith
  obtain ⟨hyf, hyv⟩ := hsqrt (x * y) hpf (by linarith)
  have hsq : m ≤ √(real_f64 (x * y)) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hy' := hrnd √(real_f64 (x * y))
    (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hsq)
  rw [← hyv] at hy'
  exact ⟨hxf, hyf, agm_step_approx hu (by linarith) hx0 hy0 hs hx' hp hy'⟩

/-! ## The error bound of the mean -/

/-- **The first 32 pairs.** From finite `x`, `y` of values `0 < Y ≤ X ≤ 2^511` with
`X·Y ≥ 2⁻¹⁰²¹`: every pair up to 32 is finite and satisfies the invariant `AgmInv`. -/
theorem agmSeq_f64_inv (hsqrt : complex.SqrtRounded_f64) (x y : Float)
    (hx : x.isFinite = true) (hy : y.isFinite = true) (hy0 : 0 < real_f64 y)
    (hyx : real_f64 y ≤ real_f64 x) (hX : real_f64 x ≤ 2 ^ 511)
    (hP : 2 ^ (-1021 : ℤ) ≤ real_f64 x * real_f64 y) (n : ℕ) (hn : n ≤ 32) :
    (agmSeq_f64 (x, y) n).1.isFinite = true ∧ (agmSeq_f64 (x, y) n).2.isFinite = true ∧
      AgmInv unitRoundoff_f64 (agm_real (real_f64 x) (real_f64 y)) (2 ^ 511) (2 ^ (-1021 : ℤ)) n
        (real_f64 (agmSeq_f64 (x, y) n).1) (real_f64 (agmSeq_f64 (x, y) n).2) := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f64
  induction n with
  | zero => exact ⟨hx, hy, agmInv_zero hu hy0 hyx hX hP⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    obtain ⟨r1, r2, r3⟩ := agmInv_range hu hu1 (by omega) (by positivity) (by positivity) h3
    have e : (2 : ℝ) ^ (-1021 : ℤ) / 2 = 2 ^ (-1022 : ℤ) := by
      rw [show (-1021 : ℤ) = -1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    rw [e] at r3
    obtain ⟨s1, s2, s3, s4⟩ := agmStep_f64_approx hsqrt _ _ h1 h2 h3.fst_pos h3.snd_pos r1 r2 r3
    exact ⟨s1, s2, agmInv_succ hu unitRoundoff_f64_le h3 s3 s4⟩

/-- **The stopping test puts the pair close together**: if `x - y ≤ ε·x` in binary64, for finite
`x`, `y` of positive values `X`, `Y` with `X ≥ 2⁻¹⁰²²`, then `X ≤ (1 + 6u)·Y`. -/
theorem le_of_agmStops_f64 (x y : Float) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hx0 : 2 ^ (-1022 : ℤ) ≤ real_f64 x) (hy0 : 0 < real_f64 y) (h : AgmStops_f64 x y) :
    real_f64 x ≤ (1 + 6 * unitRoundoff_f64) * real_f64 y := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f64
  have hu' : unitRoundoff_f64 ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hx00 : 0 < real_f64 x := lt_of_lt_of_le (by positivity) hx0
  rcases le_or_gt (real_f64 x) (real_f64 y) with hle | hlt
  · nlinarith [mul_nonneg hu hy0.le]
  obtain ⟨hef, he0, he1⟩ := eps_mul_f64 x hx hx00
  have hdf : (x - y).isFinite = true := by
    apply isFinite_sub_f64 _ _ hx hy
    rw [abs_of_pos (by linarith)]
    linarith [abs_real_le_maxFinite_f64 x hx, le_abs_self (real_f64 x)]
  have hd := abs_real_sub_sub_le_f64 _ _ hx hy hdf
  rw [abs_of_pos (show 0 < real_f64 x - real_f64 y by linarith)] at hd
  have hd0 : 0 ≤ real_f64 (x - y) := by
    rw [real_sub_f64 _ _ hx hy hdf]; exact Model.roundAt_nonneg _ (by linarith)
  have hle := (le_iff_real_f64 _ _ hdf hef hd0 he0).mp h
  have hη : underflowErr_f64 ≤ unitRoundoff_f64 * real_f64 x := by
    calc underflowErr_f64 = 2 ^ (-53 : ℤ) * 2 ^ (-1022 : ℤ) := by
          rw [underflowErr_f64_eq, ← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := by rw [unitRoundoff_f64_eq]; exact mul_le_mul_of_nonneg_left hx0 (by positivity)
  have h52 : (2 : ℝ) ^ (-52 : ℤ) = 2 * unitRoundoff_f64 := by
    rw [unitRoundoff_f64_eq, show (-52 : ℤ) = -53 + 1 by norm_num, zpow_add_one₀ (by norm_num)]
    ring
  rw [h52] at he1
  have hd1 := (abs_le.mp hd).1
  -- `X - Y ≤ u·(X - Y) + 2u·(1 + u)·X + 2η ≤ 5.1·u·X`.
  have h5 : real_f64 x - real_f64 y ≤ 5.1 * (unitRoundoff_f64 * real_f64 x) := by
    nlinarith [mul_nonneg hu hx00.le, mul_nonneg hu hy0.le]
  nlinarith [mul_nonneg hu hx00.le, mul_nonneg hu hy0.le]

/-- **The first number of the last pair** is within `(1 ± u)^(2m+6)` of `M(X, Y)`: from finite
`x`, `y` of values `0 < Y ≤ X ≤ 2^511` with `X·Y ≥ 2⁻¹⁰²¹`, for any `m ≤ 32` at which the loop
ends. -/
theorem agmSeq_f64_approx (hsqrt : complex.SqrtRounded_f64) (x y : Float)
    (hx : x.isFinite = true) (hy : y.isFinite = true) (hy0 : 0 < real_f64 y)
    (hyx : real_f64 y ≤ real_f64 x) (hX : real_f64 x ≤ 2 ^ 511)
    (hP : 2 ^ (-1021 : ℤ) ≤ real_f64 x * real_f64 y) (m : ℕ) (hm : m ≤ 32)
    (hend : AgmEnds_f64 (x, y) m) :
    (agmSeq_f64 (x, y) m).1.isFinite = true ∧
      Approx unitRoundoff_f64 (real_f64 (agmSeq_f64 (x, y) m).1)
        (agm_real (real_f64 x) (real_f64 y)) (2 * m + 6) := by
  obtain ⟨hu, hu0, hu1⟩ := agm_unitRoundoff_f64
  have hu16 : unitRoundoff_f64 ≤ 1 / 16 := unitRoundoff_f64_le
  have hinv := agmSeq_f64_inv hsqrt x y hx hy hy0 hyx hX hP
  have hrange : ∀ n ≤ 32, _ := fun n hn =>
    agmInv_range hu hu1 hn (by positivity) (by positivity) (hinv n hn).2.2
  have e : (2 : ℝ) ^ (-1021 : ℤ) / 2 = 2 ^ (-1022 : ℤ) := by
    rw [show (-1021 : ℤ) = -1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
  obtain ⟨h1, h2, h3⟩ := hinv m hm
  -- The last pair is within the factor `1 + 6u`.
  have hnear : Near (1 + 6 * unitRoundoff_f64) (real_f64 (agmSeq_f64 (x, y) m).1)
      (real_f64 (agmSeq_f64 (x, y) m).2) := by
    rcases hend with h32 | hstop
    · obtain rfl : m = 32 := by omega
      refine near_thirty_two hu0 hu1 (fun n => real_f64 (agmSeq_f64 (x, y) n).1)
        (fun n => real_f64 (agmSeq_f64 (x, y) n).2)
        (fun n hn => ⟨(hinv n hn).2.2.fst_pos, (hinv n hn).2.2.snd_pos⟩) ?_ (fun n hn => ?_)
      · -- At the start: `X² ≤ 2^1022 ≤ 2^2049·X·Y`.
        have hx0 : 0 < real_f64 x := hy0.trans_le hyx
        have hR : (1 : ℝ) ≤ 2 * 2 ^ 2 ^ 11 :=
          one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ one_le_two)
        have hR2 : (2 : ℝ) ^ 511 * 2 ^ 511 ≤ 2 * 2 ^ 2 ^ 11 * 2 ^ (-1021 : ℤ) := by
          rw [← pow_add, ← zpow_natCast, ← zpow_natCast (2 : ℝ) (2 ^ 11),
            ← zpow_one_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        refine ⟨?_, hyx.trans (le_mul_of_one_le_left hx0.le hR)⟩
        change real_f64 x ≤ 2 * 2 ^ 2 ^ 11 * real_f64 y
        have hXX := mul_le_mul hX hX hx0.le (by positivity : (0 : ℝ) ≤ 2 ^ 511)
        have hPP := mul_le_mul_of_nonneg_left hP (zero_le_one.trans hR)
        refine le_of_mul_le_mul_left ?_ hx0
        calc real_f64 x * real_f64 x ≤ 2 * 2 ^ 2 ^ 11 * (real_f64 x * real_f64 y) :=
              hXX.trans (hR2.trans hPP)
          _ = _ := mul_left_comm _ _ _
      · obtain ⟨g1, g2, g3⟩ := hinv n (by omega)
        obtain ⟨r1, r2, r3⟩ := hrange n (by omega)
        rw [e] at r3
        exact (agmStep_f64_approx hsqrt _ _ g1 g2 g3.fst_pos g3.snd_pos r1 r2 r3).2.2
    · refine ⟨le_of_agmStops_f64 _ _ h1 h2 ?_ h3.snd_pos hstop, h3.snd_le_fst.trans ?_⟩
      · -- `x² ≥ x·y/(1 + 5u) ≥ 2⁻¹⁰²³`, so `x ≥ 2⁻¹⁰²²`.
        obtain ⟨-, -, r3⟩ := hrange m hm
        rw [e] at r3
        have hm1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 16 := by
          calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-4 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) (by norm_num)
            _ = 1 / 16 := by norm_num
        have hp := h3.fst_pos
        have h5 := h3.snd_le_fst
        have hm0 : (0 : ℝ) < 2 ^ (-1022 : ℤ) := by positivity
        generalize (2 : ℝ) ^ (-1022 : ℤ) = q at *
        by_contra hlt
        push Not at hlt
        have a1 := mul_le_mul_of_nonneg_left h5 hp.le
        have a2 := mul_le_mul hlt.le hlt.le hp.le hm0.le
        have a3 := mul_le_mul_of_nonneg_left hm1 hm0.le
        nlinarith [mul_nonneg hp.le hp.le]
      · exact mul_le_mul_of_nonneg_right (by linarith) h3.fst_pos.le
  have h6 := approx_of_near hu hu16 h3.fst_pos hnear
  have := approx_trans hu (by linarith) h6 h3.mean
  exact ⟨h1, by rwa [show 6 + 2 * m = 2 * m + 6 by ring] at this⟩

/-- The value `agm_f64` returns is finite and within `(1 ± u)^(2n+6)` of `M(A, B)`, `n` the number
of steps. -/
theorem agmVal_f64_approx (hsqrt : complex.SqrtRounded_f64) (a b : Float)
    (ha : a.isFinite = true) (hb : b.isFinite = true) (ha0 : 0 < real_f64 a)
    (hb0 : 0 < real_f64 b) (hA : real_f64 a ≤ 2 ^ 511) (hB : real_f64 b ≤ 2 ^ 511)
    (hP : 2 ^ (-1021 : ℤ) ≤ real_f64 a * real_f64 b) :
    (agmVal_f64 a b).isFinite = true ∧
      Approx unitRoundoff_f64 (real_f64 (agmVal_f64 a b)) (agm_real (real_f64 a) (real_f64 b))
        (2 * agmSteps_f64 a b + 6) := by
  rw [agmVal_f64_eq_seq a b (beq_zero_false_f64 a ha ha0) (beq_zero_false_f64 b hb hb0)]
  have hend : AgmEnds_f64 (agmStart_f64 a b) (agmSteps_f64 a b) := Nat.find_spec _
  have hn := agmSteps_f64_le a b
  generalize agmSteps_f64 a b = n at hend hn ⊢
  have hlt := lt_iff_real_f64 a b ha hb ha0.le hb0.le
  unfold agmStart_f64 at hend ⊢
  split_ifs at hend ⊢ with h
  · rw [agm_real_comm]
    exact agmSeq_f64_approx hsqrt b a hb ha ha0 (hlt.mp h).le hB (by rwa [mul_comm]) n hn hend
  · exact agmSeq_f64_approx hsqrt a b ha hb hb0 (not_lt.mp (hlt.not.mp h)) hA hP n hn hend

/-- **The error bound of `agm_f64`.** For finite `a`, `b` of values `A`, `B` in `(0, 2^511]` with
`A·B ≥ 2⁻¹⁰²¹`, if libm's `sqrt` is correctly rounded (`complex.SqrtRounded_f64`): `agm_f64`
returns a finite number, after `n = agmSteps_f64 a b ≤ 32` steps, within
`((1 + u)^(2n+6) - 1)·M(A, B)` of `M(A, B)`, with `u = 2⁻⁵³`. -/
theorem agm_f64_error (hsqrt : complex.SqrtRounded_f64) (a b : Float)
    (ha : a.isFinite = true) (hb : b.isFinite = true) (ha0 : 0 < real_f64 a)
    (hb0 : 0 < real_f64 b) (hA : real_f64 a ≤ 2 ^ 511) (hB : real_f64 b ≤ 2 ^ 511)
    (hP : 2 ^ (-1021 : ℤ) ≤ real_f64 a * real_f64 b) :
    (agmVal_f64 a b).isFinite = true ∧ agmSteps_f64 a b ≤ 32 ∧
      |real_f64 (agmVal_f64 a b) - agm_real (real_f64 a) (real_f64 b)| ≤
        ((1 + 2 ^ (-53 : ℤ)) ^ (2 * agmSteps_f64 a b + 6) - 1) *
          agm_real (real_f64 a) (real_f64 b) := by
  obtain ⟨hf, h⟩ := agmVal_f64_approx hsqrt a b ha hb ha0 hb0 hA hB hP
  refine ⟨hf, agmSteps_f64_le a b, ?_⟩
  rw [← unitRoundoff_f64_eq]
  exact abs_sub_le_of_approx agm_unitRoundoff_f64.1 (by linarith [unitRoundoff_f64_le])
    (agm_real_nonneg _ _) h

/-- **The bound in numbers**: `(1 + u)^(2n+6) - 1 ≤ 7.8·10⁻¹⁵` for every `n ≤ 32`. -/
theorem agm_f64_error_le (n : ℕ) (hn : n ≤ 32) :
    (1 + 2 ^ (-53 : ℤ) : ℝ) ^ (2 * n + 6) - 1 ≤ 7.8e-15 := by
  have h1 := pow_le_pow_right₀ (show (1 : ℝ) ≤ 1 + 2 ^ (-53 : ℤ) by norm_num)
    (show 2 * n + 6 ≤ 70 by omega)
  have h2 := one_add_pow_le (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity) 70 (by norm_num)
  have h3 : (1 : ℝ) / (1 - (70 : ℕ) * 2 ^ (-53 : ℤ)) ≤ 1 + 7.8e-15 := by norm_num
  exact sub_le_iff_le_add'.mpr (h1.trans (h2.trans h3))

/-! ## The error bound of `K` -/

/-- `FRAC_PI_2` is finite. -/
theorem isFinite_fracPi2_f64 : core.f64.consts.FRAC_PI_2.isFinite = true := by decide

/-- The value of `FRAC_PI_2` is within `(1 ± u)` of `π/2`. -/
theorem approx_fracPi2_f64 :
    Approx unitRoundoff_f64 (real_f64 core.f64.consts.FRAC_PI_2) (Real.pi / 2) 1 := by
  have h : real_f64 core.f64.consts.FRAC_PI_2 = 7074237752028440 / 2 ^ 52 := by
    rw [real_f64_of_unpack (m := 7074237752028440) (e := -52) (h := by norm_num) rfl]; norm_num
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [h, unitRoundoff_f64_eq]
  constructor <;> rw [pow_one] <;> norm_num at h1 h2 ⊢ <;> linarith

/-- A quotient `FRAC_PI_2 / g`, for a finite `g` of value within `(1 ± u)^m` of `G`,
`2 ≤ m ≤ 80`, `2⁻¹⁰²¹ ≤ G ≤ 2^512`: finite, and within `((1 + u)²/(1 - u)^m - 1)·π/(2G)` of
`π/(2G)`. -/
theorem fracPi2_div_f64 (g : Float) (hg : g.isFinite = true) (G : ℝ) (m : ℕ) (hm : 2 ≤ m)
    (hm80 : m ≤ 80) (hG : 2 ^ (-1021 : ℤ) ≤ G) (hG' : G ≤ 2 ^ 512)
    (h : Approx unitRoundoff_f64 (real_f64 g) G m) :
    (core.f64.consts.FRAC_PI_2 / g).isFinite = true ∧
      |real_f64 (core.f64.consts.FRAC_PI_2 / g) - Real.pi / (2 * G)| ≤
        ((1 + 2 ^ (-53 : ℤ)) ^ 2 / (1 - 2 ^ (-53 : ℤ)) ^ m - 1) * (Real.pi / (2 * G)) := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f64
  have hu' : unitRoundoff_f64 ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hG0 : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hmr : (m : ℝ) ≤ 80 := by exact_mod_cast hm80
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmu : (m : ℝ) * unitRoundoff_f64 ≤ 1 / 100000 := by nlinarith
  -- `g` is within `15/16` and `17/16` of `G`, `FRAC_PI_2` is between 1 and 2.
  have hg1 : 15 / 16 * G ≤ real_f64 g := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hG0.le) h.1
    linarith [one_sub_pow_ge (show unitRoundoff_f64 ≤ 2 by linarith) m]
  have hg2 : real_f64 g ≤ 17 / 16 * G := by
    refine h.2.trans (mul_le_mul_of_nonneg_right ?_ hG0.le)
    refine (one_add_pow_le hu m (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have hg0 : 0 < real_f64 g := by linarith
  have hc := approx_fracPi2_f64
  have hc1 : 1 ≤ real_f64 core.f64.consts.FRAC_PI_2 := by
    have := hc.1; rw [pow_one] at this; nlinarith [Real.pi_gt_three]
  have hc2 : real_f64 core.f64.consts.FRAC_PI_2 ≤ 17 / 10 := by
    have := hc.2; rw [pow_one] at this; nlinarith [Real.pi_lt_d2]
  have hq0 := div_pos (by linarith : 0 < real_f64 core.f64.consts.FRAC_PI_2) hg0
  have hqf : (core.f64.consts.FRAC_PI_2 / g).isFinite = true := by
    apply isFinite_div_f64 _ _ isFinite_fracPi2_f64 hg hg0.ne'
    rw [abs_of_pos hq0]
    -- The quotient is at most `(17/10)/(15/16)·2^1021 ≤ 2^1022`.
    have e : (2 : ℝ) ^ (-1021 : ℤ) * 2 ^ 1020 = 1 / 2 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    refine le_trans ?_ maxFinite_f64_ge
    rw [div_le_iff₀ hg0]
    have hC : (0 : ℝ) < 2 ^ 1020 := by positivity
    generalize (2 : ℝ) ^ 1020 = C at *
    generalize (2 : ℝ) ^ (-1021 : ℤ) = q at *
    nlinarith [mul_le_mul_of_nonneg_right (hG.trans (show G ≤ 16 / 15 * real_f64 g by linarith))
      hC.le]
  have hr := abs_roundAt_sub_le_f64 (z := real_f64 core.f64.consts.FRAC_PI_2 / real_f64 g) (by
    rw [abs_of_pos hq0, le_div_iff₀ hg0]
    have e : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ 512 ≤ 1 / 2 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      calc (2 : ℝ) ^ (-1022 + ((512 : ℕ) : ℤ)) ≤ 2 ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        _ = 1 / 2 := by norm_num
    have hq : (0 : ℝ) < 2 ^ (-1022 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-1022 : ℤ) = q at *
    generalize (2 : ℝ) ^ 512 = C at *
    nlinarith [mul_le_mul_of_nonneg_left (hg2.trans (show 17 / 16 * G ≤ 17 / 16 * C by linarith))
      hq.le])
  rw [← real_div_f64 _ _ isFinite_fracPi2_f64 hg hqf] at hr
  have hfin := abs_div_sub_le hu (by linarith) (by positivity) hG0 hm hc h hr
  rw [div_div, unitRoundoff_f64_eq] at hfin
  exact ⟨hqf, hfin⟩

/-- `M(1, kp)` for `2⁻¹⁰²¹ ≤ kp ≤ 2^511` is in the same range. -/
theorem agm_one_range_f64 {x : ℝ} (h1 : 2 ^ (-1021 : ℤ) ≤ x) (h2 : x ≤ 2 ^ 511) :
    2 ^ (-1021 : ℤ) ≤ agm_real 1 x ∧ agm_real 1 x ≤ 2 ^ 512 := by
  have h3 : (2 : ℝ) ^ (-1021 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have h4 : (1 : ℝ) ≤ 2 ^ 512 := one_le_pow₀ (by norm_num)
  have h5 : (2 : ℝ) ^ 511 ≤ 2 ^ 512 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  constructor
  · rw [← agm_real_self (show (0 : ℝ) ≤ 2 ^ (-1021 : ℤ) by positivity)]
    exact agm_real_mono h3 h1
  · rw [← agm_real_self (show (0 : ℝ) ≤ 2 ^ 512 by positivity)]
    exact agm_real_mono h4 (h2.trans h5)

/-- **The error bound of `ellipk_kp_f64`.** For a finite `kp` of value `k'` with
`2⁻¹⁰²¹ ≤ k' ≤ 2^511`, if libm's `sqrt` is correctly rounded (`complex.SqrtRounded_f64`):
`ellipk_kp_f64` returns a finite number within `((1 + u)²/(1 - u)^(2n+6) - 1)·K` of
`K = π/(2·M(1, k'))`, with `n = agmSteps_f64 1 kp ≤ 32` and `u = 2⁻⁵³`. -/
theorem ellipk_kp_f64_error (hsqrt : complex.SqrtRounded_f64) (kp : Float)
    (hk : kp.isFinite = true) (hk0 : 2 ^ (-1021 : ℤ) ≤ real_f64 kp)
    (hk1 : real_f64 kp ≤ 2 ^ 511) :
    (ellipkKpVal_f64 kp).isFinite = true ∧ agmSteps_f64 one_f64 kp ≤ 32 ∧
      |real_f64 (ellipkKpVal_f64 kp) - Real.pi / (2 * agm_real 1 (real_f64 kp))| ≤
        ((1 + 2 ^ (-53 : ℤ)) ^ 2 / (1 - 2 ^ (-53 : ℤ)) ^ (2 * agmSteps_f64 one_f64 kp + 6) - 1) *
          (Real.pi / (2 * agm_real 1 (real_f64 kp))) := by
  have hn := agmSteps_f64_le one_f64 kp
  obtain ⟨hf, h⟩ := agmVal_f64_approx hsqrt one_f64 kp complex.one_isFinite_f64 hk
    (by rw [complex.real_f64_one]; norm_num) (lt_of_lt_of_le (by positivity) hk0)
    (by rw [complex.real_f64_one]; exact one_le_pow₀ (by norm_num)) hk1
    (by rw [complex.real_f64_one, one_mul]; exact hk0)
  rw [complex.real_f64_one] at h
  obtain ⟨r1, r2⟩ := agm_one_range_f64 hk0 hk1
  obtain ⟨h1, h2⟩ := fracPi2_div_f64 _ hf _ _ (by omega) (by omega) r1 r2 h
  exact ⟨h1, hn, h2⟩

/-- **The bound in numbers**: `(1 + u)²/(1 - u)^(2n+6) - 1 ≤ 8.0·10⁻¹⁵` for every `n ≤ 32`. -/
theorem ellipk_kp_f64_error_le (n : ℕ) (hn : n ≤ 32) :
    (1 + 2 ^ (-53 : ℤ) : ℝ) ^ 2 / (1 - 2 ^ (-53 : ℤ)) ^ (2 * n + 6) - 1 ≤ 8.0e-15 := by
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) := by positivity
  have h1 : (1 - 2 ^ (-53 : ℤ) : ℝ) ^ 70 ≤ (1 - 2 ^ (-53 : ℤ)) ^ (2 * n + 6) :=
    pow_le_pow_of_le_one (by norm_num) (by linarith) (by omega)
  have h2 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (1 + 2 ^ (-53 : ℤ)) ^ 2 by positivity)
    (pow_pos (show (0 : ℝ) < 1 - 2 ^ (-53 : ℤ) by norm_num) 70) h1
  have h3 := div_bound_le hu 70 (by norm_num)
  have h4 : (((70 : ℕ) : ℝ) + 2) * 2 ^ (-53 : ℤ) / (1 - (((70 : ℕ) : ℝ) + 2) * 2 ^ (-53 : ℤ)) ≤
      8.0e-15 := by norm_num
  linarith

/-- A finite binary64 number of value below 1 has a value of at most `1 - 2⁻⁵³`. -/
theorem le_of_lt_one_f64 (x : Float) (hx : x.isFinite = true) (h : real_f64 x < 1) :
    real_f64 x ≤ 1 - 2 ^ (-53 : ℤ) := by
  have h0 : (0 : ℝ) ≤ 1 - 2 ^ (-53 : ℤ) := by norm_num
  have hc := unpack_canonical Float.Model.Format.binary64 x.toModel.toBits.toBitVec hx
  rw [real_f64_eq_unpack] at h ⊢
  change Canonical 52 _ x.toModel.unpack at hc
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
      have hm53 : (m : ℝ) < 2 ^ 53 := by exact_mod_cast hc.1
      rcases le_or_gt (-53) e with he | he
      · -- A multiple of `2⁻⁵³`.
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, e = -53 + j := ⟨(e + 53).toNat, by omega⟩
        have e1 : (m : ℝ) * 2 ^ (-53 + (j : ℤ)) = ((m * 2 ^ j : ℕ) : ℝ) * 2 ^ (-53 : ℤ) := by
          rw [zpow_add₀ (by norm_num), zpow_natCast]; push_cast; ring
        have e2 : (2 : ℝ) ^ 53 * 2 ^ (-53 : ℤ) = 1 := by norm_num
        have hz : (0 : ℝ) < 2 ^ (-53 : ℤ) := by positivity
        rw [e1] at h ⊢
        generalize (2 : ℝ) ^ (-53 : ℤ) = q at *
        have h' : ((m * 2 ^ j : ℕ) : ℝ) < 2 ^ 53 := by
          by_contra hcon
          push Not at hcon
          linarith [mul_le_mul_of_nonneg_right hcon hz.le]
        have h'' : ((m * 2 ^ j : ℕ) : ℝ) + 1 ≤ 2 ^ 53 := by
          have : m * 2 ^ j < 2 ^ 53 := by exact_mod_cast h'
          exact_mod_cast this
        linarith [mul_le_mul_of_nonneg_right h'' hz.le]
      · -- Below `2^53·2⁻⁵⁴ = 1/2`.
        have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h2 : (m : ℝ) * 2 ^ e ≤ 2 ^ 53 * 2 ^ (-54 : ℤ) :=
          mul_le_mul hm53.le h1 (by positivity) (by positivity)
        exact h2.trans (by norm_num)

/-- **The complementary modulus the code forms**: for a finite `k` of value `K` with `|K| < 1`, if
libm's `sqrt` is correctly rounded, `sqrt((1 - k)·(1 + k))` is finite and within `(1 ± u)³` of
`√(1 - K²)`, which is at least `2⁻²⁷`. -/
theorem compModulus_f64_approx (hsqrt : complex.SqrtRounded_f64) (k : Float)
    (hk : k.isFinite = true) (hk1 : |real_f64 k| < 1) :
    (libm.sqrtModel_f64 ((one_f64 - k) * (one_f64 + k))).isFinite = true ∧
      2 ^ (-27 : ℤ) ≤ √(1 - real_f64 k ^ 2) ∧
      Approx unitRoundoff_f64 (real_f64 (libm.sqrtModel_f64 ((one_f64 - k) * (one_f64 + k))))
        √(1 - real_f64 k ^ 2) 3 := by
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f64
  have hu' : unitRoundoff_f64 ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hmax : (16 : ℝ) ≤ maxFinite_f64 := by
    refine le_trans ?_ maxFinite_f64_ge
    calc (16 : ℝ) = 8 * 2 := by norm_num
      _ ≤ 8 * 2 ^ 1020 :=
        mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by norm_num)) (by norm_num)
  have hrnd : ∀ z : ℝ, 2 ^ (-1022 : ℤ) ≤ |z| → _ := fun z hz => abs_roundAt_sub_le_f64 hz
  have hof := complex.one_isFinite_f64
  have ho := complex.real_f64_one
  obtain ⟨hl, hr⟩ := abs_lt.mp hk1
  -- `|K| ≤ 1 - 2⁻⁵³`.
  have hK : real_f64 k ≤ 1 - 2 ^ (-53 : ℤ) := le_of_lt_one_f64 k hk hr
  have hK' : -real_f64 k ≤ 1 - 2 ^ (-53 : ℤ) := by
    rw [← real_neg_f64 k hk]
    exact le_of_lt_one_f64 _ (isFinite_neg_f64 k hk) (by rw [real_neg_f64 k hk]; linarith)
  have hq0 : (0 : ℝ) < 2 ^ (-53 : ℤ) := by positivity
  have hqm : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-53 : ℤ) / 2 := by
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hq2 : (2 : ℝ) ^ (-27 : ℤ) * 2 ^ (-27 : ℤ) = 2 ^ (-53 : ℤ) / 2 := by norm_num
  have hq4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-27 : ℤ) / 2 := by
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-28 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hq5 : (0 : ℝ) < 2 ^ (-27 : ℤ) := by positivity
  set K := real_f64 k
  generalize (2 : ℝ) ^ (-1022 : ℤ) = m at *
  generalize (2 : ℝ) ^ (-53 : ℤ) = q at *
  generalize (2 : ℝ) ^ (-27 : ℤ) = r at *
  have hprod : q ≤ 1 - K ^ 2 := by
    rcases le_total 0 K with h0 | h0 <;> nlinarith
  -- The two factors.
  have h1f : (one_f64 - k).isFinite = true := by
    apply isFinite_sub_f64 _ _ hof hk; rw [ho, abs_le]; constructor <;> linarith
  have h2f : (one_f64 + k).isFinite = true := by
    apply isFinite_add_f64 _ _ hof hk; rw [ho, abs_le]; constructor <;> linarith
  have h1 := hrnd (1 - K) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← ho, ← real_sub_f64 _ _ hof hk h1f, ho] at h1
  have h2 := hrnd (1 + K) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [← ho, ← real_add_f64 _ _ hof hk h2f, ho] at h2
  have a1 := approx_round (by linarith) h1
  have a2 := approx_round (by linarith) h2
  -- The product.
  have hAB : 0 ≤ (1 - K) * (1 + K) := mul_nonneg (by linarith) (by linarith)
  have b1 := a1.1
  have b2 := a2.1
  have b3 := a1.2
  have b4 := a2.2
  rw [pow_one] at b1 b2 b3 b4
  set A := real_f64 (one_f64 - k)
  set B := real_f64 (one_f64 + k)
  have hA0 : 0 < A := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) b1
  have hB0 : 0 < B := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) b2
  have hABlo : m ≤ A * B := by
    have h := mul_le_mul b1 b2 (mul_nonneg (by linarith) (by linarith)) hA0.le
    have e : (1 - unitRoundoff_f64) * (1 - K) * ((1 - unitRoundoff_f64) * (1 + K)) =
        (1 - unitRoundoff_f64) ^ 2 * (1 - K ^ 2) := by ring
    rw [e] at h
    have hl : 1 / 2 ≤ (1 - unitRoundoff_f64) ^ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ 1 - K ^ 2 by linarith)]
  have hA3 : A ≤ 3 := b3.trans (by nlinarith)
  have hB3 : B ≤ 3 := b4.trans (by nlinarith)
  have hpf : ((one_f64 - k) * (one_f64 + k)).isFinite = true := by
    apply isFinite_mul_f64 _ _ h1f h2f
    rw [abs_of_pos (mul_pos hA0 hB0)]
    exact (mul_le_mul hA3 hB3 hB0.le (by norm_num)).trans (by linarith)
  have hp := hrnd (A * B) (by rwa [abs_of_pos (mul_pos hA0 hB0)])
  rw [← real_mul_f64 _ _ h1f h2f hpf] at hp
  have hp' := approx_mul hu (by linarith) (by linarith) (by linarith) a1 a2 hp
  rw [show (1 - K) * (1 + K) = 1 - K ^ 2 by ring] at hp'
  -- The square root.
  have hu1' : unitRoundoff_f64 ≤ 1 := by linarith
  have hs := approx_sqrt hu hu1' (approx_mono hu hu1' (by linarith) (by norm_num : 3 ≤ 2 * 2) hp')
  have hp0 : 0 ≤ real_f64 ((one_f64 - k) * (one_f64 + k)) :=
    approx_nonneg hu1' (by linarith) hp'
  obtain ⟨hsf, hsv⟩ := hsqrt _ hpf hp0
  have hS : r ≤ √(1 - K ^ 2) := Real.le_sqrt_of_sq_le (by rw [sq, hq2]; linarith)
  have hs1 : m ≤ √(real_f64 ((one_f64 - k) * (one_f64 + k))) := by
    have hl : 1 / 2 ≤ (1 - unitRoundoff_f64) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hl (show 0 ≤ √(1 - K ^ 2) by linarith)
    linarith [hs.1]
  have hr := hrnd √(real_f64 ((one_f64 - k) * (one_f64 + k)))
    (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
  rw [← hsv] at hr
  exact ⟨hsf, hS, approx_trans hu hu1' (approx_round (Real.sqrt_nonneg _) hr) hs⟩

/-- **The error bound of `ellipk_f64`.** For a finite `k` of value `K` with `|K| < 1`, if libm's
`sqrt` is correctly rounded (`complex.SqrtRounded_f64`): `ellipk_f64` returns a finite number
within `((1 + u)²/(1 - u)^(2n+9) - 1)·E` of `E = π/(2·M(1, √(1 - K²)))`, with `n ≤ 32` the number
of steps `agm_f64` takes and `u = 2⁻⁵³`. -/
theorem ellipk_f64_error (hsqrt : complex.SqrtRounded_f64) (k : Float)
    (hk : k.isFinite = true) (hk1 : |real_f64 k| < 1) :
    let n := agmSteps_f64 one_f64 (libm.sqrtModel_f64 ((one_f64 - k) * (one_f64 + k)))
    (ellipkVal_f64 k).isFinite = true ∧ n ≤ 32 ∧
      |real_f64 (ellipkVal_f64 k) - Real.pi / (2 * agm_real 1 √(1 - real_f64 k ^ 2))| ≤
        ((1 + 2 ^ (-53 : ℤ)) ^ 2 / (1 - 2 ^ (-53 : ℤ)) ^ (2 * n + 9) - 1) *
          (Real.pi / (2 * agm_real 1 √(1 - real_f64 k ^ 2))) := by
  intro n
  obtain ⟨hu, -, hu1⟩ := agm_unitRoundoff_f64
  have hu' : unitRoundoff_f64 ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hu1' : unitRoundoff_f64 ≤ 1 := by linarith
  obtain ⟨hcf, hc0, hc⟩ := compModulus_f64_approx hsqrt k hk hk1
  unfold ellipkVal_f64 ellipkKpVal_f64
  set kp := libm.sqrtModel_f64 ((one_f64 - k) * (one_f64 + k))
  have hn : agmSteps_f64 one_f64 kp ≤ 32 := agmSteps_f64_le _ _
  have hS1 : √(1 - real_f64 k ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [sq_nonneg (real_f64 k)]
  have hq0 : (0 : ℝ) < 2 ^ (-27 : ℤ) := by positivity
  have hq1 : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ (-27 : ℤ) / 2 := by
    calc (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ (-28 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = _ := by norm_num
  have hS0 := Real.sqrt_nonneg (1 - real_f64 k ^ 2)
  have hq2 : (2 : ℝ) ≤ 2 ^ 511 := le_self_pow₀ (by norm_num) (by norm_num)
  set S := √(1 - real_f64 k ^ 2)
  have hl : 1 / 2 ≤ (1 - unitRoundoff_f64) ^ 3 := by
    have := one_sub_pow_ge (show unitRoundoff_f64 ≤ 2 by linarith) 3
    push_cast at this; linarith
  have hr : (1 + unitRoundoff_f64) ^ 3 ≤ 2 := by
    refine (one_add_pow_le hu 3 (by push_cast; linarith)).trans ?_
    push_cast; rw [div_le_iff₀ (by linarith)]; linarith
  have hkp1 : S / 2 ≤ real_f64 kp := by
    linarith [hc.1, mul_le_mul_of_nonneg_right hl hS0]
  have hkp2 : real_f64 kp ≤ 2 := by
    linarith [hc.2, mul_le_mul_of_nonneg_right hr hS0]
  have hkp0 : 2 ^ (-1021 : ℤ) ≤ real_f64 kp :=
    hq1.trans ((div_le_div_of_nonneg_right hc0 (by norm_num)).trans hkp1)
  obtain ⟨hf, h⟩ := agmVal_f64_approx hsqrt one_f64 kp complex.one_isFinite_f64 hcf
    (by rw [complex.real_f64_one]; norm_num) (lt_of_lt_of_le (by positivity) hkp0)
    (by rw [complex.real_f64_one]; exact one_le_pow₀ (by norm_num)) (hkp2.trans hq2)
    (by rw [complex.real_f64_one, one_mul]; exact hkp0)
  rw [complex.real_f64_one] at h
  have h1 : Approx unitRoundoff_f64 1 1 3 := approx_mono hu hu1' (by norm_num) (Nat.zero_le _)
    (approx_refl _ _)
  have h' := approx_trans hu hu1' h (approx_agm_real hu hu1' h1 hc)
  obtain ⟨r1, r2⟩ := agm_one_range_f64
    (hq1.trans ((half_le_self hq0.le).trans hc0)) (hS1.trans (one_le_pow₀ (by norm_num)))
  obtain ⟨h2, h3⟩ := fracPi2_div_f64 _ hf _ _ (by omega) (by omega) r1 r2 h'
  exact ⟨h2, hn, h3⟩

/-- **The bound in numbers**: `(1 + u)²/(1 - u)^(2n+9) - 1 ≤ 8.4·10⁻¹⁵` for every `n ≤ 32`. -/
theorem ellipk_f64_error_le (n : ℕ) (hn : n ≤ 32) :
    (1 + 2 ^ (-53 : ℤ) : ℝ) ^ 2 / (1 - 2 ^ (-53 : ℤ)) ^ (2 * n + 9) - 1 ≤ 8.4e-15 := by
  have hu : (0 : ℝ) ≤ 2 ^ (-53 : ℤ) := by positivity
  have h1 : (1 - 2 ^ (-53 : ℤ) : ℝ) ^ 73 ≤ (1 - 2 ^ (-53 : ℤ)) ^ (2 * n + 9) :=
    pow_le_pow_of_le_one (by norm_num) (by linarith) (by omega)
  have h2 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ (1 + 2 ^ (-53 : ℤ)) ^ 2 by positivity)
    (pow_pos (show (0 : ℝ) < 1 - 2 ^ (-53 : ℤ) by norm_num) 73) h1
  have h3 := div_bound_le hu 73 (by norm_num)
  have h4 : (((73 : ℕ) : ℝ) + 2) * 2 ^ (-53 : ℤ) / (1 - (((73 : ℕ) : ℝ) + 2) * 2 ^ (-53 : ℤ)) ≤
      8.4e-15 := by norm_num
  linarith

end conjure_dsp_lib.special

end
