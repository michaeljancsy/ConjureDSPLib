module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Special.Basic
public import ConjureDSPLib.Gain.BridgeF32
public import ConjureDSPLib.Complex.SpecF32
public import ConjureDSPLib.Complex.BridgeF32
public import ConjureDSPLib.Analog.BridgeF32
public import ConjureDSPLib.MidSide.BridgeF32
public import ConjureDSPLib.Cast

/-!
# The modified Bessel function I₀ in f32

About `bessel_i0_f32` from `src/special.rs`, as Aeneas translated it (into
`ConjureDSPLib/Code/Funs.lean`). This file proves:

1. `special.bessel_i0_f32_eq`: the Rust function never fails and returns `i0_f32 x`, the loop
   stated in Lean's `Float32` (IEEE binary32): `q = 0.25·(x·x)`, `t₀ = s₀ = 1`, and while
   `k ≤ 500` and not `t ≤ (0.5·ε)·s`, `t ← (t·q)/(k·k)`, `s ← s + t`. `i0_f32_eq_sum`: the
   result is the sum `i0Sum_f32` up to term `i0Last_f32 x ≤ 500`, the first index at which the
   test stops the loop.
2. Exact facts in binary32, for every `x`: `bessel_i0_f32_zero` and `bessel_i0_f32_negZero`
   (the result for `±0.0` is exactly `1.0`), `bessel_i0_f32_neg` (the results for `-x` and `x`
   are the same float), and `one_le_real_i0_f32` (a finite result is at least 1).
3. `i0_f32_error`: for a finite `x` of value `X` with `|X| ≤ 91`, the result is finite, the loop
   stops at term `m = i0Last_f32 x ≤ 79`, and the result is within `i0Bound u tol m · I₀(X)` of
   `I₀(X)` (`besselI0_real`, the series as a `tsum`), with `u = 2⁻²⁴ + 2⁻⁴⁰` and
   `tol = 2⁻²⁴`. `i0_f32_error_le`: that bound is at most `2.7·10⁻⁵` for every `m ≤ 79`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.gain (castNat_f32 usize_toFloat32_eq_castNat_f32)
open scoped Nat

namespace conjure_dsp_lib.special

/-! ## What the code computes -/

/-- The binary32 constant `1.0`. -/
def i0One_f32 : Float32 := Float32.ofBits 1065353216

/-- The stopping threshold `0.5 * f32::EPSILON`, computed in binary32 as the code does. -/
def i0Tol_f32 : Float32 := Float32.ofBits 1056964608 * core.f32.F32.EPSILON

/-- `q = 0.25 * (x * x)` in binary32. -/
def i0Q_f32 (x : Float32) : Float32 := Float32.ofBits 1048576000 * (x * x)

/-- One step of the loop: `t * (q / (kf * kf))` with `kf = k as f32`. -/
def i0Step_f32 (q t : Float32) (k : ℕ) : Float32 :=
  t * (q / (castNat_f32 k * castNat_f32 k))

/-- **The loop as the code runs it**, in binary32: with term `t`, sum `s` and index `k`, stop and
return `s` when `k > 500` or `t ≤ tol·s`; otherwise compute the next term and add it. -/
def i0Loop_f32 (q t s : Float32) (k : ℕ) : Float32 :=
  if k ≤ 500 then
    if t ≤ i0Tol_f32 * s then s
    else i0Loop_f32 q (i0Step_f32 q t k) (s + i0Step_f32 q t k) (k + 1)
  else s
termination_by 501 - k

/-- **What `bessel_i0_f32` returns**: the loop started at `t = s = 1`, `k = 1`. -/
def i0_f32 (x : Float32) : Float32 := i0Loop_f32 (i0Q_f32 x) i0One_f32 i0One_f32 1

/-- The loop of the translated code computes `i0Loop_f32`, and never fails. -/
theorem bessel_i0_f32_loop_eq (q t s : Float32) (k : Std.Usize) (hk : k.val ≤ 501) :
    special.bessel_i0_f32_loop q t s k = ok (i0Loop_f32 q t s k.val) := by
  have h : special.bessel_i0_f32_loop q t s k ⦃ fun r => r = i0Loop_f32 q t s k.val ⦄ := by
    unfold special.bessel_i0_f32_loop
    apply loop.spec_decr_nat (fun x => 501 - x.2.2.val)
      (fun x => x.2.2.val ≤ 501 ∧ i0Loop_f32 q x.1 x.2.1 x.2.2.val = i0Loop_f32 q t s k.val)
    · rintro ⟨t1, s1, k1⟩ ⟨hk1, hinv⟩
      simp only at hk1 hinv
      simp only [special.bessel_i0_f32_loop.body, lift, usize_toFloat32_eq_castNat_f32]
      step*
      · -- The test passed: the loop returns `s`.
        rename_i h500 hstop
        have h500' : k1.val ≤ 500 := by scalar_tac
        have hstop' : t1 ≤ i0Tol_f32 * s1 := hstop
        rw [← hinv, i0Loop_f32]
        simp only [h500', hstop', ↓reduceIte]
      · -- The next term.
        rename_i k1' h500 hstop
        have h500' : k1'.val ≤ 500 := by scalar_tac
        have hstop' : ¬ t1 ≤ i0Tol_f32 * s1 := hstop
        refine ⟨by omega, ?_, by omega⟩
        rw [← hinv, i0Loop_f32.eq_1 q t1 s1 k1'.val, k1_post]
        simp only [h500', hstop', ↓reduceIte]
        rfl
      · -- Past term 500: the loop returns `s`.
        rename_i h500
        have h500' : ¬ k1.val ≤ 500 := by scalar_tac
        rw [← hinv, i0Loop_f32]
        simp only [h500', ↓reduceIte]
    · exact ⟨hk, rfl⟩
  exact eq_ok_of_spec h

/-- **`bessel_i0_f32` never fails and returns `i0_f32 x`**, the loop of `i0Loop_f32` from
`t = s = 1`, `k = 1`, so with at most 500 terms after the first. -/
theorem bessel_i0_f32_eq (x : Float32) : special.bessel_i0_f32 x = ok (i0_f32 x) :=
  bessel_i0_f32_loop_eq _ _ _ 1#usize (by simp)

/-- Term `k` as the code computes it: `t₀ = 1`, `t_(k+1) = t_k·(q/((k+1)·(k+1)))`. -/
def i0Term_f32 (q : Float32) : ℕ → Float32
  | 0 => i0One_f32
  | k + 1 => i0Step_f32 q (i0Term_f32 q k) (k + 1)

/-- The sum after term `k` as the code computes it: `s₀ = 1`, `s_(k+1) = s_k + t_(k+1)`. -/
def i0Sum_f32 (q : Float32) : ℕ → Float32
  | 0 => i0One_f32
  | k + 1 => i0Sum_f32 q k + i0Term_f32 q (k + 1)

/-- The loop stops after term `j`: `j ≥ 500`, or the test `t_j ≤ tol·s_j` holds. -/
def i0Stops_f32 (q : Float32) (j : ℕ) : Prop :=
  500 ≤ j ∨ i0Term_f32 q j ≤ i0Tol_f32 * i0Sum_f32 q j

instance (q : Float32) : DecidablePred (i0Stops_f32 q) := fun j => by
  unfold i0Stops_f32; infer_instance

/-- **The last term**: the first index `m` at which the loop stops (at most 500). -/
def i0Last_f32 (x : Float32) : ℕ :=
  Nat.find (⟨500, Or.inl le_rfl⟩ : ∃ j, i0Stops_f32 (i0Q_f32 x) j)

theorem i0Last_f32_le (x : Float32) : i0Last_f32 x ≤ 500 :=
  Nat.find_min' _ (Or.inl le_rfl)

theorem i0Stops_f32_last (x : Float32) : i0Stops_f32 (i0Q_f32 x) (i0Last_f32 x) :=
  Nat.find_spec (⟨500, Or.inl le_rfl⟩ : ∃ j, i0Stops_f32 (i0Q_f32 x) j)

theorem not_i0Stops_f32_of_lt (x : Float32) {j : ℕ} (hj : j < i0Last_f32 x) :
    ¬ i0Stops_f32 (i0Q_f32 x) j :=
  Nat.find_min _ hj

/-- The test never holds at the start: `1 ≤ tol·1` is false. -/
theorem not_i0Stops_f32_zero (q : Float32) : ¬ i0Stops_f32 q 0 := by
  unfold i0Stops_f32
  simp only [Nat.le_zero, OfNat.ofNat_ne_zero, false_or]
  show ¬ i0One_f32 ≤ i0Tol_f32 * i0One_f32
  decide

theorem one_le_i0Last_f32 (x : Float32) : 1 ≤ i0Last_f32 x := by
  by_contra h
  exact not_i0Stops_f32_zero _ (by simpa [show i0Last_f32 x = 0 by omega] using i0Stops_f32_last x)

/-- From term `j` on, with no stop before `m` and a stop at `m`, the loop returns `s_m`. -/
theorem i0Loop_f32_eq_sum (q : Float32) (m : ℕ) (hm : i0Stops_f32 q m)
    (hlt : ∀ j < m, ¬ i0Stops_f32 q j) (j : ℕ) (hj : j ≤ m) :
    i0Loop_f32 q (i0Term_f32 q j) (i0Sum_f32 q j) (j + 1) = i0Sum_f32 q m := by
  induction h : m - j generalizing j with
  | zero =>
    obtain rfl : j = m := by omega
    rw [i0Loop_f32]
    rcases hm with h5 | hs
    · simp [show ¬ j + 1 ≤ 500 by omega]
    · by_cases h5 : j + 1 ≤ 500 <;> simp [h5, hs]
  | succ n ih =>
    have hns := hlt j (by omega)
    simp only [i0Stops_f32, not_or] at hns
    rw [i0Loop_f32]
    simp only [show j + 1 ≤ 500 by omega, hns.2, ↓reduceIte]
    exact ih (j + 1) (by omega) (by omega)

/-- **The result is the sum up to the last term**: `i0_f32 x = s_m` with `m = i0Last_f32 x`. -/
theorem i0_f32_eq_sum (x : Float32) : i0_f32 x = i0Sum_f32 (i0Q_f32 x) (i0Last_f32 x) :=
  i0Loop_f32_eq_sum _ _ (i0Stops_f32_last x) (fun _ hj => not_i0Stops_f32_of_lt x hj) 0
    (Nat.zero_le _)

/-! ## Exact facts -/

/-- `I₀(0)`: the loop stops after one term, and the result is exactly 1. -/
theorem i0_f32_zero : i0_f32 0 = 1 := by
  have hm : i0Last_f32 0 = 1 := by
    rw [i0Last_f32, Nat.find_eq_iff]
    refine ⟨Or.inr (by decide), fun n hn => ?_⟩
    obtain rfl : n = 0 := by omega
    exact not_i0Stops_f32_zero _
  rw [i0_f32_eq_sum, hm]
  rfl

/-- **`bessel_i0_f32(0.0)` is exactly `1.0`.** -/
theorem bessel_i0_f32_zero : special.bessel_i0_f32 0 = ok 1 := by
  rw [bessel_i0_f32_eq, i0_f32_zero]

/-- `(-x)·(-x)` and `x·x` are the same binary32 number, bit for bit, for every `x`. -/
theorem neg_mul_neg_f32 (x : Float32) : (-x) * (-x) = x * x := by
  change Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.mul _ (-x).toModel.unpack
    (-x).toModel.unpack)) = Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.mul _
    x.toModel.unpack x.toModel.unpack))
  rw [complex.unpack_neg_f32, unpacked_mul_neg_neg]

theorem i0_f32_neg (x : Float32) : i0_f32 (-x) = i0_f32 x := by
  simp only [i0_f32, i0Q_f32, neg_mul_neg_f32]

/-- **Evenness, bit for bit**: `bessel_i0_f32(-x)` and `bessel_i0_f32(x)` return the same
binary32 number, for every `x` (NaN, infinities and both zeros included). -/
theorem bessel_i0_f32_neg (x : Float32) :
    special.bessel_i0_f32 (-x) = special.bessel_i0_f32 x := by
  rw [bessel_i0_f32_eq, bessel_i0_f32_eq, i0_f32_neg]

/-- **`bessel_i0_f32(-0.0)` is exactly `1.0`.** -/
theorem bessel_i0_f32_negZero : special.bessel_i0_f32 (-0) = ok 1 := by
  rw [bessel_i0_f32_neg, bessel_i0_f32_zero]

/-! ## Real values -/

theorem isFinite_i0One_f32 : i0One_f32.isFinite = true := by decide

theorem real_i0One_f32 : real_f32 i0One_f32 = 1 := by
  rw [real_f32_of_unpack (m := 2 ^ 23) (e := -23) (h := by norm_num) rfl]; norm_num

theorem isFinite_quarter_f32 : (Float32.ofBits 1048576000).isFinite = true := by decide

theorem real_quarter_f32 : real_f32 (Float32.ofBits 1048576000) = 1 / 4 := by
  rw [real_f32_of_unpack (m := 2 ^ 23) (e := -25) (h := by norm_num) rfl]; norm_num

theorem isFinite_i0Tol_f32 : i0Tol_f32.isFinite = true := by decide

/-- The threshold `0.5·ε` is exactly `2⁻²⁴`. -/
theorem real_i0Tol_f32 : real_f32 i0Tol_f32 = 2 ^ (-24 : ℤ) := by
  rw [real_f32_of_unpack (m := 2 ^ 23) (e := -47) (h := by norm_num) rfl]; norm_num

/-- `k·k` with `kf = k as f32`, for `k ≤ 2^12`, is finite and exact: its value is `k²`. -/
theorem kk_f32 (k : ℕ) (hk : k ≤ 2 ^ 12) :
    (castNat_f32 k * castNat_f32 k).isFinite = true ∧
      real_f32 (castNat_f32 k * castNat_f32 k) = (k : ℝ) ^ 2 := by
  have hk53 : k ≤ 2 ^ 24 := hk.trans (by norm_num)
  have hcf := gain.isFinite_castNat_f32 k (hk.trans (by norm_num))
  have hr := gain.real_castNat_f32 k hk53
  have hkr : (k : ℝ) ≤ 2 ^ 12 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : (k : ℝ) * k ≤ 2 ^ 24 := by nlinarith
  have hf : (castNat_f32 k * castNat_f32 k).isFinite = true := by
    apply isFinite_mul_f32 _ _ hcf hcf
    rw [hr, abs_of_nonneg (by positivity)]
    have h52 : (2 : ℝ) ^ 24 ≤ 8 * 2 ^ 124 := by
      exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 24 ≤ 124)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    exact hsq.trans (h52.trans maxFinite_f32_ge)
  refine ⟨hf, ?_⟩
  rw [real_mul_f32 _ _ hcf hcf hf, hr]
  have := Model.roundAt_intCast_of_abs_le FloatFormat.binary32 (n := ((k * k : ℕ) : ℤ)) (by
    have : ((k * k : ℕ) : ℝ) ≤ 2 ^ 24 := by push_cast; linarith
    simpa [FloatFormat.binary32] using this)
  push_cast at this
  rw [this, sq]

/-- A rounding to nearest of a value at least 0 is at least 0. -/
theorem roundAt_nonneg_f32 {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Model.roundAt FloatFormat.binary32 z := by
  have := Model.roundAt_mono FloatFormat.binary32 hz
  rwa [Model.roundAt_zero] at this

/-- **A finite result is at least 1**, for every `x`: every term is at least 0, and adding a
value at least 0 and rounding to nearest never lowers the sum. -/
theorem one_le_real_i0_f32 (x : Float32) (h : (i0_f32 x).isFinite = true) :
    1 ≤ real_f32 (i0_f32 x) := by
  rw [i0_f32_eq_sum] at h ⊢
  set q := i0Q_f32 x
  set m := i0Last_f32 x
  have hm1 := one_le_i0Last_f32 x
  have hm500 := i0Last_f32_le x
  -- Every sum up to `m` is finite, and so is every term from 1 to `m`.
  have hfin : ∀ j ≤ m, (i0Sum_f32 q j).isFinite = true ∧
      (1 ≤ j → (i0Term_f32 q j).isFinite = true) := by
    intro j hj
    induction h' : m - j generalizing j with
    | zero =>
      have hjm : j = m := by omega
      rw [hjm]
      refine ⟨h, fun _ => ?_⟩
      obtain ⟨j', hj'⟩ : ∃ j', m = j' + 1 := ⟨m - 1, by omega⟩
      rw [hj'] at h ⊢
      exact (complex.isFinite_of_add_f32 _ _ h).2
    | succ n ih =>
      have h1 := (ih (j + 1) (by omega) (by omega)).1
      have h2 := complex.isFinite_of_add_f32 _ _ h1
      refine ⟨h2.1, fun hj1 => ?_⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h3 : (i0Step_f32 q (i0Term_f32 q (j' + 1)) (j' + 2)).isFinite = true := h2.2
      exact (analog.isFinite_of_mul_f32 _ _ h3).1
  -- So `q` is finite, and so is `x * x`; the value of `q` is at least 0.
  have hs1 : (i0Step_f32 q i0One_f32 1).isFinite = true := (hfin 1 hm1).2 le_rfl
  have hqf : q.isFinite = true :=
    complex.isFinite_of_div_f32 _ _ (analog.isFinite_of_mul_f32 _ _ hs1).2
  have hpf := (analog.isFinite_of_mul_f32 _ _ hqf).2
  have hxf := (analog.isFinite_of_mul_f32 _ _ hpf).1
  have hq0 : 0 ≤ real_f32 q := by
    show 0 ≤ real_f32 (Float32.ofBits 1048576000 * (x * x))
    rw [real_mul_f32 _ _ isFinite_quarter_f32 hpf hqf, real_mul_f32 _ _ hxf hxf hpf]
    exact roundAt_nonneg_f32 (mul_nonneg (by rw [real_quarter_f32]; norm_num)
      (roundAt_nonneg_f32 (mul_self_nonneg _)))
  -- Every term up to `m` is at least 0.
  have hterm : ∀ j ≤ m, 0 ≤ real_f32 (i0Term_f32 q j) := by
    intro j hj
    induction j with
    | zero => rw [show i0Term_f32 q 0 = i0One_f32 from rfl, real_i0One_f32]; norm_num
    | succ j ih =>
      have htf : (i0Step_f32 q (i0Term_f32 q j) (j + 1)).isFinite = true := (hfin _ hj).2 (by omega)
      obtain ⟨htj, hwf⟩ := analog.isFinite_of_mul_f32 _ _ htf
      have hkk := kk_f32 (j + 1) (by omega)
      show 0 ≤ real_f32 (i0Step_f32 q (i0Term_f32 q j) (j + 1))
      unfold i0Step_f32
      rw [real_mul_f32 _ _ htj hwf htf, real_div_f32 _ _ hqf hkk.1 hwf, hkk.2]
      exact roundAt_nonneg_f32 (mul_nonneg (ih (by omega)) (roundAt_nonneg_f32
        (div_nonneg hq0 (by positivity))))
  -- The sums never go down.
  have hsum : ∀ j ≤ m, 1 ≤ real_f32 (i0Sum_f32 q j) := by
    intro j hj
    induction j with
    | zero => rw [show i0Sum_f32 q 0 = i0One_f32 from rfl, real_i0One_f32]
    | succ j ih =>
      have hsf := (hfin _ hj).1
      have h2 := complex.isFinite_of_add_f32 _ _ hsf
      show 1 ≤ real_f32 (i0Sum_f32 q j + i0Term_f32 q (j + 1))
      rw [real_add_f32 _ _ h2.1 h2.2 hsf]
      calc (1 : ℝ) ≤ real_f32 (i0Sum_f32 q j) := ih (by omega)
        _ = Model.roundAt FloatFormat.binary32 (real_f32 (i0Sum_f32 q j)) :=
            (Model.roundAt_of_genericFormat _ (mid_side.genericFormat_real_f32 _ h2.1)).symm
        _ ≤ _ := Model.roundAt_mono _ (le_add_of_nonneg_right (hterm _ hj))
  exact hsum m le_rfl

/-! ## The error bound -/

-- The constants below are powers of 2 down to `2⁻¹⁵⁰`; let `norm_num` evaluate them.
set_option exponentiation.threshold 300

/-- The relative error of one binary32 rounding whose exact result is at least `2⁻¹¹⁰` in size:
`u = 2⁻²⁴ + 2⁻⁴⁰` (the unit roundoff, plus the underflow error `2⁻¹⁵⁰` relative to
`2⁻¹¹⁰`). -/
noncomputable def i0U_f32 : ℝ := 2 ^ (-24 : ℤ) + 2 ^ (-40 : ℤ)

theorem i0U_f32_nonneg : 0 ≤ i0U_f32 := by unfold i0U_f32; positivity

theorem i0U_f32_lt_one : i0U_f32 < 1 := by unfold i0U_f32; norm_num

/-- One rounding with an exact result at least `2⁻¹¹⁰` in size has relative error at most
`i0U_f32`. -/
theorem rel_err_f32 {r z : ℝ} (hz : (2 : ℝ) ^ (-110 : ℤ) ≤ |z|)
    (h : |r - z| ≤ unitRoundoff_f32 * |z| + underflowErr_f32) : |r - z| ≤ i0U_f32 * |z| := by
  rw [unitRoundoff_f32_eq, underflowErr_f32_eq] at h
  unfold i0U_f32
  have he : (2 : ℝ) ^ (-150 : ℤ) = 2 ^ (-40 : ℤ) * 2 ^ (-110 : ℤ) := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have h2 : (0 : ℝ) < 2 ^ (-40 : ℤ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left hz h2.le
  rw [he] at h
  linarith

/-- `(1 + u)^n ≤ 2` and `(1 - u)^n ≥ 1/2` for `n ≤ 2600`. -/
theorem i0U_f32_pow (n : ℕ) (hn : n ≤ 2600) :
    (1 + i0U_f32) ^ n ≤ 2 ∧ 1 / 2 ≤ (1 - i0U_f32) ^ n := by
  have hnr : (n : ℝ) ≤ 2600 := by exact_mod_cast hn
  have hu := i0U_f32_nonneg
  have hnu : (n : ℝ) * i0U_f32 ≤ 2600 * i0U_f32 := by gcongr
  have h26 : 2600 * i0U_f32 ≤ 1 / 4 := by unfold i0U_f32; norm_num
  constructor
  · refine (one_add_pow_le hu n (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  · have := one_sub_pow_ge (show i0U_f32 ≤ 2 by linarith [i0U_f32_lt_one]) n
    linarith

/-- The two sides of `Approx` with `n ≤ 2600`: within a factor 2 either way. -/
theorem approx_f32_bounds {a A : ℝ} {n : ℕ} (hn : n ≤ 2600) (hA : 0 ≤ A)
    (h : Approx i0U_f32 a A n) : A / 2 ≤ a ∧ a ≤ 2 * A := by
  obtain ⟨h1, h2⟩ := i0U_f32_pow n hn
  constructor
  · calc A / 2 = 1 / 2 * A := by ring
      _ ≤ (1 - i0U_f32) ^ n * A := mul_le_mul_of_nonneg_right h2 hA
      _ ≤ a := h.1
  · calc a ≤ (1 + i0U_f32) ^ n * A := h.2
      _ ≤ 2 * A := mul_le_mul_of_nonneg_right h1 hA

/-- **`I₀(X) ≤ 1.2·2^127` for `|X| ≤ 91`**, under two thirds of the largest finite value: from
`besselI0_real_le_mul_exp` at `Y = 45.5`, squared, with `e < 2.7182818286`. -/
theorem besselI0_real_le_f32 {X : ℝ} (hX : |X| ≤ 91) :
    besselI0_real X ≤ 12 / 10 * 2 ^ 127 := by
  have h := besselI0_real_le_mul_exp (x := X) (Y := 91 / 2) (K := 45) (by linarith)
    (by norm_num) (by norm_num)
  refine h.trans ?_
  have he : Real.exp 1 ≤ 27182818286 / 10 ^ 10 := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hsq : Real.exp (91 / 2) ^ 2 ≤ (27182818286 / 10 ^ 10) ^ 91 := by
    rw [← Real.exp_nat_mul]
    calc Real.exp (((2 : ℕ) : ℝ) * (91 / 2)) = Real.exp 1 ^ 91 := by
          rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le he 91
  have hn : (91 ^ 45) ^ 2 * 27182818286 ^ 91 * 100 ≤
      144 * (2 ^ 127) ^ 2 * (2 ^ 45 * ((45 ! : ℕ) : ℝ)) ^ 2 * (10 ^ 10) ^ 91 := by
    have h : (91 ^ 45) ^ 2 * 27182818286 ^ 91 * 100 ≤
        144 * (2 ^ 127) ^ 2 * (2 ^ 45 * 45 !) ^ 2 * (10 ^ 10) ^ 91 := by decide +kernel
    exact_mod_cast h
  have hF : (0 : ℝ) < ((45 ! : ℕ) : ℝ) := by positivity
  refine le_of_sq_le_sq ?_ (by positivity)
  generalize ((45 ! : ℕ) : ℝ) = F at *
  rw [mul_pow]
  calc ((91 / 2) ^ 45 / F) ^ 2 * Real.exp (91 / 2) ^ 2
      ≤ ((91 / 2) ^ 45 / F) ^ 2 * (27182818286 / 10 ^ 10) ^ 91 := by gcongr
    _ = (91 ^ 45) ^ 2 * 27182818286 ^ 91 / ((2 ^ 45 * F) ^ 2 * (10 ^ 10) ^ 91) := by
        simp only [div_pow, mul_pow]; field_simp
    _ ≤ 144 * (2 ^ 127) ^ 2 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        calc _ ≤ _ := hn
          _ = _ := by ring
    _ = (12 / 10 * 2 ^ 127) ^ 2 := by ring

/-- `1.9·2^127` is below the largest finite value. -/
theorem maxFinite_f32_ge_mul : 19 / 10 * (2 : ℝ) ^ 127 ≤ maxFinite_f32 := by
  rw [maxFinite_f32_eq]; norm_num

/-- `(1 + u)^n ≤ 1.001` for `n ≤ 2600`. -/
theorem i0U_f32_pow_le (n : ℕ) (hn : n ≤ 2600) : (1 + i0U_f32) ^ n ≤ 1001 / 1000 := by
  have hnr : (n : ℝ) ≤ 2600 := by exact_mod_cast hn
  have hu := i0U_f32_nonneg
  have hnu : (n : ℝ) * i0U_f32 ≤ 2600 * i0U_f32 := by gcongr
  have h26 : 2600 * i0U_f32 ≤ 1 / 5000 := by unfold i0U_f32; norm_num
  refine (one_add_pow_le hu n (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]; linarith

/-- **One step of the loop, before it stops**, for `|X| ≤ 91` and `Q = X²/4 ≥ 2⁻⁶²`: if term
`j < 79` and sum `j` are finite and within `(1 ± u)^(4j)` and `(1 ± u)^(5j)` of the exact ones,
and the test fails at `j`, then term and sum `j + 1` are finite and within `(1 ± u)^(4(j+1))`
and `(1 ± u)^(5(j+1))`. -/
theorem i0_f32_step (q : Float32) (X : ℝ) (j : ℕ) (hj : j < 79) (hX : |X| ≤ 91)
    (hQ0 : (2 : ℝ) ^ (-62 : ℤ) ≤ X ^ 2 / 4) (hqf : q.isFinite = true)
    (hqa : Approx i0U_f32 (real_f32 q) (X ^ 2 / 4) 2)
    (htf : (i0Term_f32 q j).isFinite = true) (hsf : (i0Sum_f32 q j).isFinite = true)
    (hta : Approx i0U_f32 (real_f32 (i0Term_f32 q j)) (i0Term_real (X ^ 2 / 4) j) (4 * j))
    (hsa : Approx i0U_f32 (real_f32 (i0Sum_f32 q j))
      (∑ k ∈ Finset.range (j + 1), i0Term_real (X ^ 2 / 4) k) (5 * j))
    (hgo : ¬ i0Term_f32 q j ≤ i0Tol_f32 * i0Sum_f32 q j) :
    (i0Term_f32 q (j + 1)).isFinite = true ∧ (i0Sum_f32 q (j + 1)).isFinite = true ∧
    Approx i0U_f32 (real_f32 (i0Term_f32 q (j + 1))) (i0Term_real (X ^ 2 / 4) (j + 1))
      (4 * (j + 1)) ∧
    Approx i0U_f32 (real_f32 (i0Sum_f32 q (j + 1)))
      (∑ k ∈ Finset.range (j + 1 + 1), i0Term_real (X ^ 2 / 4) k) (5 * (j + 1)) := by
  set Q := X ^ 2 / 4 with hQdef
  clear_value Q
  set t := i0Term_f32 q j
  set s := i0Sum_f32 q j
  have hu := i0U_f32_nonneg
  have hu1 := i0U_f32_lt_one
  have hQ : 0 ≤ Q := by positivity
  have hT0 := i0Term_real_nonneg hQ j
  have hS0 : 0 ≤ ∑ k ∈ Finset.range (j + 1), i0Term_real Q k :=
    Finset.sum_nonneg fun k _ => i0Term_real_nonneg hQ k
  have hS1 : 1 ≤ ∑ k ∈ Finset.range (j + 1), i0Term_real Q k := by
    have := Finset.single_le_sum (f := i0Term_real Q) (fun k _ => i0Term_real_nonneg hQ k)
      (Finset.mem_range.mpr (Nat.succ_pos j))
    rwa [i0Term_real_zero] at this
  have hSI : ∑ k ∈ Finset.range (j + 1 + 1), i0Term_real Q k ≤ besselI0_real X := by
    rw [hQdef]; exact sum_le_besselI0_real X (j + 1 + 1)
  have hIe := besselI0_real_le_f32 hX
  have hmax := maxFinite_f32_ge_mul
  obtain ⟨hq1, hq2⟩ := approx_f32_bounds (by norm_num) hQ hqa
  obtain ⟨ht1, ht2⟩ := approx_f32_bounds (by omega) hT0 hta
  obtain ⟨hs1, hs2⟩ := approx_f32_bounds (by omega) hS0 hsa
  have hη := underflowErr_f32_eq
  have hu0 := unitRoundoff_f32_eq
  have hSj : ∑ k ∈ Finset.range (j + 1), i0Term_real Q k ≤ besselI0_real X := by
    rw [hQdef]; exact sum_le_besselI0_real X (j + 1)
  have hs0 : 0 ≤ real_f32 s := by linarith
  have h53 : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
  have h53' : (2 : ℝ) ^ (-24 : ℤ) ≤ 1 := by norm_num
  -- The test failed: `t > tol·s ≥ 2⁻²⁷`.
  have htol := isFinite_i0Tol_f32
  have hcf : (i0Tol_f32 * s).isFinite = true := by
    apply isFinite_mul_f32 _ _ htol hsf
    rw [real_i0Tol_f32, abs_mul, abs_of_pos h53, abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left hs0 h53').trans
      (abs_le.mp (abs_real_le_maxFinite_f32 _ hsf)).2
  have hc := abs_real_mul_sub_le_f32 _ _ htol hsf hcf
  rw [real_i0Tol_f32, abs_mul, abs_of_pos h53, abs_of_nonneg hs0, hu0, hη] at hc
  have hc0 : 0 ≤ real_f32 (i0Tol_f32 * s) := by
    rw [real_mul_f32 _ _ htol hsf hcf, real_i0Tol_f32]
    exact roundAt_nonneg_f32 (mul_nonneg h53.le hs0)
  have ht0 : 0 ≤ real_f32 t := by linarith
  have hgt : real_f32 (i0Tol_f32 * s) < real_f32 t := by
    rw [le_iff_real_f32 _ _ htf hcf ht0 hc0, not_le] at hgo; exact hgo
  have hcl : (2 : ℝ) ^ (-27 : ℤ) ≤ real_f32 (i0Tol_f32 * s) := by
    have h1 := (abs_le.mp hc).1
    have e1 : (2 : ℝ) ^ (-27 : ℤ) = 2 ^ (-24 : ℤ) / 8 := by
      rw [show (-27 : ℤ) = -24 + -3 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    have e2 : (2 : ℝ) ^ (-150 : ℤ) ≤ 2 ^ (-24 : ℤ) / 1000 := by norm_num
    have e3 : (2 : ℝ) ^ (-24 : ℤ) * 2 ^ (-24 : ℤ) ≤ 2 ^ (-24 : ℤ) / 1000 := by norm_num
    have e4 : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
    simp only [zpow_neg, zpow_ofNat] at *
    linarith
  -- The quotient `w = q/(j + 1)²`, by an exact number.
  have hkk := kk_f32 (j + 1) (by omega)
  have hk2 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    nlinarith
  have hk2u : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 ^ 13 := by
    have : ((j + 1 : ℕ) : ℝ) ≤ 90 := by exact_mod_cast (by omega : j + 1 ≤ 90)
    have h0 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hq0 : 0 ≤ real_f32 q := by linarith
  have hq3 : (2 : ℝ) ^ (-63 : ℤ) ≤ real_f32 q := by
    have e1 : (2 : ℝ) ^ (-63 : ℤ) = 2 ^ (-62 : ℤ) / 2 := by
      rw [show (-63 : ℤ) = -62 + -1 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    rw [e1]
    simp only [zpow_neg, zpow_ofNat] at *; linarith
  set w := q / (castNat_f32 (j + 1) * castNat_f32 (j + 1)) with hw
  have hwf : w.isFinite = true := by
    apply isFinite_div_f32 _ _ hqf hkk.1 (by rw [hkk.2]; positivity)
    rw [hkk.2, abs_div, abs_of_pos (show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ 2 by positivity)]
    exact (div_le_self (abs_nonneg _) hk2).trans (abs_real_le_maxFinite_f32 _ hqf)
  have hz1 : (2 : ℝ) ^ (-76 : ℤ) ≤ real_f32 q / ((j + 1 : ℕ) : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc (2 : ℝ) ^ (-76 : ℤ) * ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 ^ (-76 : ℤ) * 2 ^ 13 :=
          mul_le_mul_of_nonneg_left hk2u (by positivity)
      _ = 2 ^ (-63 : ℤ) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      _ ≤ _ := hq3
  have hwe := abs_real_div_sub_le_f32 _ _ hqf hkk.1 hwf
  rw [hkk.2] at hwe
  have hwe' := rel_err_f32 (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hz1) hwe
  have hwa := approx_div hu hu1.le hQ (by positivity) hqa hwe'
  have hw0 : 0 ≤ real_f32 w := approx_nonneg hu1.le (by positivity) hwa
  have hwl : (2 : ℝ) ^ (-77 : ℤ) ≤ real_f32 w := by
    have := (abs_le.mp hwe').1
    rw [abs_of_nonneg (by positivity)] at this
    have e1 : (2 : ℝ) ^ (-77 : ℤ) = 2 ^ (-76 : ℤ) / 2 := by
      rw [show (-77 : ℤ) = -76 + -1 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    have hu2 : i0U_f32 ≤ 1 / 2 := by unfold i0U_f32; norm_num
    have h2 : i0U_f32 * (real_f32 q / ((j + 1 : ℕ) : ℝ) ^ 2) ≤
        1 / 2 * (real_f32 q / ((j + 1 : ℕ) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hu2 (by positivity)
    rw [e1]
    linarith
  -- The product `t·w`.
  have hT1 : i0Term_real Q j * (Q / ((j + 1 : ℕ) : ℝ) ^ 2) = i0Term_real Q (j + 1) := by
    rw [i0Term_real_succ]; ring
  have hT10 := i0Term_real_nonneg hQ (j + 1)
  have hsum_eq : ∑ k ∈ Finset.range (j + 1 + 1), i0Term_real Q k =
      ∑ k ∈ Finset.range (j + 1), i0Term_real Q k + i0Term_real Q (j + 1) :=
    Finset.sum_range_succ _ _
  have hz2 : (2 : ℝ) ^ (-104 : ℤ) ≤ real_f32 t * real_f32 w := by
    rw [show (-104 : ℤ) = -27 + -77 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul (hcl.trans hgt.le) hwl (by positivity) ht0
  have hz2u : real_f32 t * real_f32 w ≤ 1001 / 1000 * i0Term_real Q (j + 1) := by
    calc real_f32 t * real_f32 w
        ≤ ((1 + i0U_f32) ^ (4 * j) * i0Term_real Q j) *
            ((1 + i0U_f32) ^ (2 + 1) * (Q / ((j + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul hta.2 hwa.2 hw0 (by positivity)
      _ = (1 + i0U_f32) ^ (4 * j + 3) * i0Term_real Q (j + 1) := by rw [← hT1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (i0U_f32_pow_le _ (by omega)) hT10
  have hdf : (i0Term_f32 q (j + 1)).isFinite = true := by
    show (t * w).isFinite = true
    apply isFinite_mul_f32 _ _ htf hwf
    rw [abs_of_nonneg (by positivity)]
    linarith
  have hme := rel_err_f32 (by
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hz2)
    (abs_real_mul_sub_le_f32 _ _ htf hwf hdf)
  have hta'' : Approx i0U_f32 (real_f32 (i0Term_f32 q (j + 1))) (i0Term_real Q (j + 1))
      (4 * (j + 1)) := by
    have := approx_mul hu hu1.le hT0 (by positivity) hta hwa hme
    rw [hT1] at this
    rw [show 4 * (j + 1) = 4 * j + (2 + 1) + 1 by ring]; exact this
  -- The sum.
  have ht'1 : 0 ≤ real_f32 (i0Term_f32 q (j + 1)) := approx_nonneg hu1.le hT10 hta''
  have hts : real_f32 s + real_f32 (i0Term_f32 q (j + 1)) ≤ 1001 / 1000 * besselI0_real X := by
    have h1 := hsa.2.trans (mul_le_mul_of_nonneg_right (i0U_f32_pow_le _ (by omega)) hS0)
    have h2 := hta''.2.trans (mul_le_mul_of_nonneg_right (i0U_f32_pow_le _ (by omega)) hT10)
    linarith
  have haf : (i0Sum_f32 q (j + 1)).isFinite = true := by
    show (s + i0Term_f32 q (j + 1)).isFinite = true
    apply isFinite_add_f32 _ _ hsf hdf
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hae := rel_err_f32 (by
      rw [abs_of_nonneg (by linarith)]
      simp only [zpow_neg, zpow_ofNat] at *
      linarith) (abs_real_add_sub_le_f32 _ _ hsf hdf haf)
  have hsa' := approx_add (n := 5 * (j + 1)) hu hu1.le hS0 hT10 (by omega) (by omega) hsa
    hta'' hae
  rw [← hsum_eq] at hsa'
  exact ⟨hdf, haf, hta'', hsa'⟩

/-- `q = 0.25·(x·x)` for a finite `x` of value `X` with `2⁻⁶⁰ ≤ X² ≤ 91²`: finite, and within
`(1 ± u)²` of `X²/4`. -/
theorem i0Q_f32_approx (x : Float32) (hx : x.isFinite = true) (hX : |real_f32 x| ≤ 91)
    (hX0 : (2 : ℝ) ^ (-60 : ℤ) ≤ real_f32 x ^ 2) :
    (i0Q_f32 x).isFinite = true ∧ Approx i0U_f32 (real_f32 (i0Q_f32 x)) (real_f32 x ^ 2 / 4) 2 := by
  set X := real_f32 x
  have hu := i0U_f32_nonneg
  have hu1 := i0U_f32_lt_one
  have hmax := maxFinite_f32_ge_mul
  have hXX : X * X = X ^ 2 := by ring
  have hX2 : X ^ 2 ≤ 8281 := by
    have := sq_abs X; nlinarith [abs_nonneg X]
  have hpf : (x * x).isFinite = true := by
    apply isFinite_mul_f32 _ _ hx hx
    rw [hXX, abs_of_nonneg (by positivity)]
    simp only [zpow_neg, zpow_ofNat] at *; linarith
  have hL : (2 : ℝ) ^ (-110 : ℤ) ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hpe := rel_err_f32 (by rw [hXX, abs_of_nonneg (by positivity)]; linarith)
    (abs_real_mul_sub_le_f32 _ _ hx hx hpf)
  have hpa := approx_round (mul_self_nonneg X) hpe
  rw [hXX] at hpa
  obtain ⟨hp1, hp2⟩ := approx_f32_bounds (by norm_num) (by positivity) hpa
  have hcf := isFinite_quarter_f32
  have hc := real_quarter_f32
  have hqf : (i0Q_f32 x).isFinite = true := by
    apply isFinite_mul_f32 _ _ hcf hpf
    rw [hc, abs_of_nonneg (by linarith [sq_nonneg X])]
    simp only [zpow_neg, zpow_ofNat] at *; linarith
  have hqe := rel_err_f32 (by
      rw [hc, abs_of_nonneg (by linarith [sq_nonneg X])]
      simp only [zpow_neg, zpow_ofNat] at *; linarith)
    (abs_real_mul_sub_le_f32 _ _ hcf hpf hqf)
  rw [hc] at hqe
  have hqa := approx_mul hu hu1.le (by norm_num) (sq_nonneg X) (approx_refl i0U_f32 (1 / 4))
    hpa hqe
  refine ⟨hqf, ?_⟩
  rw [show X ^ 2 / 4 = 1 / 4 * X ^ 2 by ring]
  exact hqa

/-- **Far past the peak, the terms are negligible**: for `0 ≤ Q ≤ 2071`, term 79 is at most
`1/(9·10⁸)` times the sum of terms 0 to 79. -/
theorem i0Term_real_79_le {Q : ℝ} (hQ : 0 ≤ Q) (hQu : Q ≤ 2071) :
    i0Term_real Q 79 ≤ (∑ k ∈ Finset.range 80, i0Term_real Q k) / (9 * 10 ^ 8) := by
  have h := i0Term_real_le_of_ratio hQ hQu 45 34
  have hn : (2071 : ℝ) ^ 34 * ((45 ! : ℕ) : ℝ) ^ 2 * (9 * 10 ^ 8) ≤ ((79 ! : ℕ) : ℝ) ^ 2 := by
    have h' : (2071 : ℕ) ^ 34 * (45 !) ^ 2 * (9 * 10 ^ 8) ≤ (79 !) ^ 2 := by decide +kernel
    exact_mod_cast h'
  have hf : (2071 : ℝ) ^ 34 * ((45 ! : ℕ) : ℝ) ^ 2 / (((45 + 34) ! : ℕ) : ℝ) ^ 2 ≤
      1 / (9 * 10 ^ 8) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hn
  have hT := i0Term_real_nonneg hQ 45
  have hle : i0Term_real Q 45 ≤ ∑ k ∈ Finset.range 80, i0Term_real Q k :=
    Finset.single_le_sum (f := i0Term_real Q) (fun k _ => i0Term_real_nonneg hQ k)
      (Finset.mem_range.mpr (by norm_num))
  calc i0Term_real Q 79 = i0Term_real Q (45 + 34) := rfl
    _ ≤ i0Term_real Q 45 * (1 / (9 * 10 ^ 8)) := h.trans (mul_le_mul_of_nonneg_left hf hT)
    _ ≤ (∑ k ∈ Finset.range 80, i0Term_real Q k) / (9 * 10 ^ 8) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hle (by positivity)

/-- **When `X² < 2⁻⁶⁰`**: the loop stops after one term, the result is finite, and it is within
`i0Bound u tol 1 · I₀(X)` of `I₀(X)`. -/
theorem i0_f32_small (x : Float32) (hx : x.isFinite = true)
    (hX0 : real_f32 x ^ 2 < (2 : ℝ) ^ (-60 : ℤ)) :
    i0Last_f32 x = 1 ∧ (i0_f32 x).isFinite = true ∧
      |real_f32 (i0_f32 x) - besselI0_real (real_f32 x)| ≤
        i0Bound i0U_f32 (2 ^ (-24 : ℤ)) 1 * besselI0_real (real_f32 x) := by
  set X := real_f32 x
  set q := i0Q_f32 x
  have hmax := maxFinite_f32_ge_mul
  have hη := underflowErr_f32_eq
  have hu0 := unitRoundoff_f32_eq
  have hXX : X * X = X ^ 2 := by ring
  have hX2 : 0 ≤ X ^ 2 := sq_nonneg X
  -- `p = x·x` and `q`: finite, tiny and at least 0.
  have hpf : (x * x).isFinite = true := by
    apply isFinite_mul_f32 _ _ hx hx
    rw [hXX, abs_of_nonneg hX2]
    simp only [zpow_neg, zpow_ofNat] at *; linarith
  have hpe := abs_real_mul_sub_le_f32 _ _ hx hx hpf
  rw [hXX, abs_of_nonneg hX2] at hpe
  have hp0 : 0 ≤ real_f32 (x * x) := by
    rw [real_mul_f32 _ _ hx hx hpf]; exact roundAt_nonneg_f32 (mul_self_nonneg X)
  have hp1 : real_f32 (x * x) ≤ 2 ^ (-58 : ℤ) := by
    have := (abs_le.mp hpe).2
    simp only [zpow_neg, zpow_ofNat] at *; nlinarith
  have hcf := isFinite_quarter_f32
  have hqf : q.isFinite = true := by
    apply isFinite_mul_f32 _ _ hcf hpf
    rw [real_quarter_f32, abs_of_nonneg (by positivity)]
    simp only [zpow_neg, zpow_ofNat] at *; linarith
  have hqe := abs_real_mul_sub_le_f32 _ _ hcf hpf hqf
  rw [real_quarter_f32, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 4 * real_f32 (x * x) by positivity)]
    at hqe
  change |real_f32 q - _| ≤ _ at hqe
  have hq0 : 0 ≤ real_f32 q := by
    show 0 ≤ real_f32 (Float32.ofBits 1048576000 * (x * x))
    rw [real_mul_f32 _ _ hcf hpf hqf, real_quarter_f32]
    exact roundAt_nonneg_f32 (by positivity)
  have hq1 : real_f32 q ≤ 2 ^ (-58 : ℤ) := by
    have := (abs_le.mp hqe).2
    simp only [zpow_neg, zpow_ofNat] at *; nlinarith
  -- Term 1: `1·(q/(1·1))`.
  have hof := isFinite_i0One_f32
  have hkk := kk_f32 1 (by norm_num)
  simp only [Nat.cast_one, one_pow] at hkk
  set w := q / (castNat_f32 1 * castNat_f32 1) with hw
  have hwf : w.isFinite = true := by
    apply isFinite_div_f32 _ _ hqf hkk.1 (by rw [hkk.2]; norm_num)
    rw [hkk.2, div_one]; exact abs_real_le_maxFinite_f32 _ hqf
  have hwe := abs_real_div_sub_le_f32 _ _ hqf hkk.1 hwf
  rw [hkk.2, div_one, abs_of_nonneg hq0] at hwe
  have hw0 : 0 ≤ real_f32 w := by
    rw [real_div_f32 _ _ hqf hkk.1 hwf, hkk.2, div_one]; exact roundAt_nonneg_f32 hq0
  have hw1 : real_f32 w ≤ 2 ^ (-57 : ℤ) := by
    have := (abs_le.mp hwe).2
    simp only [zpow_neg, zpow_ofNat] at *; nlinarith
  have htf : (i0Term_f32 q 1).isFinite = true := by
    show (i0One_f32 * w).isFinite = true
    apply isFinite_mul_f32 _ _ hof hwf
    rw [real_i0One_f32, one_mul]; exact abs_real_le_maxFinite_f32 _ hwf
  have hte := abs_real_mul_sub_le_f32 _ _ hof hwf htf
  rw [real_i0One_f32, one_mul, abs_of_nonneg hw0] at hte
  change |real_f32 (i0Term_f32 q 1) - _| ≤ _ at hte
  have ht0 : 0 ≤ real_f32 (i0Term_f32 q 1) := by
    show 0 ≤ real_f32 (i0One_f32 * w)
    rw [real_mul_f32 _ _ hof hwf htf, real_i0One_f32, one_mul]; exact roundAt_nonneg_f32 hw0
  have ht1 : real_f32 (i0Term_f32 q 1) ≤ 2 ^ (-56 : ℤ) := by
    have := (abs_le.mp hte).2
    simp only [zpow_neg, zpow_ofNat] at *; nlinarith
  -- Sum 1: `1 + t₁`.
  have hsf : (i0Sum_f32 q 1).isFinite = true := by
    show (i0One_f32 + i0Term_f32 q 1).isFinite = true
    apply isFinite_add_f32 _ _ hof htf
    rw [real_i0One_f32, abs_of_nonneg (by linarith)]
    simp only [zpow_neg, zpow_ofNat] at *; linarith
  have hse := abs_real_add_sub_le_f32 _ _ hof htf hsf
  rw [real_i0One_f32, abs_of_nonneg (show (0 : ℝ) ≤ 1 + real_f32 (i0Term_f32 q 1) by linarith)]
    at hse
  change |real_f32 (i0Sum_f32 q 1) - _| ≤ _ at hse
  have hs1 : 1 / 2 ≤ real_f32 (i0Sum_f32 q 1) := by
    have := (abs_le.mp hse).1
    simp only [zpow_neg, zpow_ofNat] at *; nlinarith
  -- The test holds at 1.
  have htol := isFinite_i0Tol_f32
  have hcf' : (i0Tol_f32 * i0Sum_f32 q 1).isFinite = true := by
    apply isFinite_mul_f32 _ _ htol hsf
    rw [real_i0Tol_f32, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-24 : ℤ) by positivity),
      abs_of_nonneg (show 0 ≤ real_f32 (i0Sum_f32 q 1) by linarith)]
    have := (abs_le.mp hse).2
    simp only [zpow_neg, zpow_ofNat] at *; nlinarith
  have hce := abs_real_mul_sub_le_f32 _ _ htol hsf hcf'
  rw [real_i0Tol_f32, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ (-24 : ℤ) by positivity),
    abs_of_nonneg (show 0 ≤ real_f32 (i0Sum_f32 q 1) by linarith)] at hce
  have hc0 : 2 ^ (-26 : ℤ) ≤ real_f32 (i0Tol_f32 * i0Sum_f32 q 1) := by
    have := (abs_le.mp hce).1
    simp only [zpow_neg, zpow_ofNat] at *; nlinarith
  have hstop1 : i0Stops_f32 q 1 := by
    refine Or.inr ((le_iff_real_f32 _ _ htf hcf' ht0 (by
      have : (0 : ℝ) ≤ 2 ^ (-26 : ℤ) := by positivity
      linarith)).mpr ?_)
    have : (2 : ℝ) ^ (-56 : ℤ) ≤ 2 ^ (-26 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  have hm : i0Last_f32 x = 1 := by
    rw [i0Last_f32, Nat.find_eq_iff]
    refine ⟨hstop1, fun n hn => ?_⟩
    obtain rfl : n = 0 := by omega
    exact not_i0Stops_f32_zero _
  refine ⟨hm, ?_, ?_⟩
  · rw [i0_f32_eq_sum, hm]; exact hsf
  · rw [i0_f32_eq_sum, hm]
    have hI1 := one_le_besselI0_real X
    have hB := five_mul_le_i0Bound i0U_f32_nonneg i0U_f32_lt_one
      (show (0 : ℝ) ≤ 2 ^ (-24 : ℤ) by positivity) 1 le_rfl
    have he : |real_f32 (i0Sum_f32 q 1) - 1| ≤ 2 ^ (-24 : ℤ) * 2 := by
      rw [abs_le]; constructor <;>
      · have := abs_le.mp hse
        simp only [zpow_neg, zpow_ofNat] at *; nlinarith
    have hsm := abs_sub_besselI0_le_of_small (x := X) he (by
      simp only [zpow_neg, zpow_ofNat] at *; linarith)
    have h5 : 2 ^ (-24 : ℤ) * 2 + 2 * (X ^ 2 / 4) ≤ 5 * i0U_f32 := by
      unfold i0U_f32; simp only [zpow_neg, zpow_ofNat] at *; linarith
    have hB0 : 0 ≤ i0Bound i0U_f32 (2 ^ (-24 : ℤ)) 1 := by
      have := i0U_f32_nonneg; linarith
    calc |real_f32 (i0Sum_f32 q 1) - besselI0_real X| ≤ 2 ^ (-24 : ℤ) * 2 + 2 * (X ^ 2 / 4) :=
          hsm
      _ ≤ i0Bound i0U_f32 (2 ^ (-24 : ℤ)) 1 := h5.trans hB
      _ ≤ i0Bound i0U_f32 (2 ^ (-24 : ℤ)) 1 * besselI0_real X := le_mul_of_one_le_right hB0 hI1

/-- The threshold `tol·s` for a finite sum `s` with `s ≥ 1/2`: finite, at least
`2⁻²⁵·s` and at most `(1 + u)·2⁻²⁴·s`. -/
theorem i0Tol_mul_f32 (s : Float32) (hsf : s.isFinite = true) (hs1 : 1 / 2 ≤ real_f32 s) :
    (i0Tol_f32 * s).isFinite = true ∧ 2 ^ (-25 : ℤ) * real_f32 s ≤ real_f32 (i0Tol_f32 * s) ∧
      real_f32 (i0Tol_f32 * s) ≤ (1 + i0U_f32) * 2 ^ (-24 : ℤ) * real_f32 s := by
  have htol := isFinite_i0Tol_f32
  have hmax := maxFinite_f32_ge_mul
  have hs0 : 0 ≤ real_f32 s := by linarith
  have h53 : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
  have hs2 := (abs_le.mp (abs_real_le_maxFinite_f32 _ hsf)).2
  have hcf : (i0Tol_f32 * s).isFinite = true := by
    apply isFinite_mul_f32 _ _ htol hsf
    rw [real_i0Tol_f32, abs_mul, abs_of_pos h53, abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left hs0 (by norm_num)).trans hs2
  have hc := abs_real_mul_sub_le_f32 _ _ htol hsf hcf
  rw [real_i0Tol_f32, abs_mul, abs_of_pos h53, abs_of_nonneg hs0, unitRoundoff_f32_eq,
    underflowErr_f32_eq] at hc
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  refine ⟨hcf, ?_, ?_⟩
  · simp only [zpow_neg, zpow_ofNat] at *; nlinarith
  · unfold i0U_f32; simp only [zpow_neg, zpow_ofNat] at *; nlinarith

/-- **The error bound in binary32.** For a finite `x` of value `X` with `|X| ≤ 91`:
`bessel_i0_f32` returns a finite number, the loop stops at a term `m = i0Last_f32 x ≤ 79`, and
the result is within `i0Bound u tol m · I₀(X)` of `I₀(X)` (`besselI0_real`), with
`u = 2⁻²⁴ + 2⁻⁴⁰` (`i0U_f32`) and `tol = 2⁻²⁴`. -/
theorem i0_f32_error (x : Float32) (hx : x.isFinite = true) (h91 : |real_f32 x| ≤ 91) :
    (i0_f32 x).isFinite = true ∧ i0Last_f32 x ≤ 79 ∧
      |real_f32 (i0_f32 x) - besselI0_real (real_f32 x)| ≤
        i0Bound i0U_f32 (2 ^ (-24 : ℤ)) (i0Last_f32 x) * besselI0_real (real_f32 x) := by
  by_cases hsmall : real_f32 x ^ 2 < 2 ^ (-60 : ℤ)
  · obtain ⟨hm, hf, he⟩ := i0_f32_small x hx hsmall
    exact ⟨hf, by omega, by rw [hm]; exact he⟩
  push Not at hsmall
  obtain ⟨hqf, hqa⟩ := i0Q_f32_approx x hx h91 hsmall
  set X := real_f32 x
  set q := i0Q_f32 x
  set m := i0Last_f32 x
  have hu := i0U_f32_nonneg
  have hu1 := i0U_f32_lt_one
  have hQ0 : (2 : ℝ) ^ (-62 : ℤ) ≤ X ^ 2 / 4 := by
    simp only [zpow_neg, zpow_ofNat] at *; linarith
  have hQ : 0 ≤ X ^ 2 / 4 := by positivity
  have hX2 : X ^ 2 / 4 ≤ 2071 := by
    have := sq_abs X; nlinarith [abs_nonneg X]
  -- The invariant, up to term `min m 79`.
  have hP : ∀ j, j ≤ 79 → j ≤ m → (i0Term_f32 q j).isFinite = true ∧
      (i0Sum_f32 q j).isFinite = true ∧
      Approx i0U_f32 (real_f32 (i0Term_f32 q j)) (i0Term_real (X ^ 2 / 4) j) (4 * j) ∧
      Approx i0U_f32 (real_f32 (i0Sum_f32 q j))
        (∑ k ∈ Finset.range (j + 1), i0Term_real (X ^ 2 / 4) k) (5 * j) := by
    intro j
    induction j with
    | zero =>
      intro _ _
      have h1 : real_f32 (i0Term_f32 q 0) = 1 := real_i0One_f32
      have h2 : real_f32 (i0Sum_f32 q 0) = 1 := real_i0One_f32
      refine ⟨isFinite_i0One_f32, isFinite_i0One_f32, ?_, ?_⟩
      · rw [h1, i0Term_real_zero]; exact approx_refl _ _
      · rw [h2, Finset.sum_range_one, i0Term_real_zero]; exact approx_refl _ _
    | succ j ih =>
      intro hj hjm
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) (by omega)
      have hns := not_i0Stops_f32_of_lt x (show j < m by omega)
      simp only [i0Stops_f32, not_or] at hns
      exact i0_f32_step q X j (by omega) h91 hQ0 hqf hqa h1 h2 h3 h4 hns.2
  -- Bounds on a sum `j ≤ 79`.
  have hsb : ∀ j, j ≤ 79 → j ≤ m → 1 / 2 ≤ real_f32 (i0Sum_f32 q j) ∧
      (∑ k ∈ Finset.range (j + 1), i0Term_real (X ^ 2 / 4) k) / 2 ≤ real_f32 (i0Sum_f32 q j) := by
    intro j hj hjm
    have hS0 : 0 ≤ ∑ k ∈ Finset.range (j + 1), i0Term_real (X ^ 2 / 4) k :=
      Finset.sum_nonneg fun k _ => i0Term_real_nonneg hQ k
    have hS1 : 1 ≤ ∑ k ∈ Finset.range (j + 1), i0Term_real (X ^ 2 / 4) k := by
      have := Finset.single_le_sum (f := i0Term_real (X ^ 2 / 4))
        (fun k _ => i0Term_real_nonneg hQ k) (Finset.mem_range.mpr (Nat.succ_pos j))
      rwa [i0Term_real_zero] at this
    obtain ⟨b1, b2⟩ := approx_f32_bounds (by omega) hS0 (hP j hj hjm).2.2.2
    exact ⟨by linarith, b1⟩
  -- The loop stops by term 79.
  have hm79 : m ≤ 79 := by
    by_contra hcon
    obtain ⟨h1, h2, h3, h4⟩ := hP 79 le_rfl (by omega)
    obtain ⟨b1, b3⟩ := hsb 79 le_rfl (by omega)
    have hns := not_i0Stops_f32_of_lt x (show 79 < m by omega)
    simp only [i0Stops_f32, not_or] at hns
    obtain ⟨hcf, hcl, -⟩ := i0Tol_mul_f32 _ h2 b1
    have hT0 := i0Term_real_nonneg hQ 79
    obtain ⟨-, ht2⟩ := approx_f32_bounds (by norm_num) hT0 h3
    have hgt : real_f32 (i0Tol_f32 * i0Sum_f32 q 79) < real_f32 (i0Term_f32 q 79) := by
      have hc0 : 0 ≤ real_f32 (i0Tol_f32 * i0Sum_f32 q 79) :=
        le_trans (by positivity) hcl
      rw [le_iff_real_f32 _ _ h1 hcf (by linarith [approx_f32_bounds (by norm_num) hT0 h3])
        hc0] at hns
      exact not_le.mp hns.2
    have hcap := i0Term_real_79_le hQ hX2
    have hS1 : 1 ≤ ∑ k ∈ Finset.range 80, i0Term_real (X ^ 2 / 4) k := by
      have := Finset.single_le_sum (f := i0Term_real (X ^ 2 / 4))
        (fun k _ => i0Term_real_nonneg hQ k) (Finset.mem_range.mpr (by norm_num : 0 < 80))
      rwa [i0Term_real_zero] at this
    have h54 : (0 : ℝ) < 2 ^ (-25 : ℤ) := by positivity
    have := mul_le_mul_of_nonneg_left b3 h54.le
    simp only [zpow_neg, zpow_ofNat] at *
    nlinarith
  -- At term `m` the test holds.
  obtain ⟨htf, hsf, hta, hsa⟩ := hP m hm79 le_rfl
  obtain ⟨b1, -⟩ := hsb m hm79 le_rfl
  obtain ⟨hcf, hcl, hcu⟩ := i0Tol_mul_f32 _ hsf b1
  have hstop : i0Term_f32 q m ≤ i0Tol_f32 * i0Sum_f32 q m := by
    rcases i0Stops_f32_last x with h | h
    · omega
    · exact h
  have hT0 := i0Term_real_nonneg hQ m
  have ht0 : 0 ≤ real_f32 (i0Term_f32 q m) := approx_nonneg hu1.le hT0 hta
  have hle := (le_iff_real_f32 _ _ htf hcf ht0 (le_trans (by positivity) hcl)).mp hstop
  have hTpos : 0 < i0Term_real (X ^ 2 / 4) m := by
    unfold i0Term_real
    exact div_pos (pow_pos (lt_of_lt_of_le (by positivity) hQ0) m) (by positivity)
  have hnum : 2 ^ (-24 : ℤ) * (m + 1) * (1 + i0U_f32) ^ (5 * m + 1) < (1 - i0U_f32) ^ (4 * m) := by
    obtain ⟨p1, -⟩ := i0U_f32_pow (5 * m + 1) (by omega)
    obtain ⟨-, p2⟩ := i0U_f32_pow (4 * m) (by omega)
    have hm1 : (m : ℝ) + 1 ≤ 80 := by
      have : (m : ℝ) ≤ 79 := by exact_mod_cast hm79
      linarith
    have h0 : (0 : ℝ) ≤ 2 ^ (-24 : ℤ) * (m + 1) := by positivity
    calc 2 ^ (-24 : ℤ) * (m + 1) * (1 + i0U_f32) ^ (5 * m + 1) ≤ 2 ^ (-24 : ℤ) * (m + 1) * 2 :=
          mul_le_mul_of_nonneg_left p1 h0
      _ ≤ 2 ^ (-24 : ℤ) * 80 * 2 := by gcongr
      _ < 1 / 2 := by norm_num
      _ ≤ _ := p2
  have hqm := lt_sq_of_stop hu (by positivity) hQ hsa hta hcu hle hTpos hnum
  have herr := abs_sub_besselI0_le hu hu1 (by positivity) hsa hta hcu hle hqm
  rw [i0_f32_eq_sum]
  exact ⟨hsf, hm79, herr⟩

/-- **The bound in numbers**: `i0Bound u tol m ≤ 2.7·10⁻⁵` for every `m ≤ 79`, with
`u = 2⁻²⁴ + 2⁻⁴⁰` and `tol = 2⁻²⁴`. -/
theorem i0_f32_error_le (m : ℕ) (hm : m ≤ 79) :
    i0Bound i0U_f32 (2 ^ (-24 : ℤ)) m ≤ 2.7e-5 := by
  have hu := i0U_f32_nonneg
  refine (i0Bound_mono hu i0U_f32_lt_one (by positivity) hm).trans
    ((i0Bound_le hu (by positivity) 79 (by unfold i0U_f32; norm_num)).trans ?_)
  unfold i0U_f32; norm_num

end conjure_dsp_lib.special

end
