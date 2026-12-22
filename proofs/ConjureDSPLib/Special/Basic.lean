module

public import Aeneas
public import ConjureDSPLib.FloatFacts
public import ConjureDSPLib.Cast
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The modified Bessel function I₀: facts shared by both precisions

0. `eq_ok_of_spec`: a computation that never fails and whose result is `v` returns `ok v`.
1. Lean's float model: `unpacked_mul_neg_neg` (multiplying two negated values is multiplying the
   values, for every value), `unpack_canonical` (the finite values Lean's model reads from
   bits are in canonical form) and `unpacked_le_iff` (for canonical values at least 0, Lean's
   IEEE comparison `≤` is the order of their real values), `unpacked_lt_iff` (the same for `<`,
   for canonical values of either sign), and IEEE `<` between any two values:
   `unpacked_not_lt_of_lt`, `unpacked_eq_of_not_lt` (neither below the other: the same value, two
   zeros, or a NaN) and `unpacked_lt_eq_not_le`.
2. The series on real numbers: `besselI0_real` (DLMF 10.25.2 with `ν = 0`, Mathlib's `tsum`), the
   terms `i0Term_real`, summability (`summable_i0Term_real`, `summable_besselI0_real`),
   every partial sum at most `I₀(x)` (`sum_le_besselI0_real`), `one_le_besselI0_real`,
   `besselI0_real_le_exp` (`I₀(x) ≤ e^|x|`), the size of single terms from Stirling's bound
   (`sq_mul_i0Term_real_le`), the terms left out after term `m` (`besselI0_real_sub_sum_le`) and
   the ratio of two far-apart terms (`i0Term_real_le_of_ratio`).
3. The rounding-error argument on real numbers: `Approx u a A n` (`a` is within a factor
   `(1 ± u)^n` of `A`), how it passes through a rounded product, quotient and sum, that the
   stopping test passes only once `x²/4 < m²` (`lt_sq_of_stop`), and
   `abs_sub_besselI0_le` (the error bound `i0Bound u tol m · I₀` from the stopping test),
   `abs_sub_besselI0_le_of_small` (the same when `x²/4 ≤ 1/2` and the loop stops after one term)
   and the size of `i0Bound` (`five_mul_le_i0Bound`, `i0Bound_mono`, `i0Bound_le`).
4. Values and comparisons of binary numbers: `real_f64_of_unpack`, `real_f32_of_unpack` (the
   value of a positive finite number read from its unpacked form), `le_iff_real_f64`,
   `le_iff_real_f32` (for finite numbers of value at least 0, the IEEE comparison `≤` is the order
   of their values) and `lt_iff_real_f64`, `lt_iff_real_f32` (the same for `<`, for finite numbers
   of either sign).
-/

@[expose] public section

namespace conjure_dsp_lib.special

open Aeneas Aeneas.Std Result
open Float.Model (UnpackedFloat)
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open scoped Nat

/-! ## Aeneas -/

/-- A computation that never fails and whose result equals `v` returns `ok v`. -/
theorem eq_ok_of_spec {α : Type} {x : Result α} {v : α} (h : x ⦃ fun r => r = v ⦄) :
    x = ok v := by
  cases x with
  | ret y => exact (WP.spec_ok y).mp h ▸ rfl
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

/-! ## Lean's float model -/

/-- Negating two signs and multiplying them is multiplying them. -/
theorem sign_neg_mul_neg (a b : UnpackedFloat.Sign) : (-a) * (-b) = a * b := by
  cases a <;> cases b <;> rfl

/-- Multiplying two negated values in Lean's unpacked float model is multiplying the values, for
every pair of values: NaN, infinities and signed zeros included. -/
theorem unpacked_mul_neg_neg (spec : Float.Model.Format) (x y : UnpackedFloat) :
    UnpackedFloat.mul spec x.neg y.neg = UnpackedFloat.mul spec x y := by
  cases x <;> cases y <;> simp only [UnpackedFloat.mul, UnpackedFloat.neg, sign_neg_mul_neg]

/-- Canonical form of a finite value or zero of Lean's unpacked model, for a format with `p`
fraction bits and least exponent `emin`: the mantissa is below `2^(p+1)`, the exponent is at least
`emin`, and the mantissa is at least `2^p` when the exponent is above `emin`. NaN and infinities
are not canonical here. -/
def Canonical (p : ℕ) (emin : ℤ) : UnpackedFloat → Prop
  | .finite _ m e _ => m < 2 ^ (p + 1) ∧ emin ≤ e ∧ (emin < e → 2 ^ p ≤ m)
  | .zero _ => True
  | _ => False

/-- Every finite value or zero that Lean's model reads from a bit pattern is canonical. -/
theorem unpack_canonical (spec : Float.Model.Format) (b : BitVec spec.numBits)
    (h : (UnpackedFloat.unpack spec b).isFinite = true) :
    Canonical spec.mantissaBitsWithoutImplicit
      (1 - ((spec.exponentBias : ℤ) + spec.mantissaBitsWithoutImplicit))
      (UnpackedFloat.unpack spec b) := by
  unfold UnpackedFloat.unpack at h ⊢
  simp only at h ⊢
  split_ifs at h ⊢ with h1 h2 h3 h4
  · simp [UnpackedFloat.isFinite] at h
  · simp [UnpackedFloat.isFinite] at h
  · trivial
  · refine ⟨?_, ?_, ?_⟩
    · have := (UnpackedFloat.unpackMantissa (spec := spec) b).isLt
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [h3]; simp only [BitVec.toNat_zero, Nat.cast_zero]; omega
    · rw [h3]; simp only [BitVec.toNat_zero, Nat.cast_zero]; intro h; omega
  · have hlt := (UnpackedFloat.unpackMantissa (spec := spec) b).isLt
    have key : (1#1 ++ UnpackedFloat.unpackMantissa (spec := spec) b).toNat =
        2 ^ spec.mantissaBitsWithoutImplicit +
          (UnpackedFloat.unpackMantissa (spec := spec) b).toNat := by
      rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq]; simp
    refine ⟨?_, ?_, fun _ => ?_⟩
    · rw [key, Nat.pow_succ]; omega
    · have hne : (UnpackedFloat.unpackExponent (spec := spec) b).toNat ≠ 0 := by
        intro h0; exact h3 (BitVec.eq_of_toNat_eq (by simpa using h0))
      omega
    · rw [key]; omega

/-- The real value of a canonical finite value of positive sign. -/
theorem unpackedToReal_finite_pos (m : ℕ) (e : ℤ) (hm : 0 < m) :
    Model.unpackedToReal (.finite .positive m e hm) = (m : ℝ) * 2 ^ e := by
  rw [Model.unpackedToReal_finite, Formats.Flocq.bpow_binaryRadix]
  simp [Model.modelSignBit]

/-- A finite value of negative sign has a negative real value. -/
theorem unpackedToReal_finite_neg (m : ℕ) (e : ℤ) (hm : 0 < m) :
    Model.unpackedToReal (.finite .negative m e hm) < 0 := by
  rw [Model.unpackedToReal_finite, Formats.Flocq.bpow_binaryRadix]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have := zpow_pos (by norm_num : (0 : ℝ) < 2) e
  simp only [Model.modelSignBit, ite_true, neg_mul, one_mul]
  nlinarith

/-- For canonical positive finite values, a smaller exponent means a smaller value. -/
theorem val_lt_of_exp_lt (p : ℕ) (emin : ℤ) (m₁ m₂ : ℕ) (e₁ e₂ : ℤ)
    (h₁ : m₁ < 2 ^ (p + 1)) (h₂e : emin ≤ e₁) (h₂ : emin < e₂ → 2 ^ p ≤ m₂) (he : e₁ < e₂) :
    (m₁ : ℝ) * 2 ^ e₁ < (m₂ : ℝ) * 2 ^ e₂ := by
  have hm₂ : (2 : ℝ) ^ p ≤ m₂ := by exact_mod_cast h₂ (lt_of_le_of_lt h₂e he)
  have hm₁ : (m₁ : ℝ) < 2 ^ (p + 1) := by exact_mod_cast h₁
  have hz : (0 : ℝ) < 2 ^ e₁ := zpow_pos (by norm_num) e₁
  calc (m₁ : ℝ) * 2 ^ e₁ < 2 ^ (p + 1) * 2 ^ e₁ := mul_lt_mul_of_pos_right hm₁ hz
    _ = 2 ^ p * 2 ^ (e₁ + 1) := by rw [zpow_add_one₀ (by norm_num), pow_succ]; ring
    _ ≤ 2 ^ p * 2 ^ e₂ := by
        gcongr
        · norm_num
        · omega
    _ ≤ m₂ * 2 ^ e₂ := mul_le_mul_of_nonneg_right hm₂ (zpow_pos (by norm_num) e₂).le

/-- The real value of a finite value of Lean's unpacked model: `±m·2^e`. -/
theorem unpackedToReal_finite (s : UnpackedFloat.Sign) (m : ℕ) (e : ℤ) (hm : 0 < m) :
    Model.unpackedToReal (.finite s m e hm) =
      match s with
      | .negative => -((m : ℝ) * 2 ^ e)
      | .positive => (m : ℝ) * 2 ^ e := by
  rw [Model.unpackedToReal_finite, Formats.Flocq.bpow_binaryRadix]
  cases s <;> simp [Model.modelSignBit]

/-- The comparison of two positive canonical values, exponents first and then mantissas, says
"less than" exactly when the first value is below the second. -/
theorem compare_exp_mantissa_lt_iff (p : ℕ) (emin : ℤ) (m₁ m₂ : ℕ) (e₁ e₂ : ℤ)
    (hx : m₁ < 2 ^ (p + 1) ∧ emin ≤ e₁ ∧ (emin < e₁ → 2 ^ p ≤ m₁))
    (hy : m₂ < 2 ^ (p + 1) ∧ emin ≤ e₂ ∧ (emin < e₂ → 2 ^ p ≤ m₂)) :
    (compare e₁ e₂).then (compare m₁ m₂) = .lt ↔ (m₁ : ℝ) * 2 ^ e₁ < (m₂ : ℝ) * 2 ^ e₂ := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  rcases lt_trichotomy e₁ e₂ with he | he | he
  · have hlt := val_lt_of_exp_lt p emin m₁ m₂ e₁ e₂ hx1 hx2 hy3 he
    simp only [compare_lt_iff_lt.mpr he, Ordering.lt_then, true_iff]
    exact hlt
  · subst he
    simp only [show compare e₁ e₁ = .eq from compare_eq_iff_eq.mpr rfl, Ordering.eq_then]
    have hz : (0 : ℝ) < 2 ^ e₁ := zpow_pos (by norm_num) e₁
    rw [mul_lt_mul_iff_left₀ hz, Nat.cast_lt, compare_lt_iff_lt]
  · have hlt := val_lt_of_exp_lt p emin m₂ m₁ e₂ e₁ hy1 hy2 hx3 he
    simp only [compare_gt_iff_gt.mpr he, Ordering.gt_then, reduceCtorEq, false_iff, not_lt]
    exact hlt.le

/-- **Lean's `<` on finite values.** For two canonical values (finite or zero), of either sign,
Lean's IEEE comparison `UnpackedFloat.lt` holds exactly when the first real value is below the
second. -/
theorem unpacked_lt_iff (p : ℕ) (emin : ℤ) (x y : UnpackedFloat)
    (hx : Canonical p emin x) (hy : Canonical p emin y) :
    UnpackedFloat.lt x y = true ↔ Model.unpackedToReal x < Model.unpackedToReal y := by
  have hpos : ∀ (m : ℕ) (e : ℤ), 0 < m → (0 : ℝ) < m * 2 ^ e := fun m e hm =>
    mul_pos (by exact_mod_cast hm) (zpow_pos (by norm_num) e)
  cases x with
  | infinity s => exact absurd hx (by simp [Canonical])
  | notANumber => exact absurd hx (by simp [Canonical])
  | zero s₁ =>
    cases y with
    | infinity s => exact absurd hy (by simp [Canonical])
    | notANumber => exact absurd hy (by simp [Canonical])
    | zero s₂ => simp [UnpackedFloat.lt, UnpackedFloat.compare, Model.unpackedToReal_zero]
    | finite s₂ m₂ e₂ hm₂ =>
      rw [unpackedToReal_finite, Model.unpackedToReal_zero]
      have := hpos m₂ e₂ hm₂
      cases s₂ <;> simp only [UnpackedFloat.lt, UnpackedFloat.compare]
      · simp only [Option.some_beq_some, beq_iff_eq, reduceCtorEq, false_iff]; linarith
      · simp only [beq_self_eq_true, true_iff]; linarith
  | finite s₁ m₁ e₁ hm₁ =>
    have h1 := hpos m₁ e₁ hm₁
    cases y with
    | infinity s => exact absurd hy (by simp [Canonical])
    | notANumber => exact absurd hy (by simp [Canonical])
    | zero s₂ =>
      rw [unpackedToReal_finite, Model.unpackedToReal_zero]
      cases s₁ <;> simp only [UnpackedFloat.lt, UnpackedFloat.compare]
      · simp only [beq_self_eq_true, true_iff]; linarith
      · simp only [Option.some_beq_some, beq_iff_eq, reduceCtorEq, false_iff]; linarith
    | finite s₂ m₂ e₂ hm₂ =>
      have h2 := hpos m₂ e₂ hm₂
      rw [unpackedToReal_finite, unpackedToReal_finite]
      cases s₁ <;> cases s₂ <;> simp only [UnpackedFloat.lt, UnpackedFloat.compare,
        Option.some_beq_some, beq_iff_eq]
      · rw [Ordering.swap_then, Int.compare_swap, Nat.compare_swap,
          compare_exp_mantissa_lt_iff p emin m₂ m₁ e₂ e₁ hy hx, neg_lt_neg_iff]
      · simp only [true_iff]; linarith
      · simp only [reduceCtorEq, false_iff]; linarith
      · exact compare_exp_mantissa_lt_iff p emin m₁ m₂ e₁ e₂ hx hy

/-- **Lean's `≤` on values at least 0.** For two canonical values (finite or zero) whose real
values are at least 0, Lean's IEEE comparison `UnpackedFloat.le` holds exactly when the first
real value is at most the second. -/
theorem unpacked_le_iff (p : ℕ) (emin : ℤ) (x y : UnpackedFloat)
    (hx : Canonical p emin x) (hy : Canonical p emin y)
    (hx0 : 0 ≤ Model.unpackedToReal x) (hy0 : 0 ≤ Model.unpackedToReal y) :
    UnpackedFloat.le x y = true ↔ Model.unpackedToReal x ≤ Model.unpackedToReal y := by
  cases x with
  | infinity s => exact absurd hx (by simp [Canonical])
  | notANumber => exact absurd hx (by simp [Canonical])
  | zero s₁ =>
    cases y with
    | infinity s => exact absurd hy (by simp [Canonical])
    | notANumber => exact absurd hy (by simp [Canonical])
    | zero s₂ => simp [UnpackedFloat.le, UnpackedFloat.compare]
    | finite s₂ m₂ e₂ hm₂ =>
      cases s₂ with
      | negative => exact absurd hy0 (not_le.mpr (unpackedToReal_finite_neg m₂ e₂ hm₂))
      | positive =>
        simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, Ordering.isLE_lt,
          Model.unpackedToReal_zero, true_iff]
        exact hy0
  | finite s₁ m₁ e₁ hm₁ =>
    cases s₁ with
    | negative => exact absurd hx0 (not_le.mpr (unpackedToReal_finite_neg m₁ e₁ hm₁))
    | positive =>
      have hpos₁ : (0 : ℝ) < m₁ * 2 ^ e₁ :=
        mul_pos (by exact_mod_cast hm₁) (zpow_pos (by norm_num) e₁)
      cases y with
      | infinity s => exact absurd hy (by simp [Canonical])
      | notANumber => exact absurd hy (by simp [Canonical])
      | zero s₂ =>
        simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, Ordering.isLE_gt,
          Model.unpackedToReal_zero, unpackedToReal_finite_pos, Bool.false_eq_true, false_iff,
          not_le]
        exact hpos₁
      | finite s₂ m₂ e₂ hm₂ =>
        cases s₂ with
        | negative => exact absurd hy0 (not_le.mpr (unpackedToReal_finite_neg m₂ e₂ hm₂))
        | positive =>
          obtain ⟨hx1, hx2, hx3⟩ := hx
          obtain ⟨hy1, hy2, hy3⟩ := hy
          rw [unpackedToReal_finite_pos, unpackedToReal_finite_pos]
          simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some]
          rcases lt_trichotomy e₁ e₂ with he | he | he
          · have hlt := val_lt_of_exp_lt p emin m₁ m₂ e₁ e₂ hx1 hx2 hy3 he
            simp only [compare_lt_iff_lt.mpr he, Ordering.lt_then, Ordering.isLE_lt, true_iff]
            exact hlt.le
          · subst he
            simp only [show compare e₁ e₁ = .eq from compare_eq_iff_eq.mpr rfl, Ordering.eq_then]
            have hz : (0 : ℝ) < 2 ^ e₁ := zpow_pos (by norm_num) e₁
            rw [mul_le_mul_iff_left₀ hz, Nat.cast_le]
            rcases lt_trichotomy m₁ m₂ with hm | hm | hm
            · simp [compare_lt_iff_lt.mpr hm, hm.le]
            · subst hm; simp
            · simp [compare_gt_iff_gt.mpr hm, not_le.mpr hm]
          · have hlt := val_lt_of_exp_lt p emin m₂ m₁ e₂ e₁ hy1 hy2 hx3 he
            simp only [compare_gt_iff_gt.mpr he, Ordering.gt_then, Ordering.isLE_gt,
              Bool.false_eq_true, false_iff, not_le]
            exact hlt

/-- Lean's IEEE `<` never holds both ways. -/
theorem unpacked_not_lt_of_lt (x y : UnpackedFloat) (h : UnpackedFloat.lt x y = true) :
    UnpackedFloat.lt y x = false := by
  have hz : ∀ a b : ℤ, compare b a = (compare a b).swap := fun a b => Std.OrientedCmp.eq_swap
  have hn : ∀ a b : ℕ, compare b a = (compare a b).swap := fun a b => Std.OrientedCmp.eq_swap
  cases x with
  | notANumber => simp [UnpackedFloat.lt, UnpackedFloat.compare] at h
  | infinity s₁ =>
    cases y with
    | infinity s₂ => revert h; cases s₁ <;> cases s₂ <;> decide
    | notANumber => simp [UnpackedFloat.lt, UnpackedFloat.compare]
    | _ => cases s₁ <;> simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
  | zero s₁ =>
    cases y with
    | infinity s₂ => cases s₂ <;> simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
    | finite s₂ m₂ e₂ hm₂ => cases s₂ <;> simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
    | _ => simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
  | finite s₁ m₁ e₁ hm₁ =>
    cases y with
    | infinity s₂ => cases s₁ <;> cases s₂ <;> simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
    | notANumber => simp [UnpackedFloat.lt, UnpackedFloat.compare]
    | zero s₂ => cases s₁ <;> simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
    | finite s₂ m₂ e₂ hm₂ =>
      cases s₁ <;> cases s₂ <;> simp only [UnpackedFloat.lt, UnpackedFloat.compare] at h ⊢ <;>
        first
        | rfl
        | (exact absurd h (by decide))
        | (rw [hz e₁ e₂, hn m₁ m₂]; revert h
           cases compare e₁ e₂ <;> cases compare m₁ m₂ <;> decide)

/-- Two values of Lean's model with neither below the other, the second not a zero, are the same
value, unless one is a NaN. -/
theorem unpacked_eq_of_not_lt (x y : UnpackedFloat) (h1 : UnpackedFloat.lt x y = false)
    (h2 : UnpackedFloat.lt y x = false)
    (hy : UnpackedFloat.beq y (.zero .positive) = false) :
    x = y ∨ x.isNaN = true ∨ y.isNaN = true := by
  have hz : ∀ a b : ℤ, compare b a = (compare a b).swap := fun a b => Std.OrientedCmp.eq_swap
  have hn : ∀ a b : ℕ, compare b a = (compare a b).swap := fun a b => Std.OrientedCmp.eq_swap
  cases x with
  | notANumber => exact Or.inr (Or.inl rfl)
  | infinity s₁ =>
    cases y with
    | notANumber => exact Or.inr (Or.inr rfl)
    | infinity s₂ =>
      cases s₁ <;> cases s₂ <;>
        first
        | exact Or.inl rfl
        | exact absurd h1 (by decide)
        | exact absurd h2 (by decide)
    | _ => cases s₁ <;> simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
  | zero s₁ =>
    cases y with
    | notANumber => exact Or.inr (Or.inr rfl)
    | infinity s₂ => cases s₂ <;> simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
    | finite s₂ m₂ e₂ hm₂ => cases s₂ <;> simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
    | zero s₂ => simp [UnpackedFloat.beq, UnpackedFloat.compare] at hy
  | finite s₁ m₁ e₁ hm₁ =>
    cases y with
    | notANumber => exact Or.inr (Or.inr rfl)
    | infinity s₂ => cases s₂ <;> cases s₁ <;> simp_all [UnpackedFloat.lt, UnpackedFloat.compare]
    | zero s₂ => simp [UnpackedFloat.beq, UnpackedFloat.compare] at hy
    | finite s₂ m₂ e₂ hm₂ =>
      have hem : compare e₁ e₂ = .eq → compare m₁ m₂ = .eq → e₁ = e₂ ∧ m₁ = m₂ := fun h h' =>
        ⟨compare_eq_iff_eq.mp h, compare_eq_iff_eq.mp h'⟩
      cases s₁ <;> cases s₂ <;> simp only [UnpackedFloat.lt, UnpackedFloat.compare] at h1 h2 <;>
        first
        | (exact absurd h1 (by decide))
        | (exact absurd h2 (by decide))
        | (rw [hz e₁ e₂, hn m₁ m₂] at h2
           have : e₁ = e₂ ∧ m₁ = m₂ := by
             revert h1 h2 hem
             cases compare e₁ e₂ <;> cases compare m₁ m₂ <;> simp
           obtain ⟨rfl, rfl⟩ := this
           exact Or.inl rfl)

/-- For two values that are not NaN, IEEE `x < y` is the opposite of `y ≤ x`. -/
theorem unpacked_lt_eq_not_le (x y : UnpackedFloat) (hx : x.isNaN = false)
    (hy : y.isNaN = false) : UnpackedFloat.lt x y = !UnpackedFloat.le y x := by
  have hz : ∀ a b : ℤ, compare b a = (compare a b).swap := fun a b => Std.OrientedCmp.eq_swap
  have hn : ∀ a b : ℕ, compare b a = (compare a b).swap := fun a b => Std.OrientedCmp.eq_swap
  cases x with
  | notANumber => exact absurd hx (by decide)
  | infinity s₁ =>
    cases y with
    | notANumber => exact absurd hy (by decide)
    | infinity s₂ => cases s₁ <;> cases s₂ <;> decide
    | zero s₂ => cases s₁ <;> rfl
    | finite s₂ m₂ e₂ hm₂ => cases s₁ <;> cases s₂ <;> rfl
  | zero s₁ =>
    cases y with
    | notANumber => exact absurd hy (by decide)
    | infinity s₂ => cases s₂ <;> rfl
    | zero s₂ => rfl
    | finite s₂ m₂ e₂ hm₂ => cases s₂ <;> rfl
  | finite s₁ m₁ e₁ hm₁ =>
    cases y with
    | notANumber => exact absurd hy (by decide)
    | infinity s₂ => cases s₁ <;> cases s₂ <;> rfl
    | zero s₂ => cases s₁ <;> rfl
    | finite s₂ m₂ e₂ hm₂ =>
      cases s₁ <;> cases s₂ <;> simp only [UnpackedFloat.lt, UnpackedFloat.le,
        UnpackedFloat.compare] <;>
        first
        | rfl
        | (rw [hz e₁ e₂, hn m₁ m₂]
           cases compare e₁ e₂ <;> cases compare m₁ m₂ <;> rfl)

/-- A difference with a NaN is a NaN. -/
theorem unpacked_sub_isNaN (spec : Float.Model.Format) (x y : UnpackedFloat)
    (h : x.isNaN = true ∨ y.isNaN = true) : (UnpackedFloat.sub spec x y).isNaN = true := by
  rcases h with h | h
  · cases x <;> first | rfl | simp [UnpackedFloat.isNaN] at h
  · cases y <;> first | (simp [UnpackedFloat.isNaN] at h; done) | (cases x <;> rfl)

/-- `≤` with a NaN on the left is false. -/
theorem unpacked_not_le_of_isNaN (x y : UnpackedFloat) (h : x.isNaN = true) :
    UnpackedFloat.le x y = false := by
  cases x <;> first | rfl | simp [UnpackedFloat.isNaN] at h

/-! ## The series, on real numbers -/

/-- Term `k` of the series of `I₀` with `q = x²/4`: `q^k/(k!)²`. -/
noncomputable def i0Term_real (q : ℝ) (k : ℕ) : ℝ := q ^ k / ((k ! : ℕ) : ℝ) ^ 2

/-- **`I₀(x)`**, the modified Bessel function of the first kind of order zero, as the power series
of DLMF eq. 10.25.2 with `ν = 0`: `Σ_{k≥0} (x²/4)^k/(k!)²` (Mathlib's `tsum`; the series is
summable, `summable_i0Term_real`). -/
noncomputable def besselI0_real (x : ℝ) : ℝ := ∑' k : ℕ, (x ^ 2 / 4) ^ k / ((k ! : ℕ) : ℝ) ^ 2

theorem besselI0_real_eq (x : ℝ) : besselI0_real x = ∑' k, i0Term_real (x ^ 2 / 4) k := rfl

theorem i0Term_real_nonneg {q : ℝ} (hq : 0 ≤ q) (k : ℕ) : 0 ≤ i0Term_real q k := by
  unfold i0Term_real; positivity

theorem i0Term_real_zero (q : ℝ) : i0Term_real q 0 = 1 := by simp [i0Term_real]

/-- Consecutive terms: `t_{k+1} = t_k·q/(k + 1)²`. -/
theorem i0Term_real_succ (q : ℝ) (k : ℕ) :
    i0Term_real q (k + 1) = i0Term_real q k * q / ((k + 1 : ℕ) : ℝ) ^ 2 := by
  unfold i0Term_real
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- The terms of the series at `q ≥ 0` are summable. -/
theorem summable_i0Term_real {q : ℝ} (hq : 0 ≤ q) : Summable (i0Term_real q) := by
  refine Summable.of_nonneg_of_le (i0Term_real_nonneg hq) (fun k => ?_)
    (Real.summable_pow_div_factorial q)
  unfold i0Term_real
  have h1 : (1 : ℝ) ≤ (k ! : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h0 : (0 : ℝ) < (k ! : ℕ) := by positivity
  apply div_le_div_of_nonneg_left (pow_nonneg hq k) h0
  nlinarith

theorem summable_besselI0_real (x : ℝ) : Summable (i0Term_real (x ^ 2 / 4)) :=
  summable_i0Term_real (by positivity)

/-- A partial sum is at most `I₀(x)`. -/
theorem sum_le_besselI0_real (x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, i0Term_real (x ^ 2 / 4) k ≤ besselI0_real x :=
  (summable_besselI0_real x).sum_le_tsum _ (fun k _ => i0Term_real_nonneg (by positivity) k)

/-- **`I₀(x) ≥ 1`.** -/
theorem one_le_besselI0_real (x : ℝ) : 1 ≤ besselI0_real x := by
  have h := sum_le_besselI0_real x 1
  simpa [i0Term_real_zero] using h

/-- **`I₀(x) ≤ e^|x|`**: each term is `((|x|/2)^k/k!)²`, and a sum of squares of numbers at least
0 is at most the square of their sum, which is at most `(e^(|x|/2))²`. -/
theorem besselI0_real_le_exp (x : ℝ) : besselI0_real x ≤ Real.exp |x| := by
  rw [besselI0_real_eq]
  refine Real.tsum_le_of_sum_range_le (fun k => i0Term_real_nonneg (by positivity) k) (fun n => ?_)
  have hsq : ∀ k, i0Term_real (x ^ 2 / 4) k = ((|x| / 2) ^ k / (k ! : ℕ)) ^ 2 := by
    intro k
    unfold i0Term_real
    have h4 : x ^ 2 / 4 = (|x| / 2) ^ 2 := by rw [div_pow, sq_abs]; norm_num
    rw [h4, ← pow_mul, mul_comm 2 k, pow_mul, div_pow ((|x| / 2) ^ k)]
  simp only [hsq]
  have hnn : ∀ k ∈ Finset.range n, 0 ≤ (|x| / 2) ^ k / ((k ! : ℕ) : ℝ) := fun k _ => by positivity
  calc ∑ k ∈ Finset.range n, ((|x| / 2) ^ k / ((k ! : ℕ) : ℝ)) ^ 2
      ≤ (∑ k ∈ Finset.range n, (|x| / 2) ^ k / ((k ! : ℕ) : ℝ)) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg hnn
    _ ≤ Real.exp (|x| / 2) ^ 2 := by
        gcongr
        exact Real.sum_le_exp_of_nonneg (by positivity) n
    _ = Real.exp |x| := by rw [← Real.exp_nat_mul]; ring_nf

/-- Stirling's lower bound, from Mathlib: `k! ≥ √(2πk)·(k/e)^k` for `k ≥ 1`, squared. -/
theorem factorial_sq_ge (k : ℕ) (hk : k ≠ 0) :
    2 * Real.pi * k * ((k : ℝ) / Real.exp 1) ^ (2 * k) ≤ ((k ! : ℕ) : ℝ) ^ 2 := by
  have h := Stirling.sqrt_pi_le_stirlingSeq hk
  unfold Stirling.stirlingSeq at h
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hden : 0 < √(2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
  rw [le_div_iff₀ hden] at h
  have h0 : 0 ≤ √Real.pi * (√(2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) := by positivity
  have h2 := pow_le_pow_left₀ h0 h 2
  calc 2 * Real.pi * k * ((k : ℝ) / Real.exp 1) ^ (2 * k)
      = (√Real.pi * (√(2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by positivity), ← pow_mul,
          mul_comm k 2]
        ring
    _ ≤ ((k ! : ℕ) : ℝ) ^ 2 := h2

/-- **A single term**, from Stirling's bound: `t_k ≤ e^|x|/(2πk)` for `k ≥ 1`. -/
theorem i0Term_real_le_exp_div (x : ℝ) (k : ℕ) (hk : k ≠ 0) :
    i0Term_real (x ^ 2 / 4) k ≤ Real.exp |x| / (2 * Real.pi * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  set t : ℝ := |x| / (2 * k) with ht
  have ht0 : 0 ≤ t := by positivity
  -- `e·t ≤ e^t`, from `t ≤ e^(t - 1)`.
  have het : Real.exp 1 * t ≤ Real.exp t := by
    have := Real.add_one_le_exp (t - 1)
    have h2 : Real.exp t = Real.exp 1 * Real.exp (t - 1) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le
  have hpow : (Real.exp 1 * t) ^ (2 * k) ≤ Real.exp |x| := by
    calc (Real.exp 1 * t) ^ (2 * k) ≤ Real.exp t ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) het _
      _ = Real.exp |x| := by
          rw [← Real.exp_nat_mul, ht]; congr 1; push_cast; field_simp
  have hfac := factorial_sq_ge k hk
  have hq : (x ^ 2 / 4) ^ k = ((k : ℝ) / Real.exp 1) ^ (2 * k) * (Real.exp 1 * t) ^ (2 * k) := by
    rw [← mul_pow, ht]
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    rw [show (k : ℝ) / Real.exp 1 * (Real.exp 1 * (|x| / (2 * k))) = |x| / 2 by
      field_simp]
    rw [pow_mul, div_pow (|x|) 2 2, sq_abs]; norm_num
  unfold i0Term_real
  have hA : 0 < 2 * Real.pi * k * ((k : ℝ) / Real.exp 1) ^ (2 * k) := by
    have := Real.pi_pos; positivity
  calc (x ^ 2 / 4) ^ k / ((k ! : ℕ) : ℝ) ^ 2
      ≤ (x ^ 2 / 4) ^ k / (2 * Real.pi * k * ((k : ℝ) / Real.exp 1) ^ (2 * k)) :=
        div_le_div_of_nonneg_left (by positivity) hA hfac
    _ = (Real.exp 1 * t) ^ (2 * k) / (2 * Real.pi * k) := by
        rw [hq]
        have : ((k : ℝ) / Real.exp 1) ^ (2 * k) ≠ 0 := by positivity
        field_simp
    _ ≤ Real.exp |x| / (2 * Real.pi * k) := by
        gcongr

/-- **`k²·t_k`** (which is `q·t_{k-1}`, the product the code computes before dividing by `k²`) is
at most `(|x|/2 + 1)·e^|x|/(2π)` for every `k ≥ 1`. -/
theorem sq_mul_i0Term_real_le (x : ℝ) (k : ℕ) (hk : k ≠ 0) :
    (k : ℝ) ^ 2 * i0Term_real (x ^ 2 / 4) k ≤ (|x| / 2 + 1) * Real.exp |x| / (2 * Real.pi) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hpi := Real.pi_pos
  have he := Real.exp_pos |x|
  by_cases hsmall : (k : ℝ) ≤ |x| / 2 + 1
  · calc (k : ℝ) ^ 2 * i0Term_real (x ^ 2 / 4) k
          ≤ (k : ℝ) ^ 2 * (Real.exp |x| / (2 * Real.pi * k)) :=
          mul_le_mul_of_nonneg_left (i0Term_real_le_exp_div x k hk) (by positivity)
      _ = k * Real.exp |x| / (2 * Real.pi) := by field_simp
      _ ≤ (|x| / 2 + 1) * Real.exp |x| / (2 * Real.pi) := by gcongr
  · push Not at hsmall
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : (j : ℝ) > |x| / 2 := by push_cast at hsmall; linarith
    have hj0 : (0 : ℝ) < j := lt_of_le_of_lt (by positivity) hj
    have hjne : j ≠ 0 := by intro h; rw [h] at hj0; simp at hj0
    rw [i0Term_real_succ]
    have hsq : (((j + 1 : ℕ) : ℝ)) ^ 2 ≠ 0 := by positivity
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hsq, mul_one]
    have hT := i0Term_real_le_exp_div x j hjne
    -- `q/j ≤ |x|/2`, since `j > |x|/2`.
    have hqj : x ^ 2 / 4 / j ≤ |x| / 2 + 1 := by
      rw [div_le_iff₀ hj0]
      have : x ^ 2 = |x| * |x| := by rw [← sq_abs, sq]
      rw [this]
      nlinarith [abs_nonneg x]
    calc i0Term_real (x ^ 2 / 4) j * (x ^ 2 / 4)
        ≤ Real.exp |x| / (2 * Real.pi * j) * (x ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right hT (by positivity)
      _ = x ^ 2 / 4 / j * Real.exp |x| / (2 * Real.pi) := by field_simp
      _ ≤ (|x| / 2 + 1) * Real.exp |x| / (2 * Real.pi) := by gcongr

/-- The terms after term `m` fall at least geometrically, with ratio `ρ = q/(m + 1)²`. -/
theorem i0Term_real_add_le {q : ℝ} (hq : 0 ≤ q) (m i : ℕ) :
    i0Term_real q (i + m + 1) ≤ i0Term_real q m * (q / ((m + 1 : ℕ) : ℝ) ^ 2) ^ (i + 1) := by
  induction i with
  | zero =>
    simp only [zero_add, pow_one]
    rw [i0Term_real_succ]; ring_nf; rfl
  | succ i ih =>
    rw [show i + 1 + m + 1 = (i + m + 1) + 1 by ring, i0Term_real_succ, pow_succ]
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hle : q / (((i + m + 1 + 1 : ℕ) : ℝ)) ^ 2 ≤ q / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      apply div_le_div_of_nonneg_left hq (by positivity)
      gcongr; linarith
    calc i0Term_real q (i + m + 1) * q / (((i + m + 1 + 1 : ℕ) : ℝ)) ^ 2
        = i0Term_real q (i + m + 1) * (q / (((i + m + 1 + 1 : ℕ) : ℝ)) ^ 2) := by ring
      _ ≤ (i0Term_real q m * (q / ((m + 1 : ℕ) : ℝ) ^ 2) ^ (i + 1)) *
            (q / ((m + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul ih hle (div_nonneg hq (by positivity))
            (mul_nonneg (i0Term_real_nonneg hq m) (pow_nonneg (div_nonneg hq (by positivity)) _))
      _ = _ := by ring

/-- **The terms left out.** When `q = x²/4 < m²`, the sum of the terms after term `m` is at most
`(m/2)·t_m`. -/
theorem besselI0_real_sub_sum_le (x : ℝ) (m : ℕ) (hqm : x ^ 2 / 4 < (m : ℝ) ^ 2) :
    besselI0_real x - ∑ k ∈ Finset.range (m + 1), i0Term_real (x ^ 2 / 4) k ≤
      (m / 2) * i0Term_real (x ^ 2 / 4) m := by
  set q := x ^ 2 / 4 with hqdef
  have hq : 0 ≤ q := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = q / ((m + 1 : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact div_nonneg hq hm1.le
  have hρ1 : ρ < 1 := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hρ, div_lt_one hm1]; push_cast; nlinarith
  have hS := summable_i0Term_real hq
  rw [besselI0_real_eq, ← hS.sum_add_tsum_nat_add (m + 1), add_sub_cancel_left]
  have hT0 := i0Term_real_nonneg hq m
  have hgeo : Summable (fun i : ℕ => i0Term_real q m * ρ ^ (i + 1)) :=
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (i0Term_real q m * ρ)).congr
      (fun i => by ring)
  calc ∑' i, i0Term_real q (i + (m + 1))
      ≤ ∑' i, i0Term_real q m * ρ ^ (i + 1) := by
        refine (hS.comp_injective (add_left_injective (m + 1))).tsum_le_tsum (fun i => ?_) hgeo
        have := i0Term_real_add_le hq m i
        rw [← hρ] at this
        simpa [add_assoc] using this
    _ = i0Term_real q m * (ρ / (1 - ρ)) := by
        rw [show (fun i : ℕ => i0Term_real q m * ρ ^ (i + 1)) =
          fun i => i0Term_real q m * ρ * ρ ^ i from funext fun i => by ring, tsum_mul_left,
          tsum_geometric_of_lt_one hρ0 hρ1]
        ring
    _ ≤ i0Term_real q m * (m / 2) := by
        apply mul_le_mul_of_nonneg_left _ hT0
        rw [div_le_iff₀ (by linarith)]
        have hρle : ρ ≤ (m : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
          rw [hρ]; exact div_le_div_of_nonneg_right hqm.le hm1.le
        rw [le_div_iff₀ hm1] at hρle
        push_cast at hρle ⊢
        have hm0 : (0 : ℝ) ≤ m := by positivity
        nlinarith
    _ = (m / 2) * i0Term_real q m := by ring

/-- **While the terms rise, the sum is at most `(m + 1)` times the last term**: when `m² ≤ q`,
`t_0 + … + t_m ≤ (m + 1)·t_m`. -/
theorem sum_le_of_sq_le {q : ℝ} (hq : 0 ≤ q) (m : ℕ) (hmq : (m : ℝ) ^ 2 ≤ q) :
    ∑ k ∈ Finset.range (m + 1), i0Term_real q k ≤ (m + 1) * i0Term_real q m := by
  have hmono : ∀ j, j ≤ m → i0Term_real q j ≤ i0Term_real q m := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hjm ih =>
      refine le_trans ?_ ih
      rw [i0Term_real_succ]
      have hk : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
      rw [le_div_iff₀ hk]
      have hjq : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ q := by
        refine le_trans ?_ hmq; gcongr; exact_mod_cast hjm
      exact mul_le_mul_of_nonneg_left hjq (i0Term_real_nonneg hq j)
  calc ∑ k ∈ Finset.range (m + 1), i0Term_real q k
      ≤ ∑ _k ∈ Finset.range (m + 1), i0Term_real q m :=
        Finset.sum_le_sum fun k hk => hmono k (by simp at hk; omega)
    _ = (m + 1) * i0Term_real q m := by simp

/-- **Two far-apart terms.** For `0 ≤ q ≤ Q`: `t_(a+n) ≤ t_a·Q^n·(a!)²/((a+n)!)²`. -/
theorem i0Term_real_le_of_ratio {q Q : ℝ} (hq : 0 ≤ q) (hqQ : q ≤ Q) (a n : ℕ) :
    i0Term_real q (a + n) ≤
      i0Term_real q a * (Q ^ n * ((a ! : ℕ) : ℝ) ^ 2 / (((a + n) ! : ℕ) : ℝ) ^ 2) := by
  unfold i0Term_real
  have h1 : (0 : ℝ) < ((a ! : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < (((a + n) ! : ℕ) : ℝ) := by positivity
  rw [pow_add]
  have : q ^ a * q ^ n / (((a + n) ! : ℕ) : ℝ) ^ 2 =
      q ^ a / ((a ! : ℕ) : ℝ) ^ 2 * (q ^ n * ((a ! : ℕ) : ℝ) ^ 2 / (((a + n) ! : ℕ) : ℝ) ^ 2) := by
    field_simp
  rw [this]
  gcongr

/-! ## The rounding-error argument, on real numbers -/

/-- `a` is within a factor `(1 ± u)^n` of `A`: `(1 - u)^n·A ≤ a ≤ (1 + u)^n·A`. -/
def Approx (u a A : ℝ) (n : ℕ) : Prop := (1 - u) ^ n * A ≤ a ∧ a ≤ (1 + u) ^ n * A

theorem approx_refl (u A : ℝ) : Approx u A A 0 := by simp [Approx]

theorem approx_nonneg {u a A : ℝ} {n : ℕ} (hu : u ≤ 1) (hA : 0 ≤ A) (h : Approx u a A n) :
    0 ≤ a :=
  le_trans (mul_nonneg (pow_nonneg (by linarith) n) hA) h.1

/-- A larger `n` is a weaker statement. -/
theorem approx_mono {u a A : ℝ} {n n' : ℕ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hA : 0 ≤ A)
    (hn : n ≤ n') (h : Approx u a A n) : Approx u a A n' := by
  refine ⟨le_trans ?_ h.1, le_trans h.2 ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by linarith) (by linarith) hn) hA
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hn) hA

/-- One rounding of a value `z ≥ 0` with relative error at most `u`. -/
theorem approx_round {u r z : ℝ} (hz : 0 ≤ z) (h : |r - z| ≤ u * |z|) : Approx u r z 1 := by
  rw [abs_of_nonneg hz] at h
  have := abs_le.mp h
  constructor <;> simp <;> linarith [this.1, this.2]

/-- A rounded product: `i + j + 1` factors. -/
theorem approx_mul {u a b A B r : ℝ} {i j : ℕ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (ha : Approx u a A i) (hb : Approx u b B j) (h : |r - a * b| ≤ u * |a * b|) :
    Approx u r (A * B) (i + j + 1) := by
  have ha0 := approx_nonneg hu1 hA ha
  have hb0 := approx_nonneg hu1 hB hb
  have h1 := approx_round (mul_nonneg ha0 hb0) h
  have hl : 0 ≤ 1 - u := by linarith
  refine ⟨?_, ?_⟩
  · calc (1 - u) ^ (i + j + 1) * (A * B) = (1 - u) * (((1 - u) ^ i * A) * ((1 - u) ^ j * B)) := by
          ring
      _ ≤ (1 - u) * (a * b) := by
          apply mul_le_mul_of_nonneg_left _ hl
          exact mul_le_mul ha.1 hb.1 (by positivity) ha0
      _ ≤ r := by simpa using h1.1
  · calc r ≤ (1 + u) * (a * b) := by simpa using h1.2
      _ ≤ (1 + u) * (((1 + u) ^ i * A) * ((1 + u) ^ j * B)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul ha.2 hb.2 hb0 (by positivity)
      _ = (1 + u) ^ (i + j + 1) * (A * B) := by ring

/-- A rounded quotient by an exact `c > 0`: `i + 1` factors. -/
theorem approx_div {u a A c r : ℝ} {i : ℕ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hA : 0 ≤ A) (hc : 0 < c)
    (ha : Approx u a A i) (h : |r - a / c| ≤ u * |a / c|) : Approx u r (A / c) (i + 1) := by
  have ha0 := approx_nonneg hu1 hA ha
  have h1 := approx_round (div_nonneg ha0 hc.le) h
  have hl : 0 ≤ 1 - u := by linarith
  refine ⟨?_, ?_⟩
  · calc (1 - u) ^ (i + 1) * (A / c) = (1 - u) * ((1 - u) ^ i * A / c) := by ring
      _ ≤ (1 - u) * (a / c) := by
          apply mul_le_mul_of_nonneg_left _ hl
          exact div_le_div_of_nonneg_right ha.1 hc.le
      _ ≤ r := by simpa using h1.1
  · calc r ≤ (1 + u) * (a / c) := by simpa using h1.2
      _ ≤ (1 + u) * ((1 + u) ^ i * A / c) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact div_le_div_of_nonneg_right ha.2 hc.le
      _ = (1 + u) ^ (i + 1) * (A / c) := by ring

/-- A rounded sum of two values each within `n - 1` factors: `n` factors. -/
theorem approx_add {u a b A B r : ℝ} {i j n : ℕ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hi : i + 1 ≤ n) (hj : j + 1 ≤ n) (ha : Approx u a A i) (hb : Approx u b B j)
    (h : |r - (a + b)| ≤ u * |a + b|) : Approx u r (A + B) n := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have ha' := approx_mono hu hu1 hA (by omega : i ≤ n) ha
  have hb' := approx_mono hu hu1 hB (by omega : j ≤ n) hb
  have ha0 := approx_nonneg hu1 hA ha
  have hb0 := approx_nonneg hu1 hB hb
  have h1 := approx_round (add_nonneg ha0 hb0) h
  have hl : 0 ≤ 1 - u := by linarith
  refine ⟨?_, ?_⟩
  · calc (1 - u) ^ (n + 1) * (A + B) = (1 - u) * ((1 - u) ^ n * A + (1 - u) ^ n * B) := by ring
      _ ≤ (1 - u) * (a + b) := mul_le_mul_of_nonneg_left (add_le_add ha'.1 hb'.1) hl
      _ ≤ r := by simpa using h1.1
  · calc r ≤ (1 + u) * (a + b) := by simpa using h1.2
      _ ≤ (1 + u) * ((1 + u) ^ n * A + (1 + u) ^ n * B) :=
          mul_le_mul_of_nonneg_left (add_le_add ha'.2 hb'.2) (by linarith)
      _ = (1 + u) ^ (n + 1) * (A + B) := by ring

/-- `(1 + u)^n + (1 - u)^n ≥ 2`, so `1 - (1 - u)^n ≤ (1 + u)^n - 1`. -/
theorem two_le_pow_add_pow {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (n : ℕ) :
    2 ≤ (1 + u) ^ n + (1 - u) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : (1 - u) ^ n ≤ (1 + u) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    rw [pow_succ, pow_succ]
    nlinarith [mul_nonneg hu (sub_nonneg.mpr h)]

/-- `(1 - u)^n ≥ 1 - n·u` (Bernoulli). -/
theorem one_sub_pow_ge {u : ℝ} (hu1 : u ≤ 2) (n : ℕ) : 1 - n * u ≤ (1 - u) ^ n := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith) n
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at this
  exact this

/-- `(1 + u)^n ≤ 1/(1 - n·u)` when `n·u < 1`. -/
theorem one_add_pow_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) (hnu : n * u < 1) :
    (1 + u) ^ n ≤ 1 / (1 - n * u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu1 : u ≤ 1 := by nlinarith
  rw [le_div_iff₀ (by linarith)]
  have h1 := one_sub_pow_ge (by linarith : u ≤ 2) n
  calc (1 + u) ^ n * (1 - n * u) ≤ (1 + u) ^ n * (1 - u) ^ n :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 - u ^ 2) ^ n := by rw [← mul_pow]; ring
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

/-- The error bound: `B(m) = ((1 + u)^(5m) - 1) + (m/2)·tol·(1 + u)^(5m+1)/(1 - u)^(4m)`. -/
noncomputable def i0Bound (u tol : ℝ) (m : ℕ) : ℝ :=
  ((1 + u) ^ (5 * m) - 1) + (m / 2) * tol * (1 + u) ^ (5 * m + 1) / (1 - u) ^ (4 * m)

/-- `B(m) ≥ 5u`. -/
theorem five_mul_le_i0Bound {u tol : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (htol : 0 ≤ tol) (m : ℕ)
    (hm : 1 ≤ m) : 5 * u ≤ i0Bound u tol m := by
  unfold i0Bound
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ u by linarith) (5 * m)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 0 ≤ (m / 2 : ℝ) * tol * (1 + u) ^ (5 * m + 1) / (1 - u) ^ (4 * m) := by
    have : 0 < 1 - u := by linarith
    positivity
  push_cast at h1
  nlinarith

/-- **The stopping test passes only after the peak.** If the computed sum `ŝ` and last term `t̂`
are within `(1 ± u)^(5m)` and `(1 ± u)^(4m)` of the exact ones, the test passed
(`t̂ ≤ c ≤ (1 + u)·tol·ŝ`), the last exact term is positive, and
`tol·(m + 1)·(1 + u)^(5m+1) < (1 - u)^(4m)`, then `q < m²`. -/
theorem lt_sq_of_stop {u tol q s t c : ℝ} {m : ℕ} (hu : 0 ≤ u) (htol : 0 ≤ tol)
    (hq : 0 ≤ q) (hs : Approx u s (∑ k ∈ Finset.range (m + 1), i0Term_real q k) (5 * m))
    (ht : Approx u t (i0Term_real q m) (4 * m)) (hc : c ≤ (1 + u) * tol * s) (hstop : t ≤ c)
    (hT : 0 < i0Term_real q m) (hnum : tol * (m + 1) * (1 + u) ^ (5 * m + 1) < (1 - u) ^ (4 * m)) :
    q < (m : ℝ) ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hS := sum_le_of_sq_le hq m hcon
  have h1 : (1 - u) ^ (4 * m) * i0Term_real q m ≤ (1 + u) * tol *
      ((1 + u) ^ (5 * m) * ((m + 1) * i0Term_real q m)) := by
    calc (1 - u) ^ (4 * m) * i0Term_real q m ≤ t := ht.1
      _ ≤ c := hstop
      _ ≤ (1 + u) * tol * s := hc
      _ ≤ (1 + u) * tol * ((1 + u) ^ (5 * m) * ((m + 1) * i0Term_real q m)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact le_trans hs.2 (mul_le_mul_of_nonneg_left hS (by positivity))
  have h2 : (1 - u) ^ (4 * m) ≤ tol * (m + 1) * (1 + u) ^ (5 * m + 1) := by
    have : (1 + u) * tol * ((1 + u) ^ (5 * m) * ((m + 1) * i0Term_real q m)) =
        (tol * (m + 1) * (1 + u) ^ (5 * m + 1)) * i0Term_real q m := by ring
    rw [this] at h1
    exact le_of_mul_le_mul_right h1 hT
  linarith

/-- **The error bound, from the stopping test.** With `ŝ`, `t̂` and `c` as in `lt_sq_of_stop` and
`q = x²/4 < m²`: `ŝ` is within `i0Bound u tol m · I₀(x)` of `I₀(x)`. -/
theorem abs_sub_besselI0_le {u tol x s t c : ℝ} {m : ℕ} (hu : 0 ≤ u) (hu1 : u < 1)
    (htol : 0 ≤ tol)
    (hs : Approx u s (∑ k ∈ Finset.range (m + 1), i0Term_real (x ^ 2 / 4) k) (5 * m))
    (ht : Approx u t (i0Term_real (x ^ 2 / 4) m) (4 * m)) (hc : c ≤ (1 + u) * tol * s)
    (hstop : t ≤ c) (hqm : x ^ 2 / 4 < (m : ℝ) ^ 2) :
    |s - besselI0_real x| ≤ i0Bound u tol m * besselI0_real x := by
  set q := x ^ 2 / 4 with hqdef
  have hq : 0 ≤ q := by positivity
  set S := ∑ k ∈ Finset.range (m + 1), i0Term_real q k with hSdef
  set I := besselI0_real x with hI
  have hSI : S ≤ I := sum_le_besselI0_real x (m + 1)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => i0Term_real_nonneg hq k
  have hI1 : 1 ≤ I := one_le_besselI0_real x
  have hlo : 0 < (1 - u) ^ (4 * m) := pow_pos (by linarith) _
  have hpow2 := two_le_pow_add_pow hu hu1.le (5 * m)
  have hp1 : 1 ≤ (1 + u) ^ (5 * m) := one_le_pow₀ (by linarith)
  -- The rounding part.
  have hround : |s - S| ≤ ((1 + u) ^ (5 * m) - 1) * S := by
    rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2]
  -- The terms left out.
  have htail := besselI0_real_sub_sum_le x m hqm
  have hTm : i0Term_real q m ≤ tol * (1 + u) ^ (5 * m + 1) / (1 - u) ^ (4 * m) * S := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlo]
    calc i0Term_real q m * (1 - u) ^ (4 * m) = (1 - u) ^ (4 * m) * i0Term_real q m := by ring
      _ ≤ t := ht.1
      _ ≤ c := hstop
      _ ≤ (1 + u) * tol * s := hc
      _ ≤ (1 + u) * tol * ((1 + u) ^ (5 * m) * S) :=
          mul_le_mul_of_nonneg_left hs.2 (by positivity)
      _ = tol * (1 + u) ^ (5 * m + 1) * S := by ring
  have hIS : I - S ≤ (m / 2) * (tol * (1 + u) ^ (5 * m + 1) / (1 - u) ^ (4 * m) * S) :=
    le_trans htail (mul_le_mul_of_nonneg_left hTm (by positivity))
  have hIS0 : 0 ≤ I - S := by linarith
  have hA : 0 ≤ (1 + u) ^ (5 * m) - 1 := by linarith
  have hB : 0 ≤ (m / 2 : ℝ) * tol * (1 + u) ^ (5 * m + 1) / (1 - u) ^ (4 * m) := by positivity
  calc |s - I| = |(s - S) - (I - S)| := by ring_nf
    _ ≤ |s - S| + |I - S| := abs_sub _ _
    _ ≤ ((1 + u) ^ (5 * m) - 1) * S +
          (m / 2) * (tol * (1 + u) ^ (5 * m + 1) / (1 - u) ^ (4 * m) * S) := by
        rw [abs_of_nonneg hIS0]; exact add_le_add hround hIS
    _ = i0Bound u tol m * S := by unfold i0Bound; ring
    _ ≤ i0Bound u tol m * I := mul_le_mul_of_nonneg_left hSI (by unfold i0Bound; linarith)

/-- **When the argument is tiny**: if `|ŝ - 1| ≤ e` and `q = x²/4 ≤ 1/2`, then `ŝ` is within
`e + 2q` of `I₀(x)`. -/
theorem abs_sub_besselI0_le_of_small {x s e : ℝ} (hs : |s - 1| ≤ e) (hq : x ^ 2 / 4 ≤ 1 / 2) :
    |s - besselI0_real x| ≤ e + 2 * (x ^ 2 / 4) := by
  set q := x ^ 2 / 4 with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hI1 := one_le_besselI0_real x
  -- `I₀(x) - 1 ≤ 2q`: each later term is at most `q^k`, and `Σ_{k≥1} q^k = q/(1 - q)`.
  have hle : besselI0_real x - 1 ≤ 2 * q := by
    have hS := summable_i0Term_real hq0
    rw [besselI0_real_eq, ← hS.sum_add_tsum_nat_add 1]
    simp only [Finset.range_one, Finset.sum_singleton, i0Term_real_zero, add_sub_cancel_left]
    have hq1 : q < 1 := by linarith
    have hgeo : Summable (fun i : ℕ => q * q ^ i) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left q
    calc ∑' i, i0Term_real q (i + 1) ≤ ∑' i : ℕ, q * q ^ i := by
          refine (hS.comp_injective (add_left_injective 1)).tsum_le_tsum (fun i => ?_) hgeo
          simp only [i0Term_real]
          rw [← pow_succ']
          apply div_le_self (by positivity)
          have : (1 : ℝ) ≤ ((i + 1) ! : ℕ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
          exact one_le_pow₀ this
      _ = q / (1 - q) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]; ring
      _ ≤ 2 * q := by rw [div_le_iff₀ (by linarith)]; nlinarith
  calc |s - besselI0_real x| = |(s - 1) - (besselI0_real x - 1)| := by ring_nf
    _ ≤ |s - 1| + |besselI0_real x - 1| := abs_sub _ _
    _ ≤ e + 2 * q := by
        rw [abs_of_nonneg (show 0 ≤ besselI0_real x - 1 by linarith)]; exact add_le_add hs hle

/-- `B(m)` grows with `m`. -/
theorem i0Bound_mono {u tol : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) (htol : 0 ≤ tol) {m M : ℕ}
    (hm : m ≤ M) : i0Bound u tol m ≤ i0Bound u tol M := by
  unfold i0Bound
  have h1 : (1 : ℝ) ≤ 1 + u := by linarith
  have hl0 : 0 < 1 - u := by linarith
  have hl1 : 1 - u ≤ 1 := by linarith
  have hmM : (m : ℝ) ≤ M := by exact_mod_cast hm
  have hA : (1 + u) ^ (5 * m) ≤ (1 + u) ^ (5 * M) := pow_le_pow_right₀ h1 (by omega)
  have hB : (1 + u) ^ (5 * m + 1) ≤ (1 + u) ^ (5 * M + 1) := pow_le_pow_right₀ h1 (by omega)
  have hC : (1 - u) ^ (4 * M) ≤ (1 - u) ^ (4 * m) :=
    pow_le_pow_of_le_one hl0.le hl1 (by omega)
  have hC0 : 0 < (1 - u) ^ (4 * M) := pow_pos hl0 _
  gcongr

/-- `B(M)` in a form `norm_num` can evaluate: at most
`5Mu/(1 - 5Mu) + (M/2)·tol/((1 - (5M+1)u)·(1 - 4Mu))` when `(5M + 1)·u < 1`. -/
theorem i0Bound_le {u tol : ℝ} (hu : 0 ≤ u) (htol : 0 ≤ tol) (M : ℕ)
    (hMu : (5 * M + 1) * u < 1) :
    i0Bound u tol M ≤ 5 * M * u / (1 - 5 * M * u) +
      (M / 2) * tol / ((1 - (5 * M + 1) * u) * (1 - 4 * M * u)) := by
  unfold i0Bound
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hu1 : u ≤ 1 := by nlinarith
  have hu1' : u < 1 := by nlinarith
  have h5 : ((5 * M : ℕ) : ℝ) * u < 1 := by push_cast; nlinarith
  have h51 : ((5 * M + 1 : ℕ) : ℝ) * u < 1 := by push_cast; linarith
  have h4 : 0 < 1 - 4 * (M : ℝ) * u := by nlinarith
  have hA := one_add_pow_le hu (5 * M) h5
  have hB := one_add_pow_le hu (5 * M + 1) h51
  have hC := one_sub_pow_ge (by linarith : u ≤ 2) (4 * M)
  push_cast at hA hB hC
  have hd5 : 0 < 1 - 5 * (M : ℝ) * u := by nlinarith
  have hd51 : 0 < 1 - (5 * (M : ℝ) + 1) * u := by linarith
  have e1 : 1 / (1 - 5 * (M : ℝ) * u) - 1 = 5 * M * u / (1 - 5 * M * u) := by
    field_simp; ring
  apply add_le_add
  · rw [← e1]; linarith
  · have hlo : 0 < (1 - u) ^ (4 * M) := pow_pos (by linarith) _
    rw [div_le_div_iff₀ hlo (by positivity)]
    have hp : 0 ≤ (1 + u) ^ (5 * M + 1) := by positivity
    calc (M / 2 : ℝ) * tol * (1 + u) ^ (5 * M + 1) * ((1 - (5 * M + 1) * u) * (1 - 4 * M * u))
        ≤ (M / 2 : ℝ) * tol * (1 / (1 - (5 * M + 1) * u)) *
            ((1 - (5 * M + 1) * u) * (1 - 4 * M * u)) := by
          gcongr
      _ = (M / 2 : ℝ) * tol * (1 - 4 * M * u) := by
          have := hd51.ne'
          rw [show (M / 2 : ℝ) * tol * (1 / (1 - (5 * M + 1) * u)) *
              ((1 - (5 * M + 1) * u) * (1 - 4 * M * u)) = (M / 2 : ℝ) * tol * (1 - 4 * M * u) *
              ((1 - (5 * M + 1) * u) / (1 - (5 * M + 1) * u)) by ring, div_self this, mul_one]
      _ ≤ (M / 2 : ℝ) * tol * (1 - u) ^ (4 * M) := by gcongr
    -- (an unused goal form is closed above)

/-! ## Values and comparisons of binary64 and binary32 numbers -/

/-- The real value of a positive finite binary64 number read from its unpacked form. -/
theorem real_f64_of_unpack {d : Float} {m : ℕ} {e : ℤ} {h : 0 < m}
    (hu : d.toModel.unpack = .finite .positive m e h) : real_f64 d = (m : ℝ) * 2 ^ e := by
  rw [real_f64_eq_unpack, hu, unpackedToReal_finite_pos]

/-- **The code's test, on values at least 0.** For finite binary64 numbers of value at least 0,
the IEEE comparison `a ≤ b` holds exactly when the value of `a` is at most that of `b`. -/
theorem le_iff_real_f64 (a b : Float) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (ha0 : 0 ≤ real_f64 a) (hb0 : 0 ≤ real_f64 b) : a ≤ b ↔ real_f64 a ≤ real_f64 b := by
  have hca := unpack_canonical Float.Model.Format.binary64 a.toModel.toBits.toBitVec ha
  have hcb := unpack_canonical Float.Model.Format.binary64 b.toModel.toBits.toBitVec hb
  rw [real_f64_eq_unpack] at ha0 hb0 ⊢
  rw [real_f64_eq_unpack]
  show decide (a.toModel.unpack.le b.toModel.unpack = true) = true ↔ _
  rw [decide_eq_true_iff]
  exact unpacked_le_iff _ _ _ _ hca hcb ha0 hb0

/-- For finite binary64 numbers, of either sign, the IEEE comparison `a < b` holds exactly when the
value of `a` is below that of `b`. -/
theorem lt_iff_real_f64 (a b : Float) (ha : a.isFinite = true) (hb : b.isFinite = true) :
    a < b ↔ real_f64 a < real_f64 b := by
  have hca := unpack_canonical Float.Model.Format.binary64 a.toModel.toBits.toBitVec ha
  have hcb := unpack_canonical Float.Model.Format.binary64 b.toModel.toBits.toBitVec hb
  rw [real_f64_eq_unpack, real_f64_eq_unpack]
  show decide (a.toModel.unpack.lt b.toModel.unpack = true) = true ↔ _
  rw [decide_eq_true_iff]
  exact unpacked_lt_iff _ _ _ _ hca hcb

/-- The real value of a positive finite binary32 number read from its unpacked form. -/
theorem real_f32_of_unpack {d : Float32} {m : ℕ} {e : ℤ} {h : 0 < m}
    (hu : d.toModel.unpack = .finite .positive m e h) : real_f32 d = (m : ℝ) * 2 ^ e := by
  rw [real_f32_eq_unpack, hu, unpackedToReal_finite_pos]

/-- **The code's test, on values at least 0.** For finite binary32 numbers of value at least 0,
the IEEE comparison `a ≤ b` holds exactly when the value of `a` is at most that of `b`. -/
theorem le_iff_real_f32 (a b : Float32) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (ha0 : 0 ≤ real_f32 a) (hb0 : 0 ≤ real_f32 b) : a ≤ b ↔ real_f32 a ≤ real_f32 b := by
  have hca := unpack_canonical Float.Model.Format.binary32 a.toModel.toBits.toBitVec ha
  have hcb := unpack_canonical Float.Model.Format.binary32 b.toModel.toBits.toBitVec hb
  rw [real_f32_eq_unpack] at ha0 hb0 ⊢
  rw [real_f32_eq_unpack]
  show decide (a.toModel.unpack.le b.toModel.unpack = true) = true ↔ _
  rw [decide_eq_true_iff]
  exact unpacked_le_iff _ _ _ _ hca hcb ha0 hb0

/-- For finite binary32 numbers, of either sign, the IEEE comparison `a < b` holds exactly when the
value of `a` is below that of `b`. -/
theorem lt_iff_real_f32 (a b : Float32) (ha : a.isFinite = true) (hb : b.isFinite = true) :
    a < b ↔ real_f32 a < real_f32 b := by
  have hca := unpack_canonical Float.Model.Format.binary32 a.toModel.toBits.toBitVec ha
  have hcb := unpack_canonical Float.Model.Format.binary32 b.toModel.toBits.toBitVec hb
  rw [real_f32_eq_unpack, real_f32_eq_unpack]
  show decide (a.toModel.unpack.lt b.toModel.unpack = true) = true ↔ _
  rw [decide_eq_true_iff]
  exact unpacked_lt_iff _ _ _ _ hca hcb

end conjure_dsp_lib.special

end
