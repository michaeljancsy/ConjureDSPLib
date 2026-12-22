module

public import ConjureDSPLib.Special.Basic

/-!
# The output stage: facts shared by both precisions

1. Lean's float model: `unpacked_le_iff_real` and `unpacked_lt_iff_real` (for finite values or
   zeros of any sign, in canonical form, the IEEE comparisons `≤` and `<` are those of their real
   values).
2. Lists: `scaled w n xs` (the first `n` elements multiplied by `w 0`, `w 1`, …, the rest
   unchanged), one more element (`scaled_set`), reading the next one (`getElem_scaled`), and two
   blocks joined (`scaled_append`).
-/

@[expose] public section

namespace conjure_dsp_lib.output_stage

open Float.Model (UnpackedFloat)
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.special (Canonical unpacked_le_iff unpackedToReal_finite_pos
  unpackedToReal_finite_neg)

/-! ## Lean's float model -/

/-- The real value of a finite value of negative sign is minus that of the same mantissa and
exponent with positive sign. -/
theorem unpackedToReal_finite_negative (m : ℕ) (e : ℤ) (hm : 0 < m) :
    Model.unpackedToReal (.finite .negative m e hm) =
      -Model.unpackedToReal (.finite .positive m e hm) := by
  rw [Model.unpackedToReal_finite, Model.unpackedToReal_finite]
  simp [Model.modelSignBit]

/-- Comparing two finite values of negative sign compares the positive ones the other way round. -/
theorem unpacked_le_negative (m₁ m₂ : ℕ) (e₁ e₂ : ℤ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    UnpackedFloat.le (.finite .negative m₁ e₁ h₁) (.finite .negative m₂ e₂ h₂) =
      UnpackedFloat.le (.finite .positive m₂ e₂ h₂) (.finite .positive m₁ e₁ h₁) := by
  simp only [UnpackedFloat.le, UnpackedFloat.compare, Option.any_some, Ordering.swap_then]
  rw [← Std.OrientedCmp.eq_swap (cmp := compare) (a := e₂) (b := e₁),
    ← Std.OrientedCmp.eq_swap (cmp := compare) (a := m₂) (b := m₁)]

/-- **Lean's `≤` on finite values.** For two canonical values (finite or zero) of any sign, the
IEEE comparison holds exactly when the first real value is at most the second. -/
theorem unpacked_le_iff_real (p : ℕ) (emin : ℤ) (x y : UnpackedFloat)
    (hx : Canonical p emin x) (hy : Canonical p emin y) :
    UnpackedFloat.le x y = true ↔ Model.unpackedToReal x ≤ Model.unpackedToReal y := by
  have hpos : ∀ (m : ℕ) (e : ℤ) (hm : 0 < m),
      0 < Model.unpackedToReal (.finite .positive m e hm) := fun m e hm => by
    rw [unpackedToReal_finite_pos]
    exact mul_pos (by exact_mod_cast hm) (zpow_pos (by norm_num) e)
  by_cases hx0 : 0 ≤ Model.unpackedToReal x
  · by_cases hy0 : 0 ≤ Model.unpackedToReal y
    · exact unpacked_le_iff p emin x y hx hy hx0 hy0
    · refine iff_of_false ?_ (by linarith)
      cases y with
      | infinity s => exact absurd hy (by simp [Canonical])
      | notANumber => exact absurd hy (by simp [Canonical])
      | zero s => exact absurd (by rw [Model.unpackedToReal_zero]) hy0
      | finite s₂ m₂ e₂ h₂ =>
        cases s₂ with
        | positive => exact absurd (hpos m₂ e₂ h₂).le hy0
        | negative =>
          cases x with
          | infinity s => exact absurd hx (by simp [Canonical])
          | notANumber => exact absurd hx (by simp [Canonical])
          | zero s => simp [UnpackedFloat.le, UnpackedFloat.compare]
          | finite s₁ m₁ e₁ h₁ =>
            cases s₁ with
            | negative => exact absurd hx0 (not_le.mpr (unpackedToReal_finite_neg m₁ e₁ h₁))
            | positive => simp [UnpackedFloat.le, UnpackedFloat.compare]
  · cases x with
    | infinity s => exact absurd hx (by simp [Canonical])
    | notANumber => exact absurd hx (by simp [Canonical])
    | zero s => exact absurd (by rw [Model.unpackedToReal_zero]) hx0
    | finite s₁ m₁ e₁ h₁ =>
      cases s₁ with
      | positive => exact absurd (hpos m₁ e₁ h₁).le hx0
      | negative =>
        cases y with
        | infinity s => exact absurd hy (by simp [Canonical])
        | notANumber => exact absurd hy (by simp [Canonical])
        | zero s =>
          refine iff_of_true (by simp [UnpackedFloat.le, UnpackedFloat.compare]) ?_
          rw [Model.unpackedToReal_zero]; linarith
        | finite s₂ m₂ e₂ h₂ =>
          cases s₂ with
          | positive =>
            exact iff_of_true (by simp [UnpackedFloat.le, UnpackedFloat.compare])
              (by linarith [hpos m₂ e₂ h₂])
          | negative =>
            rw [unpacked_le_negative, unpackedToReal_finite_negative,
              unpackedToReal_finite_negative, neg_le_neg_iff]
            exact unpacked_le_iff p emin _ _ hy hx (hpos m₂ e₂ h₂).le (hpos m₁ e₁ h₁).le

/-- For canonical values, `x < y` is the negation of `y ≤ x`. -/
theorem unpacked_lt_eq_not_le (p : ℕ) (emin : ℤ) (x y : UnpackedFloat)
    (hx : Canonical p emin x) (hy : Canonical p emin y) :
    UnpackedFloat.lt x y = !UnpackedFloat.le y x := by
  have key : ∀ (e₁ e₂ : ℤ) (m₁ m₂ : ℕ), ((compare e₂ e₁).then (compare m₂ m₁)) =
      ((compare e₁ e₂).then (compare m₁ m₂)).swap := by
    intro e₁ e₂ m₁ m₂
    rw [Ordering.swap_then, ← Std.OrientedCmp.eq_swap (cmp := compare) (a := e₂) (b := e₁),
      ← Std.OrientedCmp.eq_swap (cmp := compare) (a := m₂) (b := m₁)]
  cases x with
  | infinity s => exact absurd hx (by simp [Canonical])
  | notANumber => exact absurd hx (by simp [Canonical])
  | zero s₁ =>
    cases y with
    | infinity s => exact absurd hy (by simp [Canonical])
    | notANumber => exact absurd hy (by simp [Canonical])
    | zero s₂ => rfl
    | finite s₂ m₂ e₂ h₂ => cases s₂ <;> rfl
  | finite s₁ m₁ e₁ h₁ =>
    cases y with
    | infinity s => exact absurd hy (by simp [Canonical])
    | notANumber => exact absurd hy (by simp [Canonical])
    | zero s₂ => cases s₁ <;> rfl
    | finite s₂ m₂ e₂ h₂ =>
      cases s₁ <;> cases s₂ <;>
        simp only [UnpackedFloat.lt, UnpackedFloat.le, UnpackedFloat.compare, Option.any_some]
      · rw [key e₁ e₂ m₁ m₂]
        cases (compare e₁ e₂).then (compare m₁ m₂) <;> rfl
      · rfl
      · rfl
      · rw [key e₁ e₂ m₁ m₂]
        cases (compare e₁ e₂).then (compare m₁ m₂) <;> rfl

/-- **Lean's `<` on finite values**, the same as `unpacked_le_iff_real`. -/
theorem unpacked_lt_iff_real (p : ℕ) (emin : ℤ) (x y : UnpackedFloat)
    (hx : Canonical p emin x) (hy : Canonical p emin y) :
    UnpackedFloat.lt x y = true ↔ Model.unpackedToReal x < Model.unpackedToReal y := by
  rw [unpacked_lt_eq_not_le p emin x y hx hy, Bool.not_eq_true', ← Bool.not_eq_true,
    unpacked_le_iff_real p emin y x hy hx, not_le]

/-! ## Lists -/

/-- The first `n` elements of `xs` multiplied by `w 0`, `w 1`, …, and the rest unchanged. -/
def scaled {α : Type} [Mul α] (w : ℕ → α) (n : ℕ) (xs : List α) : List α :=
  xs.mapIdx fun j x => if j < n then w j * x else x

@[simp] theorem length_scaled {α : Type} [Mul α] (w : ℕ → α) (n : ℕ) (xs : List α) :
    (scaled w n xs).length = xs.length := by simp [scaled]

/-- With nothing scaled, the list is unchanged. -/
theorem scaled_zero {α : Type} [Mul α] (w : ℕ → α) (xs : List α) : scaled w 0 xs = xs :=
  List.ext_getElem (by simp) (by simp [scaled])

/-- An element not scaled yet is the original one. -/
theorem getElem_scaled {α : Type} [Mul α] (w : ℕ → α) (n : ℕ) (xs : List α)
    (h : n < (scaled w n xs).length) :
    (scaled w n xs)[n] = xs[n]'(by simpa using h) := by simp [scaled]

/-- Scaling element `n` too. -/
theorem scaled_set {α : Type} [Mul α] (w : ℕ → α) (n : ℕ) (xs : List α) (h : n < xs.length) :
    (scaled w n xs).set n (w n * xs[n]) = scaled w (n + 1) xs := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  by_cases hj : j = n
  · subst hj; simp [scaled]
  · rw [List.getElem_set_ne (Ne.symm hj)]
    simp only [scaled, List.getElem_mapIdx]
    have : j < n + 1 ↔ j < n := by omega
    simp only [this]

/-- Two blocks joined: the first scaled in full, the second with the factors that follow. -/
theorem scaled_append {α : Type} [Mul α] (w : ℕ → α) (n : ℕ) (xs ys : List α) :
    scaled w (xs.length + n) (xs ++ ys) =
      scaled w xs.length xs ++ scaled (fun j => w (xs.length + j)) n ys := by
  unfold scaled
  rw [List.mapIdx_append]
  congr 1
  · apply List.ext_getElem (by simp)
    intro j h1 h2
    have hj : j < xs.length := by simpa using h1
    simp [hj, show j < xs.length + n by omega]
  · apply List.ext_getElem (by simp)
    intro j h1 h2
    simp [Nat.add_comm j]

end conjure_dsp_lib.output_stage

end
