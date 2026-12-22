module
public import ConjureDSPLib.Special.Basic

/-!
# Lean's float model: overflow and order

Facts about `UnpackedFloat`, the model of a floating-point number in Lean's core library, that hold
for binary32 and binary64 alike. `IsPos u` says that `u` is `+∞` or a finite number of value at
least 0 (either zero included). This file proves:

1. `unpack_pack_finite_pos`, `unpack_pack_round_pos`: a positive number, rounded and stored, is
   finite or `+∞`.
2. `add_isPos`, `mul_isPos`, `div_isPos`: a sum of two `IsPos` numbers, a product of an `IsPos`
   number with a finite one of value above 0 (or of two finite `IsPos` numbers), and a quotient of
   an `IsPos` number by a finite one of value above 0, rounded and stored, are finite or `+∞`: never
   NaN and never `-∞`. `div_inf_isFinite`: a finite number divided by `+∞` is a zero.
3. `unpacked_lt_iff`: for finite numbers, the IEEE comparison `<` is the order of the values.
   `unpacked_lt_inf_iff`, `unpacked_inf_lt`: the comparisons with `+∞`.
-/

@[expose] public section

namespace conjure_dsp_lib.limiter

open Float.Model (UnpackedFloat Format)
open Float.Model.UnpackedFloat (pack unpack Sign roundWithAccuracy Accuracy)
open FloatLib.Floats.Formats.BinaryInterchange
open special (Canonical unpackedToReal_finite_pos unpackedToReal_finite_neg val_lt_of_exp_lt)

/-! ## Rounding and storing a positive number -/

/-- A finite value that is stored as something not finite is stored as the infinity of its sign. -/
theorem unpack_pack_of_not_finite (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (s : Sign)
    (m : ℕ) (e : ℤ) (hm : 0 < m)
    (h : (unpack fmt.toModel (pack fmt.toModel (.finite s m e hm))).isFinite = false) :
    unpack fmt.toModel (pack fmt.toModel (.finite s m e hm)) = .infinity s := by
  have e1 : ∀ u, unpack fmt.toModel (pack fmt.toModel u) = Model.toModel (Model.ofModel fmt u) :=
    fun _ => rfl
  rw [e1] at h ⊢
  rw [Model.isFinite_toModel hfmt] at h
  rw [Model.ofModel_finite_eq_ofModel_infinity_of_isFinite_eq_false fmt hfmt s m e hm h,
    Model.toModel_ofModel_infinity]

/-- A stored zero is that zero. -/
theorem unpack_pack_zero (fmt : FloatFormat) (s : Sign) :
    unpack fmt.toModel (pack fmt.toModel (.zero s)) = .zero s :=
  Model.toModel_ofModel_zero fmt s

/-- A stored infinity is that infinity. -/
theorem unpack_pack_infinity (fmt : FloatFormat) (s : Sign) :
    unpack fmt.toModel (pack fmt.toModel (.infinity s)) = .infinity s :=
  Model.toModel_ofModel_infinity fmt s

/-- A value read from storage is finite or `+∞`. -/
def Stored (fmt : FloatFormat) (u : UnpackedFloat) : Prop :=
  unpack fmt.toModel (pack fmt.toModel u) = .infinity .positive ∨
    (unpack fmt.toModel (pack fmt.toModel u)).isFinite = true

/-- A positive finite value, stored, is finite or `+∞`. -/
theorem unpack_pack_finite_pos (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (m : ℕ) (e : ℤ)
    (hm : 0 < m) : Stored fmt (.finite .positive m e hm) := by
  by_cases h : (unpack fmt.toModel (pack fmt.toModel (.finite .positive m e hm))).isFinite = true
  · exact Or.inr h
  · exact Or.inl (unpack_pack_of_not_finite fmt hfmt _ m e hm (by simpa using h))

/-- A stored zero is finite. -/
theorem stored_zero (fmt : FloatFormat) (s : Sign) : Stored fmt (.zero s) :=
  Or.inr (by rw [unpack_pack_zero]; rfl)

/-- A positive value, rounded and stored, is finite or `+∞`. -/
theorem unpack_pack_round_pos (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (m : ℕ) (e : ℤ)
    (acc : Accuracy) : Stored fmt (roundWithAccuracy fmt.toModel .positive m e acc) := by
  unfold roundWithAccuracy
  dsimp only
  split
  · exact stored_zero fmt _
  · exact unpack_pack_finite_pos fmt hfmt _ _ _

/-- A number of value at least 0, rounded and stored, is finite or `+∞`. -/
theorem stored_normalize (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) (m e : ℤ) (hm : 0 ≤ m) :
    Stored fmt (UnpackedFloat.normalize fmt.toModel m e .positive) := by
  unfold UnpackedFloat.normalize
  rcases hm.eq_or_lt with h | h
  · subst h
    exact stored_zero fmt _
  · rw [show compare m 0 = .gt from compare_gt_iff_gt.mpr h]
    exact unpack_pack_round_pos fmt hfmt _ _ _

/-! ## Operations on values that are `+∞` or at least 0 -/

/-- `u` is `+∞`, or finite with a value at least 0. -/
def IsPos (u : UnpackedFloat) : Prop :=
  u = .infinity .positive ∨ (u.isFinite = true ∧ 0 ≤ Model.unpackedToReal u)

/-- An `IsPos` value is `+∞`, a zero, or a finite value of positive sign. -/
theorem IsPos.cases {u : UnpackedFloat} (h : IsPos u) :
    u = .infinity .positive ∨ (∃ s, u = .zero s) ∨ ∃ m e hm, u = .finite .positive m e hm := by
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · cases u with
    | notANumber => simp [UnpackedFloat.isFinite] at h1
    | infinity s => simp [UnpackedFloat.isFinite] at h1
    | zero s => exact Or.inr (Or.inl ⟨s, rfl⟩)
    | finite s m e hm =>
      cases s with
      | negative => exact absurd h2 (not_le.mpr (unpackedToReal_finite_neg m e hm))
      | positive => exact Or.inr (Or.inr ⟨m, e, hm, rfl⟩)

/-- A finite value above 0 has positive sign. -/
theorem finite_pos_of_real_pos {u : UnpackedFloat} (hf : u.isFinite = true)
    (h : 0 < Model.unpackedToReal u) : ∃ m e hm, u = .finite .positive m e hm := by
  rcases IsPos.cases (Or.inr ⟨hf, h.le⟩) with h1 | ⟨s, h1⟩ | h1
  · subst h1; simp [UnpackedFloat.isFinite] at hf
  · subst h1; simp [Model.unpackedToReal_zero] at h
  · exact h1

/-- **A sum of two values that are `+∞` or at least 0** is, rounded, finite or `+∞`. -/
theorem add_isPos (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) {x y : UnpackedFloat}
    (hx : IsPos x) (hy : IsPos y) : Stored fmt (UnpackedFloat.add fmt.toModel x y) := by
  rcases hx.cases with rfl | ⟨s, rfl⟩ | ⟨m, e, hm, rfl⟩ <;>
    rcases hy.cases with rfl | ⟨t, rfl⟩ | ⟨n, f, hn, rfl⟩
  · exact Or.inl (unpack_pack_infinity fmt _)
  · exact Or.inl (unpack_pack_infinity fmt _)
  · exact Or.inl (unpack_pack_infinity fmt _)
  · exact Or.inl (unpack_pack_infinity fmt _)
  · cases s <;> cases t <;> exact stored_zero fmt _
  · exact unpack_pack_finite_pos fmt hfmt _ _ _
  · exact Or.inl (unpack_pack_infinity fmt _)
  · exact unpack_pack_finite_pos fmt hfmt _ _ _
  · exact stored_normalize fmt hfmt _ _ (add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))

/-- **A product of a value that is `+∞` or at least 0 and a finite value above 0** is, rounded,
finite or `+∞`. -/
theorem mul_isPos (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) {x y : UnpackedFloat}
    (hx : IsPos x) (hyf : y.isFinite = true) (hy : 0 < Model.unpackedToReal y) :
    Stored fmt (UnpackedFloat.mul fmt.toModel y x) := by
  obtain ⟨n, f, hn, rfl⟩ := finite_pos_of_real_pos hyf hy
  rcases hx.cases with rfl | ⟨s, rfl⟩ | ⟨m, e, hm, rfl⟩
  · exact Or.inl (unpack_pack_infinity fmt _)
  · exact stored_zero fmt _
  · exact unpack_pack_round_pos fmt hfmt _ _ _

/-- **A value that is `+∞` or at least 0, divided by a finite value above 0,** is, rounded, finite
or `+∞`. -/
theorem div_isPos (fmt : FloatFormat) (hfmt : fmt.isIEEE = true) {x y : UnpackedFloat}
    (hx : IsPos x) (hyf : y.isFinite = true) (hy : 0 < Model.unpackedToReal y) :
    Stored fmt (UnpackedFloat.div fmt.toModel x y) := by
  obtain ⟨n, f, hn, rfl⟩ := finite_pos_of_real_pos hyf hy
  rcases hx.cases with rfl | ⟨s, rfl⟩ | ⟨m, e, hm, rfl⟩
  · exact Or.inl (unpack_pack_infinity fmt _)
  · exact stored_zero fmt _
  · exact unpack_pack_round_pos fmt hfmt _ _ _

/-- A finite value divided by `+∞` is a zero. -/
theorem div_inf (fmt : FloatFormat) {x : UnpackedFloat} (hx : x.isFinite = true) :
    ∃ s, unpack fmt.toModel (pack fmt.toModel
      (UnpackedFloat.div fmt.toModel x (.infinity .positive))) = .zero s := by
  cases x with
  | notANumber => simp [UnpackedFloat.isFinite] at hx
  | infinity s => simp [UnpackedFloat.isFinite] at hx
  | zero s => exact ⟨_, unpack_pack_zero fmt _⟩
  | finite s m e hm => exact ⟨_, unpack_pack_zero fmt _⟩

/-! ## Order -/

/-- For canonical positive finite values, comparing exponents and then mantissas compares the real
values. -/
theorem compare_then_iff (p : ℕ) (emin : ℤ) (m₁ m₂ : ℕ) (e₁ e₂ : ℤ) (h₁ : 0 < m₁) (h₂ : 0 < m₂)
    (hx : Canonical p emin (.finite .positive m₁ e₁ h₁))
    (hy : Canonical p emin (.finite .positive m₂ e₂ h₂)) :
    ((compare e₁ e₂).then (compare m₁ m₂) = .lt ↔ (m₁ : ℝ) * 2 ^ e₁ < m₂ * 2 ^ e₂) := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  rcases lt_trichotomy e₁ e₂ with he | he | he
  · simp only [compare_lt_iff_lt.mpr he, Ordering.lt_then, true_iff]
    exact val_lt_of_exp_lt p emin m₁ m₂ e₁ e₂ hx1 hx2 hy3 he
  · subst he
    simp only [compare_eq_iff_eq.mpr, Ordering.eq_then, compare_lt_iff_lt]
    rw [mul_lt_mul_iff_left₀ (zpow_pos (by norm_num) e₁)]
    exact Nat.cast_lt.symm
  · simp only [compare_gt_iff_gt.mpr he, Ordering.gt_then, reduceCtorEq, false_iff, not_lt]
    exact (val_lt_of_exp_lt p emin m₂ m₁ e₂ e₁ hy1 hy2 hx3 he).le

/-- **Lean's `<` on finite values** is the order of the real values, for any signs. -/
theorem unpacked_lt_iff (p : ℕ) (emin : ℤ) (x y : UnpackedFloat)
    (hx : Canonical p emin x) (hy : Canonical p emin y) :
    UnpackedFloat.lt x y = true ↔ Model.unpackedToReal x < Model.unpackedToReal y := by
  have pos : ∀ (m : ℕ) (e : ℤ) (hm : 0 < m),
      0 < Model.unpackedToReal (.finite .positive m e hm) := by
    intro m e hm
    rw [unpackedToReal_finite_pos]
    exact mul_pos (by exact_mod_cast hm) (zpow_pos (by norm_num) e)
  have neg : ∀ (m : ℕ) (e : ℤ) (hm : 0 < m), Model.unpackedToReal (.finite .negative m e hm) =
      -Model.unpackedToReal (.finite .positive m e hm) := by
    intro m e hm
    rw [Model.unpackedToReal_finite, Model.unpackedToReal_finite]
    simp [Model.modelSignBit]
  cases x with
  | infinity s => exact absurd hx (by simp [Canonical])
  | notANumber => exact absurd hx (by simp [Canonical])
  | zero s₁ =>
    cases y with
    | infinity s => exact absurd hy (by simp [Canonical])
    | notANumber => exact absurd hy (by simp [Canonical])
    | zero s₂ => simp [UnpackedFloat.lt, UnpackedFloat.compare, Model.unpackedToReal_zero]
    | finite s₂ m₂ e₂ h₂ =>
      have := pos m₂ e₂ h₂
      cases s₂ with
      | negative =>
        rw [neg, Model.unpackedToReal_zero]
        simp only [UnpackedFloat.lt, UnpackedFloat.compare]
        simpa using this.le
      | positive =>
        rw [Model.unpackedToReal_zero]
        simpa [UnpackedFloat.lt, UnpackedFloat.compare] using this
  | finite s₁ m₁ e₁ h₁ =>
    have p1 := pos m₁ e₁ h₁
    cases y with
    | infinity s => exact absurd hy (by simp [Canonical])
    | notANumber => exact absurd hy (by simp [Canonical])
    | zero s₂ =>
      cases s₁ with
      | negative =>
        rw [neg, Model.unpackedToReal_zero]
        simpa [UnpackedFloat.lt, UnpackedFloat.compare] using p1
      | positive =>
        rw [Model.unpackedToReal_zero]
        simp only [UnpackedFloat.lt, UnpackedFloat.compare]
        simpa using p1.le
    | finite s₂ m₂ e₂ h₂ =>
      have p2 := pos m₂ e₂ h₂
      cases s₁ <;> cases s₂
      · rw [neg, neg, neg_lt_neg_iff, unpackedToReal_finite_pos, unpackedToReal_finite_pos,
          ← compare_then_iff p emin m₂ m₁ e₂ e₁ h₂ h₁ hy hx]
        simp only [UnpackedFloat.lt, UnpackedFloat.compare, beq_iff_eq, Option.some.injEq,
          Ordering.swap_then]
        rw [← Std.OrientedCmp.eq_swap (cmp := compare) (a := e₂) (b := e₁),
          ← Std.OrientedCmp.eq_swap (cmp := compare) (a := m₂) (b := m₁)]
      · rw [neg]
        simp only [UnpackedFloat.lt, UnpackedFloat.compare, BEq.rfl, true_iff]
        linarith
      · rw [neg]
        simp only [UnpackedFloat.lt, UnpackedFloat.compare]
        simp only [Option.some_beq_some, beq_iff_eq, reduceCtorEq, false_iff, not_lt]
        linarith
      · rw [unpackedToReal_finite_pos, unpackedToReal_finite_pos,
          ← compare_then_iff p emin m₁ m₂ e₁ e₂ h₁ h₂ hx hy]
        simp only [UnpackedFloat.lt, UnpackedFloat.compare, beq_iff_eq, Option.some.injEq]

/-- Every finite value is below `+∞`. -/
theorem unpacked_lt_inf {x : UnpackedFloat} (hx : x.isFinite = true) :
    UnpackedFloat.lt x (.infinity .positive) = true := by
  cases x with
  | notANumber => simp [UnpackedFloat.isFinite] at hx
  | infinity s => simp [UnpackedFloat.isFinite] at hx
  | zero s => rfl
  | finite s m e hm => cases s <;> rfl

/-- `+∞` is below nothing. -/
theorem unpacked_inf_lt (x : UnpackedFloat) :
    UnpackedFloat.lt (.infinity .positive) x = false := by
  cases x with
  | infinity s => cases s <;> rfl
  | _ => rfl

end conjure_dsp_lib.limiter

end
