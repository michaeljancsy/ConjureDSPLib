module

public import ConjureDSPLib.Complex.Basic

/-!
# The Jacobi elliptic functions: facts shared by both precisions

1. Lean's float model, for every value (NaN, infinities and both zeros included): a product with one
   factor negated is the product negated (`unpacked_mul_neg`), a sum of two negated values is the
   sum negated, or both sums are `+0` (`unpacked_add_neg_neg`), and packing a negated value is
   negating the packed one (`unpack_pack_neg`).
2. On real numbers, the formula the code uses for `dn` (`jacobi_dn_sq_real`).
-/

@[expose] public section

namespace conjure_dsp_lib.special

open Float.Model (UnpackedFloat)
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## Lean's float model -/

/-- Multiplying by a negated sign negates the product's sign. -/
theorem sign_mul_neg (a b : UnpackedFloat.Sign) : a * (-b) = -(a * b) := by
  cases a <;> cases b <;> rfl

/-- Rounding with the sign negated gives the negated result. -/
theorem unpacked_roundWithAccuracy_neg (spec : Float.Model.Format) (s : UnpackedFloat.Sign)
    (m : ℕ) (e : ℤ) (acc : UnpackedFloat.Accuracy) :
    UnpackedFloat.roundWithAccuracy spec (-s) m e acc =
      (UnpackedFloat.roundWithAccuracy spec s m e acc).neg := by
  unfold UnpackedFloat.roundWithAccuracy
  dsimp only
  split_ifs <;> rfl

/-- Multiplying by a negated value in Lean's unpacked float model negates the product, for every
pair of values. -/
theorem unpacked_mul_neg (spec : Float.Model.Format) (x y : UnpackedFloat) :
    UnpackedFloat.mul spec x y.neg = (UnpackedFloat.mul spec x y).neg := by
  cases x <;> cases y <;>
    simp only [UnpackedFloat.mul, UnpackedFloat.neg, sign_mul_neg, unpacked_roundWithAccuracy_neg]

/-- Rounding the negated integer mantissa negates the result, except that an exact 0 keeps its
sign. -/
theorem unpacked_normalize_neg (spec : Float.Model.Format) (m e : ℤ) (s : UnpackedFloat.Sign) :
    UnpackedFloat.normalize spec (-m) e s = (UnpackedFloat.normalize spec m e s).neg ∨
      (UnpackedFloat.normalize spec (-m) e s = .zero s ∧
        UnpackedFloat.normalize spec m e s = .zero s) := by
  unfold UnpackedFloat.normalize UnpackedFloat.round
  rcases lt_trichotomy m 0 with h | h | h
  · left
    rw [show compare m 0 = .lt from compare_lt_iff_lt.mpr h,
      show compare (-m) 0 = .gt from compare_gt_iff_gt.mpr (by omega)]
    exact unpacked_roundWithAccuracy_neg _ .negative _ _ _
  · right
    subst h
    simp
  · left
    rw [show compare m 0 = .gt from compare_gt_iff_gt.mpr h,
      show compare (-m) 0 = .lt from compare_lt_iff_lt.mpr (by omega), neg_neg]
    exact unpacked_roundWithAccuracy_neg _ .positive _ _ _

/-- Applying a negated sign to an integer negates it. -/
theorem sign_neg_apply (s : UnpackedFloat.Sign) (n : ℤ) : (-s).apply n = -s.apply n := by
  cases s
  · exact (neg_neg n).symm
  · rfl

/-- **Adding two negated values** in Lean's unpacked float model negates the sum, for every pair of
values, unless the two cancel exactly (or are zeros of opposite signs): then both sums are `+0`. -/
theorem unpacked_add_neg_neg (spec : Float.Model.Format) (x y : UnpackedFloat) :
    UnpackedFloat.add spec x.neg y.neg = (UnpackedFloat.add spec x y).neg ∨
      (UnpackedFloat.add spec x.neg y.neg = .zero .positive ∧
        UnpackedFloat.add spec x y = .zero .positive) := by
  cases x with
  | notANumber => left; cases y <;> rfl
  | infinity s => left; cases y with
    | infinity t => cases s <;> cases t <;> rfl
    | _ => rfl
  | zero s => cases y with
    | zero t => cases s <;> cases t <;> first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩
    | _ => exact Or.inl rfl
  | finite s₁ m₁ e₁ h₁ => cases y with
    | finite s₂ m₂ e₂ h₂ =>
      simp only [UnpackedFloat.add, UnpackedFloat.neg, sign_neg_apply, ← neg_add]
      exact unpacked_normalize_neg _ _ _ _
    | _ => exact Or.inl rfl

/-- Unpacking the packed form with the sign bit flipped negates the unpacked value. -/
theorem unpack_packComponents_neg (spec : Float.Model.Format) (s : UnpackedFloat.Sign)
    (e : BitVec spec.exponentBits) (m : BitVec spec.mantissaBitsWithoutImplicit) :
    UnpackedFloat.unpack spec (UnpackedFloat.packComponents spec (-s) e m) =
      (UnpackedFloat.unpack spec (UnpackedFloat.packComponents spec s e m)).neg := by
  have hs : ∀ t : UnpackedFloat.Sign, UnpackedFloat.Sign.ofBitVec t.toBitVec = t := by
    intro t; cases t <;> rfl
  unfold UnpackedFloat.unpack
  simp only [Model.unpackSign_packComponents, hs, UnpackedFloat.unpackMantissa_packComponents,
    UnpackedFloat.unpackExponent_packComponents]
  split_ifs <;> rfl

/-- **Packing a negated value**: reading back the packed form of `-v` gives the negation of what
the packed form of `v` reads back as, for every `v`. -/
theorem unpack_pack_neg (spec : Float.Model.Format) (v : UnpackedFloat) :
    UnpackedFloat.unpack spec (UnpackedFloat.pack spec v.neg) =
      (UnpackedFloat.unpack spec (UnpackedFloat.pack spec v)).neg := by
  cases v with
  | notANumber =>
    simp only [UnpackedFloat.neg, Model.unpack_pack_notANumber]
  | infinity s => exact unpack_packComponents_neg spec _ _ _
  | zero s => exact unpack_packComponents_neg spec _ _ _
  | finite s m e hm =>
    simp only [UnpackedFloat.neg, UnpackedFloat.pack, UnpackedFloat.packedInfinity]
    split_ifs <;> exact unpack_packComponents_neg spec _ _ _

/-- Packing a NaN and reading it back gives a NaN. -/
theorem unpack_pack_isNaN (spec : Float.Model.Format) (v : UnpackedFloat) (h : v.isNaN = true) :
    (UnpackedFloat.unpack spec (UnpackedFloat.pack spec v)).isNaN = true := by
  cases v <;> first | (cases h; done) | (rw [Model.unpack_pack_notANumber]; rfl)

/-- A sum with a NaN on the right is a NaN. -/
theorem unpacked_add_isNaN (spec : Float.Model.Format) (x y : UnpackedFloat)
    (h : y.isNaN = true) : (UnpackedFloat.add spec x y).isNaN = true := by
  cases y <;> first | (cases h; done) | (cases x <;> rfl)

/-- An infinity or a NaN, times a zero, is a NaN. -/
theorem unpacked_mul_zero_isNaN (spec : Float.Model.Format) (x : UnpackedFloat)
    (s : UnpackedFloat.Sign) (h : x.isFinite = false) :
    (UnpackedFloat.mul spec x (.zero s)).isNaN = true := by
  cases x <;> first | (cases h; done) | rfl

/-- A value that is its own negation is a NaN. -/
theorem unpacked_isNaN_of_eq_neg (x : UnpackedFloat) (h : x = x.neg) : x.isNaN = true := by
  cases x with
  | notANumber => rfl
  | infinity s => cases s <;> cases h
  | zero s => cases s <;> cases h
  | finite s m e hm => cases s <;> cases h

/-- Two NaNs are the same value, and a NaN is its own negation. -/
theorem unpacked_eq_of_isNaN (x y : UnpackedFloat) (hx : x.isNaN = true) (hy : y.isNaN = true) :
    x = y ∧ x.neg = x := by
  cases x <;> first | (cases hx; done) | (cases y <;> first | (cases hy; done) | exact ⟨rfl, rfl⟩)

/-! ## Real numbers -/

/-- **The formula for `dn`.** In exact arithmetic, for numbers with `s² + c² = 1` and
`k² + k'² = 1`, `1 - k²·s² = k'² + (k·c)²`. -/
theorem jacobi_dn_sq_real {s c k kp : ℝ} (h1 : s ^ 2 + c ^ 2 = 1) (h2 : k ^ 2 + kp ^ 2 = 1) :
    1 - k ^ 2 * s ^ 2 = kp * kp + k * c * (k * c) := by
  linear_combination (-k ^ 2) * h1 - h2

end conjure_dsp_lib.special
