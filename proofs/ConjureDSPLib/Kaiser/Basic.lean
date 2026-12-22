module

public import ConjureDSPLib.Special.Basic
public import ConjureDSPLib.MidSide.Basic

/-!
# The Kaiser window design: facts shared by both precisions

1. Lean's float model: `exists_nat_of_large` (a canonical value of at least `2^p`, `p` the
   precision, is a whole number), `genericFormat_half_int` (half of a whole number of at most `2^p`
   in size is on the grid) and `roundAt_neg_nearest`.
2. Real numbers: `ceil_of_floor` (the rounding up that `order_*` does with integer casts).
3. `usize`: `usize_max_eq`, `usize_max_lt` (its largest value).
4. Lists: `reverse_map_range` (a list whose entries `i` and `n - 1 - i` agree is its own reverse).
-/

@[expose] public section

namespace conjure_dsp_lib.kaiser

/-- Aeneas's largest `usize` is Lean's. -/
theorem usize_max_eq : Aeneas.Std.Usize.max = USize.size - 1 := by
  simp [Aeneas.Std.Usize.max_def, Aeneas.Std.Usize.numBits, USize.size]

/-- A `usize` has at most 64 bits. -/
theorem usize_max_lt : Aeneas.Std.Usize.max < 2 ^ 64 := by
  rw [usize_max_eq]
  rcases USize.size_eq with h | h <;> rw [h] <;> norm_num

open conjure_dsp_lib.special
open Float.Model (UnpackedFloat)
open FloatLib FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

/-- Rounding to nearest keeps `-x` opposite to `x`. -/
theorem roundAt_neg_nearest (fmt : FloatFormat) (x : ℝ) :
    Model.roundAt fmt (-x) = -Model.roundAt fmt x :=
  Model.roundAt_neg fmt x

/-- A canonical value of at least `2^(p+1)`, for a format with `p` fraction bits, is a whole
number. -/
theorem exists_nat_of_large (p : ℕ) (emin : ℤ) (x : UnpackedFloat) (hx : Canonical p emin x)
    (h : (2 : ℝ) ^ (p + 1) ≤ Model.unpackedToReal x) : ∃ k : ℕ, Model.unpackedToReal x = k := by
  have hp : (0 : ℝ) < 2 ^ (p + 1) := by positivity
  cases x with
  | infinity s => exact absurd hx (by simp [Canonical])
  | notANumber => exact absurd hx (by simp [Canonical])
  | zero s => rw [Model.unpackedToReal_zero] at h; linarith
  | finite s m e hm =>
    cases s with
    | negative => have := unpackedToReal_finite_neg m e hm; linarith
    | positive =>
      rw [unpackedToReal_finite_pos] at h ⊢
      have hm1 : (m : ℝ) < 2 ^ (p + 1) := by exact_mod_cast hx.1
      have he : 0 ≤ e := by
        by_contra hneg
        have h1 : (2 : ℝ) ^ e ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        have := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) m) h1
        linarith
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le he
      exact ⟨m * 2 ^ n, by push_cast; rfl⟩

/-- Half of a whole number `k` with `|k| ≤ 2^p` (`p = fracWidth + 1`, the precision) is on the
grid. -/
theorem genericFormat_half_int (fmt : FloatFormat) (k : ℤ) (hk : |k| ≤ 2 ^ (fmt.fracWidth + 1))
    (he : fmt.minSubnormalExponent ≤ -1) :
    Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf fmt) ((k : ℝ) / 2) := by
  have := mid_side.genericFormat_int_mul_zpow fmt k (-1) hk he
  rwa [zpow_neg_one, ← div_eq_mul_inv] at this

/-- **Rounding up from rounding down**: with `m = min ⌊Q⌋₊ U`, adding 1 when `m < U` and `m < Q`
gives `min ⌈Q⌉₊ U`. -/
theorem ceil_of_floor (Q : ℝ) (U : ℕ) :
    (if min ⌊Q⌋₊ U < U ∧ ((min ⌊Q⌋₊ U : ℕ) : ℝ) < Q then min ⌊Q⌋₊ U + 1 else min ⌊Q⌋₊ U) =
      min ⌈Q⌉₊ U := by
  have h1 : ⌊Q⌋₊ ≤ ⌈Q⌉₊ := Nat.floor_le_ceil Q
  have h2 : ⌈Q⌉₊ ≤ ⌊Q⌋₊ + 1 := Nat.ceil_le_floor_add_one Q
  rcases le_or_gt U ⌊Q⌋₊ with hU | hU
  · rw [min_eq_right hU, min_eq_right (hU.trans h1)]
    simp
  · rw [min_eq_left hU.le]
    by_cases hQ : ((⌊Q⌋₊ : ℕ) : ℝ) < Q
    · have h3 : ⌊Q⌋₊ < ⌈Q⌉₊ := Nat.lt_ceil.mpr hQ
      rw [ite_eq_left ⟨hU, hQ⟩]
      omega
    · have h3 : ⌈Q⌉₊ ≤ ⌊Q⌋₊ := Nat.ceil_le.mpr (not_lt.mp hQ)
      rw [ite_eq_right (fun h => hQ h.2)]
      omega

/-- A list of `n` entries `f i` with `f (n - 1 - i) = f i` is its own reverse. -/
theorem reverse_map_range {α : Type} (f : ℕ → α) (n : ℕ) (h : ∀ i < n, f (n - 1 - i) = f i) :
    ((List.range n).map f).reverse = (List.range n).map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    exact h i h2

end conjure_dsp_lib.kaiser

end
