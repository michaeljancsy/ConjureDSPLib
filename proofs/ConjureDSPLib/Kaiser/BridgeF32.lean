module

public import ConjureDSPLib.Kaiser.SpecF32
public import ConjureDSPLib.Kaiser.Basic
public import ConjureDSPLib.Delay.InterpInputF32
public import ConjureDSPLib.MidSide.BridgeF32
public import ConjureDSPLib.FmaFacts

/-!
# The Kaiser window design in f32: exact facts

About the binary32 values `SpecF32.lean` says the code computes:

1. **The order.** `order_f32_ceil`: for a finite `q = orderArg_f32 A dw` of value `Q`, the order is
   `⌈Q⌉₊` (0 for a negative `Q`), at most the largest `usize`. `order_f32_zero`: it is 0 whenever
   `0 < q` is false (a NaN included); `order_f32_inf`: for `q = +∞` it is the largest `usize`.
2. **Symmetry.** `window_f32_symm`, `low_pass_f32_symm`: up to length `2^24`, entries `i` and
   `L - 1 - i` are the same float, whatever libm's `sqrtf` and `sinf` return.
3. **The argument of `sqrt`.** `sqrtArg_f32_mem`: it is finite, between 0 and 1;
   `sqrtArg_f32_first`, `sqrtArg_f32_last`: exactly `+0` at both ends; `sqrtArg_f32_center`:
   exactly 1 at the center.
4. **The center and the ends.** `low_pass_f32_center`: the center tap of an odd length is
   `(wc / PI) * w`, `w` the window's center. `windowEntry_f32_center`, `windowEntry_f32_first`: if
   libm's `sqrtf` gives 1 for 1 and 0 for 0, the window is exactly 1 at the center and
   `1 / I₀(β)`, rounded, at the ends.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.gain (castNat_f32)
open conjure_dsp_lib.complex (zero_f32 one_f32)
open conjure_dsp_lib.mid_side (half_f32)

namespace conjure_dsp_lib.kaiser

/-! ## The order -/

/-- For finite binary32 numbers of value at least 0, the IEEE comparison `a < b` is the order of
their values. -/
theorem lt_iff_real_f32 (a b : Float32) (ha : a.isFinite = true) (hb : b.isFinite = true)
    (ha0 : 0 ≤ real_f32 a) (hb0 : 0 ≤ real_f32 b) : a < b ↔ real_f32 a < real_f32 b := by
  have hca := special.unpack_canonical Float.Model.Format.binary32 a.toModel.toBits.toBitVec ha
  have hcb := special.unpack_canonical Float.Model.Format.binary32 b.toModel.toBits.toBitVec hb
  rw [real_f32_eq_unpack] at ha0 hb0 ⊢
  rw [real_f32_eq_unpack]
  show decide (a.toModel.unpack.lt b.toModel.unpack = true) = true ↔ _
  rw [decide_eq_true_iff]
  exact unpacked_lt_iff _ _ _ _ hca hcb ha0 hb0

/-- A finite binary32 number of at least `2^24` is a whole number. -/
theorem exists_nat_of_large_f32 (q : Float32) (hq : q.isFinite = true)
    (h : (2 : ℝ) ^ 53 ≤ real_f32 q) : ∃ k : ℕ, real_f32 q = k := by
  have hc := special.unpack_canonical Float.Model.Format.binary32 q.toModel.toBits.toBitVec hq
  rw [real_f32_eq_unpack] at h ⊢
  exact exists_nat_of_large _ _ _ hc h

/-- For a finite `q` of value `Q` with `⌊Q⌋₊ ≤ 2^64`, the code's test `(m as f32) < q` with
`m = ⌊Q⌋₊` holds exactly when `m < Q`. -/
theorem castNat_floor_lt_iff_f32 (q : Float32) (hq : q.isFinite = true)
    (h64 : ⌊real_f32 q⌋₊ ≤ 2 ^ 64) :
    castNat_f32 ⌊real_f32 q⌋₊ < q ↔ ((⌊real_f32 q⌋₊ : ℕ) : ℝ) < real_f32 q := by
  rcases lt_or_ge (real_f32 q) 0 with hneg | h0
  · rw [Nat.floor_eq_zero.mpr (by linarith)]
    change (0 : Float32) < q ↔ _
    rw [delay.zero_lt_f32_iff_real q hq, Nat.cast_zero]
  · set m := ⌊real_f32 q⌋₊ with hm
    have hfl : (m : ℝ) ≤ real_f32 q := Nat.floor_le h0
    have hcf := gain.isFinite_castNat_f32 m h64
    have hc0 : 0 ≤ real_f32 (castNat_f32 m) := by
      rw [gain.real_castNat_f32_eq_roundAt m h64]
      exact special.roundAt_nonneg_f32 (Nat.cast_nonneg m)
    rw [lt_iff_real_f32 _ _ hcf hq hc0 h0]
    rcases le_or_gt m (2 ^ 24) with h24 | h24
    · rw [gain.real_castNat_f32 m h24]
    · have hbig : (2 : ℝ) ^ 53 ≤ real_f32 q := by
        have : ((2 ^ 24 : ℕ) : ℝ) < m := by exact_mod_cast h24
        push_cast at this
        linarith
      obtain ⟨k, hk⟩ := exists_nat_of_large_f32 q hq hbig
      have hmk : m = k := by rw [hm, hk, Nat.floor_natCast]
      have hcq : real_f32 (castNat_f32 m) = real_f32 q := by
        rw [gain.real_castNat_f32_eq_roundAt m h64, hmk, ← hk]
        exact complex.roundAt_real_f32 q hq
      rw [hcq, hk, hmk]
      simp

/-- **The rounding up**: for a finite `q` of value `Q`, `roundUp_f32 q` is `⌈Q⌉₊`, `Q` rounded up
to a whole number and at least 0, or the largest `usize` if that is smaller. -/
theorem roundUp_f32_eq (q : Float32) (hq : q.isFinite = true) :
    roundUp_f32 q = min ⌈real_f32 q⌉₊ (USize.size - 1) := by
  rw [← ceil_of_floor]
  unfold roundUp_f32
  dsimp only
  rw [toUScalar_usize_val_f32 q hq]
  by_cases h : ⌊real_f32 q⌋₊ < USize.size - 1
  · have h64 : ⌊real_f32 q⌋₊ ≤ 2 ^ 64 := by
      have : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> rw [h] <;> norm_num
      omega
    rw [min_eq_left h.le]
    simp only [castNat_floor_lt_iff_f32 q hq h64]
  · rw [min_eq_right (not_lt.mp h)]
    simp

/-- `roundUp_f32 q` is 0 whenever the IEEE comparison `0 < q` is false. -/
theorem roundUp_f32_zero (q : Float32) (h : ¬ (0 : Float32) < q) : roundUp_f32 q = 0 := by
  have h0 : (Float32.toUScalar .Usize q).val = 0 := by
    by_contra hne
    exact h (delay.zero_lt_of_toUScalar_f32 q (by omega))
  unfold roundUp_f32
  dsimp only
  rw [h0]
  exact ite_eq_right fun hc => h hc.2

/-- **The order is the formula rounded up.** For every `A` and `dw` for which
`q = orderArg_f32 A dw`, that is `(A - 8.0) / (2.285 * dw)` in binary32, is finite, of value `Q`:
`order_f32 A dw` is `⌈Q⌉₊` (0 when `Q < 0`), or the largest `usize` if that is smaller. -/
theorem order_f32_ceil (A dw : Float32) (hq : (orderArg_f32 A dw).isFinite = true) :
    order_f32 A dw ⦃ r =>
      r.val = min ⌈real_f32 (orderArg_f32 A dw)⌉₊ (USize.size - 1) ⦄ := by
  rw [← roundUp_f32_eq _ hq]
  exact order_f32_eq A dw

/-- **The order is 0 when `q` is NaN or not above 0**: whenever the IEEE comparison `0 < q` is
false, `q = orderArg_f32 A dw`. -/
theorem order_f32_zero (A dw : Float32) (h : ¬ (0 : Float32) < orderArg_f32 A dw) :
    order_f32 A dw ⦃ r => r.val = 0 ⦄ := by
  rw [← roundUp_f32_zero _ h]
  exact order_f32_eq A dw

/-- When `q = orderArg_f32 A dw` is `+∞`, the order is the largest `usize`. -/
theorem order_f32_inf (A dw : Float32)
    (h : (orderArg_f32 A dw).toModel.unpack = .infinity .positive) :
    order_f32 A dw ⦃ r => r.val = USize.size - 1 ⦄ := by
  have : roundUp_f32 (orderArg_f32 A dw) = USize.size - 1 := by
    unfold roundUp_f32
    dsimp only
    rw [toUScalar_usize_val_inf_f32 _ h]
    simp
  rw [← this]
  exact order_f32_eq A dw

/-! ## Distance from the center -/

theorem one_le_maxFinite_f32 : (1 : ℝ) ≤ maxFinite_f32 := by
  have := mid_side.two_le_maxFinite_f32
  linarith

/-- Half of a whole number of at most `2^24` in size is on binary32's grid. -/
theorem genericFormat_half_int_f32 (k : ℤ) (hk : |k| ≤ 2 ^ 24) :
    Formats.Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary32)
      ((k : ℝ) / 2) :=
  genericFormat_half_int _ k (by rw [mid_side.fracWidth_f32]; exact hk)
    (by rw [mid_side.minSubnormalExponent_f32]; norm_num)

/-- For `m ≤ 2^24`, the center is exactly `m / 2`. -/
theorem real_center_f32 (m : ℕ) (hm : m ≤ 2 ^ 24) :
    (center_f32 m).isFinite = true ∧ real_f32 (center_f32 m) = (m : ℝ) / 2 := by
  have hc := gain.isFinite_castNat_f32 m (hm.trans (by norm_num))
  have hr := gain.real_castNat_f32 m hm
  have h := mid_side.mul_half_exact_f32 (castNat_f32 m) hc (by
    rw [hr]
    have := genericFormat_half_int_f32 (m : ℤ) (by rw [abs_of_nonneg (by omega)]; exact_mod_cast hm)
    simpa using this)
  rw [hr] at h
  exact h

/-- For `i ≤ m ≤ 2^24`, the subtraction `(i as f32) - α` is exact: its value is `i - m / 2`. -/
theorem real_offset_f32 (m i : ℕ) (hm : m ≤ 2 ^ 24) (hi : i ≤ m) :
    (offset_f32 m i).isFinite = true ∧ real_f32 (offset_f32 m i) = (i : ℝ) - (m : ℝ) / 2 := by
  obtain ⟨hcf, hcr⟩ := real_center_f32 m hm
  have hif := gain.isFinite_castNat_f32 i ((hi.trans hm).trans (by norm_num))
  have hir := gain.real_castNat_f32 i (hi.trans hm)
  have hm' : (m : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hm
  have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h := mid_side.sub_exact_f32 (castNat_f32 i) (center_f32 m) hif hcf (by
    rw [hir, hcr]
    have := genericFormat_half_int_f32 (2 * (i : ℤ) - m) (by
      rw [abs_le]; constructor <;> omega)
    push_cast at this
    rwa [show (i : ℝ) - (m : ℝ) / 2 = (2 * (i : ℝ) - m) / 2 by ring]) (by
    rw [hir, hcr]
    have h1 : |(i : ℝ) - (m : ℝ) / 2| ≤ 2 ^ 24 := by rw [abs_le]; constructor <;> linarith
    have h2 : (2 : ℝ) ^ 53 ≤ 8 * 2 ^ 124 :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 24 ≤ 124)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    exact h1.trans (h2.trans maxFinite_f32_ge))
  rw [hir, hcr] at h
  exact h

/-- Entries `i` and `m - i` are at opposite distances from the center, bit for bit, when `i` is
not the center itself. -/
theorem offset_f32_reflect (m i : ℕ) (hm : m ≤ 2 ^ 24) (hi : i ≤ m) (hne : 2 * i ≠ m) :
    offset_f32 m (m - i) = -offset_f32 m i := by
  obtain ⟨hf, hr⟩ := real_offset_f32 m i hm hi
  obtain ⟨-, hr'⟩ := real_offset_f32 m (m - i) hm (Nat.sub_le m i)
  have hne' : 2 * (i : ℝ) ≠ m := by exact_mod_cast hne
  have e : real_f32 (offset_f32 m (m - i)) = -real_f32 (offset_f32 m i) := by
    rw [hr', hr, Nat.cast_sub hi]; ring
  apply mid_side.eq_of_real_f32_eq
  · rw [real_neg_f32 _ hf, e]
  · rw [e, hr]
    intro h
    exact hne' (by linarith)

/-- `|-x|` and `|x|` are the same float, bit for bit. -/
theorem abs_neg_f32 (x : Float32) : core.f32.abs (-x) = core.f32.abs x := by
  change Float32.ofModel (Float.Model.pack (-x).toModel.unpack.abs) =
    Float32.ofModel (Float.Model.pack x.toModel.unpack.abs)
  rw [complex.unpack_neg_f32]
  cases x.toModel.unpack <;> rfl

/-! ## The argument of the square root -/

/-- For `1 ≤ m ≤ 2^24` and `i ≤ m`, `r = (i - α) / α` is finite, and its value is the exact
quotient `(2i - m) / m`, rounded, so at most 1 in size. -/
theorem real_ratio_f32 (m i : ℕ) (h1 : 1 ≤ m) (hm : m ≤ 2 ^ 24) (hi : i ≤ m) :
    (offset_f32 m i / center_f32 m).isFinite = true ∧
      real_f32 (offset_f32 m i / center_f32 m) =
        Model.roundAt FloatFormat.binary32 ((2 * (i : ℝ) - m) / m) ∧
      |real_f32 (offset_f32 m i / center_f32 m)| ≤ 1 := by
  obtain ⟨hcf, hcr⟩ := real_center_f32 m hm
  obtain ⟨hof, hor⟩ := real_offset_f32 m i hm hi
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h1
  have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hz : ((i : ℝ) - (m : ℝ) / 2) / ((m : ℝ) / 2) = (2 * (i : ℝ) - m) / m := by field_simp
  have hle : (2 * (i : ℝ) - m) / m ≤ 1 := by rw [div_le_one hm0]; linarith
  have hge : -1 ≤ (2 * (i : ℝ) - m) / m := by rw [le_div_iff₀ hm0]; linarith
  have hf : (offset_f32 m i / center_f32 m).isFinite = true := by
    apply isFinite_div_f32 _ _ hof hcf (by rw [hcr]; positivity)
    rw [hor, hcr, hz]
    exact (abs_le.mpr ⟨hge, hle⟩).trans one_le_maxFinite_f32
  have hr : real_f32 (offset_f32 m i / center_f32 m) =
      Model.roundAt FloatFormat.binary32 ((2 * (i : ℝ) - m) / m) := by
    rw [real_div_f32 _ _ hof hcf hf, hor, hcr, hz]
  refine ⟨hf, hr, ?_⟩
  rw [hr, abs_le]
  constructor
  · have := Model.roundAt_mono FloatFormat.binary32 hge
    rwa [Model.roundAt_neg, Model.roundAt_one] at this
  · have := Model.roundAt_mono FloatFormat.binary32 hle
    rwa [Model.roundAt_one] at this

/-- Away from the center, `r` is not 0. -/
theorem real_ratio_f32_ne_zero (m i : ℕ) (h1 : 1 ≤ m) (hm : m ≤ 2 ^ 24) (hi : i ≤ m)
    (hne : 2 * i ≠ m) : real_f32 (offset_f32 m i / center_f32 m) ≠ 0 := by
  obtain ⟨-, hr, -⟩ := real_ratio_f32 m i h1 hm hi
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h1
  have hm' : (m : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hm
  have hround : Model.roundAt FloatFormat.binary32 ((2 : ℝ) ^ (-24 : ℤ)) = 2 ^ (-24 : ℤ) := by
    have := mid_side.genericFormat_int_mul_zpow FloatFormat.binary32 1 (-24)
      (by rw [mid_side.fracWidth_f32]; norm_num)
      (by rw [mid_side.minSubnormalExponent_f32]; norm_num)
    rw [Int.cast_one, one_mul] at this
    exact Model.roundAt_of_genericFormat _ this
  have hinv : (2 : ℝ) ^ (-24 : ℤ) ≤ 1 / m := by
    rw [zpow_neg, le_div_iff₀ hm0, inv_mul_le_iff₀ (by positivity), mul_one]
    exact_mod_cast hm'
  have hpos : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
  rw [hr]
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : 2 * (i : ℝ) + 1 ≤ m := by exact_mod_cast h
    have hz : (2 * (i : ℝ) - m) / m ≤ -2 ^ (-24 : ℤ) := by
      have : (2 * (i : ℝ) - m) / m ≤ -(1 / m) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hm0.le
      linarith
    have := Model.roundAt_mono FloatFormat.binary32 hz
    rw [Model.roundAt_neg, hround] at this
    linarith
  · have h' : (m : ℝ) + 1 ≤ 2 * i := by exact_mod_cast h
    have hz : (2 : ℝ) ^ (-24 : ℤ) ≤ (2 * (i : ℝ) - m) / m :=
      hinv.trans (div_le_div_of_nonneg_right (by linarith) hm0.le)
    have := Model.roundAt_mono FloatFormat.binary32 hz
    rw [hround] at this
    linarith

/-- **`t = 1 - r·r` is the same float at entries `i` and `m - i`.** -/
theorem sqrtArg_f32_reflect (m i : ℕ) (h1 : 1 ≤ m) (hm : m ≤ 2 ^ 24) (hi : i ≤ m) :
    sqrtArg_f32 m (m - i) = sqrtArg_f32 m i := by
  by_cases hne : 2 * i = m
  · rw [show m - i = i by omega]
  obtain ⟨hf, hr, -⟩ := real_ratio_f32 m i h1 hm hi
  obtain ⟨-, hr', -⟩ := real_ratio_f32 m (m - i) h1 hm (Nat.sub_le m i)
  have h0 := real_ratio_f32_ne_zero m i h1 hm hi hne
  have e : real_f32 (offset_f32 m (m - i) / center_f32 m) =
      -real_f32 (offset_f32 m i / center_f32 m) := by
    rw [hr', hr, ← Model.roundAt_neg, Nat.cast_sub hi]
    congr 1
    ring
  have hneg : offset_f32 m (m - i) / center_f32 m = -(offset_f32 m i / center_f32 m) := by
    apply mid_side.eq_of_real_f32_eq
    · rw [real_neg_f32 _ hf, e]
    · rw [e]; exact neg_ne_zero.mpr h0
  unfold sqrtArg_f32
  dsimp only
  rw [hneg, special.neg_mul_neg_f32]

/-- `r·r` is finite, and its value is `R²` rounded, between 0 and 1, `R` the value of `r`. -/
theorem real_ratio_sq_f32 (m i : ℕ) (h1 : 1 ≤ m) (hm : m ≤ 2 ^ 24) (hi : i ≤ m) :
    let r := offset_f32 m i / center_f32 m
    (r * r).isFinite = true ∧
      real_f32 (r * r) = Model.roundAt FloatFormat.binary32 (real_f32 r * real_f32 r) ∧
      0 ≤ real_f32 (r * r) ∧ real_f32 (r * r) ≤ 1 := by
  intro r
  obtain ⟨hf, -, hb⟩ := real_ratio_f32 m i h1 hm hi
  have hsq : real_f32 r * real_f32 r ≤ 1 := by
    rw [← abs_mul_abs_self]
    exact mul_le_one₀ hb (abs_nonneg _) hb
  have hsq0 : 0 ≤ real_f32 r * real_f32 r := mul_self_nonneg _
  have hsf : (r * r).isFinite = true := by
    apply isFinite_mul_f32 _ _ hf hf
    rw [abs_of_nonneg hsq0]
    exact hsq.trans one_le_maxFinite_f32
  have hs := real_mul_f32 r r hf hf hsf
  refine ⟨hsf, hs, ?_, ?_⟩
  · rw [hs]; exact special.roundAt_nonneg_f32 hsq0
  · have := Model.roundAt_mono FloatFormat.binary32 hsq
    rw [Model.roundAt_one] at this
    rwa [hs]

/-- **The argument of libm's `sqrtf` is between 0 and 1**, both included, and finite, for every
entry `i ≤ m` of a window of order `1 ≤ m ≤ 2^24`. -/
theorem sqrtArg_f32_mem (m i : ℕ) (h1 : 1 ≤ m) (hm : m ≤ 2 ^ 24) (hi : i ≤ m) :
    (sqrtArg_f32 m i).isFinite = true ∧ 0 ≤ real_f32 (sqrtArg_f32 m i) ∧
      real_f32 (sqrtArg_f32 m i) ≤ 1 := by
  obtain ⟨hsf, -, hs0, hs1⟩ := real_ratio_sq_f32 m i h1 hm hi
  unfold sqrtArg_f32
  dsimp only at hsf hs0 hs1 ⊢
  set s := offset_f32 m i / center_f32 m * (offset_f32 m i / center_f32 m)
  have hf : (one_f32 - s).isFinite = true := by
    apply isFinite_sub_f32 _ _ complex.one_isFinite_f32 hsf
    rw [complex.real_f32_one, abs_of_nonneg (by linarith)]
    linarith [one_le_maxFinite_f32]
  have hr := real_sub_f32 _ _ complex.one_isFinite_f32 hsf hf
  rw [complex.real_f32_one] at hr
  refine ⟨hf, ?_, ?_⟩
  · rw [hr]; exact special.roundAt_nonneg_f32 (by linarith)
  · have := Model.roundAt_mono FloatFormat.binary32 (show 1 - real_f32 s ≤ 1 by linarith)
    rw [Model.roundAt_one] at this
    rwa [hr]

/-- **At the last entry the argument of `sqrt` is exactly `+0`.** -/
theorem sqrtArg_f32_last (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ 2 ^ 24) :
    sqrtArg_f32 m m = zero_f32 := by
  obtain ⟨hf, hr, -⟩ := real_ratio_f32 m m h1 hm le_rfl
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  rw [show (2 * (m : ℝ) - m) / m = 1 by field_simp; ring, Model.roundAt_one] at hr
  have hone : offset_f32 m m / center_f32 m = one_f32 :=
    mid_side.eq_of_real_f32_eq _ _ (by rw [hr, complex.real_f32_one]) (by rw [hr]; norm_num)
  unfold sqrtArg_f32
  dsimp only
  rw [hone]
  decide

/-- **At the first entry the argument of `sqrt` is exactly `+0`.** -/
theorem sqrtArg_f32_first (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ 2 ^ 24) :
    sqrtArg_f32 m 0 = zero_f32 := by
  have := sqrtArg_f32_reflect m m h1 hm le_rfl
  rw [Nat.sub_self] at this
  rw [this, sqrtArg_f32_last m h1 hm]

/-- **At the center entry of an odd length the argument of `sqrt` is exactly 1.** -/
theorem sqrtArg_f32_center (c : ℕ) (h1 : 1 ≤ c) (hc : 2 * c ≤ 2 ^ 24) :
    sqrtArg_f32 (2 * c) c = one_f32 := by
  obtain ⟨-, hr, -⟩ := real_ratio_f32 (2 * c) c (by omega) hc (by omega)
  obtain ⟨hsf, hs, -, -⟩ := real_ratio_sq_f32 (2 * c) c (by omega) hc (by omega)
  rw [show (2 * (c : ℝ) - ((2 * c : ℕ) : ℝ)) / ((2 * c : ℕ) : ℝ) = 0 by push_cast; simp,
    Model.roundAt_zero] at hr
  dsimp only at hsf hs
  rw [hr, mul_zero, Model.roundAt_zero] at hs
  unfold sqrtArg_f32
  dsimp only
  set s := offset_f32 (2 * c) c / center_f32 (2 * c) * (offset_f32 (2 * c) c / center_f32 (2 * c))
  have hf : (one_f32 - s).isFinite = true := by
    apply isFinite_sub_f32 _ _ complex.one_isFinite_f32 hsf
    rw [complex.real_f32_one, hs, sub_zero, abs_one]
    exact one_le_maxFinite_f32
  have h := real_sub_f32 _ _ complex.one_isFinite_f32 hsf hf
  rw [complex.real_f32_one, hs, sub_zero, Model.roundAt_one] at h
  exact mid_side.eq_of_real_f32_eq _ _ (by rw [h, complex.real_f32_one]) (by rw [h]; norm_num)

/-! ## Symmetry -/

/-- The window's entries `i` and `m - i` are the same float. -/
theorem windowEntry_f32_reflect (m i : ℕ) (β : Float32) (hm : m ≤ 2 ^ 24) (hi : i ≤ m) :
    windowEntry_f32 m β (m - i) = windowEntry_f32 m β i := by
  unfold windowEntry_f32
  by_cases h : m = 0
  · simp [h]
  · rw [sqrtArg_f32_reflect m i (by omega) hm hi]

/-- The filter's taps `i` and `m - i` are the same float. -/
theorem tap_f32_reflect (m i : ℕ) (wc β : Float32) (hm : m ≤ 2 ^ 24) (hi : i ≤ m) :
    tap_f32 m wc β (m - i) = tap_f32 m wc β i := by
  have h : idealEntry_f32 m wc (m - i) = idealEntry_f32 m wc i := by
    by_cases hne : 2 * i = m
    · rw [show m - i = i by omega]
    · unfold idealEntry_f32
      rw [offset_f32_reflect m i hm hi hne, abs_neg_f32]
  unfold tap_f32
  rw [h, windowEntry_f32_reflect m i β hm hi]

/-- **The window is exactly symmetric.** For a slice of length `L ≤ 2^24` and any `β`, the result
of `window_f32` is its own reverse: entries `i` and `L - 1 - i` are the same float. -/
theorem window_f32_symm (window : Slice Float32) (β : Float32) (hL : window.length ≤ 2 ^ 24) :
    window_f32 window β ⦃ r => r.val.reverse = r.val ⦄ := by
  apply WP.spec_mono (window_f32_eq window β)
  intro r hr
  rw [hr]
  exact reverse_map_range _ _ fun i hi =>
    windowEntry_f32_reflect _ i β (by omega) (by omega)

/-- **The filter is exactly symmetric.** For a slice of length `L ≤ 2^24` and any `wc` and `β`,
the result of `low_pass_f32` is its own reverse: taps `i` and `L - 1 - i` are the same float. -/
theorem low_pass_f32_symm (kernel : Slice Float32) (wc β : Float32) (hL : kernel.length ≤ 2 ^ 24) :
    low_pass_f32 kernel wc β ⦃ r => r.val.reverse = r.val ⦄ := by
  apply WP.spec_mono (low_pass_f32_eq kernel wc β)
  intro r hr
  rw [hr]
  exact reverse_map_range _ _ fun i hi => tap_f32_reflect _ i wc β (by omega) (by omega)

/-! ## The center and the ends -/

/-- At the center of an odd length, the ideal response is `wc / PI`. -/
theorem idealEntry_f32_center (c : ℕ) (wc : Float32) (hc : 2 * c ≤ 2 ^ 24) :
    idealEntry_f32 (2 * c) wc c = wc / core.f32.consts.PI := by
  obtain ⟨hf, hr⟩ := real_offset_f32 (2 * c) c hc (by omega)
  obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f32 _ hf (by rw [hr]; push_cast; ring)
  have habs : core.f32.abs (offset_f32 (2 * c) c) = zero_f32 := by
    change Float32.ofModel (Float.Model.pack (offset_f32 (2 * c) c).toModel.unpack.abs) = _
    rw [hs]
    cases s <;> rfl
  unfold idealEntry_f32
  dsimp only
  rw [habs]
  rfl

/-- **The center tap.** For a slice of odd length `2c + 1 ≤ 2^24`, tap `c` of the result of
`low_pass_f32` is exactly `(wc / PI) * w`, with `w` entry `c` of the window. -/
theorem low_pass_f32_center (kernel : Slice Float32) (wc β : Float32) (c : ℕ)
    (hL : kernel.length = 2 * c + 1) (hc : 2 * c + 1 ≤ 2 ^ 24) :
    low_pass_f32 kernel wc β ⦃ r =>
      r.val[c]? = some (wc / core.f32.consts.PI * windowEntry_f32 (2 * c) β c) ⦄ := by
  apply WP.spec_mono (low_pass_f32_eq kernel wc β)
  intro r hr
  rw [hr, hL, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range (by omega),
    Option.map_some, tap_f32, idealEntry_f32_center c wc (by omega)]

/-- **The window is exactly 1 at the center** of an odd length `2c + 1 ≤ 2^24`, when libm's `sqrtf`
gives 1 for 1 and `I₀(β)` as computed is finite. -/
theorem windowEntry_f32_center (c : ℕ) (β : Float32) (hc : 2 * c + 1 ≤ 2 ^ 24)
    (hsqrt : libm.sqrtModel_f32 one_f32 = one_f32) (hβ : (special.i0_f32 β).isFinite = true) :
    windowEntry_f32 (2 * c) β c = one_f32 := by
  unfold windowEntry_f32
  by_cases h : 2 * c = 0
  · rw [ite_eq_left h]
  rw [ite_eq_right h, sqrtArg_f32_center c (by omega) (by omega), hsqrt, complex.mul_one_f32]
  have h1 := special.one_le_real_i0_f32 β hβ
  have hne : real_f32 (special.i0_f32 β) ≠ 0 := by linarith
  have hf : (special.i0_f32 β / special.i0_f32 β).isFinite = true := by
    apply isFinite_div_f32 _ _ hβ hβ hne
    rw [div_self hne, abs_one]
    exact one_le_maxFinite_f32
  have hr := real_div_f32 _ _ hβ hβ hf
  rw [div_self hne, Model.roundAt_one] at hr
  exact mid_side.eq_of_real_f32_eq _ _ (by rw [hr, complex.real_f32_one]) (by rw [hr]; norm_num)

/-- **The window is `1 / I₀(β)` at its first entry**, one binary32 division of the computed
`I₀(β)`, for order `1 ≤ m ≤ 2^24`, when libm's `sqrtf` gives `+0` for `+0` and `β` is finite. (By
`window_f32_symm` the last entry is the same.) -/
theorem windowEntry_f32_first (m : ℕ) (β : Float32) (h1 : 1 ≤ m) (hm : m ≤ 2 ^ 24)
    (hsqrt : libm.sqrtModel_f32 zero_f32 = zero_f32) (hβ : β.isFinite = true) :
    windowEntry_f32 m β 0 = one_f32 / special.i0_f32 β := by
  unfold windowEntry_f32
  rw [ite_eq_right (by omega), sqrtArg_f32_first m h1 hm, hsqrt]
  obtain ⟨s, hs⟩ := gain.unpack_mul_castNat_f32_zero β hβ
  have hz : β * zero_f32 = 0 ∨ β * zero_f32 = -0 := by
    cases s
    · right; exact complex.eq_of_unpack_eq_f32 _ _ hs
    · left; exact complex.eq_of_unpack_eq_f32 _ _ hs
  have h0 : special.i0_f32 (β * zero_f32) = one_f32 := by
    rcases hz with h | h
    · rw [h, special.i0_f32_zero]; rfl
    · rw [h, special.i0_f32_neg, special.i0_f32_zero]; rfl
  rw [h0]

end conjure_dsp_lib.kaiser

end
