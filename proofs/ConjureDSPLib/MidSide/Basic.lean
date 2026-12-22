module

public import ConjureDSPLib.FloatFacts

/-!
# Mid/side: facts shared by both precisions

1. `zipWith_set_step`, `getElem_zipWith_take_append`, `zipWith_take_min`, `drop_min_left`,
   `drop_min_right`: the list facts behind the block loops, which rewrite two slices together,
   sample by sample, over the shorter length.
2. `genericFormat_int_mul_zpow`, `genericFormat_half`, `genericFormat_div_two_pow`,
   `genericFormat_two_mul`: when a real number lies on a format's grid (`genericFormat`), so that
   rounding it changes nothing: a whole number times a power of two, within the format's
   precision and exponent range; half of a value on the grid that is zero or at least
   `2^(emin + p)` in size (`emin` the exponent of the smallest subnormal, `p` the precision), so
   that halving it does not underflow; a value on the grid divided by a power of two, when the
   quotient is zero or at least `2^(emin + p - 1)` in size; and twice a value on the grid.
3. `roundTrip_error`, `encodeDecode_error`: the rounding-error argument of the two round trips,
   on real numbers only, from the error bound of each rounding.
-/

@[expose] public section

open FloatLib FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq

namespace conjure_dsp_lib.mid_side

/-! ## Lists -/

/-- One loop iteration on plain lists: with the first `j` samples of `c` already replaced by
`zipWith f` of `a` and `b`, replacing sample `j` by `f a[j] b[j]` gives the first `j + 1`
replaced. (`c` is `a` or `b`: the slice being written.) -/
theorem zipWith_set_step {α : Type} (f : α → α → α) (a b c : List α) (j : ℕ)
    (hja : j < a.length) (hjb : j < b.length) (hjc : j < c.length) :
    (List.zipWith f (a.take j) (b.take j) ++ c.drop j).set j (f a[j] b[j]) =
      List.zipWith f (a.take (j + 1)) (b.take (j + 1)) ++ c.drop (j + 1) := by
  have hlen : (List.zipWith f (a.take j) (b.take j)).length = j := by
    simp; omega
  have ht : List.zipWith f (a.take (j + 1)) (b.take (j + 1)) =
      List.zipWith f (a.take j) (b.take j) ++ [f a[j] b[j]] := by
    rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hja,
      List.getElem?_eq_getElem hjb]
    rw [List.zipWith_append (by simp; omega)]
    rfl
  rw [List.drop_eq_getElem_cons hjc, List.set_append_right _ _ (by omega), hlen, Nat.sub_self,
    List.set_cons_zero, ht]
  simp

/-- Reading sample `j` after the first `j` have been replaced reads the original sample. -/
theorem getElem_zipWith_take_append {α : Type} (f : α → α → α) (a b c : List α) (j : ℕ)
    (hja : j < a.length) (hjb : j < b.length) (h) :
    (List.zipWith f (a.take j) (b.take j) ++ c.drop j)[j]'h = c[j]'(by
      have : (List.zipWith f (a.take j) (b.take j)).length = j := by simp; omega
      simp at h; omega) := by
  have hlen : (List.zipWith f (a.take j) (b.take j)).length = j := by
    simp; omega
  rw [List.getElem_append_right (by omega)]
  simp [hlen]

/-- Over the shorter length, `zipWith` of the prefixes is `zipWith` of the whole lists. -/
theorem zipWith_take_min {α : Type} (f : α → α → α) (a b : List α) :
    List.zipWith f (a.take (min a.length b.length)) (b.take (min a.length b.length)) =
      List.zipWith f a b := by
  rw [← List.take_zipWith, List.take_of_length_le (by simp)]

/-- What is left of `a` after the shorter length is what is left after `b.length` samples. -/
theorem drop_min_left {α : Type} (a b : List α) :
    a.drop (min a.length b.length) = a.drop b.length := by
  rcases le_total a.length b.length with h | h
  · rw [min_eq_left h, List.drop_length, List.drop_eq_nil_of_le h]
  · rw [min_eq_right h]

/-- What is left of `b` after the shorter length is what is left after `a.length` samples. -/
theorem drop_min_right {α : Type} (a b : List α) :
    b.drop (min a.length b.length) = b.drop a.length := by
  rw [min_comm]; exact drop_min_left b a

/-! ## Values on the grid -/

/-- A whole number `k` times `2^e` lies on the grid of `fmt` when `|k| ≤ 2^p` (`p = fracWidth + 1`,
the precision) and `e` is at least the exponent of the smallest subnormal. (The grid has no
largest exponent: whether the value is finite is a separate question.) -/
theorem genericFormat_int_mul_zpow (fmt : FloatFormat) (k e : ℤ)
    (hk : |k| ≤ 2 ^ (fmt.fracWidth + 1)) (he : fmt.minSubnormalExponent ≤ e) :
    genericFormat Numerics.binaryRadix (Model.fexpOf fmt) ((k : ℝ) * 2 ^ e) := by
  have hprec : (0 : ℤ) < ((fmt.fracWidth + 1 : ℕ) : ℤ) := by positivity
  change @genericFormat Numerics.binaryRadix
    (fltExp fmt.minSubnormalExponent ((fmt.fracWidth + 1 : ℕ) : ℤ)) (fltValidExp _ _ hprec) _
  refine (generic_format_FLT_iff _ _ hprec _).mpr ⟨hprec, ?_⟩
  have hbase : Numerics.binaryRadix.base ^ (((fmt.fracWidth + 1 : ℕ) : ℤ)).toNat =
      2 ^ (fmt.fracWidth + 1) := by
    rw [Int.toNat_natCast]; rfl
  rcases lt_or_eq_of_le hk with hlt | heq
  · refine ⟨⟨k, e⟩, ?_, ?_, he⟩
    · simp [Flocq.toReal, bpow, Numerics.binaryRadix, Numerics.Radix.toReal]
    · rw [hbase]
      have : ((k.natAbs : ℕ) : ℤ) < ((2 ^ (fmt.fracWidth + 1) : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; exact_mod_cast hlt
      exact_mod_cast this
  · have hdvd : (2 : ℤ) ∣ k := by
      rw [← dvd_abs, heq]
      exact dvd_pow_self 2 (Nat.succ_ne_zero _)
    obtain ⟨m, rfl⟩ := hdvd
    refine ⟨⟨m, e + 1⟩, ?_, ?_, by dsimp only; omega⟩
    · simp only [Flocq.toReal, bpow, Numerics.binaryRadix, Numerics.Radix.toReal]
      rw [zpow_add₀ (by norm_num)]; push_cast; ring
    · rw [hbase]
      have hm : (2 * m).natAbs = 2 ^ (fmt.fracWidth + 1) := by
        have : ((2 * m).natAbs : ℤ) = 2 ^ (fmt.fracWidth + 1) := by rw [Int.natCast_natAbs, heq]
        exact_mod_cast this
      rw [Int.natAbs_mul, pow_succ] at hm
      have := Nat.one_le_two_pow (n := fmt.fracWidth)
      dsimp only
      rw [pow_succ]
      change 2 * m.natAbs = 2 ^ fmt.fracWidth * 2 at hm
      omega

/-- Half of a value on the grid is on the grid, when the value is zero or at least
`2^(emin + p)` in size (`emin` the exponent of the smallest subnormal, `p = fracWidth + 1`): then
halving it does not underflow. -/
theorem genericFormat_half (fmt : FloatFormat) (x : ℝ)
    (hx : genericFormat Numerics.binaryRadix (Model.fexpOf fmt) x)
    (hsize : x = 0 ∨ (2 : ℝ) ^ (fmt.minSubnormalExponent + (fmt.fracWidth + 1)) ≤ |x|) :
    genericFormat Numerics.binaryRadix (Model.fexpOf fmt) (x / 2) := by
  have hprec : (0 : ℤ) < ((fmt.fracWidth + 1 : ℕ) : ℤ) := by positivity
  change @genericFormat Numerics.binaryRadix
    (fltExp fmt.minSubnormalExponent ((fmt.fracWidth + 1 : ℕ) : ℤ)) (fltValidExp _ _ hprec) _
  change @genericFormat Numerics.binaryRadix
    (fltExp fmt.minSubnormalExponent ((fmt.fracWidth + 1 : ℕ) : ℤ)) (fltValidExp _ _ hprec) _
    at hx
  obtain ⟨-, f, hf, hm, he⟩ := (generic_format_FLT_iff _ _ hprec _).mp hx
  refine (generic_format_FLT_iff _ _ hprec _).mpr ⟨hprec, ?_⟩
  have hbase : Numerics.binaryRadix.base ^ (((fmt.fracWidth + 1 : ℕ) : ℤ)).toNat =
      2 ^ (fmt.fracWidth + 1) := by
    rw [Int.toNat_natCast]; rfl
  have hval : x = (f.mantissa : ℝ) * 2 ^ f.exponent := by
    rw [hf]; simp [Flocq.toReal, bpow, Numerics.binaryRadix, Numerics.Radix.toReal]
  rcases eq_or_lt_of_le he with heq | hlt
  · -- At the smallest exponent the value is below `2^(emin + p)`, so it must be zero.
    rcases hsize with h0 | hbig
    · refine ⟨⟨0, fmt.minSubnormalExponent⟩, ?_, by rw [hbase]; simp, le_refl _⟩
      simp [h0, Flocq.toReal]
    · exfalso
      rw [hbase] at hm
      have hm' : (|(f.mantissa : ℝ)|) < 2 ^ (fmt.fracWidth + 1) := by
        have : ((f.mantissa.natAbs : ℕ) : ℝ) < 2 ^ (fmt.fracWidth + 1) := by
          exact_mod_cast hm
        rwa [Nat.cast_natAbs, Int.cast_abs] at this
      have hpos : (0 : ℝ) < 2 ^ fmt.minSubnormalExponent :=
        zpow_pos (by norm_num : (0 : ℝ) < 2) _
      have key : (2 : ℝ) ^ (fmt.minSubnormalExponent + ((fmt.fracWidth : ℤ) + 1)) =
          2 ^ fmt.minSubnormalExponent * 2 ^ (fmt.fracWidth + 1) := by
        rw [zpow_add₀ (by norm_num)]
        congr 1
      rw [hval, ← heq, abs_mul, abs_of_pos hpos, key] at hbig
      have := mul_lt_mul_of_pos_left hm' hpos
      linarith
  · refine ⟨⟨f.mantissa, f.exponent - 1⟩, ?_, hm, by dsimp only; omega⟩
    rw [hval]
    simp only [Flocq.toReal, bpow, Numerics.binaryRadix, Numerics.Radix.toReal]
    rw [zpow_sub₀ (by norm_num)]; push_cast; ring

/-- A value on the grid divided by a power of two is on the grid, when the quotient is zero or at
least `2^(emin + p - 1)` in size (the smallest normal value; `emin` and `p` as in
`genericFormat_half`). -/
theorem genericFormat_div_two_pow (fmt : FloatFormat) (x : ℝ) (bits : ℕ)
    (hx : genericFormat Numerics.binaryRadix (Model.fexpOf fmt) x)
    (hsize : x / 2 ^ bits = 0 ∨
      (2 : ℝ) ^ (fmt.minSubnormalExponent + fmt.fracWidth) ≤ |x / 2 ^ bits|) :
    genericFormat Numerics.binaryRadix (Model.fexpOf fmt) (x / 2 ^ bits) := by
  induction bits with
  | zero => simpa using hx
  | succ b ih =>
    have e : x / 2 ^ (b + 1) = x / 2 ^ b / 2 := by rw [pow_succ, div_div]
    have e2 : |x / 2 ^ b / 2| = |x / 2 ^ b| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : (2 : ℝ) ^ (fmt.minSubnormalExponent + ((fmt.fracWidth : ℤ) + 1)) =
        2 ^ (fmt.minSubnormalExponent + (fmt.fracWidth : ℤ)) * 2 := by
      rw [← add_assoc, zpow_add_one₀ (by norm_num)]
    have hp : (0 : ℝ) < 2 ^ (fmt.minSubnormalExponent + (fmt.fracWidth : ℤ)) :=
      zpow_pos (by norm_num) _
    have hs : x / 2 ^ b = 0 ∨
        (2 : ℝ) ^ (fmt.minSubnormalExponent + ((fmt.fracWidth : ℤ) + 1)) ≤ |x / 2 ^ b| := by
      rw [e, e2] at hsize
      rcases hsize with h | h
      · left; linarith
      · right; rw [h2]; linarith
    rw [e]
    refine genericFormat_half _ _ (ih (hs.imp_right fun h => ?_)) hs
    rw [h2] at h; linarith

/-- Twice a value on the grid is on the grid (the grid has no largest exponent). -/
theorem genericFormat_two_mul (fmt : FloatFormat) (x : ℝ)
    (hx : genericFormat Numerics.binaryRadix (Model.fexpOf fmt) x) :
    genericFormat Numerics.binaryRadix (Model.fexpOf fmt) (2 * x) := by
  have hprec : (0 : ℤ) < ((fmt.fracWidth + 1 : ℕ) : ℤ) := by positivity
  change @genericFormat Numerics.binaryRadix
    (fltExp fmt.minSubnormalExponent ((fmt.fracWidth + 1 : ℕ) : ℤ)) (fltValidExp _ _ hprec) _
  change @genericFormat Numerics.binaryRadix
    (fltExp fmt.minSubnormalExponent ((fmt.fracWidth + 1 : ℕ) : ℤ)) (fltValidExp _ _ hprec) _
    at hx
  obtain ⟨-, f, hf, hm, he⟩ := (generic_format_FLT_iff _ _ hprec _).mp hx
  refine (generic_format_FLT_iff _ _ hprec _).mpr ⟨hprec, ⟨f.mantissa, f.exponent + 1⟩, ?_, hm,
    by dsimp only; omega⟩
  rw [hf]
  simp only [Flocq.toReal, bpow, Numerics.binaryRadix, Numerics.Radix.toReal]
  rw [zpow_add₀ (by norm_num)]; ring

/-! ## The rounding-error argument, on real numbers -/

/-- Half of a rounded value: if `x` is within `u·|X| + η` of `X`, and `y` within
`u·|x·(1/2)| + η` of `x·(1/2)`, then `y` is within `u·(1 + u/2)·|X| + (3/2 + u/2)·η` of `X/2`. -/
theorem half_error (u η x X y : ℝ) (hu : 0 ≤ u) (hx : |x - X| ≤ u * |X| + η)
    (hy : |y - x * (1 / 2)| ≤ u * |x * (1 / 2)| + η) :
    |y - X / 2| ≤ u * (1 + u / 2) * |X| + (3 / 2 + u / 2) * η := by
  have hxabs : |x| ≤ |X| + u * |X| + η := by
    have := abs_sub_abs_le_abs_sub x X
    linarith
  have h1 : |y - X / 2| ≤ |y - x * (1 / 2)| + |x - X| / 2 := by
    have : y - X / 2 = (y - x * (1 / 2)) + (x - X) / 2 := by ring
    rw [this]
    calc _ ≤ |y - x * (1 / 2)| + |(x - X) / 2| := abs_add_le _ _
      _ = _ := by rw [abs_div, abs_two]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hy
  have h2 := mul_le_mul_of_nonneg_left hxabs hu
  linarith

/-- **Decoding an encoding, on real numbers.** `L`, `R` are the inputs; `s`, `d` the rounded sum
and difference; `m`, `h` their rounded halves (mid and side); `L₂`, `R₂` the rounded `m + h` and
`m - h`. If each rounding is within `u·|exact| + η` of its exact result, with `0 ≤ u ≤ 1/16` and
`0 ≤ η`, then `L₂` and `R₂` are each within `4u·(|L| + |R|) + 5η` of `L` and `R`. -/
theorem roundTrip_error (u η L R s d m h L₂ R₂ : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 16)
    (hη : 0 ≤ η)
    (hs : |s - (L + R)| ≤ u * |L + R| + η) (hd : |d - (L - R)| ≤ u * |L - R| + η)
    (hm : |m - s * (1 / 2)| ≤ u * |s * (1 / 2)| + η)
    (hh : |h - d * (1 / 2)| ≤ u * |d * (1 / 2)| + η)
    (hL : |L₂ - (m + h)| ≤ u * |m + h| + η) (hR : |R₂ - (m - h)| ≤ u * |m - h| + η) :
    |L₂ - L| ≤ 4 * u * (|L| + |R|) + 5 * η ∧ |R₂ - R| ≤ 4 * u * (|L| + |R|) + 5 * η := by
  have hA : 0 ≤ |L| + |R| := by positivity
  have hS : |L + R| ≤ |L| + |R| := abs_add_le _ _
  have hD : |L - R| ≤ |L| + |R| := abs_sub _ _
  have em := half_error u η s (L + R) m hu hs hm
  have eh := half_error u η d (L - R) h hu hd hh
  have hE0 : 0 ≤ u * (1 + u / 2) := by positivity
  have pS := mul_le_mul_of_nonneg_left hS hE0
  have pD := mul_le_mul_of_nonneg_left hD hE0
  -- `m + h` and `m - h` are within `E = 2u·(1 + u/2)·A + (3 + u)·η` of `L` and `R`
  -- (`A = |L| + |R|`).
  have hsum : |m + h - L| ≤ 2 * (u * (1 + u / 2)) * (|L| + |R|) + (3 + u) * η := by
    have : m + h - L = (m - (L + R) / 2) + (h - (L - R) / 2) := by ring
    rw [this]
    have := abs_add_le (m - (L + R) / 2) (h - (L - R) / 2)
    linarith
  have hdiff : |m - h - R| ≤ 2 * (u * (1 + u / 2)) * (|L| + |R|) + (3 + u) * η := by
    have : m - h - R = (m - (L + R) / 2) - (h - (L - R) / 2) := by ring
    rw [this]
    have := abs_sub (m - (L + R) / 2) (h - (L - R) / 2)
    linarith
  -- Products of `u ≤ 1/16` with the other terms.
  have hA' : 0 ≤ u * (|L| + |R|) := mul_nonneg hu hA
  have p1 := mul_le_mul_of_nonneg_right hu1 hA'
  have p2 := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu hA')
  have p3 := mul_le_mul_of_nonneg_right hu1 hη
  have p4 := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu hη)
  -- The last rounding.
  have last : ∀ x X Y : ℝ, |X| ≤ |L| + |R| →
      |x - X| ≤ 2 * (u * (1 + u / 2)) * (|L| + |R|) + (3 + u) * η →
      |Y - x| ≤ u * |x| + η → |Y - X| ≤ 4 * u * (|L| + |R|) + 5 * η := by
    intro x X Y hX hx hY
    have hxabs : |x| ≤ (|L| + |R|) + (2 * (u * (1 + u / 2)) * (|L| + |R|) + (3 + u) * η) := by
      have := abs_sub_abs_le_abs_sub x X
      linarith
    have h1 : |Y - X| ≤ |Y - x| + |x - X| := abs_sub_le _ _ _
    have h2 := mul_le_mul_of_nonneg_left hxabs hu
    linarith
  exact ⟨last _ _ _ (le_add_of_nonneg_right (abs_nonneg R)) hsum hL,
    last _ _ _ (le_add_of_nonneg_left (abs_nonneg L)) hdiff hR⟩

/-- **Encoding a decoding, on real numbers.** `M`, `S` are the inputs; `L`, `R` the rounded
`M + S` and `M - S`; `t`, `w` the rounded `L + R` and `L - R`; `m`, `h` their rounded halves. If
each rounding is within `u·|exact| + η` of its exact result, with `0 ≤ u ≤ 1/16` and `0 ≤ η`,
then `m` and `h` are each within `4u·(|M| + |S|) + 5η` of `M` and `S`. -/
theorem encodeDecode_error (u η M S L R t w m h : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 16)
    (hη : 0 ≤ η)
    (hL : |L - (M + S)| ≤ u * |M + S| + η) (hR : |R - (M - S)| ≤ u * |M - S| + η)
    (ht : |t - (L + R)| ≤ u * |L + R| + η) (hw : |w - (L - R)| ≤ u * |L - R| + η)
    (hm : |m - t * (1 / 2)| ≤ u * |t * (1 / 2)| + η)
    (hh : |h - w * (1 / 2)| ≤ u * |w * (1 / 2)| + η) :
    |m - M| ≤ 4 * u * (|M| + |S|) + 5 * η ∧ |h - S| ≤ 4 * u * (|M| + |S|) + 5 * η := by
  have hA : 0 ≤ |M| + |S| := by positivity
  have hS : |M + S| ≤ |M| + |S| := abs_add_le _ _
  have hD : |M - S| ≤ |M| + |S| := abs_sub _ _
  have pS := mul_le_mul_of_nonneg_left hS hu
  have pD := mul_le_mul_of_nonneg_left hD hu
  -- `L + R` and `L - R` are within `2u·A + 2η` of `2M` and `2S` (`A = |M| + |S|`).
  have hsum : |L + R - 2 * M| ≤ 2 * u * (|M| + |S|) + 2 * η := by
    have : L + R - 2 * M = (L - (M + S)) + (R - (M - S)) := by ring
    rw [this]
    have := abs_add_le (L - (M + S)) (R - (M - S))
    linarith
  have hdiff : |L - R - 2 * S| ≤ 2 * u * (|M| + |S|) + 2 * η := by
    have : L - R - 2 * S = (L - (M + S)) - (R - (M - S)) := by ring
    rw [this]
    have := abs_sub (L - (M + S)) (R - (M - S))
    linarith
  have hA' : 0 ≤ u * (|M| + |S|) := mul_nonneg hu hA
  have p1 := mul_le_mul_of_nonneg_right hu1 hA'
  have p2 := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu hA')
  have p3 := mul_le_mul_of_nonneg_right hu1 hη
  have p4 := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hu hη)
  have last : ∀ X x y z : ℝ, |X| ≤ |M| + |S| → |x - 2 * X| ≤ 2 * u * (|M| + |S|) + 2 * η →
      |y - x| ≤ u * |x| + η → |z - y * (1 / 2)| ≤ u * |y * (1 / 2)| + η →
      |z - X| ≤ 4 * u * (|M| + |S|) + 5 * η := by
    intro X x y z hX hx hy hz
    have h2X : |2 * X| = 2 * |X| := by rw [abs_mul, abs_two]
    have hxabs : |x| ≤ 2 * (|M| + |S|) + (2 * u * (|M| + |S|) + 2 * η) := by
      have := abs_sub_abs_le_abs_sub x (2 * X)
      linarith
    have hux := mul_le_mul_of_nonneg_left hxabs hu
    have hy2 : |y - 2 * X| ≤
        u * (2 * (|M| + |S|) + (2 * u * (|M| + |S|) + 2 * η)) + η +
          (2 * u * (|M| + |S|) + 2 * η) := by
      have h1 : |y - 2 * X| ≤ |y - x| + |x - 2 * X| := abs_sub_le _ _ _
      linarith
    have hyabs : |y| ≤ 2 * (|M| + |S|) +
        (u * (2 * (|M| + |S|) + (2 * u * (|M| + |S|) + 2 * η)) + η +
          (2 * u * (|M| + |S|) + 2 * η)) := by
      have := abs_sub_abs_le_abs_sub y (2 * X)
      linarith
    have huy := mul_le_mul_of_nonneg_left hyabs hu
    have h1 : |z - X| ≤ |z - y * (1 / 2)| + |y - 2 * X| / 2 := by
      have : z - X = (z - y * (1 / 2)) + (y - 2 * X) / 2 := by ring
      rw [this]
      calc _ ≤ |z - y * (1 / 2)| + |(y - 2 * X) / 2| := abs_add_le _ _
        _ = _ := by rw [abs_div, abs_two]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hz
    linarith
  exact ⟨last M _ _ _ (le_add_of_nonneg_right (abs_nonneg S)) hsum ht hm,
    last S _ _ _ (le_add_of_nonneg_left (abs_nonneg M)) hdiff hw hh⟩

end conjure_dsp_lib.mid_side

end
