module

public import ConjureDSPLib.Clip.Exact
public import ConjureDSPLib.MidSide.Basic
public import ConjureDSPLib.Code.Funs

/-!
# The soft clippers: facts shared by both precisions

1. `mapBody`, `mapLoop_spec`: a loop that replaces every sample `x` of a slice by `g x`, one index
   at a time, never fails and gives `List.map g`.
2. Lean's float model: `unpacked_neg_div` (dividing a negated value negates the quotient),
   `unpack_pack_neg` (packing commutes with negation), `unpacked_le_neg_neg` (negating both sides
   turns `≤` around) and `sign_neg_apply` (applying a negated sign to an integer negates it).
3. `abs_roundAt_sub_le_of_abs_le`: rounding a number at most `2^e` in size moves it by at most half
   of `2^(e - p)`, `p` the format's precision; `exists_int_mul_of_genericFormat` and
   `exists_int_mul_minSubnormal`: a value on a format's grid is a whole multiple of the grid's
   spacing there, and of the smallest subnormal.
4. `cubicRound`: the cubic `v - ((v·v)·v)/3` with each operation rounded, on real numbers, for any
   format. `cubicRound_neg`: it is odd; `cubicRound_error`: for `v` on the grid with `|v| ≤ 1` it is
   within `(13/12)·2^-p` of `v - v³/3`; `cubicRound_ne_zero`: there it is 0 only at 0.
-/

@[expose] public section

open FloatLib FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq

namespace conjure_dsp_lib.clip

/-! ## The block loops -/

section Loop

open Aeneas Aeneas.Std Result ControlFlow

/-- One iteration of a loop that replaces sample `i` of the slice by `g` of it. -/
def mapBody {α : Type} (g : α → α) (x : Slice α × Std.Usize) :
    Result (ControlFlow (Slice α × Std.Usize) (Slice α)) := do
  let i1 := Slice.len x.1
  if x.2 < i1 then
    let a ← Slice.index_usize x.1 x.2
    let s ← Slice.update x.1 x.2 (g a)
    let i2 ← x.2 + 1#usize
    ok (cont (s, i2))
  else ok (done x.1)

/-- The loop of `mapBody g`, started at 0, never fails and replaces every sample `x` by `g x`.
`f ⦃ P ⦄` is Aeneas's notation for "running `f` never fails, and its result satisfies `P`". -/
theorem mapLoop_spec {α : Type} (g : α → α) (buf : Slice α) :
    loop (mapBody g) (buf, 0#usize) ⦃ fun r => r.val = buf.val.map g ⦄ := by
  -- Invariant on the loop state `(b, j)`: the first `j` samples are done, the rest untouched.
  apply loop.spec_decr_nat (fun x => x.1.length - x.2.val)
    (fun x => x.1.length = buf.length ∧ x.2.val ≤ x.1.length ∧
      x.1.val = (buf.val.take x.2.val).map g ++ buf.val.drop x.2.val)
  · rintro ⟨b, j⟩ ⟨hlen, hj, hb⟩
    simp only at hlen hj hb
    simp only [mapBody]
    step*
    · have hjb : j.val < buf.val.length := by
        clear hb
        have : buf.val.length = b.length := hlen.symm
        scalar_tac
      have hl : ((buf.val.take j.val).map g).length = j.val := by
        rw [List.length_map, List.length_take]; omega
      have hr : a = buf.val[j.val] := by
        rw [a_post]
        refine (List.getElem_of_eq hb _).trans ?_
        rw [List.getElem_append_right (by omega)]
        simp only [hl, Nat.sub_self, List.getElem_drop, Nat.add_zero]
      subst s_post
      refine ⟨by simp [hlen], by scalar_tac, ?_, by scalar_tac⟩
      rw [Slice.set_val_eq, hb, i2_post, hr, List.drop_eq_getElem_cons hjb,
        List.set_append_right _ _ (by omega), hl, Nat.sub_self, List.set_cons_zero,
        List.take_add_one, List.getElem?_eq_getElem hjb, List.map_append, List.append_assoc]
      rfl
    · have hjl : j.val = buf.val.length := by
        clear hb
        have : buf.val.length = b.length := hlen.symm
        scalar_tac
      rw [hb, hjl, List.take_length, List.drop_length, List.append_nil]
  · simp

end Loop

/-! ## Lean's float model -/

section Model

open Float.Model (UnpackedFloat Format)
open Float.Model.UnpackedFloat

/-- Applying a negated sign to an integer negates it. -/
theorem sign_neg_apply (s : UnpackedFloat.Sign) (n : ℤ) : (-s).apply n = -s.apply n := by
  cases s
  · exact (neg_neg n).symm
  · rfl

/-- Dividing signs: negating the first negates the quotient. -/
theorem sign_neg_div (a b : UnpackedFloat.Sign) : (-a) / b = -(a / b) := by
  cases a <;> cases b <;> rfl

/-- Rounding with the other sign negates the result. -/
theorem roundWithAccuracy_neg (spec : Format) (s : UnpackedFloat.Sign) (m : ℕ) (e : ℤ)
    (acc : UnpackedFloat.Accuracy) :
    roundWithAccuracy spec (-s) m e acc = (roundWithAccuracy spec s m e acc).neg := by
  unfold roundWithAccuracy
  simp only
  split_ifs <;> rfl

/-- Dividing a negated value in Lean's unpacked float model negates the quotient, for every pair
of values. -/
theorem unpacked_neg_div (spec : Format) (x y : UnpackedFloat) :
    UnpackedFloat.div spec x.neg y = (UnpackedFloat.div spec x y).neg := by
  cases x <;> cases y <;>
    simp only [UnpackedFloat.div, UnpackedFloat.neg, sign_neg_div, roundWithAccuracy_neg]

/-- Unpacking packed components with the other sign gives the negated value. -/
theorem unpack_packComponents_neg (spec : Format) (s : UnpackedFloat.Sign)
    (e : BitVec spec.exponentBits) (m : BitVec spec.mantissaBitsWithoutImplicit) :
    unpack spec (packComponents spec (-s) e m) = (unpack spec (packComponents spec s e m)).neg := by
  have hs (s : UnpackedFloat.Sign) : UnpackedFloat.Sign.ofBitVec s.toBitVec = s := by
    cases s <;> rfl
  simp only [UnpackedFloat.unpack, unpackExponent_packComponents, unpackMantissa_packComponents,
    BinaryInterchange.Model.unpackSign_packComponents, hs]
  split_ifs <;> rfl

/-- Packing a negated value and unpacking it is negating the packed and unpacked value. -/
theorem unpack_pack_neg (spec : Format) (x : UnpackedFloat) :
    unpack spec (pack spec x.neg) = (unpack spec (pack spec x)).neg := by
  cases x with
  | notANumber => simp [UnpackedFloat.neg]
  | infinity s => simp [UnpackedFloat.neg]
  | zero s => simp [UnpackedFloat.neg]
  | finite s m e hm =>
    change unpack spec (pack spec (.finite (-s) m e hm)) = _
    simp only [UnpackedFloat.pack]
    split_ifs <;> simp only [packedInfinity, unpack_packComponents_neg]

/-- Negating both sides turns Lean's IEEE comparison `≤` around. -/
theorem unpacked_le_neg_neg (x y : UnpackedFloat) :
    UnpackedFloat.le x.neg y.neg = UnpackedFloat.le y x := by
  have key : ∀ (e₁ e₂ : ℤ) (m₁ m₂ : ℕ),
      ((compare e₁ e₂).then (compare m₁ m₂)).swap = (compare e₂ e₁).then (compare m₂ m₁) := by
    intro e₁ e₂ m₁ m₂
    rw [Ordering.swap_then, ← Std.OrientedCmp.eq_swap, ← Std.OrientedCmp.eq_swap]
  rcases x with s | _ | s | ⟨s, m, e, hm⟩ <;> rcases y with t | _ | t | ⟨t, n, f, hn⟩ <;>
    (try cases s) <;> (try cases t) <;>
    first
    | rfl
    | (simp only [UnpackedFloat.le, UnpackedFloat.neg, UnpackedFloat.compare, Option.any_some]
       exact congrArg _ (key _ _ _ _))
    | (simp only [UnpackedFloat.le, UnpackedFloat.neg, UnpackedFloat.compare, Option.any_some]
       exact congrArg _ (key _ _ _ _).symm)

end Model

/-! ## Values on the grid -/

/-- **Rounding error from a size bound.** Rounding `x` with `|x| ≤ 2^e` to nearest moves it by at
most `2^(e - p)/2`, `p = fracWidth + 1` the precision, when `2^(e - p)` is not below the smallest
subnormal. -/
theorem abs_roundAt_sub_le_of_abs_le (fmt : FloatFormat) (x : ℝ) (e : ℤ)
    (he : fmt.minSubnormalExponent ≤ e - (fmt.fracWidth + 1)) (hx : |x| ≤ 2 ^ e) :
    |Model.roundAt fmt x - x| ≤ 2 ^ (e - (fmt.fracWidth + 1)) / 2 := by
  have hpos : (0 : ℝ) ≤ 2 ^ (e - ((fmt.fracWidth : ℤ) + 1)) / 2 := by positivity
  by_cases h0 : x = 0
  · subst h0
    rw [Model.roundAt_of_genericFormat fmt generic_format_zero]
    simpa using hpos
  · rcases lt_or_eq_of_le hx with hlt | heq
    · refine (Model.abs_roundAt_sub_le fmt x).trans ?_
      have hm := magnitude_le_of_abs_lt_bpow Numerics.binaryRadix x e h0
        (by rwa [bpow_binaryRadix])
      rw [Model.halfUlpAt, Model.ulpAt, ulp.of_ne_zero _ _ x h0, bpow_binaryRadix]
      gcongr
      · norm_num
      · simp only [cexp, Model.fexpOf, fltExp]
        omega
    · have hg : genericFormat Numerics.binaryRadix (Model.fexpOf fmt) ((2 : ℝ) ^ e) := by
        have := mid_side.genericFormat_int_mul_zpow fmt 1 e (by
          simpa using one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)) (by omega)
        simpa using this
      have hx' : genericFormat Numerics.binaryRadix (Model.fexpOf fmt) x := by
        rcases abs_eq (by positivity : (0 : ℝ) ≤ 2 ^ e) |>.mp heq with h | h
        · rwa [h]
        · rw [h]; exact generic_format_neg _ hg
      rw [Model.roundAt_of_genericFormat fmt hx']
      simpa using hpos

/-- Rounding a number at most 1 in size gives a number at most 1 in size. -/
theorem abs_roundAt_le_one (fmt : FloatFormat) (x : ℝ) (hx : |x| ≤ 1) :
    |Model.roundAt fmt x| ≤ 1 := by
  have hn : Model.roundAt fmt (-x) = -Model.roundAt fmt x := Model.roundAt_neg fmt x
  rcases le_total 0 x with h | h
  · have := Model.roundAt_mem_Icc_zero_one fmt (x := x) ⟨h, (abs_le.mp hx).2⟩
    exact abs_le.mpr ⟨by linarith [this.1], this.2⟩
  · have := Model.roundAt_mem_Icc_zero_one fmt (x := -x)
      ⟨by linarith, by linarith [(abs_le.mp hx).1]⟩
    rw [hn] at this
    exact abs_le.mpr ⟨by linarith [this.2], by linarith [this.1]⟩

/-- A value on the grid is `m·2^q` with `|m| < 2^p` and `2^q` at least the smallest subnormal. -/
theorem exists_mantissa_of_genericFormat (fmt : FloatFormat) (y : ℝ)
    (hy : genericFormat Numerics.binaryRadix (Model.fexpOf fmt) y) :
    ∃ m q : ℤ, y = m * 2 ^ q ∧ |(m : ℝ)| < 2 ^ (fmt.fracWidth + 1) ∧
      fmt.minSubnormalExponent ≤ q := by
  have hprec : (0 : ℤ) < ((fmt.fracWidth + 1 : ℕ) : ℤ) := by positivity
  change @genericFormat Numerics.binaryRadix
    (fltExp fmt.minSubnormalExponent ((fmt.fracWidth + 1 : ℕ) : ℤ)) (fltValidExp _ _ hprec) _
    at hy
  obtain ⟨-, f, hf, hm, he⟩ := (generic_format_FLT_iff _ _ hprec _).mp hy
  refine ⟨f.mantissa, f.exponent, ?_, ?_, he⟩
  · rw [hf]; simp [Flocq.toReal, bpow, Numerics.binaryRadix, Numerics.Radix.toReal]
  · have hbase : Numerics.binaryRadix.base ^ (((fmt.fracWidth + 1 : ℕ) : ℤ)).toNat =
        2 ^ (fmt.fracWidth + 1) := by
      rw [Int.toNat_natCast]; rfl
    rw [hbase] at hm
    have : ((f.mantissa.natAbs : ℕ) : ℝ) < 2 ^ (fmt.fracWidth + 1) := by exact_mod_cast hm
    rwa [Nat.cast_natAbs, Int.cast_abs] at this

/-- `m·2^q` is a whole multiple of `2^r` for `r ≤ q`. -/
theorem exists_int_mul_zpow_of_le (m q r : ℤ) (h : r ≤ q) :
    ∃ k : ℤ, (m : ℝ) * 2 ^ q = k * 2 ^ r := by
  refine ⟨m * 2 ^ (q - r).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (by omega)]
  congr 2; ring

/-- A value on the grid is a whole multiple of the smallest subnormal. -/
theorem exists_int_mul_minSubnormal (fmt : FloatFormat) (y : ℝ)
    (hy : genericFormat Numerics.binaryRadix (Model.fexpOf fmt) y) :
    ∃ k : ℤ, y = k * 2 ^ fmt.minSubnormalExponent := by
  obtain ⟨m, q, rfl, -, hq⟩ := exists_mantissa_of_genericFormat fmt y hy
  exact exists_int_mul_zpow_of_le m q _ hq

/-- A value on the grid at least `2^e` in size is a whole multiple of `2^(e + 1 - p)`. -/
theorem exists_int_mul_of_genericFormat (fmt : FloatFormat) (y : ℝ) (e : ℤ)
    (hy : genericFormat Numerics.binaryRadix (Model.fexpOf fmt) y) (he : (2 : ℝ) ^ e ≤ |y|) :
    ∃ k : ℤ, y = k * 2 ^ (e - fmt.fracWidth) := by
  obtain ⟨m, q, rfl, hm, -⟩ := exists_mantissa_of_genericFormat fmt y hy
  apply exists_int_mul_zpow_of_le
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  rw [abs_mul, abs_of_pos hq] at he
  have h : (2 : ℝ) ^ e < 2 ^ (((fmt.fracWidth + 1 : ℕ) : ℤ) + q) := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    exact he.trans_lt (mul_lt_mul_of_pos_right hm hq)
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h
  push_cast at this
  omega

/-! ## The cubic with each operation rounded -/

/-- The cubic between -1 and 1 as the code computes it, `v - ((v·v)·v)/3` with each operation
rounded to nearest in the format `fmt`, on real numbers. -/
noncomputable def cubicRound (fmt : FloatFormat) (v : ℝ) : ℝ :=
  Model.roundAt fmt (v - Model.roundAt fmt
    (Model.roundAt fmt (Model.roundAt fmt (v * v) * v) / 3))

/-- The rounded cubic is odd. -/
theorem cubicRound_neg (fmt : FloatFormat) (v : ℝ) :
    cubicRound fmt (-v) = -cubicRound fmt v := by
  have hn : ∀ x : ℝ, Model.roundAt fmt (-x) = -Model.roundAt fmt x := fun x =>
    Model.roundAt_neg fmt x
  unfold cubicRound
  rw [neg_mul_neg, mul_neg, hn, neg_div, hn,
    show -v - -(Model.roundAt fmt (Model.roundAt fmt (Model.roundAt fmt (v * v) * v) / 3)) =
      -(v - Model.roundAt fmt (Model.roundAt fmt (Model.roundAt fmt (v * v) * v) / 3)) by ring,
    hn]

/-- The sizes of the intermediate results of the rounded cubic, for `v` on the grid with
`0 ≤ v ≤ 1`: the square is between 0 and 1, and the cube and its third between 0 and `v`. -/
theorem cubicRound_sizes (fmt : FloatFormat) (v : ℝ)
    (hg : genericFormat Numerics.binaryRadix (Model.fexpOf fmt) v) (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    (0 ≤ Model.roundAt fmt (v * v) ∧ Model.roundAt fmt (v * v) ≤ 1) ∧
    (0 ≤ Model.roundAt fmt (Model.roundAt fmt (v * v) * v) ∧
      Model.roundAt fmt (Model.roundAt fmt (v * v) * v) ≤ v) ∧
    (0 ≤ Model.roundAt fmt (Model.roundAt fmt (Model.roundAt fmt (v * v) * v) / 3) ∧
      Model.roundAt fmt (Model.roundAt fmt (Model.roundAt fmt (v * v) * v) / 3) ≤ v) := by
  have hs : 0 ≤ Model.roundAt fmt (v * v) ∧ Model.roundAt fmt (v * v) ≤ 1 :=
    Model.roundAt_mem_Icc_zero_one fmt ⟨mul_nonneg h0 h0, by nlinarith⟩
  have le_v : ∀ z, z ≤ v → Model.roundAt fmt z ≤ v := fun z hz => by
    have := Model.roundAt_mono fmt hz
    rwa [Model.roundAt_of_genericFormat fmt hg] at this
  have ht : 0 ≤ Model.roundAt fmt (Model.roundAt fmt (v * v) * v) ∧
      Model.roundAt fmt (Model.roundAt fmt (v * v) * v) ≤ v :=
    ⟨Model.roundAt_nonneg fmt (mul_nonneg hs.1 h0), le_v _ (by nlinarith [hs.2])⟩
  exact ⟨hs, ht, Model.roundAt_nonneg fmt (by linarith [ht.1]), le_v _ (by linarith [ht.1, ht.2])⟩

/-- **The rounding error of the cubic.** For `v` on the grid with `|v| ≤ 1`, the rounded cubic is
within `(13/12)·2^-p` of `v - v³/3`, `p = fracWidth + 1` the precision. -/
theorem cubicRound_error (fmt : FloatFormat) (v : ℝ)
    (he : fmt.minSubnormalExponent ≤ -1 - ((fmt.fracWidth : ℤ) + 1))
    (hg : genericFormat Numerics.binaryRadix (Model.fexpOf fmt) v) (hv : |v| ≤ 1) :
    |cubicRound fmt v - (v - v ^ 3 / 3)| ≤ 13 / 12 * 2 ^ (-((fmt.fracWidth : ℤ) + 1)) := by
  -- For `v ≥ 0` first; the rest follows since both sides are odd.
  have pos : ∀ w : ℝ, genericFormat Numerics.binaryRadix (Model.fexpOf fmt) w → 0 ≤ w → w ≤ 1 →
      |cubicRound fmt w - (w - w ^ 3 / 3)| ≤ 13 / 12 * 2 ^ (-((fmt.fracWidth : ℤ) + 1)) := by
    intro w hgw h0 h1
    obtain ⟨⟨s0, s1⟩, ⟨t0, t1⟩, d0, d1⟩ := cubicRound_sizes fmt w hgw h0 h1
    have r1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        |Model.roundAt fmt x - x| ≤ 2 ^ (-((fmt.fracWidth : ℤ) + 1)) / 2 := fun x hx hx1 => by
      have := abs_roundAt_sub_le_of_abs_le fmt x 0 (by omega) (by rw [abs_of_nonneg hx]; simpa)
      rwa [zero_sub] at this
    have es := r1 _ (mul_nonneg h0 h0) (by nlinarith)
    have et := r1 _ (mul_nonneg s0 h0) (by nlinarith)
    have ed := abs_roundAt_sub_le_of_abs_le fmt
      (Model.roundAt fmt (Model.roundAt fmt (w * w) * w) / 3) (-1) he (by
        rw [abs_of_nonneg (by linarith)]; norm_num; linarith)
    have ey := r1 (w - Model.roundAt fmt (Model.roundAt fmt (Model.roundAt fmt (w * w) * w) / 3))
      (by linarith) (by linarith)
    rw [show (-1 : ℤ) - ((fmt.fracWidth : ℤ) + 1) = -((fmt.fracWidth : ℤ) + 1) + -1 by ring,
      zpow_add₀ (by norm_num), zpow_neg_one] at ed
    unfold cubicRound
    have hU : (0 : ℝ) < 2 ^ (-((fmt.fracWidth : ℤ) + 1)) := by positivity
    generalize (2 : ℝ) ^ (-((fmt.fracWidth : ℤ) + 1)) = U at *
    generalize Model.roundAt fmt (w * w) = s at *
    generalize Model.roundAt fmt (s * w) = t at *
    generalize Model.roundAt fmt (t / 3) = d at *
    generalize Model.roundAt fmt (w - d) = y at *
    have h2 : |(s - w * w) * w| ≤ U / 2 := by
      rw [abs_mul, abs_of_nonneg h0]
      nlinarith [abs_nonneg (s - w * w)]
    obtain ⟨a1, a2⟩ := abs_le.mp h2
    obtain ⟨b1, b2⟩ := abs_le.mp et
    obtain ⟨c1, c2⟩ := abs_le.mp ed
    obtain ⟨e1, e2⟩ := abs_le.mp ey
    have hcube : (s - w * w) * w = s * w - w ^ 3 := by ring
    rw [hcube] at a1 a2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total 0 v with h | h
  · exact pos v hg h (abs_le.mp hv).2
  · have := pos (-v) (generic_format_neg _ hg) (by linarith) (by linarith [(abs_le.mp hv).1])
    rw [cubicRound_neg, show -cubicRound fmt v - (-v - (-v) ^ 3 / 3) =
      -(cubicRound fmt v - (v - v ^ 3 / 3)) by ring, abs_neg] at this
    exact this

/-- The rounded cubic is not 0 for `v` on the grid with `|v| ≤ 1` and `v ≠ 0`. -/
theorem cubicRound_ne_zero (fmt : FloatFormat) (v : ℝ)
    (hg : genericFormat Numerics.binaryRadix (Model.fexpOf fmt) v) (hp : 1 ≤ fmt.fracWidth)
    (hv : |v| ≤ 1) (hv0 : v ≠ 0) : cubicRound fmt v ≠ 0 := by
  have pos : ∀ w : ℝ, genericFormat Numerics.binaryRadix (Model.fexpOf fmt) w → 0 < w → w ≤ 1 →
      cubicRound fmt w ≠ 0 := by
    intro w hgw h0 h1 hz
    obtain ⟨-, ⟨t0, t1⟩, d0, d1⟩ := cubicRound_sizes fmt w hgw h0.le h1
    have hdiv := Model.abs_roundAt_sub_le_unitRoundoffAt fmt
      (Model.roundAt fmt (Model.roundAt fmt (w * w) * w) / 3)
    have hsub := Model.abs_le_underflowErrorAt_of_roundAt_eq_zero fmt hz
    -- Both `w` and the third of the cube are whole multiples of `2η`, `η` half the smallest
    -- subnormal, so their difference, at most `η`, is 0.
    obtain ⟨a, ha⟩ := exists_int_mul_minSubnormal fmt w hgw
    obtain ⟨b, hb⟩ := exists_int_mul_minSubnormal fmt _ (Model.genericFormat_roundAt fmt
      (Model.roundAt fmt (Model.roundAt fmt (w * w) * w) / 3))
    have hη : (2 : ℝ) ^ fmt.minSubnormalExponent = 2 * Model.underflowErrorAt fmt := by
      rw [Model.two_mul_underflowErrorAt, bpow_binaryRadix]
    have hηp := Model.underflowErrorAt_pos fmt
    have hu : Model.unitRoundoffAt fmt ≤ 1 / 4 := by
      rw [Model.unitRoundoffAt_eq]
      calc (2 : ℝ) ^ (-((fmt.fracWidth : ℤ) + 1)) ≤ 2 ^ (-2 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    generalize Model.roundAt fmt (Model.roundAt fmt (w * w) * w) = t at *
    generalize Model.roundAt fmt (t / 3) = d at *
    generalize Model.underflowErrorAt fmt = η at *
    generalize Model.unitRoundoffAt fmt = u at *
    rw [hη] at ha hb
    have hab : a = b := by
      by_contra hne
      have h2 : (1 : ℝ) ≤ |(a : ℝ) - b| := by
        have := Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast this
      have h3 : w - d = (a - b) * (2 * η) := by rw [ha, hb]; ring
      rw [h3, abs_mul, abs_of_pos (by linarith : 0 < 2 * η)] at hsub
      nlinarith
    have hdw : d = w := by rw [ha, hb, hab]
    -- So the third rounds to `w` itself, an error of at least `2w/3`: too much.
    have hw : 2 * η ≤ w := by
      have ha0 : 0 < a := by
        by_contra hn
        have : (a : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hn
        nlinarith
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha0
      rw [ha]; nlinarith
    rw [hdw, abs_of_nonneg (by linarith : 0 ≤ t / 3),
      abs_of_nonneg (by linarith : 0 ≤ w - t / 3)] at hdiv
    nlinarith [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ t / 3)]
  rcases lt_or_gt_of_ne hv0 with h | h
  · have := pos (-v) (generic_format_neg _ hg) (by linarith) (by linarith [(abs_le.mp hv).1])
    rwa [cubicRound_neg, neg_ne_zero] at this
  · exact pos v hg h (abs_le.mp hv).2

end conjure_dsp_lib.clip

end
