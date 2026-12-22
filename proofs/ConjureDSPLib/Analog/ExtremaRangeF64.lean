module

public import ConjureDSPLib.Analog.ExtremaF64
public import ConjureDSPLib.Analog.ExtremaExact

/-!
# Peaks and dips of an analog section in f64: no overflow

About `extrema_f64` from `src/analog/extrema.rs`. The scaling keeps every coefficient of the
section at most 2 in size, whatever its frequency, so nothing overflows on the way to the roots.
This file proves:

1. `scaledSection_f64_small`: for finite coefficients, the six coefficients of `scaledSection_f64`
   are finite and at most 2 in size, given two hypotheses about libm, `IlogbBounds_f64` and
   `ScalbnRounds_f64`.
2. `statCoefs_f64_finite`: for coefficients that are finite and at most 2 in size, the computed
   `p2`, `p1` and `p0` are finite and at most `2^7`, and the discriminant
   `p1 * p1 - 4.0 * (p2 * p0)` of `roots_f64` is finite.
3. `extrema_f64_disc_finite`: the two together, for every section of finite coefficients.
4. On the way: `Within_f64` and how it goes through an operation (`Within_f64.mul`, `.add`, `.sub`),
   and the exponents' sizes (`coefExp_f64_range`, `balance_i32_range`, `sizeExp_f64_range`), so
   that their `i32` arithmetic does not wrap.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.complex (zero_f64 halve_i32 rn add_ok_f64 sub_ok_f64 mul_ok_f64 abs_rn_le)

namespace conjure_dsp_lib.analog

/-! ## Hypotheses about libm -/

/-- The hypothesis that libm's `ilogb` of a finite `x` of nonzero value is an `e` from `-1074` to
`1023` with `|x| < 2^(e + 1)`. (Not proved here.) -/
def IlogbBounds_f64 : Prop :=
  ∀ x : Float, x.isFinite = true → real_f64 x ≠ 0 →
    -1074 ≤ (libm.ilogbModel_f64 x).val ∧ (libm.ilogbModel_f64 x).val ≤ 1023 ∧
      |real_f64 x| < 2 ^ ((libm.ilogbModel_f64 x).val + 1)

/-- The hypothesis that libm's `scalbn(x, n)`, for finite `x` with `|x·2^n| ≤ 2^1023`, is finite, of
value `x·2^n` rounded to nearest. (Not proved here.) -/
def ScalbnRounds_f64 : Prop :=
  ∀ (x : Float) (n : Std.I32), x.isFinite = true → |real_f64 x * 2 ^ n.val| ≤ 2 ^ (1023 : ℤ) →
    (libm.scalbnModel_f64 x n).isFinite = true ∧
      real_f64 (libm.scalbnModel_f64 x n) = rn (real_f64 x * 2 ^ n.val)

/-! ## Sizes of computed numbers -/

/-- `x` is finite and at most `2^k` in size. -/
def Within_f64 (k : ℕ) (x : Float) : Prop := x.isFinite = true ∧ |real_f64 x| ≤ 2 ^ (k : ℤ)

/-- Within `2^k` is within `2^m` for `k ≤ m`. -/
theorem Within_f64.mono {k m : ℕ} {x : Float} (h : Within_f64 k x) (hk : k ≤ m) :
    Within_f64 m x :=
  ⟨h.1, h.2.trans (zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hk))⟩

/-- The computed product of numbers within `2^k` and `2^m` is within `2^(k + m)`. -/
theorem Within_f64.mul {k m : ℕ} {x y : Float} (hx : Within_f64 k x) (hy : Within_f64 m y)
    (h : k + m ≤ 1023) : Within_f64 (k + m) (x * y) := by
  have hb : |real_f64 x * real_f64 y| ≤ 2 ^ ((k + m : ℕ) : ℤ) := by
    rw [abs_mul, Nat.cast_add, zpow_add₀ (by norm_num)]
    exact mul_le_mul hx.2 hy.2 (abs_nonneg _) (by positivity)
  obtain ⟨f, v⟩ := mul_ok_f64 hx.1 hy.1
    (hb.trans (zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast h)))
  exact ⟨f, by rw [v]; exact abs_rn_le _ (by omega) hb⟩

/-- `2^k + 2^k = 2^(k + 1)`. -/
theorem two_zpow_double (k : ℕ) : (2 : ℝ) ^ (k : ℤ) + 2 ^ (k : ℤ) = 2 ^ ((k + 1 : ℕ) : ℤ) := by
  rw [Nat.cast_add, zpow_add₀ (by norm_num)]; norm_num; ring

/-- The computed sum of numbers within `2^k` is within `2^(k + 1)`. -/
theorem Within_f64.add {k : ℕ} {x y : Float} (hx : Within_f64 k x) (hy : Within_f64 k y)
    (h : k + 1 ≤ 1023) : Within_f64 (k + 1) (x + y) := by
  have hb : |real_f64 x + real_f64 y| ≤ 2 ^ ((k + 1 : ℕ) : ℤ) :=
    (abs_add_le _ _).trans ((add_le_add hx.2 hy.2).trans (two_zpow_double k).le)
  obtain ⟨f, v⟩ := add_ok_f64 hx.1 hy.1
    (hb.trans (zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast h)))
  exact ⟨f, by rw [v]; exact abs_rn_le _ (by omega) hb⟩

/-- The computed difference of numbers within `2^k` is within `2^(k + 1)`. -/
theorem Within_f64.sub {k : ℕ} {x y : Float} (hx : Within_f64 k x) (hy : Within_f64 k y)
    (h : k + 1 ≤ 1023) : Within_f64 (k + 1) (x - y) := by
  have hb : |real_f64 x - real_f64 y| ≤ 2 ^ ((k + 1 : ℕ) : ℤ) :=
    (abs_sub _ _).trans ((add_le_add hx.2 hy.2).trans (two_zpow_double k).le)
  obtain ⟨f, v⟩ := sub_ok_f64 hx.1 hy.1
    (hb.trans (zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast h)))
  exact ⟨f, by rw [v]; exact abs_rn_le _ (by omega) hb⟩

/-- The constants `2.0`, `-2.0` and `4.0` are within `2`, `2` and `2^2`. -/
theorem within_constants_f64 :
    Within_f64 1 two_f64 ∧ Within_f64 1 negTwo_f64 ∧ Within_f64 2 four_f64 := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · rw [special.real_f64_of_unpack (m := 2 ^ 52) (e := -51) (h := by norm_num) rfl]; norm_num
  · rw [complex.real_f64_eq_unpacked,
      show negTwo_f64.toModel.unpack = .finite .negative (2 ^ 52) (-51) (by norm_num) from rfl,
      Model.unpackedToReal_finite]
    norm_num [Flocq.bpow_binaryRadix]
  · rw [special.real_f64_of_unpack (m := 2 ^ 52) (e := -50) (h := by norm_num) rfl]; norm_num

/-! ## The coefficients of `P` -/

/-- **No overflow from small coefficients**: for a section whose coefficients are finite and at most
2 in size, `p2`, `p1` and `p0` are finite and at most `2^7` in size, and the discriminant
`p1 * p1 - 4.0 * (p2 * p0)` is finite. -/
theorem statCoefs_f64_finite (s : SectionF64) (hn2 : Within_f64 1 s.n2) (hn1 : Within_f64 1 s.n1)
    (hn0 : Within_f64 1 s.n0) (hd2 : Within_f64 1 s.d2) (hd1 : Within_f64 1 s.d1)
    (hd0 : Within_f64 1 s.d0) :
    Within_f64 7 (statCoefs_f64 s).p2 ∧ Within_f64 7 (statCoefs_f64 s).p1 ∧
      Within_f64 7 (statCoefs_f64 s).p0 ∧
      ((statCoefs_f64 s).p1 * (statCoefs_f64 s).p1 -
        four_f64 * ((statCoefs_f64 s).p2 * (statCoefs_f64 s).p0)).isFinite = true := by
  obtain ⟨h2, hm2, h4⟩ := within_constants_f64
  have hc : Within_f64 3 (statC_f64 s) :=
    (hn0.mul hd2 (by norm_num)).sub (hn2.mul hd0 (by norm_num)) (by norm_num)
  have p2 : Within_f64 7 (statCoefs_f64 s).p2 :=
    (((hn2.mul hd1 (by norm_num)).sub (hn1.mul hd2 (by norm_num)) (by norm_num)).mul
      ((hn2.mul hd1 (by norm_num)).add (hn1.mul hd2 (by norm_num)) (by norm_num))
      (by norm_num)).add
      (h2.mul ((hn2.mul hd2 (by norm_num)).mul hc (by norm_num)) (by norm_num)) (by norm_num)
  have p0 : Within_f64 7 (statCoefs_f64 s).p0 :=
    (((hn1.mul hd0 (by norm_num)).sub (hn0.mul hd1 (by norm_num)) (by norm_num)).mul
      ((hn1.mul hd0 (by norm_num)).add (hn0.mul hd1 (by norm_num)) (by norm_num))
      (by norm_num)).add
      (h2.mul ((hn0.mul hd0 (by norm_num)).mul hc (by norm_num)) (by norm_num)) (by norm_num)
  have p1 : Within_f64 7 (statCoefs_f64 s).p1 :=
    hm2.mul (hc.mul ((hn2.mul hd0 (by norm_num)).add (hn0.mul hd2 (by norm_num)) (by norm_num))
      (by norm_num)) (by norm_num)
  exact ⟨p2, p1, p0, (((p1.mul p1 (by norm_num)).mono (m := 16) (by norm_num)).sub
    (h4.mul (p2.mul p0 (by norm_num)) (by norm_num)) (by norm_num)).1⟩

/-! ## The scaling -/

/-- Wrapping addition and subtraction of small `i32`s are exact, and halving rounds down. -/
theorem wrap_small (m n : Std.I32) (hm : |m.val| ≤ 500000) (hn : |n.val| ≤ 500000) :
    (core.num.I32.wrapping_add m n).val = m.val + n.val ∧
      (core.num.I32.wrapping_sub m n).val = m.val - n.val := by
  rw [abs_le] at hm hn
  rw [core.num.I32.wrapping_add_val_eq, core.num.I32.wrapping_sub_val_eq]
  constructor <;> exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

/-- `halve_i32` is `n / 2`, rounded down. -/
theorem halve_i32_val (n : Std.I32) : (halve_i32 n).val = n.val / 2 := by
  change (n.bv.sshiftRight 1).toInt = n.bv.toInt / 2
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; norm_num

/-- The exponent of a finite coefficient: `-100000` for a zero, else from `-1074` to `1023`, with
`|x| < 2^(e + 1)`. -/
theorem coefExp_f64_range (hl : IlogbBounds_f64) (x : Float) (hx : x.isFinite = true) :
    (real_f64 x = 0 ∧ (coefExp_f64 x).val = -100000) ∨
      (-1074 ≤ (coefExp_f64 x).val ∧ (coefExp_f64 x).val ≤ 1023 ∧
        |real_f64 x| < 2 ^ ((coefExp_f64 x).val + 1)) := by
  unfold coefExp_f64
  by_cases h : real_f64 x = 0
  · rw [complex.beq_zero_f64 x hx h]; exact Or.inl ⟨h, rfl⟩
  · rw [show (x == zero_f64) = false by simpa [bne] using complex.bne_zero_f64 _ hx h]
    exact Or.inr (hl x hx h)

/-- An exponent of a coefficient: `-100000` or from `-1074` to `1023`. -/
def IsExp (e : Std.I32) : Prop := e.val = -100000 ∨ (-1074 ≤ e.val ∧ e.val ≤ 1023)

/-- The exponent of a finite coefficient is one. -/
theorem isExp_coefExp_f64 (hl : IlogbBounds_f64) (x : Float) (hx : x.isFinite = true) :
    IsExp (coefExp_f64 x) :=
  (coefExp_f64_range hl x hx).imp (fun h => h.2) (fun h => ⟨h.1, h.2.1⟩)

/-- The balancing exponent is at most 2100 in size. -/
theorem balance_i32_range (e2 e1 e0 other : Std.I32) (h2 : IsExp e2) (h1 : IsExp e1)
    (h0 : IsExp e0) (ho : |other.val| ≤ 2100) : |(balance_i32 e2 e1 e0 other).val| ≤ 2100 := by
  have hne : ∀ e : Std.I32, IsExp e → e ≠ (-100000)#i32 → -1074 ≤ e.val ∧ e.val ≤ 1023 := by
    intro e he hn
    rcases he with h | h
    · exact absurd (IScalar.eq_of_val_eq (by rw [h]; rfl)) hn
    · exact h
  unfold balance_i32
  split_ifs with c1 c2 c3
  · obtain ⟨a, b⟩ := hne _ h2 c1.1
    obtain ⟨c, d⟩ := hne _ h0 c1.2
    rw [halve_i32_val, (wrap_small e0 e2 (abs_le.mpr (by omega)) (abs_le.mpr (by omega))).2, abs_le]
    omega
  · obtain ⟨a, b⟩ := hne _ h2 c2.1
    obtain ⟨c, d⟩ := hne _ h1 c2.2
    rw [(wrap_small e1 e2 (abs_le.mpr (by omega)) (abs_le.mpr (by omega))).2, abs_le]; omega
  · obtain ⟨a, b⟩ := hne _ h1 c3.1
    obtain ⟨c, d⟩ := hne _ h0 c3.2
    rw [(wrap_small e0 e1 (abs_le.mpr (by omega)) (abs_le.mpr (by omega))).2, abs_le]; omega
  · exact ho

/-- `larger_i32` is the maximum. -/
theorem larger_i32_val (m n : Std.I32) : (larger_i32 m n).val = max m.val n.val := by
  unfold larger_i32
  split_ifs with h
  · have : n.val ≤ m.val := h
    omega
  · have : ¬ n.val ≤ m.val := h
    omega

/-- `sizeExp_f64` is the largest of `e2 + 2k`, `e1 + k` and `e0`, for exponents `e2`, `e1` and `e0`
of coefficients and `|k| ≤ 2100`. -/
theorem sizeExp_f64_range (k : Std.I32) (x2 x1 x0 : Float) (hk : |k.val| ≤ 2100)
    (h2 : IsExp (coefExp_f64 x2)) (h1 : IsExp (coefExp_f64 x1)) :
    (sizeExp_f64 k x2 x1 x0).val = max (max ((coefExp_f64 x2).val + 2 * k.val)
      ((coefExp_f64 x1).val + k.val)) (coefExp_f64 x0).val := by
  have hk' := abs_le.mp hk
  have e1 := (wrap_small k k (abs_le.mpr (by omega)) (abs_le.mpr (by omega))).1
  unfold IsExp at h2 h1
  unfold sizeExp_f64
  rw [larger_i32_val, larger_i32_val,
    (wrap_small (coefExp_f64 x2) _ (abs_le.mpr (by omega)) (abs_le.mpr (by omega))).1,
    (wrap_small (coefExp_f64 x1) k (abs_le.mpr (by omega)) (abs_le.mpr (by omega))).1, e1]
  omega

/-- A coefficient scaled by `2^n` with `e + n ≤ 0` for its exponent `e` is within 2. -/
theorem scalbn_within (hl : IlogbBounds_f64) (hs : ScalbnRounds_f64) (x : Float)
    (hx : x.isFinite = true) (n : Std.I32) (h : (coefExp_f64 x).val + n.val ≤ 0) :
    Within_f64 1 (libm.scalbnModel_f64 x n) := by
  have hb : |real_f64 x * 2 ^ n.val| ≤ 2 ^ ((1 : ℕ) : ℤ) := by
    rcases coefExp_f64_range hl x hx with ⟨h0, _⟩ | ⟨_, _, hlt⟩
    · rw [h0, zero_mul, abs_zero]; positivity
    · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n.val)]
      refine (mul_le_mul_of_nonneg_right hlt.le (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  obtain ⟨f, v⟩ := hs x n hx (hb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  exact ⟨f, by rw [v]; exact abs_rn_le _ (by norm_num) hb⟩

/-- The coefficients of one quadratic, scaled by `2^(2k - m)`, `2^(k - m)` and `2^-m` with
`m = sizeExp_f64 k x2 x1 x0`, are within 2. -/
theorem scaledQuad_small (hl : IlogbBounds_f64) (hs : ScalbnRounds_f64) (k : Std.I32)
    (hk : |k.val| ≤ 2100) (x2 x1 x0 : Float) (h2 : x2.isFinite = true) (h1 : x1.isFinite = true)
    (h0 : x0.isFinite = true) :
    Within_f64 1 (libm.scalbnModel_f64 x2 (core.num.I32.wrapping_sub
        (core.num.I32.wrapping_add k k) (sizeExp_f64 k x2 x1 x0))) ∧
      Within_f64 1 (libm.scalbnModel_f64 x1 (core.num.I32.wrapping_sub k
        (sizeExp_f64 k x2 x1 x0))) ∧
      Within_f64 1 (libm.scalbnModel_f64 x0 (core.num.I32.wrapping_sub 0#i32
        (sizeExp_f64 k x2 x1 x0))) := by
  have g2 := isExp_coefExp_f64 hl x2 h2
  have g1 := isExp_coefExp_f64 hl x1 h1
  have g0 := isExp_coefExp_f64 hl x0 h0
  have hm := sizeExp_f64_range k x2 x1 x0 hk g2 g1
  unfold IsExp at g2 g1 g0
  have hk' := abs_le.mp hk
  have h2k := (wrap_small k k (abs_le.mpr (by omega)) (abs_le.mpr (by omega))).1
  have hz : (0#i32 : Std.I32).val = 0 := rfl
  have hmb : |(sizeExp_f64 k x2 x1 x0).val| ≤ 500000 := by rw [abs_le]; omega
  have m2 : (coefExp_f64 x2).val + 2 * k.val ≤ (sizeExp_f64 k x2 x1 x0).val := by omega
  have m1 : (coefExp_f64 x1).val + k.val ≤ (sizeExp_f64 k x2 x1 x0).val := by omega
  have m0 : (coefExp_f64 x0).val ≤ (sizeExp_f64 k x2 x1 x0).val := by omega
  have key : ∀ (x : Float) (hx : x.isFinite = true) (a b : Std.I32), |a.val| ≤ 500000 →
      |b.val| ≤ 500000 → (coefExp_f64 x).val + a.val ≤ b.val →
      Within_f64 1 (libm.scalbnModel_f64 x (core.num.I32.wrapping_sub a b)) := by
    intro x hx a b ha hb hab
    exact scalbn_within hl hs x hx _ (by rw [(wrap_small a b ha hb).2]; omega)
  exact ⟨key _ h2 _ _ (by rw [h2k, abs_le]; omega) hmb (by omega),
    key _ h1 _ _ (hk.trans (by norm_num)) hmb m1,
    key _ h0 _ _ (by rw [hz]; norm_num) hmb (by omega)⟩

/-- **The scaled coefficients are small**: for a section of finite coefficients, all six of
`scaledSection_f64` are finite and at most 2 in size, given `IlogbBounds_f64` and
`ScalbnRounds_f64`. -/
theorem scaledSection_f64_small (hl : IlogbBounds_f64) (hs : ScalbnRounds_f64) (s : SectionF64)
    (h : allFinite_f64 s = true) :
    Within_f64 1 (scaledSection_f64 s).n2 ∧ Within_f64 1 (scaledSection_f64 s).n1 ∧
      Within_f64 1 (scaledSection_f64 s).n0 ∧ Within_f64 1 (scaledSection_f64 s).d2 ∧
      Within_f64 1 (scaledSection_f64 s).d1 ∧ Within_f64 1 (scaledSection_f64 s).d0 := by
  simp only [allFinite_f64, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6⟩ := h
  have he := isExp_coefExp_f64 hl
  have hk : |(freqExp_f64 s).val| ≤ 2100 :=
    balance_i32_range _ _ _ _ (he _ f4) (he _ f5) (he _ f6)
      (balance_i32_range _ _ _ _ (he _ f1) (he _ f2) (he _ f3) (by decide))
  obtain ⟨a, b, c⟩ := scaledQuad_small hl hs (freqExp_f64 s) hk _ _ _ f1 f2 f3
  obtain ⟨d, e, f⟩ := scaledQuad_small hl hs (freqExp_f64 s) hk _ _ _ f4 f5 f6
  exact ⟨a, b, c, d, e, f⟩

/-- **Nothing overflows on the way to the roots**: for every section of finite coefficients, the
coefficients `p2`, `p1` and `p0` that `extrema_f64` computes are finite and at most `2^7` in size,
and so is finite the discriminant `p1 * p1 - 4.0 * (p2 * p0)`, given `IlogbBounds_f64` and
`ScalbnRounds_f64`. -/
theorem extrema_f64_disc_finite (hl : IlogbBounds_f64) (hs : ScalbnRounds_f64) (s : SectionF64)
    (h : allFinite_f64 s = true) :
    Within_f64 7 (statCoefs_f64 (normal_f64 s).s).p2 ∧
      Within_f64 7 (statCoefs_f64 (normal_f64 s).s).p1 ∧
      Within_f64 7 (statCoefs_f64 (normal_f64 s).s).p0 ∧
      ((statCoefs_f64 (normal_f64 s).s).p1 * (statCoefs_f64 (normal_f64 s).s).p1 -
        four_f64 * ((statCoefs_f64 (normal_f64 s).s).p2 *
          (statCoefs_f64 (normal_f64 s).s).p0)).isFinite = true := by
  obtain ⟨a, b, c, d, e, f⟩ := scaledSection_f64_small hl hs s h
  exact statCoefs_f64_finite _ a b c d e f

end conjure_dsp_lib.analog

end
