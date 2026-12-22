module

public import ConjureDSPLib.Complex.ErrorFree
public import ConjureDSPLib.Complex.BridgeF64
public import ConjureDSPLib.Special.Basic
public import ConjureDSPLib.Stft.BridgeF64

/-!
# The discriminant in f64: error-free products and sums

About the private helpers of `quad_roots_f64` in `src/complex.rs`, as Aeneas translated them, each
operation in Lean's `Float` (IEEE binary64). With `u = 2^-53`, this file proves:

1. `split_f64_eq`, `two_prod_f64_eq`, `two_sum_f64_eq`, `add_product_f64_eq`, `disc_f64_eq`: each
   helper never fails and returns exactly the formula below (`split_f64V`, `twoProd_f64`,
   `twoSum_f64`, `addProduct_f64`, `discr_f64`), in the code's order and grouping.
2. `split_f64_exact`: a normal number of size at most `2^990` is split exactly into two of at most
   26 bits.
3. `two_prod_f64_exact`: the product and its error: `p + e = x·y` exactly, for finite `x`, `y` of
   size at most `2^990`, either of value 0 or both normal with
   `2^-968 ≤ |x·y| ≤ 2^1020`.
4. `two_sum_f64_exact`: the sum and its error: `s + f = x + y` exactly, for finite `x`, `y` of size
   at most `2^1020`.
5. `disc_f64_re_error`, `disc_f64_im_error`: when every part of `a`, `b` and `c` is 0 or of size
   from `2^-480` to `2^480`, each part of the computed `d` is within `u·|D| + 80·u²·M` of the
   same part `D` of `b² - 4ac`, `M` the sum of the sizes of the products it adds. So the part is
   accurate to nearly the last digit even when most of `M` cancels.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.complex

/-! ## The formulas -/

/-- The binary64 number `2^27 + 1`. -/
def splitter_f64 : Float := Float.ofBits 4728779608772575232

/-- Veltkamp's splitting: `g = C * x`, `h = g - (g - x)`, and the pair `(h, x - h)`. -/
def splitPair_f64 (x : Float) : Float × Float :=
  let g := splitter_f64 * x
  let h := g - (g - x)
  (h, x - h)

/-- Dekker's product: `p = x * y` and `xl * yl - (((p - xh * yh) - xl * yh) - xh * yl)`. -/
def twoProd_f64 (x y : Float) : Float × Float :=
  let p := x * y
  let xs := splitPair_f64 x
  let ys := splitPair_f64 y
  (p, xs.2 * ys.2 - (((p - xs.1 * ys.1) - xs.2 * ys.1) - xs.1 * ys.2))

/-- The sum `s = x + y` and `y - (s - x)` when `|x| >= |y|`, else `x - (s - y)`. -/
def twoSum_f64 (x y : Float) : Float × Float :=
  let s := x + y
  if core.f64.abs x >= core.f64.abs y then (s, y - (s - x)) else (s, x - (s - y))

/-- Adds the product `x * y` to the sum `t.1` and the two rounding errors to `t.2`. -/
def addProduct_f64 (t : Float × Float) (x y : Float) : Float × Float :=
  let pe := twoProd_f64 x y
  let sf := twoSum_f64 t.1 pe.1
  (sf.1, t.2 + (pe.2 + sf.2))

/-! ## Single operations without overflow -/

theorem two_pow_1023_le_maxFinite_f64 : (2 : ℝ) ^ (1023 : ℤ) ≤ maxFinite_f64 := by
  refine le_trans (le_of_eq ?_) maxFinite_f64_ge
  rw [show (1023 : ℤ) = ((3 + 1020 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_add]
  norm_num

/-- A finite sum of values: finite, and the rounded exact sum. -/
theorem add_ok_f64 {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (h : |real_f64 x + real_f64 y| ≤ 2 ^ (1023 : ℤ)) :
    (x + y).isFinite = true ∧ real_f64 (x + y) = rn (real_f64 x + real_f64 y) := by
  have hf := isFinite_add_f64 x y hx hy (h.trans two_pow_1023_le_maxFinite_f64)
  exact ⟨hf, real_add_f64 x y hx hy hf⟩

/-- A difference that does not overflow: finite, and the rounded exact difference. -/
theorem sub_ok_f64 {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (h : |real_f64 x - real_f64 y| ≤ 2 ^ (1023 : ℤ)) :
    (x - y).isFinite = true ∧ real_f64 (x - y) = rn (real_f64 x - real_f64 y) := by
  have hf := isFinite_sub_f64 x y hx hy (h.trans two_pow_1023_le_maxFinite_f64)
  exact ⟨hf, real_sub_f64 x y hx hy hf⟩

/-- A product that does not overflow: finite, and the rounded exact product. -/
theorem mul_ok_f64 {x y : Float} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (h : |real_f64 x * real_f64 y| ≤ 2 ^ (1023 : ℤ)) :
    (x * y).isFinite = true ∧ real_f64 (x * y) = rn (real_f64 x * real_f64 y) := by
  have hf := isFinite_mul_f64 x y hx hy (h.trans two_pow_1023_le_maxFinite_f64)
  exact ⟨hf, real_mul_f64 x y hx hy hf⟩

/-- The value of a finite number is on the grid. -/
theorem onGrid_real_f64 {x : Float} (hx : x.isFinite = true) : OnGrid (real_f64 x) :=
  mid_side.genericFormat_real_f64 x hx

/-- Rounding does not leave a power of two behind: `|x| ≤ 2^k` gives `|rn x| ≤ 2^k`. -/
theorem abs_rn_le {x : ℝ} (k : ℤ) (hk : -1074 ≤ k) (h : |x| ≤ 2 ^ k) : |rn x| ≤ 2 ^ k := by
  have hg : rn ((2 : ℝ) ^ k) = 2 ^ k := by
    simpa using rn_of_onGrid (onGrid_int 1 k (by norm_num) hk)
  have hn : rn (-(2 : ℝ) ^ k) = -2 ^ k := by
    rw [show rn (-(2 : ℝ) ^ k) = -rn (2 ^ k) from Model.roundAt_neg _ _, hg]
  have h1 := Model.roundAt_mono FloatFormat.binary64 (abs_le.mp h).1
  have h2 := Model.roundAt_mono FloatFormat.binary64 (abs_le.mp h).2
  change rn _ ≤ rn _ at h1 h2
  rw [hn] at h1; rw [hg] at h2
  exact abs_le.mpr ⟨h1, h2⟩

/-- The value of `2^27 + 1`. -/
theorem splitter_f64_real : splitter_f64.isFinite = true ∧ real_f64 splitter_f64 = 134217729 := by
  refine ⟨by decide, ?_⟩
  rw [special.real_f64_of_unpack (m := 4503599660924928) (e := -25) (h := by norm_num) rfl]
  norm_num

/-! ## Splitting -/

/-- A number is **normal** when its size is at least `2^-1022`. -/
theorem exists_normal_mantissa {x : ℝ} (hx : OnGrid x) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |x|) :
    ∃ m e : ℤ, x = m * 2 ^ e ∧ 2 ^ 52 ≤ |m| ∧ |m| < 2 ^ 53 ∧ -1074 ≤ e := by
  have h0 : 0 < |x| := lt_of_lt_of_le (by positivity) h
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow h0 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨k, hk⟩ := clip.exists_int_mul_of_genericFormat FloatFormat.binary64 x n hx hn1
  rw [show (FloatFormat.binary64.fracWidth : ℤ) = 52 by decide] at hk
  have hn : -1023 < n := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (h.trans_lt hn2)
    omega
  have hp : (0 : ℝ) < 2 ^ (n - 52) := by positivity
  obtain ⟨q, rfl⟩ : ∃ q, n = 52 + q := ⟨n - 52, by ring⟩
  rw [show 52 + q - 52 = q by ring] at hp hk
  rw [hk, abs_mul, abs_of_pos hp] at hn1 hn2
  rw [zpow_add₀ (by norm_num)] at hn1
  rw [show 52 + q + 1 = 53 + q by ring, zpow_add₀ (by norm_num)] at hn2
  refine ⟨k, q, hk, ?_, ?_, by omega⟩
  · have := le_of_mul_le_mul_right hn1 hp
    exact_mod_cast this
  · have := lt_of_mul_lt_mul_right hn2 hp.le
    exact_mod_cast this

/-- The splitting of any finite number of size at most `2^990`: both halves are finite, with the
values of the rounded formula, `h` at most `2^1020` in size. -/
theorem splitPair_f64_real (x : Float) (hx : x.isFinite = true) (h : |real_f64 x| ≤ 2 ^ (990 : ℤ)) :
    let X := real_f64 x
    let H := rn (rn (134217729 * X) - rn (rn (134217729 * X) - X))
    (splitPair_f64 x).1.isFinite = true ∧ (splitPair_f64 x).2.isFinite = true ∧
      real_f64 (splitPair_f64 x).1 = H ∧ real_f64 (splitPair_f64 x).2 = rn (X - H) := by
  intro X H
  obtain ⟨hcf, hcv⟩ := splitter_f64_real
  have two : ∀ {a b : ℝ} (k : ℤ), |a| ≤ 2 ^ k → |b| ≤ 2 ^ k → |a - b| ≤ 2 ^ (k + 1) := by
    intro a b k ha hb
    rw [zpow_add_one₀ (by norm_num)]
    linarith [abs_sub a b]
  have up : ∀ {a : ℝ} (j k : ℤ), j ≤ k → |a| ≤ 2 ^ j → |a| ≤ (2 : ℝ) ^ k := fun j k hjk ha =>
    ha.trans (zpow_le_zpow_right₀ (by norm_num) hjk)
  have h1 : |134217729 * X| ≤ 2 ^ (1018 : ℤ) := by
    rw [abs_mul, show (1018 : ℤ) = 28 + 990 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul (by norm_num [abs_of_pos]) h (abs_nonneg _) (by positivity)
  obtain ⟨gf, gv⟩ := mul_ok_f64 hcf hx (by rw [hcv]; exact up _ _ (by norm_num) h1)
  rw [hcv] at gv
  have hg : |rn (134217729 * X)| ≤ 2 ^ (1018 : ℤ) := abs_rn_le _ (by norm_num) h1
  have h2 : |rn (134217729 * X) - X| ≤ 2 ^ (1019 : ℤ) := two 1018 hg (up _ _ (by norm_num) h)
  obtain ⟨tf, tv⟩ := sub_ok_f64 gf hx (by rw [gv]; exact up _ _ (by norm_num) h2)
  rw [gv] at tv
  have h3 : |rn (134217729 * X) - rn (rn (134217729 * X) - X)| ≤ 2 ^ (1020 : ℤ) :=
    two 1019 (up _ _ (by norm_num) hg) (abs_rn_le _ (by norm_num) h2)
  obtain ⟨hf, hv⟩ := sub_ok_f64 gf tf (by rw [gv, tv]; exact up _ _ (by norm_num) h3)
  rw [gv, tv] at hv
  have h4 : |X - H| ≤ 2 ^ (1021 : ℤ) :=
    two 1020 (up _ _ (by norm_num) h) (abs_rn_le _ (by norm_num) h3)
  obtain ⟨lf, lv⟩ := sub_ok_f64 hx hf (by rw [hv]; exact up _ _ (by norm_num) h4)
  rw [hv] at lv
  exact ⟨hf, lf, hv, lv⟩

/-- **The splitting is exact**: for finite normal `x` of size at most `2^990`, with
`(h, l) = splitPair_f64 x`, both finite, `h + l = x`, and `h = a·2^27·2^e`, `l = b·2^e` with whole
`|a|, |b| ≤ 2^26`: at most 26 significant bits each. -/
theorem split_f64_exact (x : Float) (hx : x.isFinite = true)
    (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |real_f64 x|) (h2 : |real_f64 x| ≤ 2 ^ (990 : ℤ)) :
    (splitPair_f64 x).1.isFinite = true ∧ (splitPair_f64 x).2.isFinite = true ∧
      real_f64 (splitPair_f64 x).1 + real_f64 (splitPair_f64 x).2 = real_f64 x ∧
      ∃ a b e : ℤ, real_f64 (splitPair_f64 x).1 = a * 2 ^ 27 * 2 ^ e ∧
        real_f64 (splitPair_f64 x).2 = b * 2 ^ e ∧ |a| ≤ 2 ^ 26 ∧ |b| ≤ 2 ^ 26 := by
  obtain ⟨m, e, hX, hm1, hm2, he⟩ := exists_normal_mantissa (onGrid_real_f64 hx) h1
  obtain ⟨hf, lf, hv, lv⟩ := splitPair_f64_real x hx h2
  obtain ⟨a, b, ha, hb, hab, hbb, hs⟩ := split_real m e hm1 hm2 he
  rw [← hX] at ha hb
  rw [← hv] at ha hb lv
  rw [← lv] at hb
  refine ⟨hf, lf, ?_, a, b, e, ?_, hb, hab, hbb⟩
  · rw [ha, hb, hX, ← hs]; push_cast; ring
  · rw [ha]; push_cast; ring

/-! ## Products -/

/-- **The product and its rounding error, exactly.** For finite `x`, `y` of size at most `2^990`,
either one of them of value 0, or both normal with `2^-968 ≤ |x·y| ≤ 2^1020`: with
`(p, e) = twoProd_f64 x y`, both finite, `p` is `x·y` rounded and `p + e = x·y`. -/
theorem two_prod_f64_exact (x y : Float) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hx2 : |real_f64 x| ≤ 2 ^ (990 : ℤ)) (hy2 : |real_f64 y| ≤ 2 ^ (990 : ℤ))
    (h : real_f64 x = 0 ∨ real_f64 y = 0 ∨
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |real_f64 x| ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |real_f64 y| ∧
        (2 : ℝ) ^ (-968 : ℤ) ≤ |real_f64 x * real_f64 y| ∧
        |real_f64 x * real_f64 y| ≤ 2 ^ (1020 : ℤ))) :
    (twoProd_f64 x y).1.isFinite = true ∧ (twoProd_f64 x y).2.isFinite = true ∧
      real_f64 (twoProd_f64 x y).1 = rn (real_f64 x * real_f64 y) ∧
      real_f64 (twoProd_f64 x y).1 + real_f64 (twoProd_f64 x y).2 =
        real_f64 x * real_f64 y := by
  obtain ⟨xhf, xlf, xhv, xlv⟩ := splitPair_f64_real x hx hx2
  obtain ⟨yhf, ylf, yhv, ylv⟩ := splitPair_f64_real y hy hy2
  have r0 : rn 0 = 0 := Model.roundAt_zero _
  have hbig : (0 : ℝ) ≤ 2 ^ (1023 : ℤ) := by positivity
  unfold twoProd_f64
  set xh := (splitPair_f64 x).1
  set xl := (splitPair_f64 x).2
  set yh := (splitPair_f64 y).1
  set yl := (splitPair_f64 y).2
  -- Either every product is 0, or every operation is exact.
  have hz : (real_f64 x = 0 → real_f64 xh = 0 ∧ real_f64 xl = 0) ∧
      (real_f64 y = 0 → real_f64 yh = 0 ∧ real_f64 yl = 0) := by
    constructor <;> intro h0
    · rw [xhv, xlv, h0]; simp [r0]
    · rw [yhv, ylv, h0]; simp [r0]
  by_cases h0 : real_f64 x = 0 ∨ real_f64 y = 0
  · have hp : real_f64 x * real_f64 y = 0 := by rcases h0 with h | h <;> simp [h]
    have hhl : real_f64 xh * real_f64 yh = 0 ∧ real_f64 xl * real_f64 yh = 0 ∧
        real_f64 xh * real_f64 yl = 0 ∧ real_f64 xl * real_f64 yl = 0 := by
      rcases h0 with h | h
      · obtain ⟨a, b⟩ := hz.1 h; simp [a, b]
      · obtain ⟨a, b⟩ := hz.2 h; simp [a, b]
    obtain ⟨z1, z2, z3, z4⟩ := hhl
    obtain ⟨pf, pv⟩ := mul_ok_f64 hx hy (by rw [hp, abs_zero]; exact hbig)
    obtain ⟨f1, v1⟩ := mul_ok_f64 xhf yhf (by rw [z1, abs_zero]; exact hbig)
    obtain ⟨f2, v2⟩ := mul_ok_f64 xlf yhf (by rw [z2, abs_zero]; exact hbig)
    obtain ⟨f3, v3⟩ := mul_ok_f64 xhf ylf (by rw [z3, abs_zero]; exact hbig)
    obtain ⟨f4, v4⟩ := mul_ok_f64 xlf ylf (by rw [z4, abs_zero]; exact hbig)
    rw [hp, r0] at pv; rw [z1, r0] at v1; rw [z2, r0] at v2; rw [z3, r0] at v3
    rw [z4, r0] at v4
    obtain ⟨g1, w1⟩ := sub_ok_f64 pf f1 (by rw [pv, v1, sub_zero, abs_zero]; exact hbig)
    rw [pv, v1, sub_zero, r0] at w1
    obtain ⟨g2, w2⟩ := sub_ok_f64 g1 f2 (by rw [w1, v2, sub_zero, abs_zero]; exact hbig)
    rw [w1, v2, sub_zero, r0] at w2
    obtain ⟨g3, w3⟩ := sub_ok_f64 g2 f3 (by rw [w2, v3, sub_zero, abs_zero]; exact hbig)
    rw [w2, v3, sub_zero, r0] at w3
    obtain ⟨g4, w4⟩ := sub_ok_f64 f4 g3 (by rw [v4, w3, sub_zero, abs_zero]; exact hbig)
    rw [v4, w3, sub_zero, r0] at w4
    exact ⟨pf, g4, by rw [pv, hp, r0], by rw [pv, w4, hp, add_zero]⟩
  · push Not at h0
    obtain ⟨hx1, hy1, hlo, hhi⟩ := (h.resolve_left h0.1).resolve_left h0.2
    obtain ⟨m, ex, hX, hm1, hm2, hex⟩ := exists_normal_mantissa (onGrid_real_f64 hx) hx1
    obtain ⟨n, ey, hY, hn1, hn2, hey⟩ := exists_normal_mantissa (onGrid_real_f64 hy) hy1
    obtain ⟨a, b, ea, eb, hab, hbb, hs⟩ := split_real m ex hm1 hm2 hex
    obtain ⟨c, d, ec, ed, hcb, hdb, ht⟩ := split_real n ey hn1 hn2 hey
    rw [← hX] at ea eb
    rw [← xhv] at ea eb xlv
    rw [← xlv] at eb
    rw [← hY] at ec ed
    rw [← yhv] at ec ed ylv
    rw [← ylv] at ed
    have hpow : ∀ j k : ℤ, j ≤ k → (2 : ℝ) ^ j ≤ 2 ^ k := fun j k hjk =>
      zpow_le_zpow_right₀ (by norm_num) hjk
    have hV : (0 : ℝ) < 2 ^ ex * 2 ^ ey := by positivity
    have habs : |real_f64 x * real_f64 y| = |(m : ℝ)| * |(n : ℝ)| * (2 ^ ex * 2 ^ ey) := by
      rw [hX, hY, show (m : ℝ) * 2 ^ ex * (n * 2 ^ ey) = m * n * (2 ^ ex * 2 ^ ey) by ring,
        abs_mul, abs_mul, abs_of_pos hV]
    have hm1' : (2 : ℝ) ^ 52 ≤ |(m : ℝ)| := by exact_mod_cast hm1
    have hn1' : (2 : ℝ) ^ 52 ≤ |(n : ℝ)| := by exact_mod_cast hn1
    have hm2' : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm2
    have hn2' : |(n : ℝ)| < 2 ^ 53 := by exact_mod_cast hn2
    have he : -1074 ≤ ex + ey := by
      have h1 : (2 : ℝ) ^ (-968 : ℤ) < 2 ^ (106 + (ex + ey)) := by
        refine hlo.trans_lt ?_
        rw [habs, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num) ex]
        apply mul_lt_mul_of_pos_right _ hV
        calc |(m : ℝ)| * |(n : ℝ)| < 2 ^ 53 * 2 ^ 53 :=
              mul_lt_mul'' hm2' hn2' (abs_nonneg _) (abs_nonneg _)
          _ = 2 ^ (106 : ℤ) := by norm_num
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h1
      omega
    -- `V = 2^ex·2^ey` is at most `2^916`.
    have hVle : 2 ^ ex * 2 ^ ey ≤ (2 : ℝ) ^ (916 : ℤ) := by
      have h1 : (2 : ℝ) ^ (104 : ℤ) * (2 ^ ex * 2 ^ ey) ≤ 2 ^ (104 : ℤ) * 2 ^ (916 : ℤ) := by
        rw [← zpow_add₀ (by norm_num) 104 916]
        refine le_trans ?_ hhi
        rw [habs]
        apply mul_le_mul_of_nonneg_right _ hV.le
        calc (2 : ℝ) ^ (104 : ℤ) = 2 ^ 52 * 2 ^ 52 := by norm_num
          _ ≤ _ := mul_le_mul hm1' hn1' (by positivity) (abs_nonneg _)
      exact le_of_mul_le_mul_left h1 (by positivity)
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ :=
      twoProd_real m ex a b n ey c d hm1 hm2 hn1 hn2 hab hbb hcb hdb hs ht he
    rw [← ea, ← ec] at o1 o5
    rw [← eb, ← ec] at o2
    rw [← ea, ← ed] at o3
    rw [← eb, ← ed] at o4
    rw [← ea, ← eb, ← ec] at o6
    rw [← ea, ← eb, ← ec, ← ed] at o7
    rw [← hX, ← hY] at o5 o6 o7 o8
    -- Sizes.
    have sz : ∀ (u v : ℤ) (k : ℕ) (w : ℝ), |u| ≤ 2 ^ 26 → |v| ≤ 2 ^ 26 → k ≤ 54 →
        w = u * v * 2 ^ k * (2 ^ ex * 2 ^ ey) → |w| ≤ 2 ^ (1022 : ℤ) := by
      intro u v k w hu hv hk hw
      have hu' : |(u : ℝ)| ≤ 2 ^ 26 := by exact_mod_cast hu
      have hv' : |(v : ℝ)| ≤ 2 ^ 26 := by exact_mod_cast hv
      rw [hw, abs_mul, abs_mul, abs_mul, abs_of_pos hV, abs_of_pos (by positivity : (0:ℝ) < 2 ^ k),
        show (1022 : ℤ) = 106 + 916 by norm_num, zpow_add₀ (by norm_num)]
      refine mul_le_mul ?_ hVle hV.le (by positivity)
      calc |(u : ℝ)| * |(v : ℝ)| * 2 ^ k ≤ 2 ^ 26 * 2 ^ 26 * 2 ^ 54 := by
            gcongr
            norm_num
        _ = 2 ^ (106 : ℤ) := by norm_num
    have s1 := sz a c 54 (real_f64 xh * real_f64 yh) hab hcb le_rfl
      (by rw [ea, ec]; push_cast; ring)
    have s2 : |real_f64 xl * real_f64 yh| ≤ 2 ^ (995 : ℤ) := by
      have := sz b c 54 (real_f64 xl * real_f64 yh * 2 ^ 27) hbb hcb le_rfl
        (by rw [eb, ec]; push_cast; ring)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 27),
        show (1022 : ℤ) = 995 + 27 by norm_num, zpow_add₀ (by norm_num)] at this
      exact le_of_mul_le_mul_right this (by positivity)
    have s3 : |real_f64 xh * real_f64 yl| ≤ 2 ^ (995 : ℤ) := by
      have := sz a d 54 (real_f64 xh * real_f64 yl * 2 ^ 27) hab hdb le_rfl
        (by rw [ea, ed]; push_cast; ring)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 27),
        show (1022 : ℤ) = 995 + 27 by norm_num, zpow_add₀ (by norm_num)] at this
      exact le_of_mul_le_mul_right this (by positivity)
    have s4 := sz b d 0 (real_f64 xl * real_f64 yl) hbb hdb (by norm_num)
      (by rw [eb, ed]; push_cast; ring)
    have hxy : real_f64 x * real_f64 y = real_f64 xh * real_f64 yh + real_f64 xl * real_f64 yh +
        real_f64 xh * real_f64 yl + real_f64 xl * real_f64 yl := by
      rw [hX, hY, ea, eb, ec, ed, ← hs, ← ht]; push_cast; ring
    have hT : (2 : ℝ) ^ (1023 : ℤ) = 2 * 2 ^ (1022 : ℤ) := by
      rw [show (1023 : ℤ) = 1022 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; ring
    have hU : (2 : ℝ) ^ (1022 : ℤ) = 4 * 2 ^ (1020 : ℤ) := by
      rw [show (1022 : ℤ) = 1020 + 2 by norm_num, zpow_add₀ (by norm_num)]; ring
    have hW : (2 : ℝ) ^ (995 : ℤ) ≤ 2 ^ (1020 : ℤ) := hpow _ _ (by norm_num)
    have hP : (0 : ℝ) < 2 ^ (1020 : ℤ) := by positivity
    have sp : |rn (real_f64 x * real_f64 y)| ≤ 2 ^ (1020 : ℤ) := abs_rn_le _ (by norm_num) hhi
    have hsmall := hpow 1020 1023 (by norm_num)
    have hsmall2 := hpow 1022 1023 (by norm_num)
    obtain ⟨pf, pv⟩ := mul_ok_f64 hx hy (hhi.trans hsmall)
    obtain ⟨f1, v1⟩ := mul_ok_f64 xhf yhf (s1.trans hsmall2)
    obtain ⟨f2, v2⟩ := mul_ok_f64 xlf yhf (s2.trans (hW.trans hsmall))
    obtain ⟨f3, v3⟩ := mul_ok_f64 xhf ylf (s3.trans (hW.trans hsmall))
    obtain ⟨f4, v4⟩ := mul_ok_f64 xlf ylf (s4.trans hsmall2)
    rw [rn_of_onGrid o1] at v1
    rw [rn_of_onGrid o2] at v2
    rw [rn_of_onGrid o3] at v3
    rw [rn_of_onGrid o4] at v4
    generalize real_f64 xh * real_f64 yh = P1 at *
    generalize real_f64 xl * real_f64 yh = P2 at *
    generalize real_f64 xh * real_f64 yl = P3 at *
    have s4' : |real_f64 xl * real_f64 yl| ≤ 2 ^ (1020 : ℤ) := by
      have := sz b d 2 (real_f64 xl * real_f64 yl * 2 ^ 2) hbb hdb (by norm_num)
        (by rw [eb, ed]; push_cast; ring)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 2), hU] at this
      linarith
    generalize hP4 : real_f64 xl * real_f64 yl = P4 at *
    generalize hR : rn (real_f64 x * real_f64 y) = R at *
    rw [hU] at s1 hT
    clear hU hsmall2
    generalize (2 : ℝ) ^ (1020 : ℤ) = T at *
    generalize (2 : ℝ) ^ (995 : ℤ) = T' at *
    rw [abs_le] at s1 s2 s3 s4' sp
    obtain ⟨g1, w1⟩ := sub_ok_f64 pf f1 (by
      rw [pv, v1, abs_le, hT]; constructor <;> linarith only [hP, hW, s1.1, s1.2, sp.1, sp.2])
    rw [pv, v1, rn_of_onGrid o5] at w1
    obtain ⟨g2, w2⟩ := sub_ok_f64 g1 f2 (by
      rw [w1, v2, abs_le, hT]
      constructor <;> linarith only [hP, hW, s1.1, s1.2, sp.1, sp.2, s2.1, s2.2])
    rw [w1, v2, rn_of_onGrid o6] at w2
    obtain ⟨g3, w3⟩ := sub_ok_f64 g2 f3 (by
      rw [w2, v3, abs_le, hT]
      constructor <;> linarith only [hP, hW, s1.1, s1.2, sp.1, sp.2, s2.1, s2.2, s3.1, s3.2])
    rw [w2, v3, rn_of_onGrid o7] at w3
    have hlast : P4 - (R - P1 - P2 - P3) = real_f64 x * real_f64 y - R := by rw [hxy]; ring
    obtain ⟨g4, w4⟩ := sub_ok_f64 f4 g3 (by
      rw [v4, w3, abs_le, hT]
      constructor <;> linarith only [hP, hW, s1.1, s1.2, sp.1, sp.2, s2.1, s2.2, s3.1, s3.2, s4'.1, s4'.2])
    rw [v4, w3, hlast, rn_of_onGrid o8] at w4
    exact ⟨pf, g4, pv, by rw [pv, w4]; ring⟩

end conjure_dsp_lib.complex

end
