module

public import ConjureDSPLib.Complex.ErrorFree
public import ConjureDSPLib.Complex.BridgeF64
public import ConjureDSPLib.Special.Basic

/-!
# The discriminant in f64: error-free products and sums

About the private helpers of `quad_roots_f64` in `src/complex.rs`, as Aeneas translated them, each
operation in Lean's `Float` (IEEE binary64). With `u = 2^-53`, this file proves:

1. `split_f64_eq`, `two_prod_f64_eq`, `two_sum_f64_eq`, `add_product_f64_eq`, `disc_f64_eq`: each
   helper never fails and returns exactly the formula below (`splitPair_f64`, `twoProd_f64`,
   `twoSum_f64`, `addProduct_f64`, `discr_f64`), in the code's order and grouping.
2. `split_f64_exact`: a normal number of size at most `2^990` is split exactly into two of at most
   26 bits.
3. `two_prod_f64_exact`: the product and its error: `p + e = x·y` exactly, for finite `x`, `y` of
   size at most `2^990`, either of value 0 or both normal with
   `2^-968 ≤ |x·y| ≤ 2^1020`.
4. `two_sum_f64_exact`: the sum and its error: `s + f = x + y` exactly, for finite `x`, `y` of size
   at most `2^1020`.
5. `discr_f64_re_error`, `discr_f64_im_error`: when every part of `a`, `b` and `c` is finite, and
   0 or of size from `2^-480` to `2^480`, each part of the computed `d` is within
   `u·|D| + 58·u²·M` of the same part `D` of `b² - 4ac` (`34` for the imaginary part), `M` the sum
   of the sizes of the products it adds. `u·|D|` is the error of rounding `D` itself, to first
   order.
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

/-- `b² - 4ac` with the rounding errors added back: for the real part the products `b.re * b.re`,
`-b.im * b.im`, `(-4 * a.re) * c.re` and `(4 * a.im) * c.im`, for the imaginary part
`(2 * b.re) * b.im`, `(-4 * a.re) * c.im` and `-(4 * a.im) * c.re`, added up by `addProduct_f64` in
this order; each part is the sum of the two numbers. When the imaginary sum and the plain formula
`(2 * b.re) * b.im - (a.re * c.im + a.im * c.re)` are both zeros (compare equal to 0), the imaginary
part is the plain formula's zero, for its sign. -/
def discr_f64 (a b c : ComplexF64) : ComplexF64 :=
  let ar := Float.ofBits 13839561654909534208 * a.re
  let ai := Float.ofBits 4616189618054758400 * a.im
  let re := addProduct_f64 (addProduct_f64 (addProduct_f64 (twoProd_f64 b.re b.re)
    (-b.im) b.im) ar c.re) ai c.im
  let im := addProduct_f64 (addProduct_f64
    (twoProd_f64 (Float.ofBits 4611686018427387904 * b.re) b.im) ar c.im) (-ai) c.re
  let sum := im.1 + im.2
  let plain := Float.ofBits 4611686018427387904 * b.re * b.im - (a.re * c.im + a.im * c.re)
  { re := re.1 + re.2,
    im := if sum == Float.ofBits 0 && plain == Float.ofBits 0 then plain else sum }

/-! ## What the translated code computes -/

/-- The Rust splitting is exactly `splitPair_f64`, and cannot fail. -/
theorem split_f64_eq (x : Float) : split_f64 x = ok (splitPair_f64 x) := by
  unfold split_f64 splitPair_f64 splitter_f64
  simp only [global_simps]
  rfl

/-- The Rust product with its error is exactly `twoProd_f64`, and cannot fail. -/
theorem two_prod_f64_eq (x y : Float) : two_prod_f64 x y = ok (twoProd_f64 x y) := by
  unfold two_prod_f64
  simp only [split_f64_eq, bind_ok]
  rfl

/-- The Rust sum with its error is exactly `twoSum_f64`, and cannot fail. -/
theorem two_sum_f64_eq (x y : Float) : two_sum_f64 x y = ok (twoSum_f64 x y) := by
  unfold two_sum_f64 twoSum_f64
  simp only [lift, bind_ok]
  split_ifs <;> rfl

/-- The Rust step of the compensated sum is exactly `addProduct_f64`, and cannot fail. -/
theorem add_product_f64_eq (t : Float × Float) (x y : Float) :
    add_product_f64 t x y = ok (addProduct_f64 t x y) := by
  unfold add_product_f64
  rw [two_prod_f64_eq]
  simp only [bind_ok, two_sum_f64_eq]
  rfl

/-- The Rust discriminant is exactly `discr_f64`, and cannot fail. -/
theorem disc_f64_eq (a b c : ComplexF64) : disc_f64 a b c = ok (discr_f64 a b c) := by
  have pick : ∀ (p q : Bool) (r x y : Float),
      (if p = true then (if q = true then ok (ComplexF64.mk r x) else ok (ComplexF64.mk r y))
        else ok (ComplexF64.mk r y)) =
      ok (ComplexF64.mk r (if (p && q) = true then x else y)) := by
    intro p q r x y; cases p <;> cases q <;> rfl
  unfold disc_f64
  simp only [two_prod_f64_eq, add_product_f64_eq, bind_ok]
  exact pick _ _ _ _ _

/-! ## Single operations without overflow -/

/-- A number that compares equal to `+0` is a zero: finite, of value 0. -/
theorem zero_of_beq_f64 (y : Float) (h : (y == Float.ofBits 0) = true) :
    y.isFinite = true ∧ real_f64 y = 0 := by
  change y.toModel.unpack.beq (Float.ofBits 0).toModel.unpack = true at h
  rw [show (Float.ofBits 0).toModel.unpack = .zero .positive from unpack_zero_f64] at h
  rw [real_f64_eq_unpacked]
  unfold Float.isFinite Float.Model.isFinite
  cases hu : y.toModel.unpack with
  | zero s => exact ⟨rfl, Model.unpackedToReal_zero _⟩
  | notANumber => rw [hu] at h; exact absurd h Bool.false_ne_true
  | infinity s => rw [hu] at h; cases s <;> exact absurd h Bool.false_ne_true
  | finite s m e hm => rw [hu] at h; cases s <;> exact absurd h Bool.false_ne_true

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
      (by rw [eb, ed]; ring)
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
        (by rw [eb, ed]; ring)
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
      constructor <;> linarith only [hP, hW, s1.1, s1.2, sp.1, sp.2, s2.1, s2.2, s3.1,
        s3.2, s4'.1, s4'.2])
    rw [v4, w3, hlast, rn_of_onGrid o8] at w4
    exact ⟨pf, g4, pv, by rw [pv, w4]; ring⟩

/-! ## Sums -/

/-- Rust's `abs` of a finite number is finite, of value the absolute value. -/
theorem abs_real_f64 (x : Float) (hx : x.isFinite = true) :
    (core.f64.abs x).isFinite = true ∧ real_f64 (core.f64.abs x) = |real_f64 x| := by
  have hneg := isFinite_neg_f64 x hx
  -- `abs` of a number of positive value is the number.
  have pos : ∀ v : Float, v.isFinite = true → 0 < real_f64 v → core.f64.abs v = v := by
    intro v hv h
    have hfm : v.toModel.unpack.isFinite = true := by
      simpa only [Float.isFinite, Float.Model.isFinite] using hv
    rw [real_f64_eq_unpacked] at h
    change Float.ofModel (Float.Model.pack v.toModel.unpack.abs) = v
    apply ofModel_pack_eq_of_unpack_f64
    cases hu : v.toModel.unpack with
    | zero s => rw [hu, Model.unpackedToReal_zero] at h; exact absurd h (lt_irrefl 0)
    | finite s m e hm =>
      cases s with
      | positive => rfl
      | negative =>
        rw [hu] at h
        exact absurd h (not_lt.mpr (special.unpackedToReal_finite_neg m e hm).le)
    | _ => rw [hu] at hfm; simp [Float.Model.UnpackedFloat.isFinite] at hfm
  have hsymm : core.f64.abs (-x) = core.f64.abs x := by
    change Float.ofModel (Float.Model.pack (-x).toModel.unpack.abs) =
      Float.ofModel (Float.Model.pack x.toModel.unpack.abs)
    rw [unpack_neg_f64]
    cases x.toModel.unpack <;> rfl
  rcases lt_trichotomy (real_f64 x) 0 with h | h | h
  · have hn : 0 < real_f64 (-x) := by rw [real_neg_f64 x hx]; linarith
    rw [← hsymm, pos _ hneg hn, real_neg_f64 x hx, abs_of_neg h]
    exact ⟨hneg, rfl⟩
  · obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f64 x hx h
    have hz : core.f64.abs x = zero_f64 := by
      change Float.ofModel (Float.Model.pack x.toModel.unpack.abs) = zero_f64
      rw [hs]; cases s <;> rfl
    rw [hz, h, abs_zero]
    exact ⟨zero_isFinite_f64, real_f64_zero⟩
  · rw [pos x hx h, abs_of_pos h]
    exact ⟨hx, rfl⟩

/-- **The sum and its rounding error, exactly.** For finite `x`, `y` of size at most `2^1020`, with
`(s, f) = twoSum_f64 x y`: both finite, `s` is `x + y` rounded and `s + f = x + y`. -/
theorem two_sum_f64_exact (x y : Float) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hx2 : |real_f64 x| ≤ 2 ^ (1020 : ℤ)) (hy2 : |real_f64 y| ≤ 2 ^ (1020 : ℤ)) :
    (twoSum_f64 x y).1.isFinite = true ∧ (twoSum_f64 x y).2.isFinite = true ∧
      real_f64 (twoSum_f64 x y).1 = rn (real_f64 x + real_f64 y) ∧
      real_f64 (twoSum_f64 x y).1 + real_f64 (twoSum_f64 x y).2 = real_f64 x + real_f64 y := by
  -- The case `|b| ≤ |a|`, in either order.
  have main : ∀ a b : Float, a.isFinite = true → b.isFinite = true →
      |real_f64 a| ≤ 2 ^ (1020 : ℤ) → |real_f64 b| ≤ 2 ^ (1020 : ℤ) → |real_f64 b| ≤ |real_f64 a| →
      ∀ s : Float, s.isFinite = true → real_f64 s = rn (real_f64 a + real_f64 b) →
      (b - (s - a)).isFinite = true ∧
        real_f64 s + real_f64 (b - (s - a)) = real_f64 a + real_f64 b := by
    intro a b ha hb ha2 hb2 hba s hs hsv
    obtain ⟨h1, h2⟩ := fastTwoSum_real _ _ (onGrid_real_f64 ha) (onGrid_real_f64 hb) hba
    rw [← hsv] at h1 h2
    have hT : (2 : ℝ) ^ (1023 : ℤ) = 8 * 2 ^ (1020 : ℤ) := by
      rw [show (1023 : ℤ) = 3 + 1020 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    have hs2 : |real_f64 s| ≤ 2 * 2 ^ (1020 : ℤ) := by
      have h21 : (2 : ℝ) ^ (1021 : ℤ) = 2 * 2 ^ (1020 : ℤ) := by
        rw [show (1021 : ℤ) = 1 + 1020 by norm_num, zpow_add₀ (by norm_num)]; norm_num
      rw [hsv, ← h21]
      apply abs_rn_le _ (by norm_num)
      rw [h21]
      exact (abs_add_le _ _).trans (by rw [two_mul]; exact add_le_add ha2 hb2)
    generalize (2 : ℝ) ^ (1020 : ℤ) = T at *
    rw [abs_le] at ha2 hb2 hs2
    obtain ⟨f1, v1⟩ := sub_ok_f64 hs ha (by
      rw [abs_le, hT]
      constructor <;> linarith only [ha2.1, ha2.2, hs2.1, hs2.2])
    rw [h1] at v1
    obtain ⟨f2, v2⟩ := sub_ok_f64 hb f1 (by
      rw [abs_le, hT, v1]
      constructor <;> linarith only [ha2.1, ha2.2, hs2.1, hs2.2, hb2.1, hb2.2])
    rw [v1, h2] at v2
    exact ⟨f2, by rw [v2]; ring⟩
  obtain ⟨sf, sv⟩ := add_ok_f64 hx hy (by
    have hT : (2 : ℝ) ^ (1023 : ℤ) = 8 * 2 ^ (1020 : ℤ) := by
      rw [show (1023 : ℤ) = 3 + 1020 by norm_num, zpow_add₀ (by norm_num)]; norm_num
    have hp : (0 : ℝ) < 2 ^ (1020 : ℤ) := by positivity
    rw [hT]
    exact (abs_add_le _ _).trans (by
      generalize (2 : ℝ) ^ (1020 : ℤ) = T at *
      linarith only [hx2, hy2, hp]))
  obtain ⟨axf, axv⟩ := abs_real_f64 x hx
  obtain ⟨ayf, ayv⟩ := abs_real_f64 y hy
  have hcmp : (core.f64.abs x >= core.f64.abs y) ↔ |real_f64 y| ≤ |real_f64 x| := by
    rw [ge_iff_le, special.le_iff_real_f64 _ _ ayf axf (by rw [ayv]; exact abs_nonneg _)
      (by rw [axv]; exact abs_nonneg _), axv, ayv]
  unfold twoSum_f64
  by_cases h : core.f64.abs x >= core.f64.abs y
  · simp only [h, ↓reduceIte]
    obtain ⟨a, b⟩ := main x y hx hy hx2 hy2 (hcmp.mp h) _ sf sv
    exact ⟨sf, a, sv, b⟩
  · simp only [h, ↓reduceIte]
    obtain ⟨a, b⟩ := main y x hy hx hy2 hx2 (not_le.mp (mt hcmp.mpr h)).le _ sf
      (by rw [sv, add_comm])
    exact ⟨sf, a, sv, by rw [b, add_comm]⟩

/-! ## The sum of products -/

/-- What the compensated sum `t` knows of an exact sum `S` of products whose sizes add up to at
most `M`: both parts are finite, `t.1` is within `A·u·M` of `S`, and `t.1 + t.2` within `K·u²·M`. -/
structure SumOf_f64 (A K : ℝ) (t : Float × Float) (S M : ℝ) : Prop where
  fst_isFinite : t.1.isFinite = true
  snd_isFinite : t.2.isFinite = true
  size : |S| ≤ M
  fst_error : |real_f64 t.1 - S| ≤ A * unitRoundoff_f64 * M
  sum_error : |real_f64 t.1 + real_f64 t.2 - S| ≤ K * unitRoundoff_f64 ^ 2 * M

/-- `x` and `y` can be multiplied exactly by `twoProd_f64`, with a product of size at most
`2^970`. -/
def ProductOk_f64 (x y : Float) : Prop :=
  x.isFinite = true ∧ y.isFinite = true ∧
    |real_f64 x| ≤ 2 ^ (990 : ℤ) ∧ |real_f64 y| ≤ 2 ^ (990 : ℤ) ∧
    (real_f64 x = 0 ∨ real_f64 y = 0 ∨
      ((2 : ℝ) ^ (-1022 : ℤ) ≤ |real_f64 x| ∧ (2 : ℝ) ^ (-1022 : ℤ) ≤ |real_f64 y| ∧
        (2 : ℝ) ^ (-968 : ℤ) ≤ |real_f64 x * real_f64 y| ∧
        |real_f64 x * real_f64 y| ≤ 2 ^ (970 : ℤ)))

/-- A rounded sum of two numbers on the grid is within `u` of itself, relative. -/
theorem abs_rn_add_sub_le {x y : ℝ} (hx : OnGrid x) (hy : OnGrid y) :
    |rn (x + y) - (x + y)| ≤ unitRoundoff_f64 * |x + y| := by
  obtain ⟨δ, h, hδ⟩ := Model.roundAt_add_eq_mul_one_add FloatFormat.binary64 hx hy
  change |Model.roundAt _ _ - _| ≤ _
  rw [h, show (x + y) * (1 + δ) - (x + y) = δ * (x + y) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)

/-- The product and its error, with `|e| ≤ 2u·|x·y|`. -/
theorem twoProd_f64_ok {x y : Float} (h : ProductOk_f64 x y) :
    (twoProd_f64 x y).1.isFinite = true ∧ (twoProd_f64 x y).2.isFinite = true ∧
      real_f64 (twoProd_f64 x y).1 + real_f64 (twoProd_f64 x y).2 = real_f64 x * real_f64 y ∧
      |real_f64 (twoProd_f64 x y).2| ≤ 2 * unitRoundoff_f64 * |real_f64 x * real_f64 y| ∧
      |real_f64 x * real_f64 y| ≤ 2 ^ (970 : ℤ) := by
  obtain ⟨hx, hy, hx2, hy2, h⟩ := h
  have h20 : (2 : ℝ) ^ (970 : ℤ) ≤ 2 ^ (1020 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨pf, ef, pv, hs⟩ := two_prod_f64_exact x y hx hy hx2 hy2
    (h.imp_right (Or.imp_right fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans h20⟩))
  refine ⟨pf, ef, hs, ?_, ?_⟩
  · have hev : real_f64 (twoProd_f64 x y).2 =
        -(rn (real_f64 x * real_f64 y) - real_f64 x * real_f64 y) := by rw [← pv]; linarith
    rw [hev, abs_neg]
    have hu : 0 ≤ unitRoundoff_f64 := by rw [unitRoundoff_f64_eq]; positivity
    by_cases h0 : real_f64 x * real_f64 y = 0
    · rw [h0, show rn 0 = 0 from Model.roundAt_zero _]; simp
    · have hlo : (2 : ℝ) ^ (-968 : ℤ) ≤ |real_f64 x * real_f64 y| := by
        rcases h with h | h | h
        · exact absurd (by rw [h, zero_mul]) h0
        · exact absurd (by rw [h, mul_zero]) h0
        · exact h.2.2.1
      have h1 := Model.abs_roundAt_sub_le_unitRoundoffAt FloatFormat.binary64
        (real_f64 x * real_f64 y)
      have h2 : underflowErr_f64 ≤ unitRoundoff_f64 * |real_f64 x * real_f64 y| := by
        rw [underflowErr_f64_eq, unitRoundoff_f64_eq]
        calc (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-53 : ℤ) * 2 ^ (-968 : ℤ) := by
              rw [← zpow_add₀ (by norm_num)]
              exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
          _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
      change |rn _ - _| ≤ unitRoundoff_f64 * _ + underflowErr_f64 at h1
      linarith
  · rcases h with h | h | h
    · rw [h, zero_mul, abs_zero]; positivity
    · rw [h, mul_zero, abs_zero]; positivity
    · exact h.2.2.2

/-- One product is a sum of one product. -/
theorem sumOf_twoProd_f64 {x y : Float} (h : ProductOk_f64 x y) :
    SumOf_f64 2 0 (twoProd_f64 x y) (real_f64 x * real_f64 y) |real_f64 x * real_f64 y| := by
  obtain ⟨pf, ef, hs, he, -⟩ := twoProd_f64_ok h
  refine ⟨pf, ef, le_rfl, ?_, by rw [hs]; simp⟩
  rw [show real_f64 (twoProd_f64 x y).1 - real_f64 x * real_f64 y =
    -real_f64 (twoProd_f64 x y).2 by linarith, abs_neg]
  exact he

/-- The arithmetic of adding a product `z = p + e` to a compensated sum `T1 + T2` of `S`, with each
rounding error relative to its own result: sizes. -/
theorem addProduct_sizes {A K u S M T1 T2 z p e s f g : ℝ}
    (hu0 : 0 < u) (hu1 : u ≤ 1 / 2 ^ 40) (hA0 : 0 ≤ A) (hA : A ≤ 100)
    (hK : K ≤ 1000) (hSM : |S| ≤ M) (h1 : |T1 - S| ≤ A * u * M)
    (h2 : |T1 + T2 - S| ≤ K * u ^ 2 * M) (hpe : p + e = z) (he : |e| ≤ 2 * u * |z|)
    (hsf : s + f = T1 + p) (hs : |s - (T1 + p)| ≤ u * |T1 + p|)
    (hg : |g - (e + f)| ≤ u * |e + f|) :
    |T1| ≤ 2 * M ∧ |p| ≤ 2 * |z| ∧ |e + f| ≤ 4 * (u * (M + |z|)) ∧
      |T2| ≤ (A + 1) * (u * (M + |z|)) ∧ |T2 + g| ≤ (A + 6) * (u * (M + |z|)) := by
  have hz0 := abs_nonneg z
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hSM
  have hu1' : u ≤ 1 / 1099511627776 := by norm_num at hu1 ⊢; exact hu1
  have hAu : A * u ≤ 1 / 100 := by
    calc A * u ≤ 100 * (1 / 1099511627776) := mul_le_mul hA hu1' hu0.le (by norm_num)
      _ ≤ _ := by norm_num
  have hKu : K * u ≤ 1 / 100 := by
    calc K * u ≤ 1000 * (1 / 1099511627776) := mul_le_mul hK hu1' hu0.le (by norm_num)
      _ ≤ _ := by norm_num
  have hT1 : |T1| ≤ 2 * M := by
    have h3 : A * u * M ≤ 1 / 100 * M := mul_le_mul_of_nonneg_right hAu hM0
    have h4 := abs_add_le (T1 - S) S
    rw [sub_add_cancel] at h4
    linarith
  have hP : |p| ≤ 2 * |z| := by
    have h3 : 2 * u * |z| ≤ 1 * |z| := mul_le_mul_of_nonneg_right (by linarith) hz0
    have h4 := abs_add_le z (-e)
    rw [abs_neg, ← hpe, add_neg_cancel_right, hpe] at h4
    linarith
  have hf : |f| ≤ 2 * (u * (M + |z|)) := by
    have h3 : |f| = |s - (T1 + p)| := by
      rw [← hsf, show s - (s + f) = -f by ring, abs_neg]
    have h4 : u * |T1 + p| ≤ u * (2 * M + 2 * |z|) :=
      mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hT1 hP)) hu0.le
    rw [h3]; linarith
  have huz : 0 ≤ u * M := by positivity
  have huM : 0 ≤ u * (M + |z|) := by positivity
  have he' : |e| ≤ 2 * (u * (M + |z|)) := by
    have : u * (M + |z|) = u * M + u * |z| := by ring
    linarith
  have hef : |e + f| ≤ 4 * (u * (M + |z|)) := (abs_add_le _ _).trans (by linarith)
  have hT2 : |T2| ≤ (A + 1) * (u * (M + |z|)) := by
    have h3 : K * u ^ 2 * M ≤ 1 / 100 * (u * M) := by
      calc K * u ^ 2 * M = K * u * (u * M) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hKu huz
    have h4 : A * (u * M) ≤ A * (u * (M + |z|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hu0.le) hA0
    have h5 := abs_add_le (T1 + T2 - S) (-(T1 - S))
    rw [abs_neg, show T1 + T2 - S + -(T1 - S) = T2 by ring] at h5
    have h6 : u * (M + |z|) = u * M + u * |z| := by ring
    have h7 : 0 ≤ u * |z| := by positivity
    linarith
  refine ⟨hT1, hP, hef, hT2, ?_⟩
  have h3 : u * |e + f| ≤ 1 / 4 * (4 * (u * (M + |z|))) :=
    mul_le_mul (by linarith) hef (abs_nonneg _) (by norm_num)
  have h4 := abs_add_le (g - (e + f)) (e + f)
  rw [sub_add_cancel] at h4
  have h5 := abs_add_le T2 g
  linarith

/-- The same arithmetic: errors, with `c` the rounded `T2 + g`. -/
theorem addProduct_errors {A K u S M T1 T2 z p e s f g c : ℝ}
    (hu0 : 0 < u) (hA0 : 0 ≤ A) (hK0 : 0 ≤ K)
    (hM0 : 0 ≤ M) (h1 : |T1 - S| ≤ A * u * M)
    (h2 : |T1 + T2 - S| ≤ K * u ^ 2 * M) (hpe : p + e = z)
    (hsf : s + f = T1 + p) (hg : |g - (e + f)| ≤ u * |e + f|)
    (hc : |c - (T2 + g)| ≤ u * |T2 + g|) (hef : |e + f| ≤ 4 * (u * (M + |z|)))
    (hTg : |T2 + g| ≤ (A + 6) * (u * (M + |z|))) :
    |s - (S + z)| ≤ (A + 5) * u * (M + |z|) ∧
      |s + c - (S + z)| ≤ (K + A + 12) * u ^ 2 * (M + |z|) := by
  have hz0 := abs_nonneg z
  have hle : M ≤ M + |z| := by linarith
  have hM'0 : 0 ≤ M + |z| := by linarith
  generalize M + |z| = N at *
  have huN : 0 ≤ u * N := by positivity
  have huuN : 0 ≤ u * (u * N) := by positivity
  constructor
  · have h3 : A * (u * M) ≤ A * (u * N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hu0.le) hA0
    have h4 := abs_add_le (T1 - S) (-(e + f))
    rw [abs_neg, show T1 - S + -(e + f) = s - (S + z) by linarith] at h4
    linarith
  · have h3 : K * u ^ 2 * M ≤ K * u ^ 2 * N := mul_le_mul_of_nonneg_left hle (by positivity)
    have h4 := abs_add_three (T1 + T2 - S) (g - (e + f)) (c - (T2 + g))
    rw [show T1 + T2 - S + (g - (e + f)) + (c - (T2 + g)) = s + c - (S + z) by linarith] at h4
    have h5 := mul_le_mul_of_nonneg_left hef hu0.le
    have h6 := mul_le_mul_of_nonneg_left hTg hu0.le
    have h7 : (K + A + 12) * u ^ 2 * N =
      K * u ^ 2 * N + u * (4 * (u * N)) + u * ((A + 6) * (u * N)) + 2 * (u * (u * N)) := by ring
    linarith

/-- **Adding one product** to a compensated sum: the error of the sum's first part grows by
`5·u·M`, and that of the sum of both parts by `(A + 12)·u²·M`. -/
theorem sumOf_addProduct_f64 {A K S M : ℝ} {t : Float × Float} {x y : Float}
    (hA0 : 0 ≤ A) (hA : A ≤ 100) (hK0 : 0 ≤ K) (hK : K ≤ 1000) (hM : M ≤ 2 ^ (980 : ℤ))
    (ht : SumOf_f64 A K t S M) (h : ProductOk_f64 x y) :
    SumOf_f64 (A + 5) (K + A + 12) (addProduct_f64 t x y) (S + real_f64 x * real_f64 y)
      (M + |real_f64 x * real_f64 y|) := by
  obtain ⟨tf, cf, hSM, h1, h2⟩ := ht
  obtain ⟨pf, ef, hpe, he, hz⟩ := twoProd_f64_ok h
  have hu0 : 0 < unitRoundoff_f64 := by rw [unitRoundoff_f64_eq]; positivity
  have hu1 : unitRoundoff_f64 ≤ 1 / 2 ^ 40 := by rw [unitRoundoff_f64_eq]; norm_num
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hSM
  -- Sizes, against `L = 2^980`.
  have hB : (2 : ℝ) ^ (1020 : ℤ) = 1099511627776 * 2 ^ (980 : ℤ) := by
    rw [show (1020 : ℤ) = 40 + 980 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have hB3 : (2 : ℝ) ^ (1023 : ℤ) = 8796093022208 * 2 ^ (980 : ℤ) := by
    rw [show (1023 : ℤ) = 43 + 980 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have hz' : |real_f64 x * real_f64 y| ≤ 2 ^ (980 : ℤ) :=
    hz.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hL : (0 : ℝ) < 2 ^ (980 : ℤ) := by positivity
  unfold addProduct_f64
  set p := (twoProd_f64 x y).1
  set e := (twoProd_f64 x y).2
  generalize real_f64 x * real_f64 y = z at *
  have hT1 : |real_f64 t.1| ≤ 2 * M ∧ |real_f64 p| ≤ 2 * |z| := by
    have := addProduct_sizes (f := 0) (s := real_f64 t.1 + real_f64 p)
      (g := real_f64 e) hu0 hu1 hA0 hA hK hSM h1 h2 hpe he (by ring)
      (by rw [sub_self, abs_zero]; positivity) (by rw [add_zero, sub_self, abs_zero]; positivity)
    exact ⟨this.1, this.2.1⟩
  generalize (2 : ℝ) ^ (980 : ℤ) = L at *
  obtain ⟨sf, ff, sv, hsf⟩ := two_sum_f64_exact t.1 p tf pf
    (by rw [hB]; linarith only [hT1.1, hM, hL]) (by rw [hB]; linarith only [hT1.2, hz', hL])
  have hs := abs_rn_add_sub_le (onGrid_real_f64 tf) (onGrid_real_f64 pf)
  rw [← sv] at hs
  set s := (twoSum_f64 t.1 p).1
  set f := (twoSum_f64 t.1 p).2
  have huN : unitRoundoff_f64 * (M + |z|) ≤ 2 * L := by
    have : unitRoundoff_f64 * (M + |z|) ≤ 1 * (M + |z|) :=
      mul_le_mul_of_nonneg_right (hu1.trans (by norm_num)) (by positivity)
    linarith only [this, hM, hz']
  have huN0 : 0 ≤ unitRoundoff_f64 * (M + |z|) := by positivity
  have hef := (addProduct_sizes (g := real_f64 e + real_f64 f) hu0 hu1 hA0 hA hK hSM h1 h2 hpe
    he hsf hs (by rw [sub_self, abs_zero]; positivity)).2.2.1
  obtain ⟨gf, gv⟩ := add_ok_f64 ef ff (by rw [hB3]; linarith only [hef, huN, hL])
  have hg := abs_rn_add_sub_le (onGrid_real_f64 ef) (onGrid_real_f64 ff)
  rw [← gv] at hg
  have hTg := (addProduct_sizes hu0 hu1 hA0 hA hK hSM h1 h2 hpe he hsf hs hg).2.2.2.2
  obtain ⟨rf, rv⟩ := add_ok_f64 cf gf (by
    rw [hB3]
    have : (A + 6) * (unitRoundoff_f64 * (M + |z|)) ≤ 106 * (2 * L) :=
      mul_le_mul (by linarith only [hA]) huN huN0 (by norm_num)
    linarith only [this, hTg, hL])
  have hc := abs_rn_add_sub_le (onGrid_real_f64 cf) (onGrid_real_f64 gf)
  rw [← rv] at hc
  obtain ⟨e1, e2⟩ := addProduct_errors hu0 hA0 hK0 hM0 h1 h2 hpe hsf hg hc hef hTg
  exact ⟨sf, rf, (abs_add_le _ _).trans (by linarith only [hSM]), e1, e2⟩

/-- **The final rounding**: `t.1 + t.2` rounded is within `u·|S| + (K + 1)·u²·M` of `S`. -/
theorem sumOf_total_f64 {A K S M : ℝ} {t : Float × Float} (hK : K ≤ 1000)
    (hM : M ≤ 2 ^ (980 : ℤ)) (ht : SumOf_f64 A K t S M) :
    (t.1 + t.2).isFinite = true ∧ |real_f64 (t.1 + t.2) - S| ≤
      unitRoundoff_f64 * |S| + (K + 1) * unitRoundoff_f64 ^ 2 * M := by
  obtain ⟨tf, cf, hSM, -, h2⟩ := ht
  have hu0 : 0 < unitRoundoff_f64 := by rw [unitRoundoff_f64_eq]; positivity
  have hu1 : unitRoundoff_f64 ≤ 1 / 1099511627776 := by rw [unitRoundoff_f64_eq]; norm_num
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hSM
  have hB3 : (2 : ℝ) ^ (1023 : ℤ) = 8796093022208 * 2 ^ (980 : ℤ) := by
    rw [show (1023 : ℤ) = 43 + 980 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have hL : (0 : ℝ) < 2 ^ (980 : ℤ) := by positivity
  generalize (2 : ℝ) ^ (980 : ℤ) = L at *
  have hr := abs_rn_add_sub_le (onGrid_real_f64 tf) (onGrid_real_f64 cf)
  have hv := fun h => (add_ok_f64 tf cf h).2
  have hok := fun h => (add_ok_f64 tf cf h).1
  rw [hB3] at hv hok
  generalize unitRoundoff_f64 = u at *
  generalize real_f64 t.1 + real_f64 t.2 = w at *
  have hKu : K * u ≤ 1 := by
    calc K * u ≤ 1000 * (1 / 1099511627776) := mul_le_mul hK hu1 hu0.le (by norm_num)
      _ ≤ _ := by norm_num
  have h3 : K * u ^ 2 * M ≤ M := by
    calc K * u ^ 2 * M = K * u * (u * M) := by ring
      _ ≤ 1 * (1 * M) := mul_le_mul hKu (mul_le_mul_of_nonneg_right (by linarith) hM0)
          (by positivity) (by norm_num)
      _ = M := by ring
  have h4 : |w| ≤ |S| + K * u ^ 2 * M := by
    have := abs_add_le (w - S) S
    rw [sub_add_cancel] at this
    linarith only [this, h2]
  have hw : |w| ≤ 8796093022208 * L := by linarith only [h4, h3, hSM, hM, hL]
  refine ⟨hok hw, ?_⟩
  rw [← hv hw] at hr
  have h5 := hr.trans (mul_le_mul_of_nonneg_left h4 hu0.le)
  have h6 : u * (K * u ^ 2 * M) ≤ u ^ 2 * M := by
    calc u * (K * u ^ 2 * M) = K * u * (u ^ 2 * M) := by ring
      _ ≤ 1 * (u ^ 2 * M) := mul_le_mul_of_nonneg_right hKu (by positivity)
      _ = _ := one_mul _
  have h7 := abs_add_le (real_f64 (t.1 + t.2) - w) (w - S)
  rw [sub_add_sub_cancel] at h7
  linarith only [h7, h5, h6, h2]

/-! ## The discriminant -/

/-- A finite number that is 0 or of size from `2^-480` to `2^480`. -/
def MidSize_f64 (x : Float) : Prop :=
  x.isFinite = true ∧
    (real_f64 x = 0 ∨ ((2 : ℝ) ^ (-480 : ℤ) ≤ |real_f64 x| ∧ |real_f64 x| ≤ 2 ^ (480 : ℤ)))

/-- Multiplying by a constant of value `±2^j`, `0 ≤ j ≤ 2`, is exact. -/
theorem mul_pow_exact_f64 {k x : Float} (j : ℕ) (hj : j ≤ 2) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hk : k.isFinite = true) (hkv : real_f64 k = s * 2 ^ j) (hx : MidSize_f64 x) :
    (k * x).isFinite = true ∧ real_f64 (k * x) = s * 2 ^ j * real_f64 x := by
  obtain ⟨hxf, hx⟩ := hx
  have hsa : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> simp
  rcases hx with h0 | ⟨h1, h2⟩
  · obtain ⟨f, v⟩ := mul_ok_f64 hk hxf (by rw [h0, mul_zero, abs_zero]; positivity)
    exact ⟨f, by rw [v, h0, mul_zero, mul_zero]; exact Model.roundAt_zero _⟩
  · obtain ⟨m, e, hX, hm1, hm2, he⟩ := exists_normal_mantissa (onGrid_real_f64 hxf)
      ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h1)
    have hbound : |(s : ℝ) * 2 ^ j * real_f64 x| ≤ 2 ^ (1023 : ℤ) := by
      rw [abs_mul, abs_mul, hsa, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)]
      calc (2 : ℝ) ^ j * |real_f64 x| ≤ 2 ^ 2 * 2 ^ (480 : ℤ) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) h2 (abs_nonneg _) (by positivity)
        _ = 2 ^ (482 : ℤ) := by
            rw [show (482 : ℤ) = 2 + 480 by norm_num, zpow_add₀ (by norm_num)]; norm_num
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    obtain ⟨f, v⟩ := mul_ok_f64 hk hxf (by rw [hkv]; exact hbound)
    refine ⟨f, ?_⟩
    rw [v, hkv]
    apply rn_of_onGrid
    have hg := onGrid_int (s * m) (e + j) (by
      rcases hs with rfl | rfl
      · rw [one_mul]; omega
      · rw [neg_one_mul, abs_neg]; omega) (by omega)
    rw [hX]
    convert hg using 1
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    push_cast
    ring

/-- Two factors, each a number of size from `2^-480` to `2^480` or 0 times at most 4, can be
multiplied exactly. -/
theorem productOk_of_midSize_f64 {x y x' : Float} (j : ℕ) (hj : j ≤ 2) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (hx : MidSize_f64 x) (hy : MidSize_f64 y) (hx'f : x'.isFinite = true)
    (hx' : real_f64 x' = s * 2 ^ j * real_f64 x) : ProductOk_f64 x' y := by
  obtain ⟨hxf, hx⟩ := hx
  obtain ⟨hyf, hy⟩ := hy
  have hpow : ∀ i k : ℤ, i ≤ k → (2 : ℝ) ^ i ≤ 2 ^ k := fun i k hik =>
    zpow_le_zpow_right₀ (by norm_num) hik
  have hsa : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> simp
  have hx'a : |real_f64 x'| = 2 ^ j * |real_f64 x| := by
    rw [hx', abs_mul, abs_mul, hsa, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ j)]
  have hj1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hj4 : (2 : ℝ) ^ j ≤ 2 ^ (2 : ℤ) := by
    exact_mod_cast pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  have upx : |real_f64 x| ≤ 2 ^ (480 : ℤ) := by
    rcases hx with h | h
    · rw [h, abs_zero]; positivity
    · exact h.2
  have upy : |real_f64 y| ≤ 2 ^ (480 : ℤ) := by
    rcases hy with h | h
    · rw [h, abs_zero]; positivity
    · exact h.2
  have upx' : |real_f64 x'| ≤ 2 ^ (482 : ℤ) := by
    rw [hx'a, show (482 : ℤ) = 2 + 480 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul hj4 upx (abs_nonneg _) (by positivity)
  refine ⟨hx'f, hyf, upx'.trans (hpow _ _ (by norm_num)), upy.trans (hpow _ _ (by norm_num)), ?_⟩
  rcases hx with h | ⟨h1, -⟩
  · left; rw [hx', h, mul_zero]
  rcases hy with h | ⟨h2, -⟩
  · right; left; exact h
  have lox' : (2 : ℝ) ^ (-480 : ℤ) ≤ |real_f64 x'| := by
    rw [hx'a]
    calc (2 : ℝ) ^ (-480 : ℤ) = 1 * 2 ^ (-480 : ℤ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul hj1 h1 (by positivity) (by positivity)
  refine Or.inr (Or.inr ⟨(hpow _ _ (by norm_num)).trans lox', (hpow _ _ (by norm_num)).trans h2,
    ?_, ?_⟩)
  · rw [abs_mul]
    calc (2 : ℝ) ^ (-968 : ℤ) ≤ 2 ^ ((-480 : ℤ) + -480) := hpow _ _ (by norm_num)
      _ = 2 ^ (-480 : ℤ) * 2 ^ (-480 : ℤ) := zpow_add₀ (by norm_num) _ _
      _ ≤ _ := mul_le_mul lox' h2 (by positivity) (abs_nonneg _)
  · rw [abs_mul]
    calc |real_f64 x'| * |real_f64 y| ≤ 2 ^ (482 : ℤ) * 2 ^ (480 : ℤ) :=
          mul_le_mul upx' upy (abs_nonneg _) (by positivity)
      _ = 2 ^ ((482 : ℤ) + 480) := (zpow_add₀ (by norm_num) _ _).symm
      _ ≤ _ := hpow _ _ (by norm_num)

/-- The constants: `-4`, `4` and `2`. -/
theorem disc_constants_f64 :
    ((Float.ofBits 13839561654909534208).isFinite = true ∧
      real_f64 (Float.ofBits 13839561654909534208) = ((-1 : ℤ) : ℝ) * 2 ^ 2) ∧
    ((Float.ofBits 4616189618054758400).isFinite = true ∧
      real_f64 (Float.ofBits 4616189618054758400) = ((1 : ℤ) : ℝ) * 2 ^ 2) ∧
    ((Float.ofBits 4611686018427387904).isFinite = true ∧
      real_f64 (Float.ofBits 4611686018427387904) = ((1 : ℤ) : ℝ) * 2 ^ 1) := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  · rw [show Float.ofBits 13839561654909534208 = -Float.ofBits 4616189618054758400 by rfl,
      real_neg_f64 _ (by decide),
      special.real_f64_of_unpack (m := 2 ^ 52) (e := -50) (h := by norm_num) rfl]
    norm_num
  · rw [special.real_f64_of_unpack (m := 2 ^ 52) (e := -50) (h := by norm_num) rfl]
    norm_num
  · rw [special.real_f64_of_unpack (m := 2 ^ 52) (e := -51) (h := by norm_num) rfl]
    norm_num

/-- **The real part of the discriminant** is accurate however much cancels: when every part of
`a = a₁ + i·a₂`, `b = b₁ + i·b₂` and `c = c₁ + i·c₂` is finite, and 0 or of size from `2^-480` to
`2^480`, it is finite and within `u·|D| + 58·u²·M` of `D = b₁² - b₂² - 4a₁c₁ + 4a₂c₂`, the real
part of `b² - 4ac`, with `M = b₁² + b₂² + 4|a₁c₁| + 4|a₂c₂|`. -/
theorem discr_f64_re_error (a b c : ComplexF64)
    (ha1 : MidSize_f64 a.re) (ha2 : MidSize_f64 a.im) (hb1 : MidSize_f64 b.re)
    (hb2 : MidSize_f64 b.im) (hc1 : MidSize_f64 c.re) (hc2 : MidSize_f64 c.im) :
    let D := real_f64 b.re ^ 2 - real_f64 b.im ^ 2 - 4 * real_f64 a.re * real_f64 c.re +
      4 * real_f64 a.im * real_f64 c.im
    let M := real_f64 b.re ^ 2 + real_f64 b.im ^ 2 + 4 * |real_f64 a.re * real_f64 c.re| +
      4 * |real_f64 a.im * real_f64 c.im|
    (discr_f64 a b c).re.isFinite = true ∧
      |real_f64 (discr_f64 a b c).re - D| ≤
        unitRoundoff_f64 * |D| + 58 * unitRoundoff_f64 ^ 2 * M := by
  intro D M
  obtain ⟨⟨k4f, k4v⟩, ⟨k5f, k5v⟩, -⟩ := disc_constants_f64
  obtain ⟨arf, arv⟩ := mul_pow_exact_f64 2 le_rfl (-1) (Or.inr rfl) k4f k4v ha1
  obtain ⟨aif, aiv⟩ := mul_pow_exact_f64 2 le_rfl 1 (Or.inl rfl) k5f k5v ha2
  have p1 := productOk_of_midSize_f64 0 (by norm_num) 1 (Or.inl rfl) hb1 hb1 hb1.1 (by simp)
  have p2 := productOk_of_midSize_f64 0 (by norm_num) (-1) (Or.inr rfl) hb2 hb2
    (isFinite_neg_f64 _ hb2.1) (by rw [real_neg_f64 _ hb2.1]; simp)
  have p3 := productOk_of_midSize_f64 2 le_rfl (-1) (Or.inr rfl) ha1 hc1 arf arv
  have p4 := productOk_of_midSize_f64 2 le_rfl 1 (Or.inl rfl) ha2 hc2 aif aiv
  have z1 := (twoProd_f64_ok p1).2.2.2.2
  have z2 := (twoProd_f64_ok p2).2.2.2.2
  have z3 := (twoProd_f64_ok p3).2.2.2.2
  have hL : (2 : ℝ) ^ (980 : ℤ) = 1024 * 2 ^ (970 : ℤ) := by
    rw [show (980 : ℤ) = 10 + 970 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have hL0 : (0 : ℝ) < 2 ^ (970 : ℤ) := by positivity
  have z4 := (twoProd_f64_ok p4).2.2.2.2
  generalize (2 : ℝ) ^ (970 : ℤ) = T at z1 z2 z3 z4 hL hL0
  have s1 := sumOf_twoProd_f64 p1
  have s2 := sumOf_addProduct_f64 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hL]; linarith only [z1, hL0]) s1 p2
  have s3 := sumOf_addProduct_f64 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hL]; linarith only [z1, z2, hL0]) s2 p3
  have s4 := sumOf_addProduct_f64 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hL]; linarith only [z1, z2, z3, hL0]) s3 p4
  obtain ⟨f, h⟩ := sumOf_total_f64 (by norm_num)
    (by rw [hL]; linarith only [z1, z2, z3, z4, hL0]) s4
  refine ⟨f, ?_⟩
  have eD : real_f64 b.re * real_f64 b.re + real_f64 (-b.im) * real_f64 b.im +
      real_f64 (Float.ofBits 13839561654909534208 * a.re) * real_f64 c.re +
      real_f64 (Float.ofBits 4616189618054758400 * a.im) * real_f64 c.im = D := by
    rw [real_neg_f64 _ hb2.1, arv, aiv]; push_cast; ring
  have eM : |real_f64 b.re * real_f64 b.re| + |real_f64 (-b.im) * real_f64 b.im| +
      |real_f64 (Float.ofBits 13839561654909534208 * a.re) * real_f64 c.re| +
      |real_f64 (Float.ofBits 4616189618054758400 * a.im) * real_f64 c.im| = M := by
    rw [real_neg_f64 _ hb2.1, arv, aiv, abs_mul_self, neg_mul, abs_neg, abs_mul_self,
      show ((-1 : ℤ) : ℝ) * 2 ^ 2 * real_f64 a.re * real_f64 c.re =
        -(4 * (real_f64 a.re * real_f64 c.re)) by push_cast; ring,
      show ((1 : ℤ) : ℝ) * 2 ^ 2 * real_f64 a.im * real_f64 c.im =
        4 * (real_f64 a.im * real_f64 c.im) by push_cast; ring,
      abs_neg, abs_mul, abs_mul 4 (real_f64 a.im * real_f64 c.im),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    ring
  rw [eD, eM] at h
  exact h.trans (le_of_eq (by ring))

/-- **The imaginary part of the discriminant**, under the same conditions: finite, and within
`u·|D| + 34·u²·M` of `D = 2b₁b₂ - 4a₁c₂ - 4a₂c₁`, the imaginary part of `b² - 4ac`, with
`M = 2|b₁b₂| + 4|a₁c₂| + 4|a₂c₁|`. -/
theorem discr_f64_im_error (a b c : ComplexF64)
    (ha1 : MidSize_f64 a.re) (ha2 : MidSize_f64 a.im) (hb1 : MidSize_f64 b.re)
    (hb2 : MidSize_f64 b.im) (hc1 : MidSize_f64 c.re) (hc2 : MidSize_f64 c.im) :
    let D := 2 * real_f64 b.re * real_f64 b.im - 4 * real_f64 a.re * real_f64 c.im -
      4 * real_f64 a.im * real_f64 c.re
    let M := 2 * |real_f64 b.re * real_f64 b.im| + 4 * |real_f64 a.re * real_f64 c.im| +
      4 * |real_f64 a.im * real_f64 c.re|
    (discr_f64 a b c).im.isFinite = true ∧
      |real_f64 (discr_f64 a b c).im - D| ≤
        unitRoundoff_f64 * |D| + 34 * unitRoundoff_f64 ^ 2 * M := by
  intro D M
  obtain ⟨⟨k4f, k4v⟩, ⟨k5f, k5v⟩, ⟨k2f, k2v⟩⟩ := disc_constants_f64
  obtain ⟨arf, arv⟩ := mul_pow_exact_f64 2 le_rfl (-1) (Or.inr rfl) k4f k4v ha1
  obtain ⟨aif, aiv⟩ := mul_pow_exact_f64 2 le_rfl 1 (Or.inl rfl) k5f k5v ha2
  obtain ⟨brf, brv⟩ := mul_pow_exact_f64 1 (by norm_num) 1 (Or.inl rfl) k2f k2v hb1
  have aiv' : real_f64 (-(Float.ofBits 4616189618054758400 * a.im)) =
      ((-1 : ℤ) : ℝ) * 2 ^ 2 * real_f64 a.im := by
    rw [real_neg_f64 _ aif, aiv]; push_cast; ring
  have p1 := productOk_of_midSize_f64 1 (by norm_num) 1 (Or.inl rfl) hb1 hb2 brf brv
  have p2 := productOk_of_midSize_f64 2 le_rfl (-1) (Or.inr rfl) ha1 hc2 arf arv
  have p3 := productOk_of_midSize_f64 2 le_rfl (-1) (Or.inr rfl) ha2 hc1
    (isFinite_neg_f64 _ aif) aiv'
  have z1 := (twoProd_f64_ok p1).2.2.2.2
  have z2 := (twoProd_f64_ok p2).2.2.2.2
  have z3 := (twoProd_f64_ok p3).2.2.2.2
  have hL : (2 : ℝ) ^ (980 : ℤ) = 1024 * 2 ^ (970 : ℤ) := by
    rw [show (980 : ℤ) = 10 + 970 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  have hL0 : (0 : ℝ) < 2 ^ (970 : ℤ) := by positivity
  generalize (2 : ℝ) ^ (970 : ℤ) = T at z1 z2 z3 hL hL0
  have s1 := sumOf_twoProd_f64 p1
  have s2 := sumOf_addProduct_f64 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hL]; linarith only [z1, hL0]) s1 p2
  have s3 := sumOf_addProduct_f64 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hL]; linarith only [z1, z2, hL0]) s2 p3
  obtain ⟨f, h⟩ := sumOf_total_f64 (by norm_num)
    (by rw [hL]; linarith only [z1, z2, z3, hL0]) s3
  have eD : real_f64 (Float.ofBits 4611686018427387904 * b.re) * real_f64 b.im +
      real_f64 (Float.ofBits 13839561654909534208 * a.re) * real_f64 c.im +
      real_f64 (-(Float.ofBits 4616189618054758400 * a.im)) * real_f64 c.re = D := by
    rw [aiv', arv, brv]; push_cast; ring
  have eM : |real_f64 (Float.ofBits 4611686018427387904 * b.re) * real_f64 b.im| +
      |real_f64 (Float.ofBits 13839561654909534208 * a.re) * real_f64 c.im| +
      |real_f64 (-(Float.ofBits 4616189618054758400 * a.im)) * real_f64 c.re| = M := by
    rw [aiv', arv, brv,
      show ((1 : ℤ) : ℝ) * 2 ^ 1 * real_f64 b.re * real_f64 b.im =
        2 * (real_f64 b.re * real_f64 b.im) by push_cast; ring,
      show ((-1 : ℤ) : ℝ) * 2 ^ 2 * real_f64 a.re * real_f64 c.im =
        -(4 * (real_f64 a.re * real_f64 c.im)) by push_cast; ring,
      show ((-1 : ℤ) : ℝ) * 2 ^ 2 * real_f64 a.im * real_f64 c.re =
        -(4 * (real_f64 a.im * real_f64 c.re)) by push_cast; ring,
      abs_neg, abs_neg, abs_mul 2, abs_mul 4, abs_mul 4, abs_two,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [eD, eM] at h
  have h' := h.trans (le_of_eq (by ring :
    _ = unitRoundoff_f64 * |D| + 34 * unitRoundoff_f64 ^ 2 * M))
  -- Choosing the sign of a zero does not change the value.
  unfold discr_f64
  dsimp only
  split_ifs with hz
  · rw [Bool.and_eq_true] at hz
    obtain ⟨-, s0⟩ := zero_of_beq_f64 _ hz.1
    obtain ⟨q, q0⟩ := zero_of_beq_f64 _ hz.2
    rw [s0] at h'
    exact ⟨q, by rw [q0]; exact h'⟩
  · exact ⟨f, h'⟩

end conjure_dsp_lib.complex

end
