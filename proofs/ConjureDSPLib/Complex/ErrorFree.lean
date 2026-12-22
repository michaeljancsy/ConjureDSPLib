module

public import ConjureDSPLib.Clip.Basic
public import ConjureDSPLib.FloatFacts

/-!
# Error-free sums and products in binary64, on real numbers

`rn x` is `x` rounded to nearest in binary64 (`Model.roundAt`), and `OnGrid x` says that `x` is on
the binary64 grid, so that `rn x = x`. Neither has a largest exponent: overflow is a separate
condition of the theorems about `Float`.

1. `onGrid_int`: `k·2^e` is on the grid for whole `|k| ≤ 2^53` and `e ≥ -1074`.
2. `fastTwoSum_real`: for `x`, `y` on the grid with `|y| ≤ |x|` and `s = rn (x + y)`, the numbers
   `s - x` and `y - (s - x)` are on the grid: the rounding error of a sum is computed exactly
   (T. J. Dekker, *A floating-point technique for extending the available precision*, 1971).
3. `split_real`: Veltkamp's splitting of a normal number into two of at most 26 bits.
4. `twoProd_real`: Dekker's product: the rounding error of a product is computed exactly.
-/

@[expose] public section

open FloatLib FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq

namespace conjure_dsp_lib.complex

/-- `x` rounded to nearest in binary64. -/
noncomputable abbrev rn (x : ℝ) : ℝ := Model.roundAt FloatFormat.binary64 x

/-- `x` is on the binary64 grid. -/
abbrev OnGrid (x : ℝ) : Prop :=
  genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64) x

/-- A number on the grid is its own rounding. -/
theorem rn_of_onGrid {x : ℝ} (h : OnGrid x) : rn x = x :=
  Model.roundAt_of_genericFormat _ h

/-- `k·2^e` is on the grid for whole `|k| ≤ 2^53` and `e ≥ -1074`. -/
theorem onGrid_int (k e : ℤ) (hk : |k| ≤ 2 ^ 53) (he : -1074 ≤ e) : OnGrid ((k : ℝ) * 2 ^ e) :=
  mid_side.genericFormat_int_mul_zpow FloatFormat.binary64 k e hk
    (by rw [show FloatFormat.minSubnormalExponent FloatFormat.binary64 = -1074 by decide]; exact he)

/-- The rounding error of a number at most `2^e` in size is at most `2^(e - 54)`. -/
theorem abs_rn_sub_le (x : ℝ) (e : ℤ) (he : -1021 ≤ e) (hx : |x| ≤ 2 ^ e) :
    |rn x - x| ≤ 2 ^ (e - 54) := by
  have h := clip.abs_roundAt_sub_le_of_abs_le FloatFormat.binary64 x e
    (by rw [show FloatFormat.minSubnormalExponent FloatFormat.binary64 = -1074 by decide,
          show (FloatFormat.binary64.fracWidth : ℤ) = 52 by decide]; omega) hx
  rw [show (FloatFormat.binary64.fracWidth : ℤ) = 52 by decide] at h
  refine h.trans_eq ?_
  rw [show e - (52 + 1) = (e - 54) + 1 by ring, zpow_add_one₀ (by norm_num)]
  ring

/-- A rounded number of size at least `2^e` is a whole multiple of `2^(e - 52)`. -/
theorem rn_multiple (x : ℝ) (e : ℤ) (h : (2 : ℝ) ^ e ≤ |rn x|) :
    ∃ k : ℤ, rn x = k * 2 ^ (e - 52) :=
  clip.exists_int_mul_of_genericFormat FloatFormat.binary64 (rn x) e
    (Model.genericFormat_roundAt _ _) h

/-- `2^e ≤ |x|` gives `2^e ≤ |rn x|`. -/
theorem le_abs_rn (x : ℝ) (e : ℤ) (he : -1074 ≤ e) (h : (2 : ℝ) ^ e ≤ |x|) :
    (2 : ℝ) ^ e ≤ |rn x| := by
  have hg : rn ((2 : ℝ) ^ e) = 2 ^ e := by
    have := rn_of_onGrid (onGrid_int 1 e (by norm_num) he)
    simpa using this
  have hneg : rn (-x) = -rn x := Model.roundAt_neg _ x
  rcases le_abs'.mp h with h | h
  · have := Model.roundAt_mono FloatFormat.binary64 (show (2 : ℝ) ^ e ≤ -x by linarith)
    change rn _ ≤ rn _ at this
    rw [hg, hneg] at this
    exact this.trans (neg_le_abs _)
  · have := Model.roundAt_mono FloatFormat.binary64 h
    change rn _ ≤ rn _ at this
    rw [hg] at this
    exact this.trans (le_abs_self _)

/-! ## Sums -/

/-- **The error of a rounded sum is on the grid and computed exactly.** For `x`, `y` on the grid
with `|y| ≤ |x|` and `s = rn (x + y)`: `rn (s - x) = s - x` and `rn (y - (s - x)) = x + y - s`. -/
theorem fastTwoSum_real (x y : ℝ) (hx : OnGrid x) (hy : OnGrid y) (hyx : |y| ≤ |x|) :
    rn (rn (x + y) - x) = rn (x + y) - x ∧
      rn (y - (rn (x + y) - x)) = x + y - rn (x + y) := by
  have hprec : (0 : ℤ) < ((FloatFormat.binary64.fracWidth + 1 : ℕ) : ℤ) := by positivity
  have herr : OnGrid (x + y - rn (x + y)) := by
    have h := add_round_error_generic (β := Numerics.binaryRadix)
      (fexp := Model.fexpOf FloatFormat.binary64) (rnd := nearestEven) hx hy
    have h2 := generic_format_neg _ h
    rwa [neg_sub] at h2
  suffices h : OnGrid (rn (x + y) - x) by
    refine ⟨rn_of_onGrid h, ?_⟩
    rw [show y - (rn (x + y) - x) = x + y - rn (x + y) by ring]
    exact rn_of_onGrid herr
  obtain ⟨m, ex, hxm, hm, hex⟩ :=
    clip.exists_mantissa_of_genericFormat FloatFormat.binary64 x hx
  obtain ⟨n, ey, hyn, hn, hey⟩ :=
    clip.exists_mantissa_of_genericFormat FloatFormat.binary64 y hy
  rw [show FloatFormat.minSubnormalExponent FloatFormat.binary64 = -1074 by decide] at hex hey
  rw [show FloatFormat.binary64.fracWidth + 1 = 53 by decide] at hm hn
  have hm' : |m| < 2 ^ 53 := by exact_mod_cast hm
  have hn' : |n| < 2 ^ 53 := by exact_mod_cast hn
  set z := x + y with hz
  by_cases hz0 : z = 0
  · rw [hz0, show rn 0 = 0 from Model.roundAt_zero _, zero_sub]
    exact generic_format_neg _ hx
  -- `2^q` is the spacing of the grid at `z`.
  set q := cexp Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64) z with hq
  have hqdef : q = max (magnitude Numerics.binaryRadix z - 53) (-1074) := by
    rw [hq]; rfl
  have hq0 : -1074 ≤ q := by rw [hqdef]; exact le_max_right _ _
  have hs : ∃ k : ℤ, rn z = k * 2 ^ q := by
    refine ⟨nearestEven (scaledMantissa Numerics.binaryRadix
      (Model.fexpOf FloatFormat.binary64) z), ?_⟩
    change Flocq.round nearestEven z = _
    unfold Flocq.round
    simp [Flocq.toReal, bpow_binaryRadix, hq]
  obtain ⟨k, hk⟩ := hs
  have hzlt : |z| < 2 ^ (q + 53) := by
    have h := abs_lt_bpow_magnitude Numerics.binaryRadix z
    rw [bpow_binaryRadix] at h
    refine h.trans_le (zpow_le_zpow_right₀ (by norm_num) ?_)
    rw [hqdef]; have := le_max_left (magnitude Numerics.binaryRadix z - 53) (-1074); omega
  have herr2 : |rn z - z| ≤ 2 ^ (q - 1) := by
    have h := abs_rn_sub_le z (q + 53) (by omega) hzlt.le
    rwa [show q + 53 - 54 = q - 1 by ring] at h
  have hsx : rn z - x = (rn z - z) + y := by rw [hz]; ring
  have hyab : |y| < 2 ^ (ey + 53) := by
    rw [hyn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ey), add_comm,
      zpow_add₀ (by norm_num)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hn) (by positivity)
  -- Bounded multiples of `2^r` are on the grid.
  have key : ∀ (r : ℤ) (j : ℤ), -1074 ≤ r → rn z - x = j * 2 ^ r → |rn z - x| ≤ 2 ^ (r + 53) →
      OnGrid (rn z - x) := by
    intro r j hr hj hb
    rw [hj]
    apply onGrid_int j r _ hr
    rw [hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ r), add_comm,
      zpow_add₀ (by norm_num)] at hb
    have := le_of_mul_le_mul_right hb (by positivity)
    exact_mod_cast this
  by_cases h1 : q ≤ ex
  · by_cases h2 : q ≤ ey
    · -- The sum is exact.
      obtain ⟨a, ha⟩ := clip.exists_int_mul_zpow_of_le m ex q h1
      obtain ⟨b, hb⟩ := clip.exists_int_mul_zpow_of_le n ey q h2
      have hzab : z = ((a + b : ℤ) : ℝ) * 2 ^ q := by
        rw [hz, hxm, hyn, ha, hb]; push_cast; ring
      have hg : OnGrid z := by
        rw [hzab]
        apply onGrid_int _ _ _ hq0
        rw [hzab, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q), add_comm q,
          zpow_add₀ (by norm_num)] at hzlt
        have := lt_of_mul_lt_mul_right hzlt (by positivity)
        exact_mod_cast this.le
      rw [rn_of_onGrid hg, hz, add_sub_cancel_left]
      exact hy
    · obtain ⟨a, ha⟩ := clip.exists_int_mul_zpow_of_le m ex q h1
      refine key q (k - a) hq0 (by rw [hk, hxm, ha]; push_cast; ring) ?_
      have h3 : |y| ≤ 2 ^ (q + 52) :=
        hyab.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have h4 : (2 : ℝ) ^ (q - 1) ≤ 2 ^ (q + 52) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      calc |rn z - x| ≤ |rn z - z| + |y| := by rw [hsx]; exact abs_add_le _ _
        _ ≤ 2 ^ (q + 52) + 2 ^ (q + 52) := add_le_add (herr2.trans h4) h3
        _ = 2 ^ (q + 53) := by
          rw [show q + 53 = (q + 52) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
  · push Not at h1
    -- `q = ex + 1`.
    have hxab : |x| ≤ (2 ^ 53 - 1) * 2 ^ ex := by
      rw [hxm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ex)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have : |m| ≤ 2 ^ 53 - 1 := by omega
      exact_mod_cast this
    have hzb : |z| < 2 ^ (ex + 54) := by
      have h54 : (2 : ℝ) ^ (ex + 54) = 2 * (2 ^ 53 * 2 ^ ex) := by
        rw [zpow_add₀ (by norm_num)]; norm_num; ring
      have hpe : (0 : ℝ) < 2 ^ ex := by positivity
      have := abs_add_le x y
      rw [← hz] at this
      rw [h54]; nlinarith
    have hq1 : q ≤ ex + 1 := by
      have := magnitude_le_of_abs_lt_bpow Numerics.binaryRadix z (ex + 54) hz0
        (by rwa [bpow_binaryRadix])
      rw [hqdef]; apply max_le <;> omega
    obtain ⟨a, ha⟩ := clip.exists_int_mul_zpow_of_le k q ex h1.le
    refine key ex (a - m) hex (by rw [hk, ha, hxm]; push_cast; ring) ?_
    have h4 : (2 : ℝ) ^ (q - 1) ≤ 2 ^ ex := zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc |rn z - x| ≤ |rn z - z| + |y| := by rw [hsx]; exact abs_add_le _ _
      _ ≤ 2 ^ ex + (2 ^ 53 - 1) * 2 ^ ex := add_le_add (herr2.trans h4) (hyx.trans hxab)
      _ = 2 ^ (ex + 53) := by rw [zpow_add₀ (by norm_num)]; norm_num; ring

/-! ## Splitting -/

/-- Rounding `X·2^e`, `X` whole, as a statement about whole numbers: with `2^a ≤ |X| ≤ 2^b` the
result is `k·2^(a - 52)·2^e` and moves by at most `2^(b - 54)·2^e`. -/
theorem rn_int_scaled (X : ℤ) (e : ℤ) (a b : ℕ) (ha : 52 ≤ a) (hb : 54 ≤ b)
    (hea : -1074 ≤ e + a) (heb : -1021 ≤ e + b) (h1 : 2 ^ a ≤ |X|) (h2 : |X| ≤ 2 ^ b) :
    ∃ k : ℤ, rn ((X : ℝ) * 2 ^ e) = ((k * 2 ^ (a - 52) : ℤ) : ℝ) * 2 ^ e ∧
      |k * 2 ^ (a - 52) - X| ≤ 2 ^ (b - 54) := by
  have hp : (0 : ℝ) < 2 ^ e := by positivity
  have hab : |(X : ℝ) * 2 ^ e| = |(X : ℝ)| * 2 ^ e := by rw [abs_mul, abs_of_pos hp]
  have h1' : (2 : ℝ) ^ (e + a) ≤ |(X : ℝ) * 2 ^ e| := by
    rw [hab, zpow_add₀ (by norm_num), mul_comm, zpow_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hp.le
  have h2' : |(X : ℝ) * 2 ^ e| ≤ (2 : ℝ) ^ (e + b) := by
    rw [hab, zpow_add₀ (by norm_num), mul_comm, zpow_natCast]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hp.le
  obtain ⟨k, hk⟩ := rn_multiple _ _ (le_abs_rn _ _ hea h1')
  have hk' : rn ((X : ℝ) * 2 ^ e) = ((k * 2 ^ (a - 52) : ℤ) : ℝ) * 2 ^ e := by
    rw [hk, show e + a - 52 = ((a - 52 : ℕ) : ℤ) + e by omega, zpow_add₀ (by norm_num),
      zpow_natCast]
    push_cast; ring
  refine ⟨k, hk', ?_⟩
  have h := abs_rn_sub_le _ _ heb h2'
  rw [hk', ← sub_mul, abs_mul, abs_of_pos hp,
    show e + b - 54 = ((b - 54 : ℕ) : ℤ) + e by omega, zpow_add₀ (by norm_num), zpow_natCast] at h
  have := le_of_mul_le_mul_right h hp
  exact_mod_cast this

/-- **Veltkamp's splitting.** For `x = m·2^e` with `2^52 ≤ |m| < 2^53` and `e ≥ -1074`, with
`g = rn ((2^27 + 1)·x)`, `t = rn (g - x)`, `h = rn (g - t)` and `l = rn (x - h)`:
`h = a·2^27·2^e` and `l = b·2^e` with whole `|a|, |b| ≤ 2^26`, and `x = h + l`. -/
theorem split_real (m e : ℤ) (h1 : 2 ^ 52 ≤ |m|) (h2 : |m| < 2 ^ 53) (he : -1074 ≤ e) :
    let x := (m : ℝ) * 2 ^ e
    let g := rn (134217729 * x)
    let h := rn (g - rn (g - x))
    ∃ a b : ℤ, h = ((a * 2 ^ 27 : ℤ) : ℝ) * 2 ^ e ∧ rn (x - h) = (b : ℝ) * 2 ^ e ∧
      |a| ≤ 2 ^ 26 ∧ |b| ≤ 2 ^ 26 ∧ a * 2 ^ 27 + b = m := by
  intro x g h
  have hcx : 134217729 * x = ((134217729 * m : ℤ) : ℝ) * 2 ^ e := by push_cast; ring
  -- `g = k·2^27·2^e`, with an error of at most `2^27`, or `2^26` when `|C·m| ≤ 2^80`.
  have hg : ∃ k : ℤ, g = ((k * 2 ^ 27 : ℤ) : ℝ) * 2 ^ e ∧ 2 ^ 79 ≤ |k * 2 ^ 27 - m| ∧
      |k * 2 ^ 27 - m| ≤ 2 ^ 80 := by
    by_cases h80 : |134217729 * m| ≤ 2 ^ 80
    · obtain ⟨k, hk, hd⟩ := rn_int_scaled (134217729 * m) e 79 80 (by norm_num) (by norm_num)
        (by push_cast; omega) (by push_cast; omega) (by rw [abs_mul]; norm_num; omega) h80
      refine ⟨k, by rw [← hk, ← hcx], ?_, ?_⟩ <;> norm_num at hd h80 ⊢ <;> rw [abs_le] at hd
      · rw [le_abs]
        rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h1 h2
        · left
          rcases h1.eq_or_lt with h | h <;> norm_num at h
          · subst h; omega
          · omega
        · right
          rcases h1.eq_or_lt with h | h <;> norm_num at h
          · obtain rfl : m = -4503599627370496 := by omega
            omega
          · omega
      · rw [abs_le]
        rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] at h1 h2 <;> constructor <;> omega
    · obtain ⟨k, hk, hd⟩ := rn_int_scaled (134217729 * m) e 79 81 (by norm_num) (by norm_num)
        (by push_cast; omega) (by push_cast; omega) (by rw [abs_mul]; norm_num; omega)
        (by rw [abs_mul]; norm_num; omega)
      refine ⟨k, by rw [← hk, ← hcx], ?_, ?_⟩ <;>
        norm_num [abs_mul] at hd h80 ⊢ <;> rcases abs_cases m with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rw [h] at h1 h2 h80 <;>
        rw [abs_le] at hd <;> first | (rw [le_abs]; omega) | (rw [abs_le]; omega)
  obtain ⟨k, hgk, hlo, hhi⟩ := hg
  have hgx : g - x = ((k * 2 ^ 27 - m : ℤ) : ℝ) * 2 ^ e := by rw [hgk]; push_cast; ring
  obtain ⟨j, hj, hjd⟩ := rn_int_scaled (k * 2 ^ 27 - m) e 79 80 (by norm_num) (by norm_num)
    (by push_cast; omega) (by push_cast; omega) hlo hhi
  norm_num at hjd
  have ha : |k - j| ≤ 2 ^ 26 := by
    rw [abs_le] at hjd ⊢
    rw [abs_lt] at h2
    norm_num at h2 ⊢
    omega
  have hb : |m - (k - j) * 2 ^ 27| ≤ 2 ^ 26 := by
    rw [abs_le] at hjd ⊢; norm_num; omega
  have hh : h = (((k - j) * 2 ^ 27 : ℤ) : ℝ) * 2 ^ e := by
    change rn (g - rn (g - x)) = _
    rw [hgx, hj, hgk, ← sub_mul]
    rw [show (((k * 2 ^ 27 : ℤ) : ℝ) - ((j * 2 ^ (79 - 52) : ℤ) : ℝ)) * 2 ^ e =
      ((k - j : ℤ) : ℝ) * 2 ^ (e + 27) by
        rw [zpow_add₀ (by norm_num)]; push_cast; norm_num; ring]
    rw [rn_of_onGrid (onGrid_int _ _ (ha.trans (by norm_num)) (by omega)),
      zpow_add₀ (by norm_num)]
    push_cast; norm_num; ring
  refine ⟨k - j, m - (k - j) * 2 ^ 27, hh, ?_, ha, hb, by ring⟩
  rw [hh, show x - (((k - j) * 2 ^ 27 : ℤ) : ℝ) * 2 ^ e =
    ((m - (k - j) * 2 ^ 27 : ℤ) : ℝ) * 2 ^ e by push_cast; ring]
  exact rn_of_onGrid (onGrid_int _ _ (hb.trans (by norm_num)) he)

/-! ## Products -/

/-- **Dekker's product**, from the halves `x = xh + xl` and `y = yh + yl` of `split_real`: with
`p = rn (x·y)`, every product and difference in
`e = xl·yl - (((p - xh·yh) - xl·yh) - xh·yl)` is on the grid, and `e = x·y - p`. -/
theorem twoProd_real (m ex a b n ey c d : ℤ)
    (hm1 : 2 ^ 52 ≤ |m|) (hm2 : |m| < 2 ^ 53) (hn1 : 2 ^ 52 ≤ |n|) (hn2 : |n| < 2 ^ 53)
    (ha : |a| ≤ 2 ^ 26) (hb : |b| ≤ 2 ^ 26) (hc : |c| ≤ 2 ^ 26) (hd : |d| ≤ 2 ^ 26)
    (hmab : a * 2 ^ 27 + b = m) (hncd : c * 2 ^ 27 + d = n) (he : -1074 ≤ ex + ey) :
    let x := (m : ℝ) * 2 ^ ex
    let y := (n : ℝ) * 2 ^ ey
    let xh := ((a * 2 ^ 27 : ℤ) : ℝ) * 2 ^ ex
    let xl := (b : ℝ) * 2 ^ ex
    let yh := ((c * 2 ^ 27 : ℤ) : ℝ) * 2 ^ ey
    let yl := (d : ℝ) * 2 ^ ey
    let p := rn (x * y)
    OnGrid (xh * yh) ∧ OnGrid (xl * yh) ∧ OnGrid (xh * yl) ∧ OnGrid (xl * yl) ∧
      OnGrid (p - xh * yh) ∧ OnGrid (p - xh * yh - xl * yh) ∧
      OnGrid (p - xh * yh - xl * yh - xh * yl) ∧ OnGrid (x * y - p) := by
  intro x y xh xl yh yl p
  set e := ex + ey with hedef
  have hV : (2 : ℝ) ^ ex * 2 ^ ey = 2 ^ e := (zpow_add₀ (by norm_num) _ _).symm
  have hxy : x * y = ((m * n : ℤ) : ℝ) * 2 ^ e := by
    rw [← hV]; push_cast; ring
  have bnd : ∀ u v : ℤ, |u| ≤ 2 ^ 26 → |v| ≤ 2 ^ 26 → |u * v| ≤ 2 ^ 52 := by
    intro u v hu hv
    rw [abs_mul, show (2 : ℤ) ^ 52 = 2 ^ 26 * 2 ^ 26 by norm_num]
    exact mul_le_mul hu hv (abs_nonneg _) (by norm_num)
  have hac := bnd a c ha hc
  have hbc := bnd b c hb hc
  have had := bnd a d ha hd
  have hbd := bnd b d hb hd
  have hmn1 : 2 ^ 104 ≤ |m * n| := by
    rw [abs_mul, show (2 : ℤ) ^ 104 = 2 ^ 52 * 2 ^ 52 by norm_num]
    exact mul_le_mul hm1 hn1 (by norm_num) (abs_nonneg _)
  have hmn2 : |m * n| ≤ 2 ^ 106 := by
    rw [abs_mul, show (2 : ℤ) ^ 106 = 2 ^ 53 * 2 ^ 53 by norm_num]
    exact mul_le_mul hm2.le hn2.le (abs_nonneg _) (by norm_num)
  obtain ⟨k, hk, hkd⟩ := rn_int_scaled (m * n) e 104 106 (by norm_num) (by norm_num)
    (by push_cast; omega) (by push_cast; omega) hmn1 hmn2
  have hp : p = ((k * 2 ^ 52 : ℤ) : ℝ) * 2 ^ e := by
    change rn (x * y) = _; rw [hxy, hk]
  norm_num at hkd
  have hmn : m * n = a * c * 2 ^ 54 + (b * c + a * d) * 2 ^ 27 + b * d := by
    rw [← hmab, ← hncd]; ring
  generalize hA : a * c = A at *
  generalize hB : b * c = B at *
  generalize hD : a * d = D at *
  generalize hE : b * d = E at *
  rw [hmn] at hkd
  norm_num at hac hbc had hbd hkd
  rw [abs_le] at hac hbc had hbd hkd
  -- A value `v·2^r·2^e` with `|v| ≤ 2^53` is on the grid.
  have grid : ∀ (w : ℝ) (v : ℤ) (r : ℕ), w = ((v * 2 ^ r : ℤ) : ℝ) * 2 ^ e → |v| ≤ 2 ^ 53 →
      OnGrid w := by
    intro w v r hw hv
    have := onGrid_int v (e + r) hv (by omega)
    rwa [zpow_add₀ (by norm_num) e, zpow_natCast,
      show (v : ℝ) * (2 ^ e * 2 ^ r) = ((v * 2 ^ r : ℤ) : ℝ) * 2 ^ e by push_cast; ring,
      ← hw] at this
  have e1 : xh * yh = ((A * 2 ^ 54 : ℤ) : ℝ) * 2 ^ e := by
    change ((a * 2 ^ 27 : ℤ) : ℝ) * 2 ^ ex * (((c * 2 ^ 27 : ℤ) : ℝ) * 2 ^ ey) = _
    rw [← hV, ← hA]; push_cast; ring
  have e2 : xl * yh = ((B * 2 ^ 27 : ℤ) : ℝ) * 2 ^ e := by
    change (b : ℝ) * 2 ^ ex * (((c * 2 ^ 27 : ℤ) : ℝ) * 2 ^ ey) = _
    rw [← hV, ← hB]; push_cast; ring
  have e3 : xh * yl = ((D * 2 ^ 27 : ℤ) : ℝ) * 2 ^ e := by
    change ((a * 2 ^ 27 : ℤ) : ℝ) * 2 ^ ex * ((d : ℝ) * 2 ^ ey) = _
    rw [← hV, ← hD]; push_cast; ring
  have e4 : xl * yl = ((E * 2 ^ 0 : ℤ) : ℝ) * 2 ^ e := by
    change (b : ℝ) * 2 ^ ex * ((d : ℝ) * 2 ^ ey) = _
    rw [← hV, ← hE]; push_cast; ring
  refine ⟨grid _ A 54 e1 ?_, grid _ B 27 e2 ?_, grid _ D 27 e3 ?_, grid _ E 0 e4 ?_,
    grid _ (k - A * 4) 52 (by rw [hp, e1]; push_cast; ring) ?_,
    grid _ (k * 2 ^ 25 - A * 2 ^ 27 - B) 27 (by rw [hp, e1, e2]; push_cast; ring) ?_,
    grid _ (k * 2 ^ 25 - A * 2 ^ 27 - B - D) 27 (by rw [hp, e1, e2, e3]; push_cast; ring) ?_,
    grid _ (A * 2 ^ 54 + (B + D) * 2 ^ 27 + E - k * 2 ^ 52) 0
      (by rw [hp, hxy, hmn]; push_cast; ring) ?_⟩ <;>
    rw [abs_le] <;> norm_num <;> omega

end conjure_dsp_lib.complex

end
