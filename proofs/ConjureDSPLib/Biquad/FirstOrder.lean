module

public import ConjureDSPLib.Biquad.SpecF64
public import ConjureDSPLib.Biquad.SpecF32
public import ConjureDSPLib.Biquad.Exact
public import ConjureDSPLib.Complex.RootsF64
public import ConjureDSPLib.Complex.RootsF32

/-!
# First-order sections through the bilinear transform

About `CoeffsF64::bilinear`, `CoeffsF32::bilinear` and `bilinear1` (`src/biquad.rs`), for a section
with `n2` and `d2` of value 0. `u` is `2^-53` in binary64 and `2^-24` in binary32. This file proves:

1. `bilinear_first_order_f64`, `bilinear_first_order_f32`: `bilinear` returns what `bilinear1` does
   on the same arguments, and in it `b2` and `a2` are `+0`: no pole or zero at `z = -1` is added.
2. `bilinear1_stable_f64`, `bilinear1_stable_f32`: for `d1`, `d0` and the computed `k` of positive
   value, with the computed `d0 * k` and `d1 + d0 * k` finite and `P` the value of the computed
   `d0 * k`, the stored `a1` is finite with `|a1| ≤ 1`, and `|a1| < 1` when `4u·d1 ≤ P` and
   `4u·P ≤ d1`. The pole of the stored coefficients is at `-a1`.
3. `bilinear_constant_f64`, `bilinear_constant_f32`: when `n1` and `d1` are of value 0 too, the
   result is the gain `b0 = n0 / d0`, with the other coefficients `+0`.
4. `bilinear_real_constant`: `n0/d0` is the transfer function of that section, at every `s`.
5. `bilinear_real_first_order`: in exact arithmetic both formulas give the same transfer function
   when `n2 = d2 = 0`, at every `z ≠ -1`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.biquad

/-! ## Exact arithmetic -/

/-- For `n2 = d2 = 0`, `K ≠ 0`, `d1 + d0·K ≠ 0` and `z ≠ -1`, the second-order formula and the
first-order one have the same transfer function. -/
theorem bilinear_real_first_order (s : analog.SectionReal) (K : ℝ) (hK : K ≠ 0)
    (hn : s.n2 = 0) (hd : s.d2 = 0) (ha0 : bilinear1A0_real s K ≠ 0) (z : ℂ) (hz : z ≠ -1) :
    zTransfer_real (bilinear_real s K) z = zTransfer_real (bilinear1_real s K) z := by
  have h2 : bilinearA0_real s K ≠ 0 := by
    have : bilinearA0_real s K = K * bilinear1A0_real s K := by
      unfold bilinearA0_real bilinear1A0_real; rw [hd]; ring
    rw [this]; exact mul_ne_zero hK ha0
  rw [bilinear_real_transfer s K hK h2 z hz, bilinear1_real_transfer s K hK ha0 z hz]
  unfold analog.transfer_real
  simp [hn, hd]

/-- For `n2 = d2 = n1 = d1 = 0`, the section's transfer function is `n0/d0` at every `s`. -/
theorem bilinear_real_constant (s : analog.SectionReal) (hn2 : s.n2 = 0) (hd2 : s.d2 = 0)
    (hn1 : s.n1 = 0) (hd1 : s.d1 = 0) (x : ℂ) :
    analog.transfer_real s x = (s.n0 : ℂ) / s.d0 := by
  unfold analog.transfer_real
  simp [hn2, hd2, hn1, hd1]

/-! ## Rounding -/

/-- The size of the quotient `(P - D)/(P + D)` after rounding the difference and the sum with
relative error `u`: at most `1 - u` when neither of `P`, `D > 0` is below `4u` of the other. -/
theorem abs_quotient_le {P D u x y : ℝ} (hP : 0 < P) (hD : 0 < D) (hu0 : 0 < u)
    (hu : u ≤ 1 / 16) (h1 : 4 * u * D ≤ P) (h2 : 4 * u * P ≤ D)
    (hx : |x - (P - D)| ≤ u * |P - D|) (hy : |y - (D + P)| ≤ u * |D + P|) :
    |x / y| ≤ 1 - u := by
  rw [abs_of_pos (by linarith : 0 < D + P)] at hy
  have hylo : (1 - u) * (D + P) ≤ y := by linarith [(abs_le.mp hy).1]
  have hy0 : 0 < y := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) hylo
  have hxs : |x| ≤ (1 + u) * |P - D| := by
    have := abs_add_le (x - (P - D)) (P - D)
    rw [sub_add_cancel] at this
    linarith
  have hd : |P - D| ≤ (1 - 4 * u) * (D + P) := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_div, abs_of_pos hy0, div_le_iff₀ hy0]
  have hs : 0 < D + P := by linarith
  calc |x| ≤ (1 + u) * ((1 - 4 * u) * (D + P)) :=
        hxs.trans (mul_le_mul_of_nonneg_left hd (by linarith))
    _ ≤ (1 - u) * ((1 - u) * (D + P)) := by nlinarith [mul_pos hu0 hs, mul_pos hu0 (mul_pos hu0 hs)]
    _ ≤ (1 - u) * y := mul_le_mul_of_nonneg_left hylo (by linarith)

/-! ## binary64 -/

/-- **A first-order section stays first-order**, binary64: when `n2` and `d2` are finite of value 0,
`bilinear` is `bilinear1`, and it returns `b2 = a2 = +0`. -/
theorem bilinear_first_order_f64 (s : analog.SectionF64) (freq_hz sample_rate_hz : Float)
    (hn : s.n2.isFinite = true) (hn0 : real_f64 s.n2 = 0)
    (hd : s.d2.isFinite = true) (hd0 : real_f64 s.d2 = 0) :
    CoeffsF64.bilinear s freq_hz sample_rate_hz = CoeffsF64.bilinear1 s freq_hz sample_rate_hz ∧
      CoeffsF64.bilinear s freq_hz sample_rate_hz ⦃ fun c => c.b2 = 0 ∧ c.a2 = 0 ⦄ := by
  have h : CoeffsF64.bilinear s freq_hz sample_rate_hz =
      CoeffsF64.bilinear1 s freq_hz sample_rate_hz := by
    rw [CoeffsF64.bilinear_eq]
    rw [show (s.n2 == 0) = true from complex.beq_zero_f64 _ hn hn0,
      show (s.d2 == 0) = true from complex.beq_zero_f64 _ hd hd0]
    rfl
  refine ⟨h, ?_⟩
  rw [h, CoeffsF64.bilinear1_eq]
  split_ifs <;> simp

/-- **A constant section is a gain**, binary64: when `n1` and `d1` are finite of value 0,
`bilinear1` returns `b0 = n0 / d0` and `b1 = b2 = a1 = a2 = +0`; and so does `bilinear` when `n2`
and `d2` are too. The filter then has no memory: no pole or zero is left at `z = -1`. -/
theorem bilinear_constant_f64 (s : analog.SectionF64) (freq_hz sample_rate_hz : Float)
    (hn1 : s.n1.isFinite = true) (hn10 : real_f64 s.n1 = 0)
    (hd1 : s.d1.isFinite = true) (hd10 : real_f64 s.d1 = 0) :
    CoeffsF64.bilinear1 s freq_hz sample_rate_hz =
        ok { b0 := s.n0 / s.d0, b1 := 0, b2 := 0, a1 := 0, a2 := 0 } ∧
      (s.n2.isFinite = true → real_f64 s.n2 = 0 → s.d2.isFinite = true → real_f64 s.d2 = 0 →
        CoeffsF64.bilinear s freq_hz sample_rate_hz =
          ok { b0 := s.n0 / s.d0, b1 := 0, b2 := 0, a1 := 0, a2 := 0 }) := by
  have h : CoeffsF64.bilinear1 s freq_hz sample_rate_hz =
      ok { b0 := s.n0 / s.d0, b1 := 0, b2 := 0, a1 := 0, a2 := 0 } := by
    rw [CoeffsF64.bilinear1_eq]
    rw [show (s.n1 == 0) = true from complex.beq_zero_f64 _ hn1 hn10,
      show (s.d1 == 0) = true from complex.beq_zero_f64 _ hd1 hd10]
    rfl
  exact ⟨h, fun hn hn0 hd hd0 => by
    rw [(bilinear_first_order_f64 s freq_hz sample_rate_hz hn hn0 hd hd0).1, h]⟩

/-- **The stored first-order coefficients are stable**, binary64. With
`k = libm.tanModel_f64 (PI * freq_hz / sample_rate_hz)`: when `d1`, `d0` and `k` are finite of
positive value and the computed `d0 * k` and `d1 + d0 * k` are finite, `bilinear1` returns a finite
`a1` with `|a1| ≤ 1`. If also `4u·d1 ≤ P` and `4u·P ≤ d1`, `P` the value of the computed `d0 * k`,
then `|a1| < 1`. -/
theorem bilinear1_stable_f64 (s : analog.SectionF64) (freq_hz sample_rate_hz : Float)
    (hd1 : s.d1.isFinite = true) (hd1p : 0 < real_f64 s.d1)
    (hd0 : s.d0.isFinite = true) (hd0p : 0 < real_f64 s.d0)
    (hk : (libm.tanModel_f64 (core.f64.consts.PI * freq_hz / sample_rate_hz)).isFinite = true)
    (hkp : 0 < real_f64 (libm.tanModel_f64 (core.f64.consts.PI * freq_hz / sample_rate_hz)))
    (hP : (s.d0 * libm.tanModel_f64 (core.f64.consts.PI * freq_hz / sample_rate_hz)).isFinite =
      true)
    (hA : (s.d1 + s.d0 *
      libm.tanModel_f64 (core.f64.consts.PI * freq_hz / sample_rate_hz)).isFinite = true) :
    CoeffsF64.bilinear1 s freq_hz sample_rate_hz ⦃ fun c =>
      c.a1.isFinite = true ∧ |real_f64 c.a1| ≤ 1 ∧
      (4 * unitRoundoff_f64 * real_f64 s.d1 ≤
          real_f64 (s.d0 * libm.tanModel_f64 (core.f64.consts.PI * freq_hz / sample_rate_hz)) →
        4 * unitRoundoff_f64 *
          real_f64 (s.d0 * libm.tanModel_f64 (core.f64.consts.PI * freq_hz / sample_rate_hz)) ≤
          real_f64 s.d1 → |real_f64 c.a1| < 1) ⦄ := by
  rw [CoeffsF64.bilinear1_eq,
    show (s.d1 == 0) = false from (by simpa [bne] using complex.bne_zero_f64 _ hd1 hd1p.ne' :
      (s.d1 == complex.zero_f64) = false),
    Bool.and_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize libm.tanModel_f64 (core.f64.consts.PI * freq_hz / sample_rate_hz) = k at *
  simp only [WP.spec_ok]
  have hu0 : 0 < unitRoundoff_f64 := by rw [unitRoundoff_f64_eq]; positivity
  -- The product is at least 0.
  have hPv := real_mul_f64 _ _ hd0 hk hP
  have hP0 : 0 ≤ real_f64 (s.d0 * k) := by
    rw [hPv]
    have := Model.roundAt_mono FloatFormat.binary64 (mul_pos hd0p hkp).le
    rwa [Model.roundAt_zero] at this
  generalize s.d0 * k = p at *
  have hpm := abs_real_le_maxFinite_f64 _ hP
  have hdm := abs_real_le_maxFinite_f64 _ hd1
  rw [abs_of_nonneg hP0] at hpm
  rw [abs_of_pos hd1p] at hdm
  have hle : |real_f64 p - real_f64 s.d1| ≤ real_f64 s.d1 + real_f64 p := by
    rw [abs_le]; constructor <;> linarith
  have hF : (p - s.d1).isFinite = true := by
    apply isFinite_sub_f64 _ _ hP hd1
    rw [abs_le]; constructor <;> linarith
  have hFv := real_sub_f64 _ _ hP hd1 hF
  have hAv := real_add_f64 _ _ hd1 hP hA
  -- The denominator is positive, and at least the numerator in size.
  have hA0 : 0 < real_f64 (s.d1 + p) := by
    have := Model.roundAt_mono FloatFormat.binary64
      (show real_f64 s.d1 ≤ real_f64 s.d1 + real_f64 p by linarith)
    rw [← hAv, complex.roundAt_real_f64 _ hd1] at this
    linarith
  have hFA : |real_f64 (p - s.d1)| ≤ real_f64 (s.d1 + p) := by
    rw [abs_le] at hle
    have h1 := Model.roundAt_mono FloatFormat.binary64 hle.1
    have h2 := Model.roundAt_mono FloatFormat.binary64 hle.2
    rw [show Model.roundAt FloatFormat.binary64 (-(real_f64 s.d1 + real_f64 p)) =
      -Model.roundAt FloatFormat.binary64 (real_f64 s.d1 + real_f64 p) from Model.roundAt_neg _ _,
      ← hFv, ← hAv] at h1
    rw [← hFv, ← hAv] at h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hq : |real_f64 (p - s.d1) / real_f64 (s.d1 + p)| ≤ 1 := by
    rw [abs_div, abs_of_pos hA0, div_le_one hA0]; exact hFA
  have hone : Model.roundAt FloatFormat.binary64 1 = 1 := by
    have h := complex.roundAt_real_f64 complex.one_f64 complex.one_isFinite_f64
    rwa [complex.real_f64_one] at h
  have bound : ∀ (x B : ℝ), Model.roundAt FloatFormat.binary64 B = B → |x| ≤ B →
      |Model.roundAt FloatFormat.binary64 x| ≤ B := by
    intro x B hB hx
    have h1 := Model.roundAt_mono FloatFormat.binary64 (abs_le.mp hx).1
    have h2 := Model.roundAt_mono FloatFormat.binary64 (abs_le.mp hx).2
    rw [show Model.roundAt FloatFormat.binary64 (-B) = -Model.roundAt FloatFormat.binary64 B from
      Model.roundAt_neg _ _, hB] at h1
    rw [hB] at h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hQ : ((p - s.d1) / (s.d1 + p)).isFinite = true := by
    apply isFinite_div_f64 _ _ hF hA hA0.ne'
    refine hq.trans ?_
    have h := abs_real_le_maxFinite_f64 complex.one_f64 complex.one_isFinite_f64
    rwa [complex.real_f64_one, abs_one] at h
  have hQv := real_div_f64 _ _ hF hA hQ
  refine ⟨hQ, by rw [hQv]; exact bound _ 1 hone hq, ?_⟩
  intro h1 h2
  have hPp : 0 < real_f64 p := lt_of_lt_of_le (by positivity) h1
  have rel : ∀ a b : ℝ,
      Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64) a →
      Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64) b →
      |Model.roundAt FloatFormat.binary64 (a + b) - (a + b)| ≤ unitRoundoff_f64 * |a + b| := by
    intro a b ha hb
    obtain ⟨δ, h, hδ⟩ := Model.roundAt_add_eq_mul_one_add FloatFormat.binary64 ha hb
    rw [h, show (a + b) * (1 + δ) - (a + b) = δ * (a + b) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
  have gp := mid_side.genericFormat_real_f64 p hP
  have gd := mid_side.genericFormat_real_f64 s.d1 hd1
  have gn : Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64)
      (-real_f64 s.d1) := by
    rw [← real_neg_f64 _ hd1]
    exact mid_side.genericFormat_real_f64 _ (isFinite_neg_f64 _ hd1)
  have e1 := rel _ _ gp gn
  rw [← sub_eq_add_neg, ← hFv] at e1
  have e2 := rel _ _ gd gp
  rw [← hAv] at e2
  have h3 := abs_quotient_le hPp hd1p hu0 unitRoundoff_f64_le h1 h2 e1 e2
  have hgrid : Model.roundAt FloatFormat.binary64 (1 - unitRoundoff_f64) =
      1 - unitRoundoff_f64 := by
    apply Model.roundAt_of_genericFormat
    have := mid_side.genericFormat_int_mul_zpow FloatFormat.binary64 (2 ^ 53 - 1) (-53)
      (by decide) (by decide)
    convert this using 1
    rw [unitRoundoff_f64_eq]
    norm_num
  rw [hQv]
  exact lt_of_le_of_lt (bound _ _ hgrid h3) (by linarith)

/-! ## binary32 -/

/-- **A first-order section stays first-order**, binary32: when `n2` and `d2` are finite of value 0,
`bilinear` is `bilinear1`, and it returns `b2 = a2 = +0`. -/
theorem bilinear_first_order_f32 (s : analog.SectionF32) (freq_hz sample_rate_hz : Float32)
    (hn : s.n2.isFinite = true) (hn0 : real_f32 s.n2 = 0)
    (hd : s.d2.isFinite = true) (hd0 : real_f32 s.d2 = 0) :
    CoeffsF32.bilinear s freq_hz sample_rate_hz = CoeffsF32.bilinear1 s freq_hz sample_rate_hz ∧
      CoeffsF32.bilinear s freq_hz sample_rate_hz ⦃ fun c => c.b2 = 0 ∧ c.a2 = 0 ⦄ := by
  have h : CoeffsF32.bilinear s freq_hz sample_rate_hz =
      CoeffsF32.bilinear1 s freq_hz sample_rate_hz := by
    rw [CoeffsF32.bilinear_eq]
    rw [show (s.n2 == 0) = true from complex.beq_zero_f32 _ hn hn0,
      show (s.d2 == 0) = true from complex.beq_zero_f32 _ hd hd0]
    rfl
  refine ⟨h, ?_⟩
  rw [h, CoeffsF32.bilinear1_eq]
  split_ifs <;> simp

/-- **A constant section is a gain**, binary32: when `n1` and `d1` are finite of value 0,
`bilinear1` returns `b0 = n0 / d0` and `b1 = b2 = a1 = a2 = +0`; and so does `bilinear` when `n2`
and `d2` are too. The filter then has no memory: no pole or zero is left at `z = -1`. -/
theorem bilinear_constant_f32 (s : analog.SectionF32) (freq_hz sample_rate_hz : Float32)
    (hn1 : s.n1.isFinite = true) (hn10 : real_f32 s.n1 = 0)
    (hd1 : s.d1.isFinite = true) (hd10 : real_f32 s.d1 = 0) :
    CoeffsF32.bilinear1 s freq_hz sample_rate_hz =
        ok { b0 := s.n0 / s.d0, b1 := 0, b2 := 0, a1 := 0, a2 := 0 } ∧
      (s.n2.isFinite = true → real_f32 s.n2 = 0 → s.d2.isFinite = true → real_f32 s.d2 = 0 →
        CoeffsF32.bilinear s freq_hz sample_rate_hz =
          ok { b0 := s.n0 / s.d0, b1 := 0, b2 := 0, a1 := 0, a2 := 0 }) := by
  have h : CoeffsF32.bilinear1 s freq_hz sample_rate_hz =
      ok { b0 := s.n0 / s.d0, b1 := 0, b2 := 0, a1 := 0, a2 := 0 } := by
    rw [CoeffsF32.bilinear1_eq]
    rw [show (s.n1 == 0) = true from complex.beq_zero_f32 _ hn1 hn10,
      show (s.d1 == 0) = true from complex.beq_zero_f32 _ hd1 hd10]
    rfl
  exact ⟨h, fun hn hn0 hd hd0 => by
    rw [(bilinear_first_order_f32 s freq_hz sample_rate_hz hn hn0 hd hd0).1, h]⟩

/-- **The stored first-order coefficients are stable**, binary32. With
`k = libm.tanModel_f32 (PI * freq_hz / sample_rate_hz)`: when `d1`, `d0` and `k` are finite of
positive value and the computed `d0 * k` and `d1 + d0 * k` are finite, `bilinear1` returns a finite
`a1` with `|a1| ≤ 1`. If also `4u·d1 ≤ P` and `4u·P ≤ d1`, `P` the value of the computed `d0 * k`,
then `|a1| < 1`. -/
theorem bilinear1_stable_f32 (s : analog.SectionF32) (freq_hz sample_rate_hz : Float32)
    (hd1 : s.d1.isFinite = true) (hd1p : 0 < real_f32 s.d1)
    (hd0 : s.d0.isFinite = true) (hd0p : 0 < real_f32 s.d0)
    (hk : (libm.tanModel_f32 (core.f32.consts.PI * freq_hz / sample_rate_hz)).isFinite = true)
    (hkp : 0 < real_f32 (libm.tanModel_f32 (core.f32.consts.PI * freq_hz / sample_rate_hz)))
    (hP : (s.d0 * libm.tanModel_f32 (core.f32.consts.PI * freq_hz / sample_rate_hz)).isFinite =
      true)
    (hA : (s.d1 + s.d0 *
      libm.tanModel_f32 (core.f32.consts.PI * freq_hz / sample_rate_hz)).isFinite = true) :
    CoeffsF32.bilinear1 s freq_hz sample_rate_hz ⦃ fun c =>
      c.a1.isFinite = true ∧ |real_f32 c.a1| ≤ 1 ∧
      (4 * unitRoundoff_f32 * real_f32 s.d1 ≤
          real_f32 (s.d0 * libm.tanModel_f32 (core.f32.consts.PI * freq_hz / sample_rate_hz)) →
        4 * unitRoundoff_f32 *
          real_f32 (s.d0 * libm.tanModel_f32 (core.f32.consts.PI * freq_hz / sample_rate_hz)) ≤
          real_f32 s.d1 → |real_f32 c.a1| < 1) ⦄ := by
  rw [CoeffsF32.bilinear1_eq,
    show (s.d1 == 0) = false from (by simpa [bne] using complex.bne_zero_f32 _ hd1 hd1p.ne' :
      (s.d1 == complex.zero_f32) = false),
    Bool.and_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize libm.tanModel_f32 (core.f32.consts.PI * freq_hz / sample_rate_hz) = k at *
  simp only [WP.spec_ok]
  have hu0 : 0 < unitRoundoff_f32 := by rw [unitRoundoff_f32_eq]; positivity
  -- The product is at least 0.
  have hPv := real_mul_f32 _ _ hd0 hk hP
  have hP0 : 0 ≤ real_f32 (s.d0 * k) := by
    rw [hPv]
    have := Model.roundAt_mono FloatFormat.binary32 (mul_pos hd0p hkp).le
    rwa [Model.roundAt_zero] at this
  generalize s.d0 * k = p at *
  have hpm := abs_real_le_maxFinite_f32 _ hP
  have hdm := abs_real_le_maxFinite_f32 _ hd1
  rw [abs_of_nonneg hP0] at hpm
  rw [abs_of_pos hd1p] at hdm
  have hle : |real_f32 p - real_f32 s.d1| ≤ real_f32 s.d1 + real_f32 p := by
    rw [abs_le]; constructor <;> linarith
  have hF : (p - s.d1).isFinite = true := by
    apply isFinite_sub_f32 _ _ hP hd1
    rw [abs_le]; constructor <;> linarith
  have hFv := real_sub_f32 _ _ hP hd1 hF
  have hAv := real_add_f32 _ _ hd1 hP hA
  -- The denominator is positive, and at least the numerator in size.
  have hA0 : 0 < real_f32 (s.d1 + p) := by
    have := Model.roundAt_mono FloatFormat.binary32
      (show real_f32 s.d1 ≤ real_f32 s.d1 + real_f32 p by linarith)
    rw [← hAv, complex.roundAt_real_f32 _ hd1] at this
    linarith
  have hFA : |real_f32 (p - s.d1)| ≤ real_f32 (s.d1 + p) := by
    rw [abs_le] at hle
    have h1 := Model.roundAt_mono FloatFormat.binary32 hle.1
    have h2 := Model.roundAt_mono FloatFormat.binary32 hle.2
    rw [show Model.roundAt FloatFormat.binary32 (-(real_f32 s.d1 + real_f32 p)) =
      -Model.roundAt FloatFormat.binary32 (real_f32 s.d1 + real_f32 p) from Model.roundAt_neg _ _,
      ← hFv, ← hAv] at h1
    rw [← hFv, ← hAv] at h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hq : |real_f32 (p - s.d1) / real_f32 (s.d1 + p)| ≤ 1 := by
    rw [abs_div, abs_of_pos hA0, div_le_one hA0]; exact hFA
  have hone : Model.roundAt FloatFormat.binary32 1 = 1 := by
    have h := complex.roundAt_real_f32 complex.one_f32 complex.one_isFinite_f32
    rwa [complex.real_f32_one] at h
  have bound : ∀ (x B : ℝ), Model.roundAt FloatFormat.binary32 B = B → |x| ≤ B →
      |Model.roundAt FloatFormat.binary32 x| ≤ B := by
    intro x B hB hx
    have h1 := Model.roundAt_mono FloatFormat.binary32 (abs_le.mp hx).1
    have h2 := Model.roundAt_mono FloatFormat.binary32 (abs_le.mp hx).2
    rw [show Model.roundAt FloatFormat.binary32 (-B) = -Model.roundAt FloatFormat.binary32 B from
      Model.roundAt_neg _ _, hB] at h1
    rw [hB] at h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hQ : ((p - s.d1) / (s.d1 + p)).isFinite = true := by
    apply isFinite_div_f32 _ _ hF hA hA0.ne'
    refine hq.trans ?_
    have h := abs_real_le_maxFinite_f32 complex.one_f32 complex.one_isFinite_f32
    rwa [complex.real_f32_one, abs_one] at h
  have hQv := real_div_f32 _ _ hF hA hQ
  refine ⟨hQ, by rw [hQv]; exact bound _ 1 hone hq, ?_⟩
  intro h1 h2
  have hPp : 0 < real_f32 p := lt_of_lt_of_le (by positivity) h1
  have rel : ∀ a b : ℝ,
      Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary32) a →
      Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary32) b →
      |Model.roundAt FloatFormat.binary32 (a + b) - (a + b)| ≤ unitRoundoff_f32 * |a + b| := by
    intro a b ha hb
    obtain ⟨δ, h, hδ⟩ := Model.roundAt_add_eq_mul_one_add FloatFormat.binary32 ha hb
    rw [h, show (a + b) * (1 + δ) - (a + b) = δ * (a + b) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hδ (abs_nonneg _)
  have gp := mid_side.genericFormat_real_f32 p hP
  have gd := mid_side.genericFormat_real_f32 s.d1 hd1
  have gn : Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary32)
      (-real_f32 s.d1) := by
    rw [← real_neg_f32 _ hd1]
    exact mid_side.genericFormat_real_f32 _ (isFinite_neg_f32 _ hd1)
  have e1 := rel _ _ gp gn
  rw [← sub_eq_add_neg, ← hFv] at e1
  have e2 := rel _ _ gd gp
  rw [← hAv] at e2
  have h3 := abs_quotient_le hPp hd1p hu0 unitRoundoff_f32_le h1 h2 e1 e2
  have hgrid : Model.roundAt FloatFormat.binary32 (1 - unitRoundoff_f32) =
      1 - unitRoundoff_f32 := by
    apply Model.roundAt_of_genericFormat
    have := mid_side.genericFormat_int_mul_zpow FloatFormat.binary32 (2 ^ 24 - 1) (-24)
      (by decide) (by decide)
    convert this using 1
    rw [unitRoundoff_f32_eq]
    norm_num
  rw [hQv]
  exact lt_of_le_of_lt (bound _ _ hgrid h3) (by linarith)

end conjure_dsp_lib.biquad

end
