module

public import ConjureDSPLib.MidSide.SpecF64
public import ConjureDSPLib.MidSide.Basic
public import ConjureDSPLib.FloatFacts

/-!
# Mid/side in f64: round trips, exact and rounded

What decoding an encoded pair (`dec_f64` after `enc_f64`, `SpecF64.lean`) and encoding a decoded
pair give back, in binary64. This file proves:

1. `decode_encode_f64_exact`: when `left + right` and `left - right` are computed with no rounding
   and halving them does not underflow (each is zero or at least `2^-1021` in size), decoding the
   encoded pair gives values exactly `left`'s and `right`'s; each channel is bit for bit the input
   when its value is not zero, and a zero (of either sign) when it is.
   `encode_decode_f64_exact`: the same for encoding a decoded pair, when `mid + side` and
   `mid - side` are computed with no rounding and `2·|mid|`, `2·|side|` are at most the largest
   finite value.
2. `decode_encode_f64_fixed`, `encode_decode_f64_fixed`: for inputs whose values are whole
   multiples of `2^-52` at most 1 in size, the conditions hold, so both round trips are exact.
3. `decode_encode_f64_not_exact`, `encode_decode_f64_not_exact`: neither round trip is exact in
   general: `left = 1`, `right = 2^-60` comes back as `(1, 0)`, and so does `mid = 1`,
   `side = 2^-60`.
4. `decode_encode_f64_error`, `encode_decode_f64_error`: for finite inputs with
   `|x| + |y| ≤ 2^1020`, each channel of either round trip is finite and
   within `4u·(|x| + |y|) + 5η` of the input (`u = 2^-53`, `η = 2^-1075`).

The real-number argument of 4 is in `Basic.lean` (`roundTrip_error`, `encodeDecode_error`).
-/

@[expose] public section

open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.mid_side

/-! ## Facts about binary64 numbers -/

/-- The constant 0.5 is finite. -/
theorem half_isFinite_f64 : half_f64.isFinite = true := by decide

/-- The constant 0.5 has the value 1/2. -/
theorem real_f64_half : real_f64 half_f64 = 1 / 2 := by
  have h : Model.toDyadic? (toModel (ofFloat half_f64 : Binary64)) =
      some ⟨false, 2 ^ 52, -53⟩ := by decide
  unfold real_f64 toReal
  rw [Model.toReal_eq, h]
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  norm_num

/-- Two binary64 numbers with the same nonzero value are the same number, bit for bit. -/
theorem eq_of_real_f64_eq (v w : Float) (h : real_f64 v = real_f64 w) (h0 : real_f64 v ≠ 0) :
    v = w := by
  have hm : toModel (ofFloat v : Binary64) = toModel (ofFloat w : Binary64) :=
    Model.eq_of_toReal_eq_of_nonzero h h0
  have e : (toFloat (ofFloat v : Binary64)).toModel = (toFloat (ofFloat w : Binary64)).toModel := by
    rw [toModel_toFloat_eq, toModel_toFloat_eq]; exact congrArg _ hm
  rw [toFloat_ofFloat, toFloat_ofFloat] at e
  cases v with
  | ofModel a => cases w with
    | ofModel b => exact congrArg Float.ofModel e

/-- The value of a finite binary64 number lies on binary64's grid. -/
theorem genericFormat_real_f64 (v : Float) (hv : v.isFinite = true) :
    Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64) (real_f64 v) :=
  Model.toReal_genericFormat_of_isFinite _ (isFinite_ofFloat v hv)

/-- Binary64 stores 52 fraction bits (a precision of 53 bits). -/
theorem fracWidth_f64 : FloatFormat.binary64.fracWidth = 52 := by decide

/-- The exponent of binary64's smallest subnormal, `2^-1074`. -/
theorem minSubnormalExponent_f64 : FloatFormat.binary64.minSubnormalExponent = -1074 := by
  decide

/-- A sum whose exact value is on the grid and at most the largest finite value in size is
computed with no rounding. -/
theorem add_exact_f64 (x y : Float) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hg : Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64)
      (real_f64 x + real_f64 y))
    (hb : |real_f64 x + real_f64 y| ≤ maxFinite_f64) :
    (x + y).isFinite = true ∧ real_f64 (x + y) = real_f64 x + real_f64 y := by
  have hf := isFinite_add_f64 x y hx hy hb
  exact ⟨hf, by rw [real_add_f64 x y hx hy hf, Model.roundAt_of_genericFormat _ hg]⟩

/-- The same for a difference. -/
theorem sub_exact_f64 (x y : Float) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hg : Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64)
      (real_f64 x - real_f64 y))
    (hb : |real_f64 x - real_f64 y| ≤ maxFinite_f64) :
    (x - y).isFinite = true ∧ real_f64 (x - y) = real_f64 x - real_f64 y := by
  have hf := isFinite_sub_f64 x y hx hy hb
  exact ⟨hf, by rw [real_sub_f64 x y hx hy hf, Model.roundAt_of_genericFormat _ hg]⟩

/-- Halving a finite number whose half is on the grid is exact. -/
theorem mul_half_exact_f64 (x : Float) (hx : x.isFinite = true)
    (hg : Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64)
      (real_f64 x / 2)) :
    (x * half_f64).isFinite = true ∧ real_f64 (x * half_f64) = real_f64 x / 2 := by
  have hb : |real_f64 x * real_f64 half_f64| ≤ maxFinite_f64 := by
    have := abs_real_le_maxFinite_f64 x hx
    rw [real_f64_half, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg (real_f64 x)]
  have hf := isFinite_mul_f64 x half_f64 hx half_isFinite_f64 hb
  refine ⟨hf, ?_⟩
  rw [real_mul_f64 x half_f64 hx half_isFinite_f64 hf, real_f64_half,
    show real_f64 x * (1 / 2) = real_f64 x / 2 by ring, Model.roundAt_of_genericFormat _ hg]

/-! ## Exact round trips -/

/-- **Decoding an encoding is exact when nothing is rounded, f64.** When `left` and `right` are
finite, `left + right` and `left - right` are finite with values exactly `L + R` and `L - R`
(computed with no rounding), and each of `L + R`, `L - R` is zero or at least `2^-1021` in size
(so halving it does not underflow), then both channels of `dec_f64` after `enc_f64` are finite with
values exactly `L` and `R`; each is `left` (or `right`) itself, bit for bit, when that value is
not zero. (When it is zero, the channel is a zero, possibly of the other sign.) Here `L`, `R` are
the values of `left`, `right`. -/
theorem decode_encode_f64_exact (left right : Float)
    (hl : left.isFinite = true) (hr : right.isFinite = true)
    (hs : (left + right).isFinite = true)
    (hs' : real_f64 (left + right) = real_f64 left + real_f64 right)
    (hd : (left - right).isFinite = true)
    (hd' : real_f64 (left - right) = real_f64 left - real_f64 right)
    (hus : real_f64 left + real_f64 right = 0 ∨
      (2 : ℝ) ^ (-1021 : ℤ) ≤ |real_f64 left + real_f64 right|)
    (hud : real_f64 left - real_f64 right = 0 ∨
      (2 : ℝ) ^ (-1021 : ℤ) ≤ |real_f64 left - real_f64 right|) :
    (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).1.isFinite = true ∧
    (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).2.isFinite = true ∧
    real_f64 (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).1 = real_f64 left ∧
    real_f64 (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).2 = real_f64 right ∧
    (real_f64 left ≠ 0 → (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).1 = left) ∧
    (real_f64 right ≠ 0 → (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).2 = right) := by
  have hexp : (2 : ℝ) ^ (FloatFormat.binary64.minSubnormalExponent +
      (FloatFormat.binary64.fracWidth + 1)) = 2 ^ (-1021 : ℤ) := by
    rw [minSubnormalExponent_f64, fracWidth_f64]; norm_num
  obtain ⟨hm, hm'⟩ := mul_half_exact_f64 (left + right) hs
    (by rw [hs']; exact genericFormat_half _ _ (hs' ▸ genericFormat_real_f64 _ hs) (by rwa [hexp]))
  obtain ⟨hh, hh'⟩ := mul_half_exact_f64 (left - right) hd
    (by rw [hd']; exact genericFormat_half _ _ (hd' ▸ genericFormat_real_f64 _ hd) (by rwa [hexp]))
  rw [hs'] at hm'
  rw [hd'] at hh'
  have eL : real_f64 ((left + right) * half_f64) + real_f64 ((left - right) * half_f64) =
      real_f64 left := by rw [hm', hh']; ring
  have eR : real_f64 ((left + right) * half_f64) - real_f64 ((left - right) * half_f64) =
      real_f64 right := by rw [hm', hh']; ring
  obtain ⟨hL, hL'⟩ := add_exact_f64 _ _ hm hh (by rw [eL]; exact genericFormat_real_f64 _ hl)
    (by rw [eL]; exact abs_real_le_maxFinite_f64 _ hl)
  obtain ⟨hR, hR'⟩ := sub_exact_f64 _ _ hm hh (by rw [eR]; exact genericFormat_real_f64 _ hr)
    (by rw [eR]; exact abs_real_le_maxFinite_f64 _ hr)
  rw [eL] at hL'
  rw [eR] at hR'
  simp only [enc_f64, dec_f64]
  exact ⟨hL, hR, hL', hR', fun h0 => eq_of_real_f64_eq _ _ hL' (hL' ▸ h0),
    fun h0 => eq_of_real_f64_eq _ _ hR' (hR' ▸ h0)⟩

/-- **Encoding a decoding is exact when nothing is rounded, f64.** When `mid` and `side` are
finite, `mid + side` and `mid - side` are finite with values exactly `M + S` and `M - S`
(computed with no rounding), and `2·|M|` and `2·|S|` are at most the largest finite value, then
both channels of `enc_f64` after `dec_f64` are finite with values exactly `M` and `S`; each is
`mid` (or `side`) itself, bit for bit, when that value is not zero. Here `M`, `S` are the values of
`mid`, `side`. -/
theorem encode_decode_f64_exact (mid side : Float)
    (hm : mid.isFinite = true) (hs : side.isFinite = true)
    (hL : (mid + side).isFinite = true)
    (hL' : real_f64 (mid + side) = real_f64 mid + real_f64 side)
    (hR : (mid - side).isFinite = true)
    (hR' : real_f64 (mid - side) = real_f64 mid - real_f64 side)
    (hbm : 2 * |real_f64 mid| ≤ maxFinite_f64) (hbs : 2 * |real_f64 side| ≤ maxFinite_f64) :
    (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).1.isFinite = true ∧
    (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).2.isFinite = true ∧
    real_f64 (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).1 = real_f64 mid ∧
    real_f64 (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).2 = real_f64 side ∧
    (real_f64 mid ≠ 0 → (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).1 = mid) ∧
    (real_f64 side ≠ 0 → (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).2 = side) := by
  have e2 : real_f64 (mid + side) + real_f64 (mid - side) = 2 * real_f64 mid := by
    rw [hL', hR']; ring
  have e2' : real_f64 (mid + side) - real_f64 (mid - side) = 2 * real_f64 side := by
    rw [hL', hR']; ring
  obtain ⟨ht, ht'⟩ := add_exact_f64 _ _ hL hR
    (by rw [e2]; exact genericFormat_two_mul _ _ (genericFormat_real_f64 _ hm))
    (by rw [e2, abs_mul, abs_two]; exact hbm)
  obtain ⟨hw, hw'⟩ := sub_exact_f64 _ _ hL hR
    (by rw [e2']; exact genericFormat_two_mul _ _ (genericFormat_real_f64 _ hs))
    (by rw [e2', abs_mul, abs_two]; exact hbs)
  rw [e2] at ht'
  rw [e2'] at hw'
  obtain ⟨hM, hM'⟩ := mul_half_exact_f64 _ ht
    (by rw [ht', mul_div_cancel_left₀ _ two_ne_zero]; exact genericFormat_real_f64 _ hm)
  obtain ⟨hS, hS'⟩ := mul_half_exact_f64 _ hw
    (by rw [hw', mul_div_cancel_left₀ _ two_ne_zero]; exact genericFormat_real_f64 _ hs)
  rw [ht', mul_div_cancel_left₀ _ two_ne_zero] at hM'
  rw [hw', mul_div_cancel_left₀ _ two_ne_zero] at hS'
  simp only [enc_f64, dec_f64]
  exact ⟨hM, hS, hM', hS', fun h0 => eq_of_real_f64_eq _ _ hM' (hM' ▸ h0),
    fun h0 => eq_of_real_f64_eq _ _ hS' (hS' ▸ h0)⟩

/-! ## Fixed-point audio -/

/-- A whole multiple of `2^-52` at most 2 in size lies on binary64's grid. -/
theorem genericFormat_grid_f64 (k : ℤ) (hk : |(k : ℝ) * 2 ^ (-52 : ℤ)| ≤ 2) :
    Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64)
      ((k : ℝ) * 2 ^ (-52 : ℤ)) := by
  apply genericFormat_int_mul_zpow
  · rw [fracWidth_f64]
    have hp : (0 : ℝ) < 2 ^ (-52 : ℤ) := zpow_pos (by norm_num) _
    rw [abs_mul, abs_of_pos hp] at hk
    have h1 : |(k : ℝ)| ≤ 2 ^ 53 := by
      have : |(k : ℝ)| ≤ 2 / 2 ^ (-52 : ℤ) := (le_div_iff₀ hp).mpr hk
      have e : (2 : ℝ) / 2 ^ (-52 : ℤ) = 2 ^ 53 := by
        rw [zpow_neg, div_inv_eq_mul]; norm_num
      linarith
    exact_mod_cast h1
  · rw [minSubnormalExponent_f64]; norm_num

/-- `2` is at most the largest finite binary64 value. -/
theorem two_le_maxFinite_f64 : (2 : ℝ) ≤ maxFinite_f64 := by
  have h8 := maxFinite_f64_ge
  have h1 : (1 : ℝ) ≤ 2 ^ 1020 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 1020 = P at h8 h1
  linarith

/-- **Fixed-point audio, decoding an encoding, f64.** For finite `left` and `right` whose values
are whole multiples of `2^-52` and at most 1 in size (for example 24-bit audio read as floats),
the conclusion of `decode_encode_f64_exact` holds: the round trip gives values exactly `L` and
`R`, and each channel is the input, bit for bit, when its value is not zero. -/
theorem decode_encode_f64_fixed (left right : Float)
    (hl : left.isFinite = true) (hr : right.isFinite = true)
    (kl : ∃ k : ℤ, real_f64 left = k * 2 ^ (-52 : ℤ))
    (kr : ∃ k : ℤ, real_f64 right = k * 2 ^ (-52 : ℤ))
    (hl1 : |real_f64 left| ≤ 1) (hr1 : |real_f64 right| ≤ 1) :
    (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).1.isFinite = true ∧
    (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).2.isFinite = true ∧
    real_f64 (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).1 = real_f64 left ∧
    real_f64 (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).2 = real_f64 right ∧
    (real_f64 left ≠ 0 → (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).1 = left) ∧
    (real_f64 right ≠ 0 → (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).2 = right) := by
  obtain ⟨a, ha⟩ := kl
  obtain ⟨b, hb⟩ := kr
  have hp : (0 : ℝ) < 2 ^ (-52 : ℤ) := zpow_pos (by norm_num) _
  have hsum : real_f64 left + real_f64 right = ((a + b : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
    rw [ha, hb]; push_cast; ring
  have hdif : real_f64 left - real_f64 right = ((a - b : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
    rw [ha, hb]; push_cast; ring
  have b2 : |real_f64 left + real_f64 right| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have b2' : |real_f64 left - real_f64 right| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hmax := two_le_maxFinite_f64
  obtain ⟨hs, hs'⟩ := add_exact_f64 _ _ hl hr
    (by rw [hsum]; exact genericFormat_grid_f64 _ (hsum ▸ b2)) (b2.trans hmax)
  obtain ⟨hd, hd'⟩ := sub_exact_f64 _ _ hl hr
    (by rw [hdif]; exact genericFormat_grid_f64 _ (hdif ▸ b2')) (b2'.trans hmax)
  -- A nonzero whole multiple of `2^-52` is at least `2^-52 ≥ 2^-1021` in size.
  have big : ∀ k : ℤ, (k : ℝ) * 2 ^ (-52 : ℤ) = 0 ∨
      (2 : ℝ) ^ (-1021 : ℤ) ≤ |(k : ℝ) * 2 ^ (-52 : ℤ)| := by
    intro k
    rcases eq_or_ne k 0 with h | h
    · left; simp [h]
    · right
      rw [abs_mul, abs_of_pos hp]
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      have : (2 : ℝ) ^ (-1021 : ℤ) ≤ 2 ^ (-52 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      nlinarith
  exact decode_encode_f64_exact left right hl hr hs hs' hd hd' (hsum ▸ big _) (hdif ▸ big _)

/-- **Fixed-point audio, encoding a decoding, f64.** For finite `mid` and `side` whose values are
whole multiples of `2^-52` and at most 1 in size, the conclusion of `encode_decode_f64_exact`
holds. -/
theorem encode_decode_f64_fixed (mid side : Float)
    (hm : mid.isFinite = true) (hs : side.isFinite = true)
    (km : ∃ k : ℤ, real_f64 mid = k * 2 ^ (-52 : ℤ))
    (ks : ∃ k : ℤ, real_f64 side = k * 2 ^ (-52 : ℤ))
    (hm1 : |real_f64 mid| ≤ 1) (hs1 : |real_f64 side| ≤ 1) :
    (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).1.isFinite = true ∧
    (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).2.isFinite = true ∧
    real_f64 (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).1 = real_f64 mid ∧
    real_f64 (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).2 = real_f64 side ∧
    (real_f64 mid ≠ 0 → (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).1 = mid) ∧
    (real_f64 side ≠ 0 → (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).2 = side) := by
  obtain ⟨a, ha⟩ := km
  obtain ⟨b, hb⟩ := ks
  have hsum : real_f64 mid + real_f64 side = ((a + b : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
    rw [ha, hb]; push_cast; ring
  have hdif : real_f64 mid - real_f64 side = ((a - b : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
    rw [ha, hb]; push_cast; ring
  have b2 : |real_f64 mid + real_f64 side| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have b2' : |real_f64 mid - real_f64 side| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hmax := two_le_maxFinite_f64
  obtain ⟨hL, hL'⟩ := add_exact_f64 _ _ hm hs
    (by rw [hsum]; exact genericFormat_grid_f64 _ (hsum ▸ b2)) (b2.trans hmax)
  obtain ⟨hR, hR'⟩ := sub_exact_f64 _ _ hm hs
    (by rw [hdif]; exact genericFormat_grid_f64 _ (hdif ▸ b2')) (b2'.trans hmax)
  exact encode_decode_f64_exact mid side hm hs hL hL' hR hR' (by linarith) (by linarith)

/-! ## Not exact in general -/

/-- The binary64 number `2^-60` (bits `0x3C30000000000000`). -/
def twoPowNeg60_f64 : Float := Float.ofBits 0x3C30000000000000

/-- `twoPowNeg60_f64` has the value `2^-60`. -/
theorem real_f64_twoPowNeg60 : real_f64 twoPowNeg60_f64 = 2 ^ (-60 : ℤ) := by
  have h : Model.toDyadic? (toModel (ofFloat twoPowNeg60_f64 : Binary64)) =
      some ⟨false, 2 ^ 52, -112⟩ := by decide
  unfold real_f64 toReal
  rw [Model.toReal_eq, h]
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  norm_num

/-- **Decoding an encoding is not exact in general, f64.** `left = 1`, `right = 2^-60` encodes to
`mid = side = 0.5` and decodes to `(1, 0)`: the
decoded `right` is `+0`. -/
theorem decode_encode_f64_not_exact :
    real_f64 twoPowNeg60_f64 = 2 ^ (-60 : ℤ) ∧
    enc_f64 1 twoPowNeg60_f64 = (half_f64, half_f64) ∧
    dec_f64 (enc_f64 1 twoPowNeg60_f64).1 (enc_f64 1 twoPowNeg60_f64).2 = (1, 0) :=
  ⟨real_f64_twoPowNeg60, by decide +kernel, by decide +kernel⟩

/-- **Encoding a decoding is not exact in general, f64.** `mid = 1`, `side = 2^-60` decodes to
`(1, 1)` and encodes back to `(1, 0)`: the encoded `side` is `+0`. -/
theorem encode_decode_f64_not_exact :
    dec_f64 1 twoPowNeg60_f64 = (1, 1) ∧
    enc_f64 (dec_f64 1 twoPowNeg60_f64).1 (dec_f64 1 twoPowNeg60_f64).2 = (1, 0) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ## Error bounds -/

/-- One rounding at most doubles a value's size, plus `η`, when `u ≤ 1/16`: a crude bound used
to show the intermediate results are finite. -/
theorem abs_le_of_round_f64 (z X : ℝ)
    (h : |z - X| ≤ unitRoundoff_f64 * |X| + underflowErr_f64) :
    |z| ≤ 2 * |X| + 1 := by
  have hu := unitRoundoff_f64_le
  have hη : underflowErr_f64 ≤ 1 :=
    underflowErr_f64_le.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
  have := abs_sub_abs_le_abs_sub z X
  have := mul_le_mul_of_nonneg_right hu (abs_nonneg X)
  linarith [abs_nonneg X]

/-- `4·2^1020 + 4` is at most the largest finite binary64 value. -/
theorem room_f64 : 4 * (2 : ℝ) ^ 1020 + 4 ≤ maxFinite_f64 := by
  have h8 := maxFinite_f64_ge
  have h1 : (1 : ℝ) ≤ 2 ^ 1020 := one_le_pow₀ (by norm_num)
  generalize (2 : ℝ) ^ 1020 = P at h8 h1 ⊢
  linarith

/-- A value times `0.5` is half the value in size. -/
theorem abs_mul_half_f64 (x : Float) :
    |real_f64 x * real_f64 half_f64| = |real_f64 x| / 2 := by
  rw [real_f64_half, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring

/-- **The error of decoding an encoding, f64.** When `left` and `right` are finite with
`|L| + |R| ≤ 2^1020`: each channel of `dec_f64` after
`enc_f64` is finite and within `4u·(|L| + |R|) + 5η` of the input, where `L`, `R` are the values
of `left`, `right`, `u = 2^-53` and `η = 2^-1075`. -/
theorem decode_encode_f64_error (left right : Float)
    (hl : left.isFinite = true) (hr : right.isFinite = true)
    (hb : |real_f64 left| + |real_f64 right| ≤ 2 ^ 1020) :
    (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).1.isFinite = true ∧
    (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).2.isFinite = true ∧
    |real_f64 (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).1 - real_f64 left| ≤
      4 * unitRoundoff_f64 * (|real_f64 left| + |real_f64 right|) + 5 * underflowErr_f64 ∧
    |real_f64 (dec_f64 (enc_f64 left right).1 (enc_f64 left right).2).2 - real_f64 right| ≤
      4 * unitRoundoff_f64 * (|real_f64 left| + |real_f64 right|) + 5 * underflowErr_f64 := by
  simp only [enc_f64, dec_f64]
  have room := room_f64
  generalize (2 : ℝ) ^ 1020 = P at hb room
  have hP : 0 ≤ P := le_trans (by positivity) hb
  have hu0 : 0 ≤ unitRoundoff_f64 := by rw [unitRoundoff_f64_eq]; positivity
  have hS : |real_f64 left + real_f64 right| ≤ |real_f64 left| + |real_f64 right| :=
    abs_add_le _ _
  have hD : |real_f64 left - real_f64 right| ≤ |real_f64 left| + |real_f64 right| := abs_sub _ _
  -- The sum and difference.
  have fs := isFinite_add_f64 left right hl hr (by linarith)
  have fd := isFinite_sub_f64 left right hl hr (by linarith)
  have es := abs_real_add_sub_le_f64 left right hl hr fs
  have ed := abs_real_sub_sub_le_f64 left right hl hr fd
  have bs := abs_le_of_round_f64 _ _ es
  have bd := abs_le_of_round_f64 _ _ ed
  -- Their halves.
  have fm := isFinite_mul_f64 _ _ fs half_isFinite_f64
    (by rw [abs_mul_half_f64]; linarith [abs_real_le_maxFinite_f64 _ fs])
  have fh := isFinite_mul_f64 _ _ fd half_isFinite_f64
    (by rw [abs_mul_half_f64]; linarith [abs_real_le_maxFinite_f64 _ fd])
  have em := abs_real_mul_sub_le_f64 _ _ fs half_isFinite_f64 fm
  have eh := abs_real_mul_sub_le_f64 _ _ fd half_isFinite_f64 fh
  have bm := abs_le_of_round_f64 _ _ em
  have bh := abs_le_of_round_f64 _ _ eh
  rw [abs_mul_half_f64] at bm bh
  rw [real_f64_half] at em eh
  -- The decoded channels.
  have hmh := abs_add_le (real_f64 ((left + right) * half_f64))
    (real_f64 ((left - right) * half_f64))
  have hmh' := abs_sub (real_f64 ((left + right) * half_f64))
    (real_f64 ((left - right) * half_f64))
  have fL := isFinite_add_f64 _ _ fm fh (by linarith)
  have fR := isFinite_sub_f64 _ _ fm fh (by linarith)
  have eL := abs_real_add_sub_le_f64 _ _ fm fh fL
  have eR := abs_real_sub_sub_le_f64 _ _ fm fh fR
  obtain ⟨h1, h2⟩ := roundTrip_error unitRoundoff_f64 underflowErr_f64 _ _ _ _ _ _ _ _ hu0
    unitRoundoff_f64_le underflowErr_f64_nonneg es ed em eh eL eR
  exact ⟨fL, fR, h1, h2⟩

/-- **The error of encoding a decoding, f64.** When `mid` and `side` are finite with
`|M| + |S| ≤ 2^1020`: each channel of `enc_f64` after
`dec_f64` is finite and within `4u·(|M| + |S|) + 5η` of the input, where `M`, `S` are the values
of `mid`, `side`, `u = 2^-53` and `η = 2^-1075`. -/
theorem encode_decode_f64_error (mid side : Float)
    (hm : mid.isFinite = true) (hs : side.isFinite = true)
    (hb : |real_f64 mid| + |real_f64 side| ≤ 2 ^ 1020) :
    (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).1.isFinite = true ∧
    (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).2.isFinite = true ∧
    |real_f64 (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).1 - real_f64 mid| ≤
      4 * unitRoundoff_f64 * (|real_f64 mid| + |real_f64 side|) + 5 * underflowErr_f64 ∧
    |real_f64 (enc_f64 (dec_f64 mid side).1 (dec_f64 mid side).2).2 - real_f64 side| ≤
      4 * unitRoundoff_f64 * (|real_f64 mid| + |real_f64 side|) + 5 * underflowErr_f64 := by
  simp only [enc_f64, dec_f64]
  have room := room_f64
  generalize (2 : ℝ) ^ 1020 = P at hb room
  have hP : 0 ≤ P := le_trans (by positivity) hb
  have hu0 : 0 ≤ unitRoundoff_f64 := by rw [unitRoundoff_f64_eq]; positivity
  have hS : |real_f64 mid + real_f64 side| ≤ |real_f64 mid| + |real_f64 side| := abs_add_le _ _
  have hD : |real_f64 mid - real_f64 side| ≤ |real_f64 mid| + |real_f64 side| := abs_sub _ _
  -- The decoded channels.
  have fL := isFinite_add_f64 mid side hm hs (by linarith)
  have fR := isFinite_sub_f64 mid side hm hs (by linarith)
  have eL := abs_real_add_sub_le_f64 mid side hm hs fL
  have eR := abs_real_sub_sub_le_f64 mid side hm hs fR
  have bL := abs_le_of_round_f64 _ _ eL
  have bR := abs_le_of_round_f64 _ _ eR
  -- Their sum and difference.
  have hLR := abs_add_le (real_f64 (mid + side)) (real_f64 (mid - side))
  have hLR' := abs_sub (real_f64 (mid + side)) (real_f64 (mid - side))
  have ft := isFinite_add_f64 _ _ fL fR (by linarith)
  have fw := isFinite_sub_f64 _ _ fL fR (by linarith)
  have et := abs_real_add_sub_le_f64 _ _ fL fR ft
  have ew := abs_real_sub_sub_le_f64 _ _ fL fR fw
  -- Their halves.
  have fm := isFinite_mul_f64 _ _ ft half_isFinite_f64
    (by rw [abs_mul_half_f64]; linarith [abs_real_le_maxFinite_f64 _ ft])
  have fh := isFinite_mul_f64 _ _ fw half_isFinite_f64
    (by rw [abs_mul_half_f64]; linarith [abs_real_le_maxFinite_f64 _ fw])
  have em := abs_real_mul_sub_le_f64 _ _ ft half_isFinite_f64 fm
  have eh := abs_real_mul_sub_le_f64 _ _ fw half_isFinite_f64 fh
  rw [real_f64_half] at em eh
  obtain ⟨h1, h2⟩ := encodeDecode_error unitRoundoff_f64 underflowErr_f64 _ _ _ _ _ _ _ _ hu0
    unitRoundoff_f64_le underflowErr_f64_nonneg eL eR et ew em eh
  exact ⟨fm, fh, h1, h2⟩

end conjure_dsp_lib.mid_side

end
