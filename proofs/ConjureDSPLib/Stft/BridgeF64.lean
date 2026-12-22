module

public import ConjureDSPLib.Stft.SpecF64
public import ConjureDSPLib.FftReal.BridgeF64

/-!
# The scaling of the magnitudes is exact, in f64

For `n = 2^bits` with `2 ≤ bits ≤ 30`:

1. `edge_f64_exact`, `inner_f64_exact`: the scales are finite with values exactly `2/n` and `4/n`.
2. `mul_edge_f64_exact`, `mul_inner_f64_exact`: multiplying a finite number by either has no
   rounding when the exact product is 0 or at least `2^-1022` in size (the smallest normal number).

`abs_f64_exact`: for a finite `v`, `absVal_f64 v` is finite with value exactly `|V|`, `V` the value
of `v`.
-/

@[expose] public section

open Aeneas Aeneas.Std conjure_dsp_lib.fft_real
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.stft

/-- **The scale of the bins `0` and `n/2` is exact, f64.** For `n = 2^bits` with
`2 ≤ bits ≤ 30`, `2.0 / n` is finite with value exactly `2/n`. -/
theorem edge_f64_exact (bits : ℕ) (h2 : 2 ≤ bits) (hbits : bits ≤ 30) :
    (edge_f64 (2 ^ bits)).isFinite = true ∧ real_f64 (edge_f64 (2 ^ bits)) = 2 / 2 ^ bits := by
  have hall : ∀ b : ℕ, b < 31 → (edge_f64 (2 ^ b)).isFinite = true ∧
      Model.toDyadic? (toModel (ofFloat (edge_f64 (2 ^ b)) : Binary64)) =
        some ⟨false, 2 ^ 52, -51 - (b : ℤ)⟩ := by decide +kernel
  obtain ⟨hf, hd⟩ := hall bits (by omega)
  refine ⟨hf, ?_⟩
  unfold real_f64 toReal
  rw [Model.toReal_eq, hd]
  simp only [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  rw [zpow_sub₀ (by norm_num), zpow_natCast, mul_div_assoc']
  norm_num

/-- **The scale of the bins between is exact, f64.** For `n = 2^bits` with `2 ≤ bits ≤ 30`,
`4.0 / n` is finite with value exactly `4/n`. -/
theorem inner_f64_exact (bits : ℕ) (h2 : 2 ≤ bits) (hbits : bits ≤ 30) :
    (inner_f64 (2 ^ bits)).isFinite = true ∧ real_f64 (inner_f64 (2 ^ bits)) = 4 / 2 ^ bits := by
  have hall : ∀ b : ℕ, b < 31 → (inner_f64 (2 ^ b)).isFinite = true ∧
      Model.toDyadic? (toModel (ofFloat (inner_f64 (2 ^ b)) : Binary64)) =
        some ⟨false, 2 ^ 52, -50 - (b : ℤ)⟩ := by decide +kernel
  obtain ⟨hf, hd⟩ := hall bits (by omega)
  refine ⟨hf, ?_⟩
  unfold real_f64 toReal
  rw [Model.toReal_eq, hd]
  simp only [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  rw [zpow_sub₀ (by norm_num), zpow_natCast, mul_div_assoc']
  norm_num

/-- Multiplying a finite `t` of value `X` by a finite number of value `1 / 2^j` is exact when
`X / 2^j` is 0 or at least `2^-1022` in size. -/
theorem mul_two_pow_f64_exact (t m : Float) (j : ℕ) (hf : t.isFinite = true)
    (hmf : m.isFinite = true) (hm : real_f64 m = 1 / 2 ^ j)
    (hs : real_f64 t / 2 ^ j = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |real_f64 t / 2 ^ j|) :
    (t * m).isFinite = true ∧ real_f64 (t * m) = real_f64 t / 2 ^ j := by
  have e : real_f64 t * real_f64 m = real_f64 t / 2 ^ j := by rw [hm, mul_one_div]
  have hb : |real_f64 t * real_f64 m| ≤ maxFinite_f64 := by
    rw [e, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ j by positivity)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans
      (abs_real_le_maxFinite_f64 t hf)
  have hrf := isFinite_mul_f64 t m hf hmf hb
  refine ⟨hrf, ?_⟩
  rw [real_mul_f64 t m hf hmf hrf, e]
  exact Model.roundAt_of_genericFormat _
    (mid_side.genericFormat_div_two_pow _ _ _ (mid_side.genericFormat_real_f64 t hf)
      (by rw [mid_side.minSubnormalExponent_f64, mid_side.fracWidth_f64]; exact hs))

/-- **Scaling the bins `0` and `n/2` is exact, f64.** For `n = 2^bits` with `2 ≤ bits ≤ 30`,
multiplying a finite `t` of value `X` by `edge_f64 n` gives a finite number of value exactly
`X·(2/n)`, when that is 0 or at least `2^-1022` in size. -/
theorem mul_edge_f64_exact (t : Float) (bits : ℕ) (h2 : 2 ≤ bits) (hbits : bits ≤ 30)
    (hf : t.isFinite = true) (hs : real_f64 t * (2 / 2 ^ bits) = 0 ∨
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |real_f64 t * (2 / 2 ^ bits)|) :
    (t * edge_f64 (2 ^ bits)).isFinite = true ∧
      real_f64 (t * edge_f64 (2 ^ bits)) = real_f64 t * (2 / 2 ^ bits) := by
  obtain ⟨hmf, hm⟩ := edge_f64_exact bits h2 hbits
  obtain ⟨j, rfl⟩ : ∃ j, bits = j + 1 := ⟨bits - 1, by omega⟩
  have e : (2 : ℝ) / 2 ^ (j + 1) = 1 / 2 ^ j := by rw [pow_succ]; field_simp
  rw [e] at hm hs ⊢
  rw [mul_one_div] at hs ⊢
  exact mul_two_pow_f64_exact t _ j hf hmf hm hs

/-- **Scaling the bins between is exact, f64.** For `n = 2^bits` with `2 ≤ bits ≤ 30`, multiplying
a finite `t` of value `X` by `inner_f64 n` gives a finite number of value exactly `X·(4/n)`, when
that is 0 or at least `2^-1022` in size. -/
theorem mul_inner_f64_exact (t : Float) (bits : ℕ) (h2 : 2 ≤ bits) (hbits : bits ≤ 30)
    (hf : t.isFinite = true) (hs : real_f64 t * (4 / 2 ^ bits) = 0 ∨
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |real_f64 t * (4 / 2 ^ bits)|) :
    (t * inner_f64 (2 ^ bits)).isFinite = true ∧
      real_f64 (t * inner_f64 (2 ^ bits)) = real_f64 t * (4 / 2 ^ bits) := by
  obtain ⟨hmf, hm⟩ := inner_f64_exact bits h2 hbits
  obtain ⟨j, rfl⟩ : ∃ j, bits = j + 2 := ⟨bits - 2, by omega⟩
  have e : (4 : ℝ) / 2 ^ (j + 2) = 1 / 2 ^ j := by rw [pow_add]; field_simp; norm_num
  rw [e] at hm hs ⊢
  rw [mul_one_div] at hs ⊢
  exact mul_two_pow_f64_exact t _ j hf hmf hm hs

/-- For a finite `v`, `v < 0` (IEEE comparison) holds exactly when the value of `v` is below 0. -/
theorem lt_zero_f64_iff_real (v : Float) (hv : v.isFinite = true) :
    v < complex.zero_f64 ↔ real_f64 v < 0 := by
  rw [real_f64_eq_unpack]
  have hfm : v.toModel.unpack.isFinite = true := by
    simpa only [Float.isFinite, Float.Model.isFinite] using hv
  show (Float.lt v complex.zero_f64 = true) ↔ _
  unfold Float.lt
  show decide (v.toModel.unpack.lt complex.zero_f64.toModel.unpack = true) = true ↔ _
  rw [show complex.zero_f64.toModel.unpack = .zero .positive from rfl, decide_eq_true_iff]
  cases hu : v.toModel.unpack with
  | notANumber => simp [hu, Float.Model.UnpackedFloat.isFinite] at hfm
  | infinity s => simp [hu, Float.Model.UnpackedFloat.isFinite] at hfm
  | zero s =>
    cases s <;> simp [Model.unpackedToReal_zero, Float.Model.UnpackedFloat.lt,
      Float.Model.UnpackedFloat.compare]
  | finite s m e hm =>
    rw [Model.unpackedToReal_finite, Formats.Flocq.bpow_binaryRadix]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hpos : (0 : ℝ) < m * 2 ^ e := mul_pos hm0 (zpow_pos (by norm_num) e)
    cases s <;> simp only [Model.modelSignBit, ite_true, ite_false, Bool.false_eq_true, one_mul,
      neg_mul]
    · simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare, hpos]
    · simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare, hpos.le]

/-- **`abs` is exact, f64.** For a finite `v`, `absVal_f64 v` is finite, and its value is exactly
the absolute value of that of `v`. -/
theorem abs_f64_exact (v : Float) (hv : v.isFinite = true) :
    (absVal_f64 v).isFinite = true ∧ real_f64 (absVal_f64 v) = |real_f64 v| := by
  unfold absVal_f64
  split_ifs with h
  · have h0 := (lt_zero_f64_iff_real v hv).mp h
    exact ⟨isFinite_neg_f64 v hv, by rw [real_neg_f64 v hv, abs_of_neg h0]⟩
  · have h0 := mt (lt_zero_f64_iff_real v hv).mpr h
    exact ⟨hv, (abs_of_nonneg (not_lt.mp h0)).symm⟩

end conjure_dsp_lib.stft

end
