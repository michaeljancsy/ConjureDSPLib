module

public import ConjureDSPLib.Stft.SpecF64
public import ConjureDSPLib.FirDesign.BridgeF64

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

/-- For `n = 2^(b+1)`, `2.0 / n` is the same number as `1.0 / 2^b`. -/
theorem edge_f64_eq_rescaleFactor (b : ℕ) (hb : b < 30) :
    edge_f64 (2 ^ (b + 1)) = rescaleFactor_f64 (2 ^ b) := by
  have hall : ∀ b : ℕ, b < 30 → edge_f64 (2 ^ (b + 1)) = rescaleFactor_f64 (2 ^ b) := by
    decide +kernel
  exact hall b hb

/-- For `n = 2^(b+2)`, `4.0 / n` is the same number as `1.0 / 2^b`. -/
theorem inner_f64_eq_rescaleFactor (b : ℕ) (hb : b < 29) :
    inner_f64 (2 ^ (b + 2)) = rescaleFactor_f64 (2 ^ b) := by
  have hall : ∀ b : ℕ, b < 29 → inner_f64 (2 ^ (b + 2)) = rescaleFactor_f64 (2 ^ b) := by
    decide +kernel
  exact hall b hb

/-- **The scale of the bins `0` and `n/2` is exact, f64.** For `n = 2^bits` with
`2 ≤ bits ≤ 30`, `2.0 / n` is finite with value exactly `2/n`. -/
theorem edge_f64_exact (bits : ℕ) (h2 : 2 ≤ bits) (hbits : bits ≤ 30) :
    (edge_f64 (2 ^ bits)).isFinite = true ∧ real_f64 (edge_f64 (2 ^ bits)) = 2 / 2 ^ bits := by
  obtain ⟨j, rfl⟩ : ∃ j, bits = j + 1 := ⟨bits - 1, by omega⟩
  obtain ⟨hf, hv⟩ := rescaleFactor_two_pow_f64 j (by omega)
  rw [edge_f64_eq_rescaleFactor j (by omega)]
  refine ⟨hf, ?_⟩
  rw [hv, zpow_neg, zpow_natCast, pow_succ]
  field_simp

/-- **The scale of the bins between is exact, f64.** For `n = 2^bits` with `2 ≤ bits ≤ 30`,
`4.0 / n` is finite with value exactly `4/n`. -/
theorem inner_f64_exact (bits : ℕ) (h2 : 2 ≤ bits) (hbits : bits ≤ 30) :
    (inner_f64 (2 ^ bits)).isFinite = true ∧ real_f64 (inner_f64 (2 ^ bits)) = 4 / 2 ^ bits := by
  obtain ⟨j, rfl⟩ : ∃ j, bits = j + 2 := ⟨bits - 2, by omega⟩
  obtain ⟨hf, hv⟩ := rescaleFactor_two_pow_f64 j (by omega)
  rw [inner_f64_eq_rescaleFactor j (by omega)]
  refine ⟨hf, ?_⟩
  rw [hv, zpow_neg, zpow_natCast, pow_add]
  field_simp
  norm_num

/-- **Scaling the bins `0` and `n/2` is exact, f64.** For `n = 2^bits` with `2 ≤ bits ≤ 30`,
multiplying a finite `t` of value `X` by `edge_f64 n` gives a finite number of value exactly
`X·(2/n)`, when that is 0 or at least `2^-1022` in size. -/
theorem mul_edge_f64_exact (t : Float) (bits : ℕ) (h2 : 2 ≤ bits) (hbits : bits ≤ 30)
    (hf : t.isFinite = true) (hs : real_f64 t * (2 / 2 ^ bits) = 0 ∨
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |real_f64 t * (2 / 2 ^ bits)|) :
    (t * edge_f64 (2 ^ bits)).isFinite = true ∧
      real_f64 (t * edge_f64 (2 ^ bits)) = real_f64 t * (2 / 2 ^ bits) := by
  obtain ⟨j, rfl⟩ : ∃ j, bits = j + 1 := ⟨bits - 1, by omega⟩
  have e : (2 : ℝ) / 2 ^ (j + 1) = 1 / 2 ^ j := by rw [pow_succ]; field_simp
  rw [e, mul_one_div] at hs ⊢
  rw [edge_f64_eq_rescaleFactor j (by omega)]
  exact fir_design.mul_inv_n_f64_exact t j (by omega) hf hs

/-- **Scaling the bins between is exact, f64.** For `n = 2^bits` with `2 ≤ bits ≤ 30`, multiplying
a finite `t` of value `X` by `inner_f64 n` gives a finite number of value exactly `X·(4/n)`, when
that is 0 or at least `2^-1022` in size. -/
theorem mul_inner_f64_exact (t : Float) (bits : ℕ) (h2 : 2 ≤ bits) (hbits : bits ≤ 30)
    (hf : t.isFinite = true) (hs : real_f64 t * (4 / 2 ^ bits) = 0 ∨
      (2 : ℝ) ^ (-1022 : ℤ) ≤ |real_f64 t * (4 / 2 ^ bits)|) :
    (t * inner_f64 (2 ^ bits)).isFinite = true ∧
      real_f64 (t * inner_f64 (2 ^ bits)) = real_f64 t * (4 / 2 ^ bits) := by
  obtain ⟨j, rfl⟩ : ∃ j, bits = j + 2 := ⟨bits - 2, by omega⟩
  have e : (4 : ℝ) / 2 ^ (j + 2) = 1 / 2 ^ j := by rw [pow_add]; field_simp; norm_num
  rw [e, mul_one_div] at hs ⊢
  rw [inner_f64_eq_rescaleFactor j (by omega)]
  exact fir_design.mul_inv_n_f64_exact t j (by omega) hf hs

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
