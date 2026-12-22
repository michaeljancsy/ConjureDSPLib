module

public import ConjureDSPLib.FirDesign.SpecF32
public import ConjureDSPLib.FftReal.BridgeF32

/-!
# The division by `n` is exact, in f32

`mul_inv_n_f32_exact`: the factor of the design, `1.0 / n` rounded to binary32, turns a finite
number of value `X` into a finite one of value exactly `X / n`, for `n = 2^bits` with `bits ≤ 30`,
when `X / n` is 0 or at least `2^-126` in size (the smallest normal number).
-/

@[expose] public section

open Aeneas Aeneas.Std conjure_dsp_lib.fft_real

namespace conjure_dsp_lib.fir_design

/-- **Dividing by `n` is exact, f32.** For `n = 2^bits` with `bits ≤ 30`, multiplying a finite `t`
of value `X` by `rescaleFactor_f32 n`, which is `1.0 / n` rounded to binary32, gives a finite number
of value exactly `X / n`, when `X / n` is 0 or at least `2^-126` in size. -/
theorem mul_inv_n_f32_exact (t : Float32) (bits : ℕ) (hbits : bits ≤ 30) (hf : t.isFinite = true)
    (hs : real_f32 t / 2 ^ bits = 0 ∨ (2 : ℝ) ^ (-126 : ℤ) ≤ |real_f32 t / 2 ^ bits|) :
    (t * rescaleFactor_f32 (2 ^ bits)).isFinite = true ∧
      real_f32 (t * rescaleFactor_f32 (2 ^ bits)) = real_f32 t / 2 ^ bits := by
  have hU : 2 ^ bits ≤ Usize.max := by
    have : 2 ^ bits ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hbits
    scalar_tac
  -- One element of a block of `n` copies of `t`, rescaled.
  obtain ⟨x, hx⟩ : ∃ x : Slice Float32, x.val = List.replicate (2 ^ bits) t :=
    ⟨Slice.from (List.replicate (2 ^ bits) t) (by simpa using hU), by simp⟩
  have hl : x.length = 2 ^ bits := by simp only [Slice.length, hx, List.length_replicate]
  have hv : vals x.val 0 = t := by
    rw [hx, vals_eq _ _ (by simp), List.getElem_replicate]
  obtain ⟨r, hr, h'⟩ := delay.exists_ok_of_spec (rescale_f32_eq x)
  have hrv : vals r.val 0 = t * rescaleFactor_f32 (2 ^ bits) := by
    have hr0 : r.val = List.replicate (2 ^ bits) (t * rescaleFactor_f32 (2 ^ bits)) := by
      rw [h', hl, hx, List.map_replicate]
    rw [hr0, vals_eq _ _ (by simp), List.getElem_replicate]
  have h := rescale_f32_exact x bits hbits hl
  rw [hr, WP.spec_ok] at h
  have h0 := h.2 0 (by rw [hl]; positivity)
  rw [hv, hrv] at h0
  exact h0 hf hs

end conjure_dsp_lib.fir_design

end
