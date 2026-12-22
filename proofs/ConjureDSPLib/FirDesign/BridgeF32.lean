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
  let x : Slice Float32 := ⟨List.replicate (2 ^ bits) t, by simpa using hU⟩
  have hx : x.length = 2 ^ bits := by simp [x]
  have hv : vals x.val 0 = t := by
    rw [vals_eq _ _ (by simp [x])]; simp [x]
  obtain ⟨r, hr, _, h⟩ := delay.exists_ok_of_spec (rescale_f32_exact x bits hbits hx)
  obtain ⟨r', hr', h'⟩ := delay.exists_ok_of_spec (rescale_f32_eq x)
  obtain rfl : r = r' := by rw [hr] at hr'; exact Result.ok.inj hr'
  have hrv : vals r.val 0 = t * rescaleFactor_f32 (2 ^ bits) := by
    rw [h', vals_eq _ _ (by simp [x]), List.getElem_map, hx]; simp [x]
  have := h 0 (by rw [hx]; positivity)
  rw [hv, hrv] at this
  exact this hf hs

end conjure_dsp_lib.fir_design

end
