module

public import ConjureDSPLib.FirDesign.Exact

/-!
# The design from a complex response in exact arithmetic

`fromResponse` of `Basic.lean` on real numbers, with `q = √2/2`, `invN = 1/n` and a table holding
the exact cosines, for every size `n = 2^bits` with `bits ≥ 1`:

1. `fromResponse_real_dft`: without a window, the kernel's DFT at bin `k ≤ n/2` is
   `(-1)^k·(re[k] + j·im[k])`, without the imaginary part at `k = 0` and `k = n/2`;
   `fromResponse_real_dft_all` is the same for every `k`.
2. `fromResponse_real_dft_hann`: with the periodic Hann window, the DFT is that of the target
   smoothed with the weights 1/4, 1/2, 1/4.
3. `responseAt_real_add`, `responseAt_real_reflect`: the target at every bin (`responseAt_real`)
   has period `n`, and its values at `k` and `n - k` are complex conjugates.
-/

@[expose] public section

open Finset conjure_dsp_lib.fft_real

namespace conjure_dsp_lib.fir_design

/-- The design on real numbers, `n = 2^bits`: `fromResponse` with `√2/2`, `2` and `1/n`. -/
noncomputable def fromResponse_real (trig : ℕ → ℝ) (bits : ℕ) (re im window : ℕ → ℝ) : ℕ → ℝ :=
  fromResponse (√2 / 2) 2 (1 / 2 ^ bits) trig bits re im window

/-- The target at a bin `k ≤ n/2`: `re k + j·im k`, without the imaginary part at `0` and `n/2`. -/
noncomputable def responseLow_real (n : ℕ) (re im : ℕ → ℝ) (k : ℕ) : ℂ :=
  re k + (if k = 0 ∨ k = n / 2 then 0 else im k : ℝ) * Complex.I

/-- The target at any bin `k`: with period `n`, and its value at `n - k` the complex conjugate of
its value at `k`. -/
noncomputable def responseAt_real (n : ℕ) (re im : ℕ → ℝ) (k : ℕ) : ℂ :=
  if k % n ≤ n / 2 then responseLow_real n re im (k % n)
  else (starRingEnd ℂ) (responseLow_real n re im (n - k % n))

theorem responseAt_real_low {n k : ℕ} (hn : 0 < n) (hk : k ≤ n / 2) (re im : ℕ → ℝ) :
    responseAt_real n re im k = re k + (if k = 0 ∨ k = n / 2 then 0 else im k : ℝ) * Complex.I := by
  rw [responseAt_real, Nat.mod_eq_of_lt (by omega), ite_eq_left hk, responseLow_real]

/-- The target has period `n`. -/
theorem responseAt_real_add (n : ℕ) (re im : ℕ → ℝ) (k : ℕ) :
    responseAt_real n re im (k + n) = responseAt_real n re im k := by
  rw [responseAt_real, responseAt_real, Nat.add_mod_right]

theorem conj_responseLow_real {n k : ℕ} (hk : k = 0 ∨ k = n / 2) (re im : ℕ → ℝ) :
    (starRingEnd ℂ) (responseLow_real n re im k) = responseLow_real n re im k := by
  rw [responseLow_real, ite_eq_left hk]
  simp

/-- The target's values at `k` and `n - k` are complex conjugates, for even `n`. -/
theorem responseAt_real_reflect {h k : ℕ} (hh : 0 < h) (hk : k ≤ 2 * h) (re im : ℕ → ℝ) :
    responseAt_real (2 * h) re im (2 * h - k) =
      (starRingEnd ℂ) (responseAt_real (2 * h) re im k) := by
  have h2 : 2 * h / 2 = h := by omega
  have h0 : ∀ m, responseAt_real (2 * h) re im m = if m % (2 * h) ≤ h
      then responseLow_real (2 * h) re im (m % (2 * h))
      else (starRingEnd ℂ) (responseLow_real (2 * h) re im (2 * h - m % (2 * h))) := fun m => by
    rw [responseAt_real, h2]
  have c0 := conj_responseLow_real (n := 2 * h) (k := 0) (Or.inl rfl) re im
  have ch := conj_responseLow_real (n := 2 * h) (k := h) (Or.inr h2.symm) re im
  rw [h0, h0]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Nat.sub_zero, Nat.mod_self, Nat.zero_mod, ite_eq_left (Nat.zero_le _), c0]
  rcases Nat.eq_or_lt_of_le hk with rfl | hlt
  · rw [Nat.sub_self, Nat.mod_self, Nat.zero_mod, ite_eq_left (Nat.zero_le _), c0]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show 2 * h - k < 2 * h by omega)]
  rcases Nat.lt_trichotomy k h with h1 | rfl | h1
  · rw [ite_eq_right (by omega), ite_eq_left h1.le, show 2 * h - (2 * h - k) = k by omega]
  · simp only [show 2 * k - k = k by omega, le_refl, ite_true, ch]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), Complex.conj_conj]

/-- **The unwindowed design matches the target at every bin**, in exact arithmetic: for every
`n = 2^bits` with `bits ≥ 1`, a table of exact cosines and any `k`, the DFT of the kernel at bin `k`
is `(-1)^k·H[k]`, `H` the target extended with period `n` and conjugate symmetry
(`responseAt_real`). -/
theorem fromResponse_real_dft_all (bits : ℕ) (hb : 1 ≤ bits) (trig re im : ℕ → ℝ)
    (ht : ExactTable trig bits) (k : ℕ) :
    dft_real (2 ^ bits) (fromResponse_real trig bits re im (fun _ => 1)) k =
      (-1) ^ k * responseAt_real (2 ^ bits) re im k := by
  obtain ⟨b, rfl⟩ : ∃ b, bits = b + 1 := ⟨bits - 1, by omega⟩
  have hp : 0 < 2 ^ b := by positivity
  have hn : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
  have h2 : 2 ^ (b + 1) / 2 = 2 ^ b := by omega
  rw [fromResponse_real, fromResponse, kernelOf_real_dft _ hb]
  set f := responseLayout (2 ^ (b + 1)) re im with hf
  set t := inverse (√2 / 2) 2 trig (b + 1) f with hT
  have low : ∀ m ≤ 2 ^ b, cosSum (2 ^ (b + 1)) t m = 2 ^ (b + 1) * re m ∧
      sinSum (2 ^ (b + 1)) t m =
        -(2 ^ (b + 1) * if m = 0 ∨ m = 2 ^ b then 0 else im m) := by
    intro m hm
    obtain ⟨h1, h3⟩ := inverse_sums ht f hm
    refine ⟨by rw [h1, hf, responseLayout, h2, ite_eq_left hm], ?_⟩
    rw [h3]
    split_ifs with h
    · simp
    · rw [hf, responseLayout, h2, ite_eq_right (by omega), Nat.add_sub_cancel_left, mul_neg]
  obtain ⟨hc, hs⟩ := sums_mod (n := 2 ^ (b + 1)) (by positivity) t k
  have hlt := Nat.mod_lt k (show 0 < 2 ^ (b + 1) by positivity)
  rw [dft_real_eq, ← hc, ← hs, responseAt_real, h2]
  congr 1
  split_ifs with h
  · obtain ⟨h1, h3⟩ := low _ h
    rw [h1, h3, responseLow_real, h2]
    push_cast
    field_simp
    ring
  · obtain ⟨h1, h3⟩ := low (2 ^ (b + 1) - k % 2 ^ (b + 1)) (by omega)
    rw [cosSum_reflect (by positivity) hlt.le] at h1
    rw [sinSum_reflect (by positivity) hlt.le, neg_inj] at h3
    rw [h1, h3, responseLow_real, h2]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp
    ring

/-- **The unwindowed design matches the target at the bins `0, …, n/2`**, in exact arithmetic: for
every `n = 2^bits` with `bits ≥ 1` and a table of exact cosines, the DFT of the kernel at bin
`k ≤ n/2` is `(-1)^k·(re[k] + j·im[k])`, without the imaginary part at `k = 0` and `k = n/2`. -/
theorem fromResponse_real_dft (bits : ℕ) (hb : 1 ≤ bits) (trig re im : ℕ → ℝ)
    (ht : ExactTable trig bits) (k : ℕ) (hk : k ≤ 2 ^ bits / 2) :
    dft_real (2 ^ bits) (fromResponse_real trig bits re im (fun _ => 1)) k =
      (-1) ^ k *
        (re k + (if k = 0 ∨ k = 2 ^ bits / 2 then 0 else im k : ℝ) * Complex.I) := by
  rw [fromResponse_real_dft_all bits hb trig re im ht, responseAt_real_low (by positivity) hk]

/-- **With the periodic Hann window the target is smoothed**, in exact arithmetic: for every
`n = 2^bits` with `bits ≥ 1`, a table of exact cosines and any `k`, the DFT of the kernel at bin `k`
is `(-1)^k·(H[k]/2 + H[k-1]/4 + H[k+1]/4)`, `H` the target extended with period `n` and conjugate
symmetry (`responseAt_real`); `H[k-1]` is written `H[k + (n-1)]`. -/
theorem fromResponse_real_dft_hann (bits : ℕ) (hb : 1 ≤ bits) (trig re im : ℕ → ℝ)
    (ht : ExactTable trig bits) (k : ℕ) :
    dft_real (2 ^ bits) (fromResponse_real trig bits re im (hann_real (2 ^ bits))) k =
      (-1) ^ k * (responseAt_real (2 ^ bits) re im k / 2 +
        responseAt_real (2 ^ bits) re im (k + (2 ^ bits - 1)) / 4 +
        responseAt_real (2 ^ bits) re im (k + 1) / 4) := by
  have hw : fromResponse_real trig bits re im (hann_real (2 ^ bits)) =
      fun i => fromResponse_real trig bits re im (fun _ => 1) i * hann_real (2 ^ bits) i :=
    funext fun i => by simp only [fromResponse_real, fromResponse, kernelOf, mul_one]
  have hodd : Odd (2 ^ bits - 1) := by
    obtain ⟨b, rfl⟩ : ∃ b, bits = b + 1 := ⟨bits - 1, by omega⟩
    have : 0 < 2 ^ b := by positivity
    exact ⟨2 ^ b - 1, by rw [pow_succ]; omega⟩
  rw [hw, dft_real_hann (by positivity)]
  simp only [fromResponse_real_dft_all _ hb trig re im ht]
  rw [pow_add, hodd.neg_one_pow, pow_succ]
  ring

end conjure_dsp_lib.fir_design

end
