module

public import ConjureDSPLib.FirDesign.Basic
public import ConjureDSPLib.FftReal.Exact

/-!
# The window method in exact arithmetic

The design of `Basic.lean` on real numbers, with `q = √2/2`, `invN = 1/n` and a table holding the
exact cosines, for every size `n = 2^bits` with `bits ≥ 1`:

1. `linearPhase_real_dft`: without a window, the kernel's DFT at bin `k ≤ n/2` is
   `(-1)^k·a[k]`, `a` the target; `linearPhase_real_dft_all` is the same for every `k`.
2. `linearPhase_real_symm`: the kernel is symmetric about `n/2`, for a symmetric window.
3. `linearPhase_real_dft_hann`: with the periodic Hann window, the DFT is that of the target
   smoothed with the weights 1/4, 1/2, 1/4.
4. `linearPhase_real_response`: for a symmetric window that is 0 at 0, the frequency response is
   `e^(-jωn/2)` times a real number, at every `ω`.
5. `hann_real_zero`, `hann_real_half`, `hann_real_symm`: the periodic Hann window's values at `0`
   and `n/2`, and its symmetry about `n/2`.
-/

@[expose] public section

open Finset conjure_dsp_lib.fft_real

namespace conjure_dsp_lib.fir_design

/-- The design on real numbers, `n = 2^bits`: `linearPhase` with `√2/2`, `2`, `0` and `1/n`. -/
noncomputable def linearPhase_real (trig : ℕ → ℝ) (bits : ℕ) (a window : ℕ → ℝ) : ℕ → ℝ :=
  linearPhase (√2 / 2) 2 0 (1 / 2 ^ bits) trig bits a window

/-- The periodic Hann window of length `n`: `1/2 - 1/2·cos(2πi/n)`. -/
noncomputable def hann_real (n i : ℕ) : ℝ := 1 / 2 - 1 / 2 * Real.cos (2 * Real.pi * i / n)

/-- The target at any bin `k`: with period `n`, and even about 0 and `n/2`. -/
def evenAt_real (n : ℕ) (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k % n ≤ n / 2 then a (k % n) else a (n - k % n)

/-! ## Sums over a period -/

/-- Reversing a period of `n` indices, 0 staying in place. -/
theorem sum_range_neg {n : ℕ} (hn : 0 < n) (g : ℕ → ℝ) :
    ∑ p ∈ range n, g ((n - p) % n) = ∑ p ∈ range n, g p := by
  have inv : ∀ p < n, (n - (n - p) % n) % n = p := by
    intro p hp
    rcases Nat.eq_zero_or_pos p with rfl | h0
    · simp
    · rw [Nat.mod_eq_of_lt (show n - p < n by omega), show n - (n - p) = p by omega,
        Nat.mod_eq_of_lt hp]
  refine sum_nbij' (fun p => (n - p) % n) (fun p => (n - p) % n) ?_ ?_ ?_ ?_ ?_
  · exact fun p _ => mem_range.mpr (Nat.mod_lt _ hn)
  · exact fun p _ => mem_range.mpr (Nat.mod_lt _ hn)
  · exact fun p hp => inv p (mem_range.mp hp)
  · exact fun p hp => inv p (mem_range.mp hp)
  · exact fun _ _ => rfl

theorem half_shift_cases {h i : ℕ} (hi : i < 2 * h) :
    (i < h ∧ (i + h) % (2 * h) = i + h) ∨ (h ≤ i ∧ (i + h) % (2 * h) = i - h) := by
  rcases Nat.lt_or_ge i h with h1 | h1
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt (by omega)⟩
  · refine Or.inr ⟨h1, ?_⟩
    rw [show i + h = i - h + 2 * h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Shifting a period of `2h` indices by `h`. -/
theorem sum_range_shift {h : ℕ} (hh : 0 < h) (g : ℕ → ℝ) :
    ∑ p ∈ range (2 * h), g ((p + h) % (2 * h)) = ∑ p ∈ range (2 * h), g p := by
  have inv : ∀ p < 2 * h, ((p + h) % (2 * h) + h) % (2 * h) = p := by
    intro p hp
    rw [Nat.mod_add_mod, show p + h + h = p + 2 * h by ring, Nat.add_mod_right,
      Nat.mod_eq_of_lt hp]
  refine sum_nbij' (fun p => (p + h) % (2 * h)) (fun p => (p + h) % (2 * h)) ?_ ?_ ?_ ?_ ?_
  · exact fun p _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  · exact fun p _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  · exact fun p hp => inv p (mem_range.mp hp)
  · exact fun p hp => inv p (mem_range.mp hp)
  · exact fun _ _ => rfl

/-! ## The DFT of a shifted, a reversed and a windowed sequence -/

theorem dft_real_eq (n : ℕ) (x : ℕ → ℝ) (k : ℕ) :
    dft_real n x k = (cosSum n x k : ℂ) - (sinSum n x k : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [dft_re]
  · simp [← dft_im]

theorem sums_mod {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) (k : ℕ) :
    cosSum n x (k % n) = cosSum n x k ∧ sinSum n x (k % n) = sinSum n x k := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : ∀ p : ℕ, 2 * Real.pi * (k * p) / n =
      2 * Real.pi * ((k % n : ℕ) * p) / n + ((k / n * p : ℕ) : ℝ) * (2 * Real.pi) := by
    intro p
    have hk : (k : ℝ) = n * (k / n : ℕ) + (k % n : ℕ) := by
      exact_mod_cast (Nat.div_add_mod k n).symm
    generalize k / n = d at hk ⊢
    generalize k % n = m at hk ⊢
    rw [hk]
    push_cast
    field_simp
    ring
  exact ⟨sum_congr rfl fun p _ => by rw [e p, Real.cos_add_nat_mul_two_pi],
    sum_congr rfl fun p _ => by rw [e p, Real.sin_add_nat_mul_two_pi]⟩

/-- Shifting by half a period multiplies bin `k` by `(-1)^k`. -/
theorem centered_sums {h : ℕ} (hh : 0 < h) (x : ℕ → ℝ) (k : ℕ) :
    cosSum (2 * h) (centered (2 * h) x) k = (-1) ^ k * cosSum (2 * h) x k ∧
      sinSum (2 * h) (centered (2 * h) x) k = (-1) ^ k * sinSum (2 * h) x k := by
  have hh' : (h : ℝ) ≠ 0 := by positivity
  have h2 : 2 * h / 2 = h := by omega
  have e : ∀ p < 2 * h, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 2 * Real.pi * (k * p) / ((2 * h : ℕ) : ℝ) =
      2 * Real.pi * (k * ((p + h) % (2 * h) : ℕ)) / ((2 * h : ℕ) : ℝ) + s * (k * Real.pi) := by
    intro p hp
    rcases half_shift_cases hp with ⟨h1, e1⟩ | ⟨h1, e1⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [e1]; push_cast; field_simp; ring
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [e1, Nat.cast_sub h1]; push_cast; field_simp; ring
  unfold cosSum sinSum centered
  rw [h2, mul_sum, mul_sum,
    ← sum_range_shift hh
      (fun p => (-1) ^ k * (x p * Real.cos (2 * Real.pi * (k * p) / ((2 * h : ℕ) : ℝ)))),
    ← sum_range_shift hh
      (fun p => (-1) ^ k * (x p * Real.sin (2 * Real.pi * (k * p) / ((2 * h : ℕ) : ℝ))))]
  constructor
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨s, hs, hp⟩ := e p (mem_range.mp hp)
    rw [hp]
    rcases hs with rfl | rfl
    · rw [one_mul, Real.cos_add_nat_mul_pi]; ring
    · rw [neg_one_mul, ← sub_eq_add_neg, Real.cos_sub_nat_mul_pi]; ring
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨s, hs, hp⟩ := e p (mem_range.mp hp)
    rw [hp]
    rcases hs with rfl | rfl
    · rw [one_mul, Real.sin_add_nat_mul_pi]; ring
    · rw [neg_one_mul, ← sub_eq_add_neg, Real.sin_sub_nat_mul_pi]; ring

theorem reversed_sums {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) (k : ℕ) :
    cosSum n (fun p => x ((n - p) % n)) k = cosSum n x k ∧
      sinSum n (fun p => x ((n - p) % n)) k = -sinSum n x k := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : ∀ p < n, ∃ m : ℕ, 2 * Real.pi * (k * p) / (n : ℝ) =
      (m : ℝ) * (2 * Real.pi) - 2 * Real.pi * (k * ((n - p) % n : ℕ)) / (n : ℝ) := by
    intro p hp
    rcases Nat.eq_zero_or_pos p with rfl | h0
    · exact ⟨0, by simp⟩
    · refine ⟨k, ?_⟩
      rw [Nat.mod_eq_of_lt (show n - p < n by omega), Nat.cast_sub hp.le]
      field_simp
      ring
  unfold cosSum sinSum
  rw [← sum_neg_distrib,
    ← sum_range_neg hn (fun p => x p * Real.cos (2 * Real.pi * (k * p) / (n : ℝ))),
    ← sum_range_neg hn (fun p => -(x p * Real.sin (2 * Real.pi * (k * p) / (n : ℝ))))]
  constructor
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨m, hm⟩ := e p (mem_range.mp hp)
    rw [hm, Real.cos_nat_mul_two_pi_sub]
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨m, hm⟩ := e p (mem_range.mp hp)
    rw [hm, Real.sin_nat_mul_two_pi_sub]
    ring

/-- The DFT of a sequence times the periodic Hann window. -/
theorem dft_real_hann {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) (k : ℕ) :
    dft_real n (fun i => x i * hann_real n i) k =
      dft_real n x k / 2 - dft_real n x (k + (n - 1)) / 4 - dft_real n x (k + 1) / 4 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e1 : ∀ p : ℕ, 2 * Real.pi * ((k + 1 : ℕ) * p) / (n : ℝ) =
      2 * Real.pi * (k * p) / n + 2 * Real.pi * p / n := by
    intro p; push_cast; field_simp
  have e2 : ∀ p : ℕ, 2 * Real.pi * ((k + (n - 1) : ℕ) * p) / (n : ℝ) =
      2 * Real.pi * (k * p) / n - 2 * Real.pi * p / n + p * (2 * Real.pi) := by
    intro p; push_cast [Nat.cast_sub (show 1 ≤ n from hn)]; field_simp; ring
  have hc : cosSum n (fun i => x i * hann_real n i) k =
      cosSum n x k / 2 - cosSum n x (k + (n - 1)) / 4 - cosSum n x (k + 1) / 4 := by
    unfold cosSum hann_real
    rw [sum_div, sum_div, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [e1, e2, Real.cos_add_nat_mul_two_pi, Real.cos_add, Real.cos_sub]
    ring
  have hs : sinSum n (fun i => x i * hann_real n i) k =
      sinSum n x k / 2 - sinSum n x (k + (n - 1)) / 4 - sinSum n x (k + 1) / 4 := by
    unfold sinSum hann_real
    rw [sum_div, sum_div, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [e1, e2, Real.sin_add_nat_mul_two_pi, Real.sin_add, Real.sin_sub]
    ring
  simp only [dft_real_eq, hc, hs]
  push_cast
  ring

/-! ## The inverse transform of a spectrum, and of a zero-phase one -/

section
variable {b : ℕ} {trig : ℕ → ℝ} (ht : ExactTable trig (b + 1)) (f a : ℕ → ℝ)
include ht

/-- The DFT of the inverse transform of any `f`, at the bins `0, …, n/2`: `n` times what `f` holds
in the FFT's layout, real at 0 and `n/2`. -/
theorem inverse_sums {k : ℕ} (hk : k ≤ 2 ^ b) :
    cosSum (2 ^ (b + 1)) (inverse (√2 / 2) 2 trig (b + 1) f) k = 2 ^ (b + 1) * f k ∧
      sinSum (2 ^ (b + 1)) (inverse (√2 / 2) 2 trig (b + 1) f) k =
        if k = 0 ∨ k = 2 ^ b then 0 else 2 ^ (b + 1) * f (2 ^ b + k) := by
  set t := inverse (√2 / 2) 2 trig (b + 1) f with hT
  have hp : 0 < 2 ^ b := by positivity
  have hn : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
  have h2 : 2 ^ (b + 1) / 2 = 2 ^ b := by omega
  have key : ∀ k < 2 ^ (b + 1), dftLayout_real (2 ^ (b + 1)) t k = 2 ^ (b + 1) * f k :=
    fun k hk => by
      rw [← forward_real_eq_dft (b + 1) trig t ht k hk, hT, forward_real_inverse _ _ _ ht k hk]
  constructor
  · have := key k (by omega)
    rwa [dftLayout_eq, h2, ite_eq_left hk] at this
  · split_ifs with h
    · rcases h with rfl | rfl
      · exact sinSum_zero _ _
      · rw [hn]; exact sinSum_half hp _
    · have := key (2 ^ b + k) (by omega)
      rwa [dftLayout_eq, h2, ite_eq_right (by omega), Nat.add_sub_cancel_left] at this

/-- The inverse transform of the zero-phase target: its DFT is `n` times the target. -/
theorem inverse_zeroPhase_sums (k : ℕ) :
    cosSum (2 ^ (b + 1)) (inverse (√2 / 2) 2 trig (b + 1) (zeroPhase 0 (2 ^ (b + 1)) a)) k =
        2 ^ (b + 1) * evenAt_real (2 ^ (b + 1)) a k ∧
      sinSum (2 ^ (b + 1)) (inverse (√2 / 2) 2 trig (b + 1) (zeroPhase 0 (2 ^ (b + 1)) a)) k =
        0 := by
  set t := inverse (√2 / 2) 2 trig (b + 1) (zeroPhase 0 (2 ^ (b + 1)) a) with hT
  have hp : 0 < 2 ^ b := by positivity
  have hn : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
  have h2 : 2 ^ (b + 1) / 2 = 2 ^ b := by omega
  have low : ∀ k ≤ 2 ^ b, cosSum (2 ^ (b + 1)) t k = 2 ^ (b + 1) * a k ∧
      sinSum (2 ^ (b + 1)) t k = 0 := by
    intro k hk
    obtain ⟨h1, h3⟩ := inverse_sums ht (zeroPhase 0 (2 ^ (b + 1)) a) hk
    refine ⟨by rw [h1, zeroPhase, h2, ite_eq_left hk], ?_⟩
    rw [h3]
    split_ifs with h
    · rfl
    · rw [zeroPhase, h2, ite_eq_right (by omega), mul_zero]
  obtain ⟨hc, hs⟩ := sums_mod (n := 2 ^ (b + 1)) (by positivity) t k
  rw [← hc, ← hs, evenAt_real, h2]
  have hlt := Nat.mod_lt k (show 0 < 2 ^ (b + 1) by positivity)
  split_ifs with h
  · exact low _ h
  · obtain ⟨h1, h3⟩ := low (2 ^ (b + 1) - k % 2 ^ (b + 1)) (by omega)
    rw [cosSum_reflect (by positivity) hlt.le] at h1
    rw [sinSum_reflect (by positivity) hlt.le] at h3
    exact ⟨h1, by linarith⟩

/-- The inverse transform `t` of the zero-phase target is even: `t[n - p] = t[p]`. -/
theorem inverse_zeroPhase_even {p : ℕ} (hp : p < 2 ^ (b + 1)) :
    inverse (√2 / 2) 2 trig (b + 1) (zeroPhase 0 (2 ^ (b + 1)) a) ((2 ^ (b + 1) - p) %
        2 ^ (b + 1)) =
      inverse (√2 / 2) 2 trig (b + 1) (zeroPhase 0 (2 ^ (b + 1)) a) p := by
  set t := inverse (√2 / 2) 2 trig (b + 1) (zeroPhase 0 (2 ^ (b + 1)) a) with hT
  have e : ∀ k < 2 ^ (b + 1), dftLayout_real (2 ^ (b + 1))
      (fun p => t ((2 ^ (b + 1) - p) % 2 ^ (b + 1))) k = dftLayout_real (2 ^ (b + 1)) t k := by
    intro k _
    obtain ⟨h1, _⟩ := reversed_sums (n := 2 ^ (b + 1)) (by positivity) t k
    obtain ⟨_, h2⟩ := reversed_sums (n := 2 ^ (b + 1)) (by positivity) t (k - 2 ^ (b + 1) / 2)
    rw [dftLayout_eq, dftLayout_eq, h1, h2, (inverse_zeroPhase_sums ht a _).2, neg_zero]
  have h1 := inverse_real_dft (b + 1) trig (fun p => t ((2 ^ (b + 1) - p) % 2 ^ (b + 1))) ht p hp
  rw [inverse_congr _ _ _ _ e p hp, inverse_real_dft (b + 1) trig t ht p hp] at h1
  exact (mul_left_cancel₀ (by positivity) h1).symm

end

/-! ## The kernel -/

theorem linearPhase_real_apply (trig : ℕ → ℝ) (bits : ℕ) (a w : ℕ → ℝ) (i : ℕ) :
    linearPhase_real trig bits a w i = linearPhase_real trig bits a (fun _ => 1) i * w i := by
  simp only [linearPhase_real, linearPhase, kernelOf, mul_one]

/-- **From the inverse FFT to the kernel**, in exact arithmetic: for every `n = 2^bits` with
`bits ≥ 1` and any `spectrum` and table, the DFT of the kernel that steps 2 to 4 make without a
window is, at any bin `k`, `(-1)^k/n` times that of the inverse FFT of `spectrum`. -/
theorem kernelOf_real_dft (bits : ℕ) (hb : 1 ≤ bits) (trig spectrum : ℕ → ℝ) (k : ℕ) :
    dft_real (2 ^ bits) (kernelOf (√2 / 2) 2 (1 / 2 ^ bits) trig bits spectrum (fun _ => 1)) k =
      (-1) ^ k * (dft_real (2 ^ bits) (inverse (√2 / 2) 2 trig bits spectrum) k / 2 ^ bits) := by
  obtain ⟨b, rfl⟩ : ∃ b, bits = b + 1 := ⟨bits - 1, by omega⟩
  set t := inverse (√2 / 2) 2 trig (b + 1) spectrum with hT
  set K := kernelOf (√2 / 2) 2 (1 / 2 ^ (b + 1)) trig (b + 1) spectrum (fun _ => 1) with hK
  obtain ⟨h3, h4⟩ := centered_sums (h := 2 ^ b) (by positivity) t k
  rw [show 2 * 2 ^ b = 2 ^ (b + 1) by ring] at h3 h4
  have e : ∀ p, K p = centered (2 ^ (b + 1)) t p * (1 / 2 ^ (b + 1)) := fun p => by
    rw [hK, kernelOf, ← hT, mul_one]
  have ec : cosSum (2 ^ (b + 1)) K k =
      cosSum (2 ^ (b + 1)) (centered (2 ^ (b + 1)) t) k * (1 / 2 ^ (b + 1)) := by
    unfold cosSum
    rw [sum_mul]
    exact sum_congr rfl fun p _ => by rw [e]; ring
  have es : sinSum (2 ^ (b + 1)) K k =
      sinSum (2 ^ (b + 1)) (centered (2 ^ (b + 1)) t) k * (1 / 2 ^ (b + 1)) := by
    unfold sinSum
    rw [sum_mul]
    exact sum_congr rfl fun p _ => by rw [e]; ring
  rw [dft_real_eq, dft_real_eq, ec, es, h3, h4]
  push_cast
  ring

/-- **The unwindowed design matches the target at every bin**, in exact arithmetic: for every
`n = 2^bits` with `bits ≥ 1`, a table of exact cosines and any `k`, the DFT of the kernel at bin `k`
is `(-1)^k·A[k]`, `A` the target extended evenly and with period `n` (`evenAt_real`). -/
theorem linearPhase_real_dft_all (bits : ℕ) (hb : 1 ≤ bits) (trig a : ℕ → ℝ)
    (ht : ExactTable trig bits) (k : ℕ) :
    dft_real (2 ^ bits) (linearPhase_real trig bits a (fun _ => 1)) k =
      (-1) ^ k * (evenAt_real (2 ^ bits) a k : ℂ) := by
  obtain ⟨b, rfl⟩ : ∃ b, bits = b + 1 := ⟨bits - 1, by omega⟩
  obtain ⟨h1, h2⟩ := inverse_zeroPhase_sums ht a k
  rw [linearPhase_real, linearPhase, kernelOf_real_dft _ hb, dft_real_eq, h1, h2]
  push_cast
  field_simp
  ring

theorem evenAt_real_low {n k : ℕ} (hn : 0 < n) (hk : k ≤ n / 2) (a : ℕ → ℝ) :
    evenAt_real n a k = a k := by
  rw [evenAt_real, Nat.mod_eq_of_lt (by omega), ite_eq_left hk]

/-- **The unwindowed design matches the target at the bins `0, …, n/2`**, in exact arithmetic: for
every `n = 2^bits` with `bits ≥ 1` and a table of exact cosines, the DFT of the kernel at bin
`k ≤ n/2` is `(-1)^k·a[k]`. -/
theorem linearPhase_real_dft (bits : ℕ) (hb : 1 ≤ bits) (trig a : ℕ → ℝ)
    (ht : ExactTable trig bits) (k : ℕ) (hk : k ≤ 2 ^ bits / 2) :
    dft_real (2 ^ bits) (linearPhase_real trig bits a (fun _ => 1)) k = (-1) ^ k * (a k : ℂ) := by
  rw [linearPhase_real_dft_all bits hb trig a ht, evenAt_real_low (by positivity) hk]

/-- **The kernel is symmetric about `n/2`**, in exact arithmetic, when the window is: for every
`n = 2^bits` with `bits ≥ 1` and a table of exact cosines, tap `n - i` equals tap `i` for
`0 < i < n`. The window that is 1 everywhere is symmetric, so this covers the unwindowed design. -/
theorem linearPhase_real_symm (bits : ℕ) (hb : 1 ≤ bits) (trig a w : ℕ → ℝ)
    (ht : ExactTable trig bits) (hw : ∀ i, 0 < i → i < 2 ^ bits → w (2 ^ bits - i) = w i)
    (i : ℕ) (h0 : 0 < i) (hi : i < 2 ^ bits) :
    linearPhase_real trig bits a w (2 ^ bits - i) = linearPhase_real trig bits a w i := by
  obtain ⟨b, rfl⟩ : ∃ b, bits = b + 1 := ⟨bits - 1, by omega⟩
  have hn : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
  have h2 : 2 ^ (b + 1) / 2 = 2 ^ b := by omega
  have hlt := Nat.mod_lt (i + 2 ^ b) (show 0 < 2 ^ (b + 1) by positivity)
  have e := inverse_zeroPhase_even ht a hlt
  have idx : (2 ^ (b + 1) - i + 2 ^ b) % 2 ^ (b + 1) =
      (2 ^ (b + 1) - (i + 2 ^ b) % 2 ^ (b + 1)) % 2 ^ (b + 1) := by
    rw [hn] at hi ⊢
    rcases half_shift_cases hi with ⟨h1, e1⟩ | ⟨h1, e1⟩
    · rw [e1, show 2 * 2 ^ b - i + 2 ^ b = 2 ^ b - i + 2 * 2 ^ b by omega, Nat.add_mod_right]
      congr 1
      omega
    · rw [e1]
      congr 1
      omega
  simp only [linearPhase_real, linearPhase, kernelOf, centered, h2]
  rw [idx, e, hw i h0 hi]

/-- **With the periodic Hann window the target is smoothed**, in exact arithmetic: for every
`n = 2^bits` with `bits ≥ 1` and a table of exact cosines, the DFT of the kernel at bin `k ≤ n/2`
is `(-1)^k·(a[k]/2 + a[k-1]/4 + a[k+1]/4)`, with `a[1]` for `a[-1]` and `a[n/2-1]` for
`a[n/2+1]`. -/
theorem linearPhase_real_dft_hann (bits : ℕ) (hb : 1 ≤ bits) (trig a : ℕ → ℝ)
    (ht : ExactTable trig bits) (k : ℕ) (hk : k ≤ 2 ^ bits / 2) :
    dft_real (2 ^ bits) (linearPhase_real trig bits a (hann_real (2 ^ bits))) k =
      (-1) ^ k * ((a k / 2 + (if k = 0 then a 1 else a (k - 1)) / 4 +
        (if k = 2 ^ bits / 2 then a (2 ^ bits / 2 - 1) else a (k + 1)) / 4 : ℝ) : ℂ) := by
  have hw : linearPhase_real trig bits a (hann_real (2 ^ bits)) =
      fun i => linearPhase_real trig bits a (fun _ => 1) i * hann_real (2 ^ bits) i :=
    funext fun i => linearPhase_real_apply _ _ _ _ _
  obtain ⟨b, rfl⟩ : ∃ b, bits = b + 1 := ⟨bits - 1, by omega⟩
  have hn : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
  have hp : 0 < 2 ^ b := by positivity
  have h2 : 2 ^ (b + 1) / 2 = 2 ^ b := by omega
  rw [hw, dft_real_hann (by positivity)]
  simp only [linearPhase_real_dft_all _ hb trig a ht]
  rw [evenAt_real_low (by positivity) hk]
  rw [h2] at hk ⊢
  have e1 : evenAt_real (2 ^ (b + 1)) a (k + (2 ^ (b + 1) - 1)) =
      if k = 0 then a 1 else a (k - 1) := by
    unfold evenAt_real
    rw [h2]
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [ite_eq_left rfl, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      split_ifs with h
      · congr 1; omega
      · congr 1; omega
    · rw [show k + (2 ^ (b + 1) - 1) = k - 1 + 2 ^ (b + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), ite_eq_left (show k - 1 ≤ 2 ^ b by omega),
        ite_eq_right (show ¬ k = 0 by omega)]
  have e2 : evenAt_real (2 ^ (b + 1)) a (k + 1) =
      if k = 2 ^ b then a (2 ^ b - 1) else a (k + 1) := by
    unfold evenAt_real
    rw [h2]
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · rw [ite_eq_left rfl]
      rcases Nat.eq_or_lt_of_le (show 1 ≤ 2 ^ b from hp) with h1 | h1
      · have : 2 ^ (b + 1) = 2 := by omega
        rw [this, ← h1]; simp
      · rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
        congr 1; omega
    · rw [Nat.mod_eq_of_lt (by omega), ite_eq_left (show k + 1 ≤ 2 ^ b by omega),
        ite_eq_right (show ¬ k = 2 ^ b by omega)]
  have s1 : (-1 : ℂ) ^ (k + (2 ^ (b + 1) - 1)) = -(-1) ^ k := by
    rw [pow_add, Odd.neg_one_pow (show Odd (2 ^ (b + 1) - 1) from ⟨2 ^ b - 1, by omega⟩),
      mul_neg_one]
  rw [e1, e2, s1, pow_succ]
  push_cast
  ring

/-- **The delay is `n/2` samples at every frequency**, in exact arithmetic: for every `n = 2^bits`
with `bits ≥ 1`, a table of exact cosines, and a window symmetric about `n/2` with `w 0 = 0`, the
filter's response at `ω`, `Σ_{i < n} kernel[i]·e^(-jωi)`, is `e^(-jωn/2)` times a real number. -/
theorem linearPhase_real_response (bits : ℕ) (hb : 1 ≤ bits) (trig a w : ℕ → ℝ)
    (ht : ExactTable trig bits) (hw : ∀ i, 0 < i → i < 2 ^ bits → w (2 ^ bits - i) = w i)
    (hw0 : w 0 = 0) (ω : ℝ) :
    ∑ i ∈ range (2 ^ bits), (linearPhase_real trig bits a w i : ℂ) *
        Complex.exp (-(ω * i * Complex.I)) =
      Complex.exp (-(ω * (2 ^ bits / 2) * Complex.I)) *
        ((∑ i ∈ range (2 ^ bits), linearPhase_real trig bits a w i *
          Real.cos (ω * (i - 2 ^ bits / 2)) : ℝ) : ℂ) := by
  have hsymm := linearPhase_real_symm bits hb trig a w ht hw
  have hz : linearPhase_real trig bits a w 0 = 0 := by rw [linearPhase_real_apply, hw0, mul_zero]
  generalize linearPhase_real trig bits a w = K at hsymm hz ⊢
  have hs : ∑ i ∈ range (2 ^ bits), K i * Real.sin (ω * (i - 2 ^ bits / 2)) = 0 := by
    have h1 := sum_range_neg (n := 2 ^ bits) (by positivity)
      (fun i => K i * Real.sin (ω * (i - 2 ^ bits / 2)))
    have h2 : ∑ p ∈ range (2 ^ bits), K ((2 ^ bits - p) % 2 ^ bits) *
          Real.sin (ω * (((2 ^ bits - p) % 2 ^ bits : ℕ) - 2 ^ bits / 2)) =
        -∑ i ∈ range (2 ^ bits), K i * Real.sin (ω * (i - 2 ^ bits / 2)) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun p hp => ?_
      have hp := mem_range.mp hp
      rcases Nat.eq_zero_or_pos p with rfl | h0
      · simp [hz]
      · rw [Nat.mod_eq_of_lt (by omega), hsymm p h0 hp, Nat.cast_sub hp.le, ← mul_neg,
          ← Real.sin_neg]
        push_cast
        congr 2
        ring
    linarith
  have hterm : ∀ i : ℕ, (K i : ℂ) * Complex.exp (-(ω * i * Complex.I)) =
      Complex.exp (-(ω * (2 ^ bits / 2) * Complex.I)) *
        (((K i * Real.cos (ω * (i - 2 ^ bits / 2)) : ℝ) : ℂ) -
          ((K i * Real.sin (ω * (i - 2 ^ bits / 2)) : ℝ) : ℂ) * Complex.I) := by
    intro i
    have e : Complex.exp (-(ω * i * Complex.I)) = Complex.exp (-(ω * (2 ^ bits / 2) * Complex.I)) *
        Complex.exp (((-(ω * (i - 2 ^ bits / 2)) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast
    ring
  simp only [hterm]
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, hs]
  simp

/-! ## The periodic Hann window -/

/-- The window is 0 at 0. -/
theorem hann_real_zero (n : ℕ) : hann_real n 0 = 0 := by simp [hann_real]

/-- The window is 1 in the middle, for even `n > 0`. -/
theorem hann_real_half {h : ℕ} (hh : 0 < h) : hann_real (2 * h) h = 1 := by
  have hh' : (h : ℝ) ≠ 0 := by positivity
  rw [hann_real, show 2 * Real.pi * h / ((2 * h : ℕ) : ℝ) = Real.pi by push_cast; field_simp,
    Real.cos_pi]
  norm_num

/-- The window is symmetric about `n/2`. -/
theorem hann_real_symm {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    hann_real n (n - i) = hann_real n i := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [hann_real, hann_real, Nat.cast_sub hi,
    show 2 * Real.pi * ((n : ℝ) - i) / n = 2 * Real.pi - 2 * Real.pi * i / n by field_simp,
    Real.cos_two_pi_sub]

end conjure_dsp_lib.fir_design

end
