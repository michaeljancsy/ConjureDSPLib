module

public import ConjureDSPLib.Stft.Basic
public import ConjureDSPLib.FirDesign.Exact

/-!
# Short-time Fourier analysis in exact arithmetic

The magnitudes of `Basic.lean` on real numbers, with `√2/2`, `2/n`, `4/n`, the square root and a
table of cosines all exact, for every frame length `n = 2^bits` with `bits ≥ 2`:

1. `frameMag_real_eq`: for any window, `mag[k]` is the size of the windowed frame's DFT at bin `k`,
   times `4/n`, or `2/n` at `k = 0` and `k = n/2`.
2. `frameMag_real_sine`: with the periodic Hann window, a sine at the center of a bin reads its
   amplitude there, half of it at the two neighbors, and 0 elsewhere.
3. `frameMag_real_const`, `frameMag_real_alternating`: what a constant and `A·(-1)^i` read.

The DFT of a sine, windowed (`dft_real_hann_cos`), comes from the sum of a cosine over whole
periods (`sum_cos_period`).
-/

@[expose] public section

open Finset conjure_dsp_lib.fft_real conjure_dsp_lib.fir_design

namespace conjure_dsp_lib.stft

/-- The magnitudes of a frame on real numbers, `n = 2^bits`: `frameMag` with `√2/2`, the real
square root and absolute value, `2/n` and `4/n`. -/
noncomputable def frameMag_real (trig : ℕ → ℝ) (bits : ℕ) (window x : ℕ → ℝ) : ℕ → ℝ :=
  frameMag (√2 / 2) Real.sqrt (fun v => |v|) (2 / 2 ^ bits) (4 / 2 ^ bits) trig bits window x

/-- **The magnitudes are those of the DFT, scaled**, in exact arithmetic: for every `n = 2^bits`
with `bits ≥ 2`, a table of exact cosines, any window and any bin `k ≤ n/2`, `mag[k]` is `|X[k]|`
times `2/n` for `k = 0` and `k = n/2`, and times `4/n` for the others, `X` being the DFT of the
samples times the window. -/
theorem frameMag_real_eq (bits : ℕ) (hb : 2 ≤ bits) (trig window x : ℕ → ℝ)
    (ht : ExactTable trig bits) (k : ℕ) (hk : k ≤ 2 ^ bits / 2) :
    frameMag_real trig bits window x k =
      ‖dft_real (2 ^ bits) (fun i => x i * window i) k‖ *
        (if k = 0 ∨ k = 2 ^ bits / 2 then 2 / 2 ^ bits else 4 / 2 ^ bits) := by
  obtain ⟨b, rfl⟩ : ∃ b, bits = b + 1 := ⟨bits - 1, by omega⟩
  have hn : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
  have hp : 0 < 2 ^ b := by positivity
  have h2 : 2 ^ (b + 1) / 2 = 2 ^ b := by omega
  set y := fun i => x i * window i with hy
  have hf := forward_real_eq_dft (b + 1) trig y ht
  have hnorm : ‖dft_real (2 ^ (b + 1)) y k‖ =
      √(cosSum (2 ^ (b + 1)) y k * cosSum (2 ^ (b + 1)) y k +
        sinSum (2 ^ (b + 1)) y k * sinSum (2 ^ (b + 1)) y k) := by
    rw [Complex.norm_def, Complex.normSq_apply, dft_re, ← dft_im]
    ring_nf
  rw [h2] at hk
  have e1 : forward (√2 / 2) trig (b + 1) y k = cosSum (2 ^ (b + 1)) y k := by
    rw [hf k (by omega), dftLayout_eq, h2, ite_eq_left hk]
  unfold frameMag_real frameMag magnitudes
  rw [h2, hnorm, ← hy]
  by_cases hc : k = 0 ∨ k = 2 ^ b
  · have hs : sinSum (2 ^ (b + 1)) y k = 0 := by
      rcases hc with rfl | rfl
      · exact sinSum_zero _ _
      · rw [hn]; exact sinSum_half hp _
    rw [ite_eq_left hc, ite_eq_left hc, e1, hs, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
  · rw [ite_eq_right hc, ite_eq_right hc, e1, hf (2 ^ b + k) (by omega), dftLayout_eq, h2,
      ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-! ## The DFT of a sine -/

/-- The sum of a cosine over `m` whole periods in `n` samples: 0, unless `n` divides `m`. -/
theorem sum_cos_period {n : ℕ} (hn : 0 < n) (m : ℤ) (φ : ℝ) :
    ∑ p ∈ range n, Real.cos (2 * Real.pi * (m * p) / n + φ) =
      if (n : ℤ) ∣ m then n * Real.cos φ else 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  split_ifs with h
  · obtain ⟨d, rfl⟩ := h
    have e : ∀ p ∈ range n, Real.cos (2 * Real.pi * (((n * d : ℤ) : ℝ) * p) / n + φ) =
        Real.cos φ := fun p _ => by
      rw [show 2 * Real.pi * (((n * d : ℤ) : ℝ) * p) / n + φ =
        φ + ((d * p : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp; ring,
        Real.cos_add_int_mul_two_pi]
    rw [sum_congr rfl e]
    simp
  · have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    set z := Complex.exp (2 * Real.pi * m / n * Complex.I) with hz
    have hz1 : z ≠ 1 := by
      intro h1
      obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.mp h1
      apply h
      refine ⟨j, ?_⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      have : (m : ℂ) = n * j := by
        have h3 : (2 * Real.pi * Complex.I : ℂ) * m = (2 * Real.pi * Complex.I) * (n * j) := by
          field_simp at hj
          linear_combination (2 * Real.pi * Complex.I) * hj
        exact mul_left_cancel₀ hpi h3
      exact_mod_cast this
    have hzn : z ^ n = 1 := by
      rw [hz, ← Complex.exp_nat_mul,
        show (n : ℂ) * (2 * Real.pi * m / n * Complex.I) = m * (2 * Real.pi * Complex.I) by
          field_simp]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hsum : ∑ p ∈ range n, z ^ p = 0 := by
      rw [geom_sum_eq hz1, hzn, sub_self, zero_div]
    have e : ∀ p ∈ range n, Real.cos (2 * Real.pi * (m * p) / n + φ) =
        (Complex.exp (φ * Complex.I) * z ^ p).re := fun p _ => by
      rw [hz, ← Complex.exp_nat_mul, ← Complex.exp_add,
        show (φ : ℂ) * Complex.I + p * (2 * Real.pi * m / n * Complex.I) =
          ((2 * Real.pi * (m * p) / n + φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    rw [sum_congr rfl e, ← Complex.re_sum, ← mul_sum, hsum, mul_zero, Complex.zero_re]

/-- `n` where `n` divides `m`, else 0. -/
def comb_real (n : ℕ) (m : ℤ) : ℝ := if (n : ℤ) ∣ m then n else 0

theorem sum_cos_eq_comb {n : ℕ} (hn : 0 < n) (m : ℤ) (φ : ℝ) :
    ∑ p ∈ range n, Real.cos (2 * Real.pi * (m * p) / n + φ) = comb_real n m * Real.cos φ := by
  rw [sum_cos_period hn, comb_real]
  split_ifs <;> ring

/-- The two sums of the DFT of `A·cos(2πcp/n + φ)`, at any bin. -/
theorem sums_cos {n : ℕ} (hn : 0 < n) (c k : ℕ) (A φ : ℝ) :
    cosSum n (fun p => A * Real.cos (2 * Real.pi * (c * p) / n + φ)) k =
        A / 2 * Real.cos φ * (comb_real n (c + k) + comb_real n (c - k)) ∧
      sinSum n (fun p => A * Real.cos (2 * Real.pi * (c * p) / n + φ)) k =
        A / 2 * Real.sin φ * (comb_real n (c + k) - comb_real n (c - k)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have s : ∀ m : ℤ, ∑ p ∈ range n, Real.sin (2 * Real.pi * (m * p) / n + φ) =
      comb_real n m * Real.sin φ := fun m => by
    have h := sum_cos_eq_comb hn m (φ - Real.pi / 2)
    simp only [← add_sub_assoc, Real.cos_sub_pi_div_two] at h
    exact h
  have ep : ∀ p : ℕ, 2 * Real.pi * (((c + k : ℤ) : ℝ) * p) / n + φ =
      (2 * Real.pi * (c * p) / n + φ) + 2 * Real.pi * (k * p) / n := fun p => by
    push_cast; ring
  have em : ∀ p : ℕ, 2 * Real.pi * (((c - k : ℤ) : ℝ) * p) / n + φ =
      (2 * Real.pi * (c * p) / n + φ) - 2 * Real.pi * (k * p) / n := fun p => by
    push_cast; ring
  constructor
  · rw [mul_add, mul_assoc, mul_assoc, mul_comm (Real.cos φ), mul_comm (Real.cos φ),
      ← sum_cos_eq_comb hn, ← sum_cos_eq_comb hn, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [ep, em, Real.cos_add _ (2 * Real.pi * (k * p) / n),
      Real.cos_sub _ (2 * Real.pi * (k * p) / n)]
    ring
  · rw [mul_sub, mul_assoc, mul_assoc, mul_comm (Real.sin φ), mul_comm (Real.sin φ),
      ← s, ← s, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [ep, em, Real.sin_add _ (2 * Real.pi * (k * p) / n),
      Real.sin_sub _ (2 * Real.pi * (k * p) / n)]
    ring

/-- The Hann window's smoothing of `comb_real`: `m` is `c + k` or `c - k`. -/
noncomputable def hannComb_real (n : ℕ) (m : ℤ) : ℝ :=
  comb_real n m / 2 - comb_real n (m - 1) / 4 - comb_real n (m + 1) / 4

theorem comb_real_add_self (n : ℕ) (m : ℤ) : comb_real n (m + n) = comb_real n m := by
  simp only [comb_real, dvd_add_self_right]

/-- The DFT of `A·cos(2πcp/n + φ)` times the periodic Hann window, at any bin. -/
theorem dft_real_hann_cos {n : ℕ} (hn : 0 < n) (c k : ℕ) (A φ : ℝ) :
    dft_real n (fun p => A * Real.cos (2 * Real.pi * (c * p) / n + φ) * hann_real n p) k =
      ((A / 2 * Real.cos φ * (hannComb_real n (c + k) + hannComb_real n (c - k)) : ℝ) : ℂ) -
      ((A / 2 * Real.sin φ * (hannComb_real n (c + k) - hannComb_real n (c - k)) : ℝ) : ℂ) *
        Complex.I := by
  rw [dft_real_hann hn (fun p => A * Real.cos (2 * Real.pi * (c * p) / n + φ))]
  simp only [dft_real_eq, sums_cos hn]
  have e1 : comb_real n (c + ((k + (n - 1) : ℕ) : ℤ)) = comb_real n (c + k - 1) := by
    rw [← comb_real_add_self n (c + k - 1)]; congr 1; push_cast [Nat.cast_sub hn]; ring
  have e2 : comb_real n (c - ((k + (n - 1) : ℕ) : ℤ)) = comb_real n (c - k + 1) := by
    rw [← comb_real_add_self n (c - ((k + (n - 1) : ℕ) : ℤ))]
    congr 1; push_cast [Nat.cast_sub hn]; ring
  have e3 : comb_real n (c + ((k + 1 : ℕ) : ℤ)) = comb_real n (c + k + 1) := by
    congr 1
  have e4 : comb_real n (c - ((k + 1 : ℕ) : ℤ)) = comb_real n (c - k - 1) := by
    congr 1; push_cast; ring
  rw [e1, e2, e3, e4]
  simp only [hannComb_real]
  push_cast
  ring

theorem comb_real_eq_zero {n : ℕ} {m : ℤ} (h0 : m ≠ 0) (h1 : -n < m) (h2 : m < n) :
    comb_real n m = 0 := by
  rw [comb_real, ite_eq_right]
  intro h
  exact h0 (Int.eq_zero_of_abs_lt_dvd h (abs_lt.mpr ⟨h1, h2⟩))

theorem comb_real_zero (n : ℕ) : comb_real n 0 = n := by simp [comb_real]

theorem comb_real_self (n : ℕ) : comb_real n n = n := by simp [comb_real]

/-! ## What the magnitudes read, with the Hann window -/

section
variable (bits : ℕ) (hb : 2 ≤ bits) (trig : ℕ → ℝ) (ht : ExactTable trig bits) (A : ℝ)
include hb ht

/-- **A sine at the center of a bin reads its amplitude**, in exact arithmetic: for every
`n = 2^bits` with `bits ≥ 2`, a table of exact cosines, the periodic Hann window and
`2 ≤ c ≤ n/2 - 2`, the magnitudes of `A·cos(2πci/n + φ)` are `|A|` at bin `c`, `|A|/2` at the bins
`c - 1` and `c + 1`, and 0 at every other bin `k ≤ n/2`. -/
theorem frameMag_real_sine (φ : ℝ) (c : ℕ) (h2 : 2 ≤ c) (hc : c + 2 ≤ 2 ^ bits / 2) (k : ℕ)
    (hk : k ≤ 2 ^ bits / 2) :
    frameMag_real trig bits (hann_real (2 ^ bits))
        (fun i => A * Real.cos (2 * Real.pi * (c * i) / 2 ^ bits + φ)) k =
      if k = c then |A| else if k + 1 = c ∨ k = c + 1 then |A| / 2 else 0 := by
  have hp : 0 < 2 ^ bits := by positivity
  have hr : (0 : ℝ) < 2 ^ bits := by positivity
  have key := dft_real_hann_cos hp c k A φ
  push_cast at key
  rw [frameMag_real_eq bits hb trig _ _ ht k hk, key]
  have hplus : hannComb_real (2 ^ bits) (c + k) = 0 := by
    rw [hannComb_real, comb_real_eq_zero (by omega) (by omega) (by omega),
      comb_real_eq_zero (by omega) (by omega) (by omega),
      comb_real_eq_zero (by omega) (by omega) (by omega)]
    ring
  have hnorm : ∀ a : ℝ, ‖((A : ℂ) / 2 * Complex.cos φ * (0 + (a : ℂ)) -
      A / 2 * Complex.sin φ * (0 - (a : ℂ)) * Complex.I)‖ = |A| / 2 * |a| := fun a => by
    rw [show (A : ℂ) / 2 * Complex.cos φ * (0 + (a : ℂ)) -
      A / 2 * Complex.sin φ * (0 - (a : ℂ)) * Complex.I =
      ((A / 2 * a : ℝ) : ℂ) * (Complex.cos φ + Complex.sin φ * Complex.I) by push_cast; ring,
      ← Complex.exp_mul_I, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_div, abs_two]
  rw [hplus, Complex.ofReal_zero, hnorm]
  rcases eq_or_ne k c with rfl | h0
  · have hm : hannComb_real (2 ^ bits) (k - k) = 2 ^ bits / 2 := by
      rw [hannComb_real, sub_self, comb_real_zero,
        comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega)]
      push_cast; ring
    rw [hm, ite_eq_left rfl, ite_eq_right (by omega),
      abs_of_pos (show (0 : ℝ) < 2 ^ bits / 2 by positivity)]
    field_simp
    norm_num
  rw [ite_eq_right h0]
  by_cases h1 : k + 1 = c ∨ k = c + 1
  · have hm : hannComb_real (2 ^ bits) (c - k) = -(2 ^ bits / 4) := by
      rw [hannComb_real, comb_real_eq_zero (m := c - k) (by omega) (by omega) (by omega)]
      rcases h1 with h1 | h1
      · rw [show (c : ℤ) - k - 1 = 0 by omega, comb_real_zero,
          comb_real_eq_zero (by omega) (by omega) (by omega)]
        push_cast; ring
      · rw [show (c : ℤ) - k + 1 = 0 by omega, comb_real_zero,
          comb_real_eq_zero (by omega) (by omega) (by omega)]
        push_cast; ring
    rw [hm, ite_eq_left h1, ite_eq_right (by omega), abs_neg,
      abs_of_pos (show (0 : ℝ) < 2 ^ bits / 4 by positivity)]
    field_simp
  · have hm : hannComb_real (2 ^ bits) (c - k) = 0 := by
      rw [hannComb_real, comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega)]
      ring
    rw [hm, ite_eq_right h1, abs_zero, mul_zero, zero_mul]

/-- **A constant reads its size at bins 0 and 1**, in exact arithmetic: for every `n = 2^bits` with
`bits ≥ 2`, a table of exact cosines and the periodic Hann window, the magnitudes of the constant
`A` are `|A|` at bins 0 and 1 and 0 at every other bin `k ≤ n/2`. -/
theorem frameMag_real_const (k : ℕ) (hk : k ≤ 2 ^ bits / 2) :
    frameMag_real trig bits (hann_real (2 ^ bits)) (fun _ => A) k = if k ≤ 1 then |A| else 0 := by
  have hp : 0 < 2 ^ bits := by positivity
  have hr : (0 : ℝ) < 2 ^ bits := by positivity
  have h4 : 2 ^ 2 ≤ 2 ^ bits := Nat.pow_le_pow_right (by norm_num) hb
  have key := dft_real_hann_cos hp 0 k A 0
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, add_zero, Real.cos_zero, mul_one,
    Real.sin_zero, Complex.ofReal_zero, sub_zero, zero_add, zero_sub] at key
  rw [frameMag_real_eq bits hb trig _ _ ht k hk, key, Complex.norm_real, Real.norm_eq_abs]
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | h
  · have hm : hannComb_real (2 ^ bits) 0 = 2 ^ bits / 2 := by
      rw [hannComb_real, comb_real_zero, comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega)]
      push_cast; ring
    rw [Nat.cast_zero, neg_zero, hm, ite_eq_left (Or.inl rfl), ite_eq_left (by omega),
      show A / 2 * ((2 : ℝ) ^ bits / 2 + 2 ^ bits / 2) = A * (2 ^ bits / 2) by ring, abs_mul,
      abs_of_pos (show (0 : ℝ) < 2 ^ bits / 2 by positivity)]
    field_simp
  · have hm : hannComb_real (2 ^ bits) (1 : ℕ) = -(2 ^ bits / 4) := by
      rw [hannComb_real, comb_real_eq_zero (by omega) (by omega) (by omega), Nat.cast_one,
        sub_self, comb_real_zero, comb_real_eq_zero (by omega) (by omega) (by omega)]
      push_cast; ring
    have hm' : hannComb_real (2 ^ bits) (-(1 : ℕ)) = -(2 ^ bits / 4) := by
      rw [hannComb_real, comb_real_eq_zero (by omega) (by omega) (by omega), Nat.cast_one,
        neg_add_cancel, comb_real_zero, comb_real_eq_zero (by omega) (by omega) (by omega)]
      push_cast; ring
    rw [hm, hm', ite_eq_right (by omega), ite_eq_left (by omega),
      show A / 2 * (-((2 : ℝ) ^ bits / 4) + -(2 ^ bits / 4)) = -(A * (2 ^ bits / 4)) by ring,
      abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ bits / 4 by positivity)]
    field_simp
  · have hm : hannComb_real (2 ^ bits) k = 0 := by
      rw [hannComb_real, comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega)]
      ring
    have hm' : hannComb_real (2 ^ bits) (-k) = 0 := by
      rw [hannComb_real, comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega)]
      ring
    rw [hm, hm', ite_eq_right (show ¬ k ≤ 1 by omega), add_zero, mul_zero, abs_zero, zero_mul]

/-- **The highest frequency reads its amplitude at bins `n/2 - 1` and `n/2`**, in exact arithmetic:
for every `n = 2^bits` with `bits ≥ 2`, a table of exact cosines and the periodic Hann window, the
magnitudes of `A·(-1)^i` are `|A|` at those two bins and 0 at every other bin `k ≤ n/2`. -/
theorem frameMag_real_alternating (k : ℕ) (hk : k ≤ 2 ^ bits / 2) :
    frameMag_real trig bits (hann_real (2 ^ bits)) (fun i => A * (-1) ^ i) k =
      if 2 ^ bits / 2 ≤ k + 1 then |A| else 0 := by
  have hp : 0 < 2 ^ bits := by positivity
  have hr : (0 : ℝ) < 2 ^ bits := by positivity
  have h4 : 2 ^ 2 ≤ 2 ^ bits := Nat.pow_le_pow_right (by norm_num) hb
  obtain ⟨h, hh⟩ : ∃ h, 2 ^ bits = 2 * h :=
    ⟨2 ^ (bits - 1), by rw [← pow_succ']; congr 1; omega⟩
  have hhr : (2 : ℝ) ^ bits = 2 * h := by exact_mod_cast hh
  have hh0 : (h : ℝ) ≠ 0 := by
    have : h ≠ 0 := by omega
    exact_mod_cast this
  have hd : 2 ^ bits / 2 = h := by omega
  rw [hd] at hk
  have hx : (fun i : ℕ => A * (-1) ^ i * hann_real (2 ^ bits) i) = fun p : ℕ =>
      A * Real.cos (2 * Real.pi * (h * p) / ((2 ^ bits : ℕ) : ℝ) + 0) * hann_real (2 ^ bits) p := by
    funext i
    rw [show 2 * Real.pi * (h * i) / ((2 ^ bits : ℕ) : ℝ) + 0 = i * Real.pi by
      push_cast; rw [hhr]; field_simp; ring, Real.cos_nat_mul_pi]
  have key := dft_real_hann_cos hp h k A 0
  simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, zero_mul, Complex.ofReal_zero,
    sub_zero] at key
  rw [frameMag_real_eq bits hb trig _ _ ht k (by omega), hx]
  simp only [add_zero] at key ⊢
  rw [key, Complex.norm_real, Real.norm_eq_abs, hd]
  rcases (by omega : k = h ∨ k + 1 = h ∨ k + 2 ≤ h) with rfl | hk1 | hk2
  · have hm : hannComb_real (2 ^ bits) (k + k) = 2 ^ bits / 2 := by
      rw [hannComb_real, show (k : ℤ) + k = (2 ^ bits : ℕ) by omega, comb_real_self,
        comb_real_eq_zero (by omega) (by omega) (by omega),
        add_comm, comb_real_add_self, comb_real_eq_zero (by omega) (by omega) (by omega)]
      push_cast; ring
    have hm' : hannComb_real (2 ^ bits) (k - k) = 2 ^ bits / 2 := by
      rw [hannComb_real, sub_self, comb_real_zero,
        comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega)]
      push_cast; ring
    rw [hm, hm', ite_eq_left (Or.inr rfl), ite_eq_left (by omega),
      show A / 2 * ((2 : ℝ) ^ bits / 2 + 2 ^ bits / 2) = A * (2 ^ bits / 2) by ring, abs_mul,
      abs_of_pos (show (0 : ℝ) < 2 ^ bits / 2 by positivity)]
    field_simp
  · have hm : hannComb_real (2 ^ bits) (h + k) = -(2 ^ bits / 4) := by
      rw [hannComb_real, comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega),
        show (h : ℤ) + k + 1 = (2 ^ bits : ℕ) by omega, comb_real_self]
      push_cast; ring
    have hm' : hannComb_real (2 ^ bits) (h - k) = -(2 ^ bits / 4) := by
      rw [hannComb_real, comb_real_eq_zero (by omega) (by omega) (by omega),
        show (h : ℤ) - k - 1 = 0 by omega, comb_real_zero,
        comb_real_eq_zero (by omega) (by omega) (by omega)]
      push_cast; ring
    rw [hm, hm', ite_eq_right (by omega), ite_eq_left (by omega),
      show A / 2 * (-((2 : ℝ) ^ bits / 4) + -(2 ^ bits / 4)) = -(A * (2 ^ bits / 4)) by ring,
      abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ bits / 4 by positivity)]
    field_simp
  · have hm : hannComb_real (2 ^ bits) (h + k) = 0 := by
      rw [hannComb_real, comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega)]
      ring
    have hm' : hannComb_real (2 ^ bits) (h - k) = 0 := by
      rw [hannComb_real, comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega),
        comb_real_eq_zero (by omega) (by omega) (by omega)]
      ring
    rw [hm, hm', ite_eq_right (show ¬ h ≤ k + 1 by omega), add_zero, mul_zero, abs_zero, zero_mul]

end

end conjure_dsp_lib.stft

end
