module

public import ConjureDSPLib.FftReal.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# The real FFT in exact arithmetic

The passes of `Basic.lean` on real numbers, with `q = √2/2` and a table holding the exact cosines,
for every size `n = 2^bits`:

1. `forward_real_eq_dft`: the forward transform is the discrete Fourier transform, in the layout
   `f[k] = Re X[k]` for `k ≤ n/2`, `f[n/2 + k] = -Im X[k]` for `1 ≤ k < n/2`.
2. `inverse_real_forward`: the inverse of the forward transform of `x` is `n·x`; so the inverse of
   the DFT of `x` in that layout is `n·x` (`inverse_real_dft`).
3. `forward_real_inverse`: the forward transform of the inverse of any `f` is `n·f`.
-/

@[expose] public section

open Finset

namespace conjure_dsp_lib.fft_real

/-- The discrete Fourier transform of `x 0, …, x (n - 1)`:
`X[k] = Σ_{p < n} x[p]·e^(-j2πkp/n)`. -/
noncomputable def dft (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℂ :=
  ∑ p ∈ range n, (x p : ℂ) * Complex.exp (-(2 * Real.pi * (k * p) / n * Complex.I))

/-- FFTReal's layout of the DFT of `n` real samples in `n` real numbers: `Re X[k]` at `k ≤ n/2`,
and `-Im X[k]` at `n/2 + k` for `k ≥ 1`. -/
noncomputable def dftLayout (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k ≤ n / 2 then (dft n x k).re else -(dft n x (k - n / 2)).im

/-- The first entries of `trig` are the exact cosine table for size `2^bits`: for each level
`l = 3, …, bits - 1`, `cos(i·π/2^l)` at `2^(l-1) - 4 + i`, for `i < 2^(l-1)`. -/
def ExactTable (trig : ℕ → ℝ) (bits : ℕ) : Prop :=
  ∀ l i, 3 ≤ l → l < bits → i < 2 ^ (l - 1) →
    trig (2 ^ (l - 1) - 4 + i) = Real.cos (i * Real.pi / 2 ^ l)

theorem ExactTable.level_eq {trig : ℕ → ℝ} {bits : ℕ} (ht : ExactTable trig bits) {j i : ℕ}
    (hj : j + 3 < bits) (hi : i < 2 ^ (j + 2)) :
    level trig (2 ^ (j + 2)) i = Real.cos (i * Real.pi / 2 ^ (j + 3)) :=
  ht (j + 3) i (by omega) hj hi

/-! ## Cosine and sine sums -/

/-- `Σ_{p < n} x[p]·cos(2πkp/n)`, the real part of `X[k]`. -/
noncomputable def cosSum (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ range n, x p * Real.cos (2 * Real.pi * (k * p) / n)

/-- `Σ_{p < n} x[p]·sin(2πkp/n)`, minus the imaginary part of `X[k]`. -/
noncomputable def sinSum (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ p ∈ range n, x p * Real.sin (2 * Real.pi * (k * p) / n)

theorem dft_term (n : ℕ) (a : ℝ) (k p : ℕ) :
    (a : ℂ) * Complex.exp (-(2 * Real.pi * (k * p) / n * Complex.I)) =
      ((a * Real.cos (2 * Real.pi * (k * p) / n) : ℝ) : ℂ)
        + ((-(a * Real.sin (2 * Real.pi * (k * p) / n)) : ℝ) : ℂ) * Complex.I := by
  rw [show -(2 * (Real.pi : ℂ) * (k * p) / n * Complex.I) =
    ((-(2 * Real.pi * (k * p) / n) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem dft_re (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : (dft n x k).re = cosSum n x k := by
  rw [dft, Complex.re_sum, cosSum]
  refine sum_congr rfl fun p _ => ?_
  rw [dft_term]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    add_zero]

theorem dft_im (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : -(dft n x k).im = sinSum n x k := by
  rw [dft, Complex.im_sum, sinSum, ← sum_neg_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [dft_term]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    zero_add, neg_neg]

theorem dftLayout_eq (n : ℕ) (x : ℕ → ℝ) (k : ℕ) :
    dftLayout n x k = if k ≤ n / 2 then cosSum n x k else sinSum n x (k - n / 2) := by
  rw [dftLayout, dft_re, dft_im]

/-- Splitting a sum of `2m` terms into its even and odd ones. -/
theorem sum_range_two_mul' (m : ℕ) (g : ℕ → ℝ) :
    ∑ p ∈ range (2 * m), g p = ∑ q ∈ range m, g (2 * q) + ∑ q ∈ range m, g (2 * q + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

/-- The cosine sum of `2m` samples from the sums of the even and of the odd ones. -/
theorem cosSum_two_mul {m : ℕ} (hm : 0 < m) (x : ℕ → ℝ) (k : ℕ) :
    cosSum (2 * m) x k = cosSum m (fun q => x (2 * q)) k
      + (cosSum m (fun q => x (2 * q + 1)) k * Real.cos (k * Real.pi / m)
        - sinSum m (fun q => x (2 * q + 1)) k * Real.sin (k * Real.pi / m)) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [cosSum, sinSum]
  rw [sum_range_two_mul', sum_mul, sum_mul, ← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun q _ => ?_
    congr 2
    push_cast
    field_simp
  · refine sum_congr rfl fun q _ => ?_
    rw [show 2 * Real.pi * ((k : ℝ) * ((2 * q + 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ)
      = 2 * Real.pi * (k * q) / m + k * Real.pi / m by push_cast; field_simp, Real.cos_add]
    ring

/-- The sine sum of `2m` samples from the sums of the even and of the odd ones. -/
theorem sinSum_two_mul {m : ℕ} (hm : 0 < m) (x : ℕ → ℝ) (k : ℕ) :
    sinSum (2 * m) x k = sinSum m (fun q => x (2 * q)) k
      + (cosSum m (fun q => x (2 * q + 1)) k * Real.sin (k * Real.pi / m)
        + sinSum m (fun q => x (2 * q + 1)) k * Real.cos (k * Real.pi / m)) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [cosSum, sinSum]
  rw [sum_range_two_mul', sum_mul, sum_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun q _ => ?_
    congr 2
    push_cast
    field_simp
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    rw [show 2 * Real.pi * ((k : ℝ) * ((2 * q + 1 : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ)
      = 2 * Real.pi * (k * q) / m + k * Real.pi / m by push_cast; field_simp, Real.sin_add]
    ring

theorem angle_reflect {m k p : ℕ} (hm : 0 < m) (hk : k ≤ m) :
    2 * Real.pi * (((m - k : ℕ) : ℝ) * p) / m = p * (2 * Real.pi) - 2 * Real.pi * (k * p) / m := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_sub hk]
  field_simp

theorem cosSum_reflect {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) (x : ℕ → ℝ) :
    cosSum m x (m - k) = cosSum m x k :=
  sum_congr rfl fun p _ => by rw [angle_reflect hm hk, Real.cos_nat_mul_two_pi_sub]

theorem sinSum_reflect {m k : ℕ} (hm : 0 < m) (hk : k ≤ m) (x : ℕ → ℝ) :
    sinSum m x (m - k) = -sinSum m x k := by
  rw [sinSum, sinSum, ← sum_neg_distrib]
  exact sum_congr rfl fun p _ => by rw [angle_reflect hm hk, Real.sin_nat_mul_two_pi_sub]; ring

theorem sinSum_zero (m : ℕ) (x : ℕ → ℝ) : sinSum m x 0 = 0 := by
  simp [sinSum]

theorem sinSum_half {h : ℕ} (hh : 0 < h) (x : ℕ → ℝ) : sinSum (2 * h) x h = 0 := by
  have := sinSum_reflect (m := 2 * h) (k := h) (by omega) (by omega) x
  rw [show 2 * h - h = h by omega] at this
  linarith

/-! ## One block of a pass -/

/-- One block of a forward pass turns the DFT layouts of the even and odd samples into the DFT
layout of all of them. -/
theorem directBlock_dft {h : ℕ} (hh : 0 < h) (t s x : ℕ → ℝ)
    (ht : ∀ i, 0 < i → i < h → t i = Real.cos (i * Real.pi / (2 * h)))
    (he : ∀ r < 2 * h, s r = dftLayout (2 * h) (fun q => x (2 * q)) r)
    (ho : ∀ r < 2 * h, s (2 * h + r) = dftLayout (2 * h) (fun q => x (2 * q + 1)) r) :
    ∀ r < 4 * h, directBlock t h s r = dftLayout (4 * h) x r := by
  have hh' : (h : ℝ) ≠ 0 := by positivity
  have h0 : 0 < 2 * h := by omega
  have hdiv : 2 * h / 2 = h := by omega
  have hdiv4 : 4 * h / 2 = 2 * h := by omega
  have cE : ∀ k ≤ h, k < 2 * h → s k = cosSum (2 * h) (fun q => x (2 * q)) k := fun k hk hk2 => by
    rw [he k hk2, dftLayout_eq, hdiv, ite_eq_left hk]
  have sE : ∀ i, 0 < i → i < h → s (h + i) = sinSum (2 * h) (fun q => x (2 * q)) i :=
    fun i hi hi2 => by
      rw [he _ (by omega), dftLayout_eq, hdiv, ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have cO : ∀ k ≤ h, s (2 * h + k) = cosSum (2 * h) (fun q => x (2 * q + 1)) k := fun k hk => by
    rw [ho k (by omega), dftLayout_eq, hdiv, ite_eq_left hk]
  have sO : ∀ i, 0 < i → i < h → s (3 * h + i) = sinSum (2 * h) (fun q => x (2 * q + 1)) i :=
    fun i hi hi2 => by
      rw [show 3 * h + i = 2 * h + (h + i) by ring, ho _ (by omega), dftLayout_eq, hdiv,
        ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have hsin : ∀ i, 0 < i → i < h → t (h - i) = Real.sin (i * Real.pi / (2 * h)) :=
    fun i hi hi2 => by
      rw [ht _ (by omega) (by omega), Nat.cast_sub hi2.le, ← Real.cos_pi_div_two_sub]
      congr 1
      field_simp
  have C2 := cosSum_two_mul h0 x
  have S2 := sinSum_two_mul h0 x
  rw [show 2 * (2 * h) = 4 * h by ring] at C2 S2
  push_cast at C2 S2
  -- The twiddle factors at the reflected frequency.
  have ang : ∀ i ≤ 2 * h, ((2 * h - i : ℕ) : ℝ) * Real.pi / (2 * h)
      = Real.pi - i * Real.pi / (2 * h) := fun i hi => by
    rw [Nat.cast_sub hi]; push_cast; field_simp
  intro r hr
  rw [dftLayout_eq, hdiv4]
  unfold directBlock
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 <;> try omega
  · subst h1
    have := cO 0 (by omega)
    rw [Nat.add_zero] at this
    rw [C2, cE 0 (by omega) (by omega), this]
    simp
  · have hr0 : 0 < r := by omega
    rw [C2, cE r (by omega) (by omega), cO r (by omega), sO r hr0 h3, ht r hr0 h3, hsin r hr0 h3]
  · subst h5
    rw [C2, cE r le_rfl (by omega), sinSum_half hh,
      show (r : ℝ) * Real.pi / (2 * r) = Real.pi / 2 by field_simp, Real.cos_pi_div_two]
    ring
  · obtain ⟨i, rfl⟩ : ∃ i, r = 2 * h - i := ⟨2 * h - r, by omega⟩
    have hi : 0 < i := by omega
    have hi2 : i < h := by omega
    rw [show 2 * h - (2 * h - i) = i by omega, C2, cosSum_reflect h0 (by omega),
      cosSum_reflect h0 (by omega), sinSum_reflect h0 (by omega), ang i (by omega),
      Real.cos_pi_sub, Real.sin_pi_sub, cE i (by omega) (by omega), cO i (by omega), sO i hi hi2,
      ht i hi hi2, hsin i hi hi2]
    ring
  · subst h9
    have := cO 0 (by omega)
    rw [Nat.add_zero] at this
    have e := cosSum_reflect h0 (Nat.zero_le _) (fun q => x (2 * q))
    have e' := cosSum_reflect h0 (Nat.zero_le _) (fun q => x (2 * q + 1))
    have e'' := sinSum_reflect h0 (Nat.zero_le _) (fun q => x (2 * q + 1))
    rw [Nat.sub_zero] at e e' e''
    have a := ang 0 (by omega)
    rw [Nat.sub_zero] at a
    rw [C2, a, e, e', e'', sinSum_zero, cE 0 (by omega) (by omega), this]
    simp
    ring
  · obtain ⟨i, rfl⟩ : ∃ i, r = 2 * h + i := ⟨r - 2 * h, by omega⟩
    have hi : 0 < i := by omega
    have hi2 : i < h := by omega
    rw [Nat.add_sub_cancel_left, S2, cO i (by omega), sO i hi hi2, sE i hi hi2, ht i hi hi2,
      hsin i hi hi2]
    ring
  · subst h13
    have := cO h le_rfl
    rw [show 2 * h + h = 3 * h by ring] at this
    rw [show 3 * h - 2 * h = h by omega, S2, sinSum_half hh, sinSum_half hh, this,
      show (h : ℝ) * Real.pi / (2 * h) = Real.pi / 2 by field_simp, Real.sin_pi_div_two]
    ring
  · obtain ⟨i, rfl⟩ : ∃ i, r = 4 * h - i := ⟨4 * h - r, by omega⟩
    have hi : 0 < i := by omega
    have hi2 : i < h := by omega
    rw [show 4 * h - (4 * h - i) = i by omega, show 4 * h - i - 2 * h = 2 * h - i by omega, S2,
      cosSum_reflect h0 (by omega), sinSum_reflect h0 (by omega), sinSum_reflect h0 (by omega),
      ang i (by omega), Real.cos_pi_sub, Real.sin_pi_sub, cO i (by omega), sO i hi hi2,
      sE i hi hi2, ht i hi hi2, hsin i hi hi2]
    ring

/-! ## The forward transform -/

/-- The samples whose DFT block `c` of size `2^p` holds after pass `p`: every `2^m`-th sample of
`x` from sample `rev m c`, with `m = bits - p`. -/
def subSeq (x : ℕ → ℝ) (m c q : ℕ) : ℝ := x (rev m c + q * 2 ^ m)

theorem subSeq_even (x : ℕ → ℝ) (m c : ℕ) :
    (fun q => subSeq x m c (2 * q)) = subSeq x (m + 1) (2 * c) := by
  funext q
  rw [subSeq, subSeq, rev, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos]
  congr 1
  ring

theorem subSeq_odd (x : ℕ → ℝ) (m c : ℕ) :
    (fun q => subSeq x m c (2 * q + 1)) = subSeq x (m + 1) (2 * c + 1) := by
  funext q
  rw [subSeq, subSeq, rev, show (2 * c + 1) % 2 = 1 by omega, show (2 * c + 1) / 2 = c by omega]
  congr 1
  ring

/-- One forward pass, block by block: DFTs of size `2h` become DFTs of size `4h`. -/
theorem directPass_dft {h m n : ℕ} (hh : 0 < h) (hn : 4 * h ∣ n) (t s x : ℕ → ℝ)
    (ht : ∀ i, 0 < i → i < h → t i = Real.cos (i * Real.pi / (2 * h)))
    (hs : ∀ k < n, s k = dftLayout (2 * h) (subSeq x (m + 1) (k / (2 * h))) (k % (2 * h))) :
    ∀ k < n, blocks (4 * h) (directBlock t h) s k =
      dftLayout (4 * h) (subSeq x m (k / (4 * h))) (k % (4 * h)) := by
  intro k hk
  have h2 : 0 < 2 * h := by omega
  refine directBlock_dft hh t _ _ ht (fun r hr => ?_) (fun r hr => ?_) _
    (Nat.mod_lt _ (by omega))
  · rw [subSeq_even, hs _ (block_lt hn hk (by omega)),
      show 4 * h * (k / (4 * h)) + r = r + 2 * h * (2 * (k / (4 * h))) by ring,
      Nat.add_mul_div_left _ _ h2, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hr, zero_add,
      Nat.mod_eq_of_lt hr]
  · rw [subSeq_odd, hs _ (block_lt hn hk (by omega)),
      show 4 * h * (k / (4 * h)) + (2 * h + r) = r + 2 * h * (2 * (k / (4 * h)) + 1) by ring,
      Nat.add_mul_div_left _ _ h2, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hr, zero_add,
      Nat.mod_eq_of_lt hr]

theorem direct4_dft (x : ℕ → ℝ) :
    ∀ r < 4, direct4 (x 0) (x 2) (x 1) (x 3) r = dftLayout 4 x r := by
  have h32 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi]; simp
  have s32 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi]; simp
  have c3 : Real.cos (3 * Real.pi) = -1 := by
    rw [show 3 * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  intro r hr
  rw [dftLayout_eq]
  interval_cases r <;> simp [direct4, cosSum, sinSum, sum_range_succ]
  · ring
  · rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, show 2 * Real.pi * 2 / 4 = Real.pi by ring,
      show 2 * Real.pi * 3 / 4 = 3 * Real.pi / 2 by ring, h32]
    simp
    ring
  · rw [show 2 * Real.pi * 2 / 4 = Real.pi by ring,
      show 2 * Real.pi * (2 * 2) / 4 = 2 * Real.pi by ring,
      show 2 * Real.pi * (2 * 3) / 4 = 3 * Real.pi by ring, c3]
    simp
    ring
  · rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, show 2 * Real.pi * 2 / 4 = Real.pi by ring,
      show 2 * Real.pi * 3 / 4 = 3 * Real.pi / 2 by ring, s32]
    simp
    ring

/-- Passes 1 and 2 give the DFTs of size 4. -/
theorem directPass12_dft (m : ℕ) (x : ℕ → ℝ) (k : ℕ) :
    directPass12 (m + 2) x k = dftLayout 4 (subSeq x m (k / 4)) (k % 4) := by
  rw [← direct4_dft _ _ (Nat.mod_lt k (by norm_num))]
  have e : ∀ i < 4, rev (m + 2) (4 * (k / 4) + i) =
      rev m (k / 4) + (i % 2 * 2 + i / 2) * 2 ^ m := by
    intro i hi
    rw [rev, rev, show (4 * (k / 4) + i) % 2 = i % 2 by omega,
      show (4 * (k / 4) + i) / 2 % 2 = i / 2 by omega,
      show (4 * (k / 4) + i) / 2 / 2 = k / 4 by omega]
    ring
  simp only [directPass12, blocks, subSeq]
  rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num)]

/-- On real numbers, pass 3 is the later passes' block with `h = 2` and `cos(π/4) = q`. -/
theorem direct8_eq (q : ℝ) (s : ℕ → ℝ) :
    ∀ r < 8, direct8 q s r = directBlock (fun _ => q) 2 s r := by
  intro r hr
  interval_cases r <;> simp [direct8, directBlock] <;> ring

/-- The forward passes give the DFTs of size `2^(j+3)`. -/
theorem directPasses_dft {b : ℕ} (trig x : ℕ → ℝ) (ht : ExactTable trig (b + 3)) (j : ℕ)
    (hj : j ≤ b) : ∀ k < 2 ^ (b + 3), directPasses (√2 / 2) trig (b + 3) x j k =
      dftLayout (2 ^ (j + 3)) (subSeq x (b - j) (k / 2 ^ (j + 3))) (k % 2 ^ (j + 3)) := by
  induction j with
  | zero =>
    intro k hk
    have h := directPass_dft (h := 2) (m := b) (n := 2 ^ (b + 3)) two_pos
      ⟨2 ^ b, by ring⟩ (fun _ => √2 / 2) (directPass12 (b + 3) x) x
      (fun i hi hi2 => by
        obtain rfl : i = 1 := by omega
        rw [← Real.cos_pi_div_four]; congr 1; push_cast; ring)
      (fun k _ => directPass12_dft (b + 1) x k) k hk
    rw [directPasses, blocks, direct8_eq _ _ _ (Nat.mod_lt _ (by norm_num))]
    exact h
  | succ j ih =>
    intro k hk
    have e4 : 4 * 2 ^ (j + 2) = 2 ^ (j + 1 + 3) := by ring
    have e2 : 2 * 2 ^ (j + 2) = 2 ^ (j + 3) := by ring
    have h := directPass_dft (h := 2 ^ (j + 2)) (m := b - (j + 1)) (n := 2 ^ (b + 3))
      (by positivity) (by rw [e4]; exact pow_dvd_pow 2 (by omega)) (level trig (2 ^ (j + 2)))
      (directPasses (√2 / 2) trig (b + 3) x j) x
      (fun i _ hi2 => by
        rw [ht.level_eq (by omega) hi2]
        congr 2
        norm_cast
        rw [e2])
      (by rw [e2, show b - (j + 1) + 1 = b - j by omega]; exact ih (by omega)) k hk
    rw [e4] at h
    rw [directPasses, e4]
    exact h

/-- **The forward transform is the DFT**, in exact arithmetic: for every size `n = 2^bits`, with
`q = √2/2` and a table of exact cosines, output `k < n` is `Re X[k]` for `k ≤ n/2` and
`-Im X[k - n/2]` for `k > n/2`. -/
theorem forward_real_eq_dft (bits : ℕ) (trig x : ℕ → ℝ) (ht : ExactTable trig bits) :
    ∀ k < 2 ^ bits, forward (√2 / 2) trig bits x k = dftLayout (2 ^ bits) x k := by
  intro k hk
  match bits, ht with
  | 0, _ =>
    obtain rfl : k = 0 := by simpa using hk
    simp [forward, dftLayout_eq, cosSum]
  | 1, _ =>
    have hk : k < 2 := by simpa using hk
    rw [dftLayout_eq]
    interval_cases k <;> simp [forward, cosSum, sum_range_succ]
    ring
  | 2, _ => exact direct4_dft x k hk
  | b + 3, ht =>
    rw [forward, directPasses_dft trig x ht b le_rfl k hk, Nat.sub_self, Nat.div_eq_of_lt hk,
      Nat.mod_eq_of_lt hk]
    congr 1
    funext q
    simp [subSeq, rev]

/-! ## The inverse transform -/

section Inverse

variable {t : ℕ → ℝ} {h : ℕ} (ht : ∀ i, 0 < i → i < h → t i ^ 2 + t (h - i) ^ 2 = 1)
include ht

/-- One block of an inverse pass undoes one block of the forward pass, but for a factor 2. -/
theorem inverseBlock_directBlock (s : ℕ → ℝ) :
    ∀ r < 4 * h, inverseBlock 2 t h (directBlock t h s) r = 2 * s r := by
  intro r hr
  have d0 : directBlock t h s 0 = s 0 + s (2 * h) := by simp [directBlock]
  have dh : 0 < h → directBlock t h s h = s h := fun _ => by
    unfold directBlock; split_ifs <;> first | omega | rfl
  have d2 : 0 < h → directBlock t h s (2 * h) = s 0 - s (2 * h) := fun _ => by
    unfold directBlock; split_ifs <;> first | omega | rfl
  have d3 : 0 < h → directBlock t h s (3 * h) = s (3 * h) := fun _ => by
    unfold directBlock; split_ifs <;> first | omega | rfl
  have dA : ∀ i, 0 < i → i < h → directBlock t h s i =
      s i + (s (2 * h + i) * t i - s (3 * h + i) * t (h - i)) := fun i _ _ => by
    unfold directBlock; split_ifs <;> first | omega | rfl
  have dB : ∀ i, 0 < i → i < h → directBlock t h s (2 * h - i) =
      s i - (s (2 * h + i) * t i - s (3 * h + i) * t (h - i)) := fun i _ _ => by
    unfold directBlock
    rw [show 2 * h - (2 * h - i) = i by omega]
    split_ifs <;> first | omega | rfl
  have dC : ∀ i, 0 < i → i < h → directBlock t h s (2 * h + i) =
      (s (2 * h + i) * t (h - i) + s (3 * h + i) * t i) + s (h + i) := fun i _ _ => by
    unfold directBlock
    rw [show 2 * h + i - 2 * h = i by omega]
    split_ifs <;> first | omega | rfl
  have dD : ∀ i, 0 < i → i < h → directBlock t h s (4 * h - i) =
      (s (2 * h + i) * t (h - i) + s (3 * h + i) * t i) - s (h + i) := fun i _ _ => by
    unfold directBlock
    rw [show 4 * h - (4 * h - i) = i by omega]
    split_ifs <;> first | omega | rfl
  unfold inverseBlock
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · rw [d0, d2 (by omega), h1]; ring
  · rw [dA r (by omega) h2, dB r (by omega) h2]; ring
  · rw [dh (by omega), h3]; ring
  · obtain ⟨i, rfl⟩ : ∃ i, r = h + i := ⟨r - h, by omega⟩
    rw [Nat.add_sub_cancel_left, dC i (by omega) (by omega), dD i (by omega) (by omega)]
    ring
  · rw [d0, d2 (by omega), h5]; ring
  · obtain ⟨i, rfl⟩ : ∃ i, r = 2 * h + i := ⟨r - 2 * h, by omega⟩
    rw [Nat.add_sub_cancel_left, dA i (by omega) (by omega), dB i (by omega) (by omega),
      dC i (by omega) (by omega), dD i (by omega) (by omega)]
    linear_combination 2 * s (2 * h + i) * ht i (by omega) (by omega)
  · rw [d3 (by omega), h7]; ring
  · obtain ⟨i, rfl⟩ : ∃ i, r = 3 * h + i := ⟨r - 3 * h, by omega⟩
    rw [Nat.add_sub_cancel_left, dA i (by omega) (by omega), dB i (by omega) (by omega),
      dC i (by omega) (by omega), dD i (by omega) (by omega)]
    linear_combination 2 * s (3 * h + i) * ht i (by omega) (by omega)

/-- One block of a forward pass undoes one block of the inverse pass, but for a factor 2. -/
theorem directBlock_inverseBlock (s : ℕ → ℝ) :
    ∀ r < 4 * h, directBlock t h (inverseBlock 2 t h s) r = 2 * s r := by
  intro r hr
  have d0 : inverseBlock 2 t h s 0 = s 0 + s (2 * h) := by simp [inverseBlock]
  have dh : 0 < h → inverseBlock 2 t h s h = s h * 2 := fun _ => by
    unfold inverseBlock; split_ifs <;> first | omega | rfl
  have d2 : 0 < h → inverseBlock 2 t h s (2 * h) = s 0 - s (2 * h) := fun _ => by
    unfold inverseBlock; split_ifs <;> first | omega | rfl
  have d3 : 0 < h → inverseBlock 2 t h s (3 * h) = s (3 * h) * 2 := fun _ => by
    unfold inverseBlock; split_ifs <;> first | omega | rfl
  have dA : ∀ i, 0 < i → i < h → inverseBlock 2 t h s i = s i + s (2 * h - i) := fun i _ _ => by
    unfold inverseBlock; split_ifs <;> first | omega | rfl
  have dB : ∀ i, 0 < i → i < h → inverseBlock 2 t h s (h + i) =
      s (2 * h + i) - s (4 * h - i) := fun i _ _ => by
    unfold inverseBlock
    rw [show h + i - h = i by omega]
    split_ifs <;> first | omega | rfl
  have dC : ∀ i, 0 < i → i < h → inverseBlock 2 t h s (2 * h + i) =
      (s i - s (2 * h - i)) * t i + (s (2 * h + i) + s (4 * h - i)) * t (h - i) := fun i _ _ => by
    unfold inverseBlock
    rw [show 2 * h + i - 2 * h = i by omega]
    split_ifs <;> first | omega | rfl
  have dD : ∀ i, 0 < i → i < h → inverseBlock 2 t h s (3 * h + i) =
      (s (2 * h + i) + s (4 * h - i)) * t i - (s i - s (2 * h - i)) * t (h - i) := fun i _ _ => by
    unfold inverseBlock
    rw [show 3 * h + i - 3 * h = i by omega]
    split_ifs <;> first | omega | rfl
  unfold directBlock
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · rw [d0, d2 (by omega), h1]; ring
  · rw [dA r (by omega) h2, dC r (by omega) h2, dD r (by omega) h2]
    linear_combination (s r - s (2 * h - r)) * ht r (by omega) (by omega)
  · rw [dh (by omega), h3]; ring
  · obtain ⟨i, rfl⟩ : ∃ i, r = 2 * h - i := ⟨2 * h - r, by omega⟩
    rw [show 2 * h - (2 * h - i) = i by omega, dA i (by omega) (by omega),
      dC i (by omega) (by omega), dD i (by omega) (by omega)]
    linear_combination -(s i - s (2 * h - i)) * ht i (by omega) (by omega)
  · rw [d0, d2 (by omega), h5]; ring
  · obtain ⟨i, rfl⟩ : ∃ i, r = 2 * h + i := ⟨r - 2 * h, by omega⟩
    rw [Nat.add_sub_cancel_left, dB i (by omega) (by omega), dC i (by omega) (by omega),
      dD i (by omega) (by omega)]
    linear_combination (s (2 * h + i) + s (4 * h - i)) * ht i (by omega) (by omega)
  · rw [d3 (by omega), h7]; ring
  · obtain ⟨i, rfl⟩ : ∃ i, r = 4 * h - i := ⟨4 * h - r, by omega⟩
    rw [show 4 * h - (4 * h - i) = i by omega, dB i (by omega) (by omega),
      dC i (by omega) (by omega), dD i (by omega) (by omega)]
    linear_combination (s (2 * h + i) + s (4 * h - i)) * ht i (by omega) (by omega)

end Inverse

theorem directBlock_smul (t : ℕ → ℝ) (h : ℕ) (a : ℝ) (s : ℕ → ℝ) (r : ℕ) :
    directBlock t h (fun k => a * s k) r = a * directBlock t h s r := by
  unfold directBlock; split_ifs <;> ring

theorem inverseBlock_smul (t : ℕ → ℝ) (h : ℕ) (a : ℝ) (s : ℕ → ℝ) (r : ℕ) :
    inverseBlock 2 t h (fun k => a * s k) r = a * inverseBlock 2 t h s r := by
  unfold inverseBlock; split_ifs <;> ring

/-- Two block passes in a row, the first scaled by `a`: when `A` undoes `B` on a block but for a
factor `c`, and each is linear, they give `a·c` times the input. -/
theorem blocks_blocks {m : ℕ} (hm : 0 < m) (A B : (ℕ → ℝ) → ℕ → ℝ) (a c : ℝ)
    (hA : ∀ s s' : ℕ → ℝ, (∀ r < m, s r = s' r) → ∀ r < m, A s r = A s' r)
    (hsm : ∀ s r, A (fun k => a * s k) r = a * A s r)
    (hAB : ∀ s, ∀ r < m, A (B s) r = c * s r) (s : ℕ → ℝ) (k : ℕ) :
    blocks m A (fun k => a * blocks m B s k) k = a * c * s k := by
  have hk := Nat.mod_lt k hm
  rw [blocks, hsm, hA _ (B fun r => s (m * (k / m) + r)) (fun r hr => ?_) _ hk, hAB _ _ hk,
    Nat.div_add_mod, mul_assoc]
  rw [blocks, Nat.mul_add_div hm, Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr]

/-- The two factors `c`, `s` of each butterfly are a cosine and a sine of one angle. -/
theorem level_sq_add_sq {trig : ℕ → ℝ} {b : ℕ} (ht : ExactTable trig (b + 3)) {j : ℕ}
    (hj : j < b) (i : ℕ) (hi : 0 < i) (hi2 : i < 2 ^ (j + 2)) :
    level trig (2 ^ (j + 2)) i ^ 2 + level trig (2 ^ (j + 2)) (2 ^ (j + 2) - i) ^ 2 = 1 := by
  rw [ht.level_eq (by omega) hi2, ht.level_eq (by omega) (by omega),
    Nat.cast_sub hi2.le,
    show (((2 ^ (j + 2) : ℕ) : ℝ) - i) * Real.pi / 2 ^ (j + 3)
      = Real.pi / 2 - i * Real.pi / 2 ^ (j + 3) by push_cast; field_simp; ring,
    Real.cos_pi_div_two_sub]
  exact Real.cos_sq_add_sin_sq _

theorem sqrt_two_div_two_sq : (√2 / 2) ^ 2 + (√2 / 2) ^ 2 = (1 : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem inverse8_eq (q : ℝ) (s : ℕ → ℝ) :
    ∀ r < 8, inverse8 q 2 s r = inverseBlock 2 (fun _ => q) 2 s r := by
  intro r hr
  interval_cases r <;> simp [inverse8, inverseBlock] <;> ring

theorem inverse8_direct8 (s : ℕ → ℝ) :
    ∀ r < 8, inverse8 (√2 / 2) 2 (direct8 (√2 / 2) s) r = 2 * s r := by
  intro r hr
  rw [inverse8_eq _ _ r hr, inverseBlock_congr 2 _ 2 _ _ (direct8_eq _ s) r hr]
  exact inverseBlock_directBlock (fun _ _ _ => sqrt_two_div_two_sq) s r hr

theorem direct8_inverse8 (s : ℕ → ℝ) :
    ∀ r < 8, direct8 (√2 / 2) (inverse8 (√2 / 2) 2 s) r = 2 * s r := by
  intro r hr
  rw [direct8_eq _ _ r hr, directBlock_congr _ 2 _ _ (inverse8_eq _ s) r hr]
  exact directBlock_inverseBlock (fun _ _ _ => sqrt_two_div_two_sq) s r hr

theorem direct8_smul (q a : ℝ) (s : ℕ → ℝ) (r : ℕ) :
    direct8 q (fun k => a * s k) r = a * direct8 q s r := by
  unfold direct8; split <;> ring

theorem inverse8_smul (q a : ℝ) (s : ℕ → ℝ) (r : ℕ) :
    inverse8 q 2 (fun k => a * s k) r = a * inverse8 q 2 s r := by
  unfold inverse8; split <;> ring

/-- The inverse passes undo the forward passes one by one, from the last. -/
theorem inversePasses_directPasses {b : ℕ} {trig : ℕ → ℝ} (ht : ExactTable trig (b + 3))
    (x : ℕ → ℝ) (j : ℕ) (hj : j ≤ b) :
    inversePasses 2 trig b (directPasses (√2 / 2) trig (b + 3) x b) j =
      fun k => 2 ^ j * directPasses (√2 / 2) trig (b + 3) x (b - j) k := by
  induction j with
  | zero => funext k; simp [inversePasses]
  | succ j ih =>
    funext k
    obtain ⟨i, hi⟩ : ∃ i, b - j = i + 1 := ⟨b - j - 1, by omega⟩
    rw [inversePasses, ih (by omega), show b - (j + 1) = i by omega, hi,
      show b + 1 - j = i + 2 by omega]
    simp only [directPasses]
    rw [blocks_blocks (by positivity) _ _ _ 2 (inverseBlock_congr 2 _ _) (inverseBlock_smul _ _ _)
      (inverseBlock_directBlock (level_sq_add_sq ht (by omega))), pow_succ]

/-- The forward passes undo the inverse passes one by one, from the last. -/
theorem directPasses_inversePasses {b : ℕ} {trig : ℕ → ℝ} (ht : ExactTable trig (b + 3))
    (x f : ℕ → ℝ) (a : ℝ)
    (h0 : ∀ k < 2 ^ (b + 3), directPasses (√2 / 2) trig (b + 3) x 0 k =
      a * inversePasses 2 trig b f b k) (j : ℕ) (hj : j ≤ b) :
    ∀ k < 2 ^ (b + 3), directPasses (√2 / 2) trig (b + 3) x j k =
      a * 2 ^ j * inversePasses 2 trig b f (b - j) k := by
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    intro k hk
    obtain ⟨i, hi⟩ : ∃ i, b - j = i + 1 := ⟨b - j - 1, by omega⟩
    rw [directPasses, blocks_congr (n := 2 ^ (b + 3))
      ⟨2 ^ i, by rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega⟩
      (by positivity) _ (directBlock_congr _ _) (ih (by omega)) k hk,
      show b - (j + 1) = i by omega, hi]
    simp only [inversePasses]
    rw [show b + 1 - i = j + 2 by omega,
      blocks_blocks (by positivity) _ _ _ 2 (directBlock_congr _ _) (directBlock_smul _ _ _)
      (directBlock_inverseBlock (level_sq_add_sq ht (by omega))), pow_succ]
    ring

theorem inverse4_direct4 (s : ℕ → ℝ) :
    ∀ r < 4, inverse4 2 (direct4 (s 0) (s 1) (s 2) (s 3)) r = 4 * s r := by
  intro r hr
  interval_cases r <;> simp [inverse4, direct4] <;> ring

theorem direct4_inverse4 (s : ℕ → ℝ) : ∀ r < 4, direct4 (inverse4 2 s 0) (inverse4 2 s 1)
    (inverse4 2 s 2) (inverse4 2 s 3) r = 4 * s r := by
  intro r hr
  interval_cases r <;> simp [inverse4, direct4] <;> ring

theorem inverse4_smul (a : ℝ) (s : ℕ → ℝ) (r : ℕ) :
    inverse4 2 (fun k => a * s k) r = a * inverse4 2 s r := by
  unfold inverse4; split <;> ring

/-- **The inverse undoes the forward transform**, in exact arithmetic, but for the factor `n`: for
every size `n = 2^bits`, with `q = √2/2` and a table of exact cosines, the inverse of the forward
transform of `x` is `n·x`. -/
theorem inverse_real_forward (bits : ℕ) (trig x : ℕ → ℝ) (ht : ExactTable trig bits) :
    ∀ k < 2 ^ bits, inverse (√2 / 2) 2 trig bits (forward (√2 / 2) trig bits x) k =
      2 ^ bits * x k := by
  intro k hk
  match bits, ht with
  | 0, _ => simp [inverse, forward]
  | 1, _ =>
    have hk : k < 2 := by simpa using hk
    interval_cases k <;> simp [inverse, forward] <;> ring
  | 2, _ =>
    have hk : k < 4 := by simpa using hk
    interval_cases k <;> simp [inverse, forward, inverse4, direct4, rev] <;> ring
  | b + 3, ht =>
    have h8 : blocks 8 (inverse8 (√2 / 2) 2)
        (fun k => 2 ^ b * directPasses (√2 / 2) trig (b + 3) x 0 k) =
        fun k => 2 ^ b * 2 * directPass12 (b + 3) x k := by
      funext k
      exact blocks_blocks (by norm_num) _ _ _ 2 (inverse8_congr _ 2) (inverse8_smul _ _)
        inverse8_direct8 _ k
    rw [inverse, forward, inversePasses_directPasses ht x b le_rfl, Nat.sub_self, h8,
      inversePass12, directPass12, blocks_blocks (by norm_num) _ _ _ 4 (inverse4_congr 2)
        (inverse4_smul _) inverse4_direct4, rev_rev _ _ hk]
    ring

/-- **The forward transform undoes the inverse**, in exact arithmetic, but for the factor `n`: for
every size `n = 2^bits`, with `q = √2/2` and a table of exact cosines, the forward transform of the
inverse of any `f` is `n·f`. -/
theorem forward_real_inverse (bits : ℕ) (trig f : ℕ → ℝ) (ht : ExactTable trig bits) :
    ∀ k < 2 ^ bits, forward (√2 / 2) trig bits (inverse (√2 / 2) 2 trig bits f) k =
      2 ^ bits * f k := by
  intro k hk
  match bits, ht with
  | 0, _ => simp [inverse, forward]
  | 1, _ =>
    have hk : k < 2 := by simpa using hk
    interval_cases k <;> simp [inverse, forward] <;> ring
  | 2, _ =>
    have hk : k < 4 := by simpa using hk
    interval_cases k <;> simp [inverse, forward, inverse4, direct4, rev] <;> ring
  | b + 3, ht =>
    have h8 : (8 : ℕ) ∣ 2 ^ (b + 3) := ⟨2 ^ b, by ring⟩
    have h4 : (4 : ℕ) ∣ 2 ^ (b + 3) := ⟨2 ^ (b + 1), by ring⟩
    -- Passes 1 and 2 of the inverse's output.
    have h12 : ∀ k < 2 ^ (b + 3), directPass12 (b + 3) (inverse (√2 / 2) 2 trig (b + 3) f) k =
        4 * blocks 8 (inverse8 (√2 / 2) 2) (inversePasses 2 trig b f b) k := by
      intro k hk
      have e : ∀ i < 4, inverse (√2 / 2) 2 trig (b + 3) f (rev (b + 3) (4 * (k / 4) + i)) =
          inverse4 2 (fun r => blocks 8 (inverse8 (√2 / 2) 2) (inversePasses 2 trig b f b)
            (4 * (k / 4) + r)) i := by
        intro i hi
        rw [inverse, inversePass12, rev_rev _ _ (block_lt h4 hk hi), blocks,
          Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hi, Nat.add_zero, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hi]
      rw [directPass12, blocks]
      beta_reduce
      rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num),
        e 3 (by norm_num), direct4_inverse4 _ _ (Nat.mod_lt k (by norm_num)), Nat.div_add_mod]
    have h0 : ∀ k < 2 ^ (b + 3), directPasses (√2 / 2) trig (b + 3)
        (inverse (√2 / 2) 2 trig (b + 3) f) 0 k = 4 * 2 * inversePasses 2 trig b f b k := by
      intro k hk
      rw [directPasses, blocks_congr h8 (by norm_num) _ (direct8_congr _) h12 k hk]
      exact blocks_blocks (by norm_num) _ _ _ 2 (direct8_congr _) (direct8_smul _ _)
        direct8_inverse8 _ k
    rw [forward, directPasses_inversePasses ht _ f _ h0 b le_rfl k hk, Nat.sub_self,
      inversePasses]
    ring

/-- The inverse transform depends only on the first `n` values. -/
theorem inverse_congr {α : Type} [Add α] [Sub α] [Mul α] (q two : α) (trig : ℕ → α) (bits : ℕ)
    {f f' : ℕ → α} (h : ∀ k < 2 ^ bits, f k = f' k) :
    ∀ k < 2 ^ bits, inverse q two trig bits f k = inverse q two trig bits f' k := by
  intro k hk
  match bits with
  | 0 => exact h k hk
  | 1 => simp only [inverse]; rw [h 0 (by norm_num), h 1 (by norm_num)]
  | 2 => exact inverse4_congr two f f' h _ (rev_lt 2 k)
  | b + 3 =>
    have hp : ∀ j ≤ b, ∀ k < 2 ^ (b + 3), inversePasses two trig b f j k =
        inversePasses two trig b f' j k := by
      intro j
      induction j with
      | zero => exact fun _ => h
      | succ j ih =>
        intro hj
        exact blocks_congr
          ⟨2 ^ j, by rw [show 4 = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega⟩
          (by positivity) _ (inverseBlock_congr two _ _) (ih (by omega))
    exact blocks_congr ⟨2 ^ (b + 1), by ring⟩ (by norm_num) _ (inverse4_congr two)
      (blocks_congr ⟨2 ^ b, by ring⟩ (by norm_num) _ (inverse8_congr q two) (hp b le_rfl)) _
      (rev_lt _ _)

/-- **The inverse transform of the DFT of `x`**, in FFTReal's layout, is `n·x`, in exact
arithmetic: for every size `n = 2^bits`, with `q = √2/2` and a table of exact cosines. -/
theorem inverse_real_dft (bits : ℕ) (trig x : ℕ → ℝ) (ht : ExactTable trig bits) :
    ∀ k < 2 ^ bits, inverse (√2 / 2) 2 trig bits (dftLayout (2 ^ bits) x) k = 2 ^ bits * x k := by
  intro k hk
  rw [← inverse_congr _ _ _ _ (forward_real_eq_dft bits trig x ht) k hk]
  exact inverse_real_forward bits trig x ht k hk

end conjure_dsp_lib.fft_real

end
