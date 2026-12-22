module

public import ConjureDSPLib.Convolution.Basic
public import ConjureDSPLib.FftReal.Exact

/-!
# Partitioned convolution in exact arithmetic

The steps of `Basic.lean` on real numbers, with `√2/2` and a table of exact cosines in the
transforms and `1/K` exact, for every block length `B = 2^b` and every number `P ≥ 1` of partitions:

1. `dft_circular`: the DFT turns circular convolution into the product of the DFTs, and
   `binProduct_real_dft` says so in FFTReal's layout.
2. `filterOut_real_eq_convolution`: starting from silence, every output sample is
   `Σ_{m ≤ n} h[m]·x[n - m]`, the convolution of the whole input with the filter, with no delay.
-/

@[expose] public section

open Finset

namespace conjure_dsp_lib.convolution

open conjure_dsp_lib.fft_real

/-! ## Circular convolution -/

/-- The circular convolution of `x` and `h` over `K` samples. -/
def circular_real (K : ℕ) (x h : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ m ∈ range K, h m * x ((q + (K - m)) % K)

/-- `e^(-j2πa/K)`. -/
noncomputable def root (K a : ℕ) : ℂ := Complex.exp (-(2 * Real.pi * a / K * Complex.I))

theorem root_add (K a b : ℕ) : root K (a + b) = root K a * root K b := by
  unfold root
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem root_mul_self {K : ℕ} (hK : 0 < K) (a : ℕ) : root K (K * a) = 1 := by
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  unfold root
  rw [Complex.exp_eq_one_iff]
  refine ⟨-a, ?_⟩
  push_cast
  field_simp

theorem root_mul_mod {K : ℕ} (hK : 0 < K) (k a : ℕ) : root K (k * (a % K)) = root K (k * a) := by
  conv_rhs => rw [← Nat.mod_add_div a K, Nat.mul_add, root_add,
    show k * (K * (a / K)) = K * (k * (a / K)) by ring, root_mul_self hK, mul_one]

theorem dft_eq_root (K : ℕ) (x : ℕ → ℝ) (k : ℕ) :
    dft_real K x k = ∑ p ∈ range K, (x p : ℂ) * root K (k * p) := by
  unfold dft_real root
  push_cast
  rfl

/-- **The DFT of a circular convolution** is the product of the DFTs. -/
theorem dft_circular {K : ℕ} (hK : 0 < K) (x h : ℕ → ℝ) (k : ℕ) :
    dft_real K (circular_real K x h) k = dft_real K x k * dft_real K h k := by
  have shift : ∀ m ∈ range K, ∑ q ∈ range K, (x ((q + (K - m)) % K) : ℂ) * root K (k * q) =
      ∑ r ∈ range K, (x r : ℂ) * root K (k * (r + m)) := by
    intro m hm
    have hm := mem_range.mp hm
    refine sum_nbij' (fun q => (q + (K - m)) % K) (fun r => (r + m) % K) ?_ ?_ ?_ ?_ ?_
    · exact fun q _ => mem_range.mpr (Nat.mod_lt _ hK)
    · exact fun q _ => mem_range.mpr (Nat.mod_lt _ hK)
    · intro q hq
      have hq := mem_range.mp hq
      simp only [Nat.mod_add_mod]
      rw [show q + (K - m) + m = q + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
    · intro r hr
      have hr := mem_range.mp hr
      simp only [Nat.mod_add_mod]
      rw [show r + m + (K - m) = r + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · intro q hq
      have hq := mem_range.mp hq
      congr 1
      rw [← root_mul_mod hK k ((q + (K - m)) % K + m), Nat.mod_add_mod,
        show q + (K - m) + m = q + K by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  calc dft_real K (circular_real K x h) k
      = ∑ q ∈ range K, ∑ m ∈ range K,
          (h m : ℂ) * ((x ((q + (K - m)) % K) : ℂ) * root K (k * q)) := by
        rw [dft_eq_root]
        refine sum_congr rfl fun q _ => ?_
        rw [circular_real, Complex.ofReal_sum, sum_mul]
        refine sum_congr rfl fun m _ => ?_
        push_cast
        ring
    _ = ∑ m ∈ range K, (h m : ℂ) * ∑ r ∈ range K, (x r : ℂ) * root K (k * (r + m)) := by
        rw [sum_comm]
        refine sum_congr rfl fun m hm => ?_
        rw [← mul_sum, shift m hm]
    _ = dft_real K x k * dft_real K h k := by
        rw [dft_eq_root, dft_eq_root, mul_comm, sum_mul]
        refine sum_congr rfl fun m _ => ?_
        rw [mul_assoc, mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [Nat.mul_add, root_add]
        ring

/-! ## The stored layout -/

/-- **The product in FFTReal's layout**: `binProduct`, with exact operations, of the DFTs of `x` and
`h` over `K = 2·B` samples is the DFT of their circular convolution. -/
theorem binProduct_real_dft {B : ℕ} (hB : 0 < B) (x h : ℕ → ℝ) :
    ∀ k < 2 * B, binProduct mulRe mulIm B (dftLayout_real (2 * B) x) (dftLayout_real (2 * B) h) k =
      dftLayout_real (2 * B) (circular_real (2 * B) x h) k := by
  have hK : 0 < 2 * B := by omega
  have lo : ∀ (y : ℕ → ℝ) (k : ℕ), k ≤ B → dftLayout_real (2 * B) y k =
      (dft_real (2 * B) y k).re := fun y k hk => by
    rw [dftLayout_real, ite_eq_left (by omega)]
  have hi : ∀ (y : ℕ → ℝ) (k : ℕ), 0 < k → dftLayout_real (2 * B) y (B + k) =
      -(dft_real (2 * B) y k).im := fun y k hk => by
    rw [dftLayout_real, ite_eq_right (by omega), show B + k - 2 * B / 2 = k by omega]
  intro k hk
  unfold binProduct
  split_ifs with h1 h2
  · -- `X[0]` and `X[B]` are real.
    have him : (dft_real (2 * B) x k).im = 0 := by
      rw [← neg_eq_zero, dft_im]
      rcases h1 with rfl | rfl
      · exact sinSum_zero _ _
      · exact sinSum_half hB _
    rw [lo x k (by omega), lo h k (by omega), lo _ k (by omega), dft_circular hK, Complex.mul_re,
      him, zero_mul, sub_zero]
  · rw [lo x k (by omega), lo h k (by omega), hi x k (by omega), hi h k (by omega),
      lo _ k (by omega), dft_circular hK, Complex.mul_re, mulRe]
    ring
  · obtain ⟨i, rfl⟩ : ∃ i, k = B + i := ⟨k - B, by omega⟩
    rw [Nat.add_sub_cancel_left, lo x i (by omega), lo h i (by omega), hi x i (by omega),
      hi h i (by omega), hi _ i (by omega), dft_circular hK, Complex.mul_im, mulIm]
    ring

/-- The DFT in FFTReal's layout is linear. -/
theorem dftLayout_real_add (K : ℕ) (x y : ℕ → ℝ) (k : ℕ) :
    dftLayout_real K x k + dftLayout_real K y k = dftLayout_real K (fun q => x q + y q) k := by
  rw [dftLayout_eq, dftLayout_eq, dftLayout_eq]
  split_ifs
  · rw [cosSum, cosSum, cosSum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  · rw [sinSum, sinSum, sinSum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring

theorem dftLayout_real_mul (K : ℕ) (x : ℕ → ℝ) (a : ℝ) (k : ℕ) :
    dftLayout_real K x k * a = dftLayout_real K (fun q => x q * a) k := by
  rw [dftLayout_eq, dftLayout_eq]
  split_ifs
  · rw [cosSum, cosSum, sum_mul]
    exact sum_congr rfl fun p _ => by ring
  · rw [sinSum, sinSum, sum_mul]
    exact sum_congr rfl fun p _ => by ring

theorem dftLayout_real_zero (K k : ℕ) : dftLayout_real K (fun _ => 0) k = 0 := by
  rw [dftLayout_eq]
  split_ifs <;> simp [cosSum, sinSum]

/-- Step 3 on the DFTs of real buffers is the DFT of the sum of their circular convolutions. -/
theorem spectrumSum_real_dft {B : ℕ} (hB : 0 < B) (x h : ℕ → ℕ → ℝ) (p : ℕ) :
    ∀ k < 2 * B, spectrumSum mulRe mulIm B (fun r => dftLayout_real (2 * B) (x r))
      (fun r => dftLayout_real (2 * B) (h r)) p k =
      dftLayout_real (2 * B)
        (fun q => ∑ r ∈ range (p + 1), circular_real (2 * B) (x r) (h r) q) k := by
  induction p with
  | zero =>
    intro k hk
    simp only [spectrumSum, zero_add, sum_range_one]
    exact binProduct_real_dft hB _ _ k hk
  | succ p ih =>
    intro k hk
    simp only [spectrumSum]
    rw [ih k hk, binProduct_real_dft hB _ _ k hk, dftLayout_real_add]
    simp only [sum_range_succ _ (p + 1)]

/-! ## The output -/

/-- The convolution of the input `x` with the filter `h`, at time `n`, from silence:
`Σ_{m ≤ n} h[m]·x[n - m]`. -/
def convolution_real (h x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ m ∈ range (n + 1), h m * x (n - m)

/-- In the second half of the buffer, the circular convolution with a partition is free of time
aliasing: it is the partition's part of the convolution. -/
theorem circular_real_partition {B : ℕ} (h x : ℕ → ℝ) (j p i : ℕ) (hi : i < B) (hp : p ≤ j) :
    circular_real (2 * B) (frame 0 B x (j - p)) (partitionTime 0 B h p) (B + i) =
      ∑ m ∈ range B, h (p * B + m) *
        if p * B + m ≤ j * B + i then x (j * B + i - (p * B + m)) else 0 := by
  have hj : j * B = (j - p) * B + p * B := by rw [← Nat.add_mul, Nat.sub_add_cancel hp]
  rw [circular_real, two_mul, sum_range_add, add_eq_left.mpr]
  · refine sum_congr rfl fun m hm => ?_
    have hm := mem_range.mp hm
    rw [partitionTime, ite_eq_left hm, show B + i + (B + B - m) = B + i - m + (B + B) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), frame]
    congr 1
    by_cases h1 : p * B + m ≤ j * B + i
    · rw [ite_eq_left h1, ite_eq_right (by omega)]
      congr 1
      omega
    · rw [ite_eq_right h1, ite_eq_left (by omega)]
  · refine sum_eq_zero fun m _ => ?_
    rw [partitionTime, ite_eq_right (by omega), zero_mul]

/-- A sum over `P` partitions of `B` samples is a sum over `P·B` samples. -/
theorem sum_partitions (B : ℕ) (g : ℕ → ℝ) (P : ℕ) :
    ∑ p ∈ range P, ∑ m ∈ range B, g (p * B + m) = ∑ n ∈ range (P * B), g n := by
  induction P with
  | zero => simp
  | succ P ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

/-- **The output is the convolution**, in exact arithmetic. For blocks of `B = 2^b` samples and
`P ≥ 1` partitions, with `√2/2` and a table of exact cosines in the transforms and spectra prepared
with the factor `1/K`, `K = 2·B`: starting from silence, sample `i` of the output of call `j`
(counting from 0) is `Σ_{m ≤ n} h[m]·x[n - m]` at `n = j·B + i`, the time of that call's input
sample `i`, for every filter `h` that is zero from `P·B` on. -/
theorem filterOut_real_eq_convolution (b P : ℕ) (hP : 0 < P) (trig h x : ℕ → ℝ)
    (ht : ExactTable trig (b + 1)) (hh : ∀ n, P * 2 ^ b ≤ n → h n = 0) (j i : ℕ) (hi : i < 2 ^ b) :
    filterOut (inverse (√2 / 2) 2 trig (b + 1)) mulRe mulIm (2 ^ b) P
      (pastSpectrum (forward (√2 / 2) trig (b + 1)) 0 (2 ^ b) x j)
      (filterSpectra (forward (√2 / 2) trig (b + 1)) (1 / 2 ^ (b + 1)) 0 (2 ^ b) h) i =
    convolution_real h x (j * 2 ^ b + i) := by
  have hK : 2 ^ (b + 1) = 2 * 2 ^ b := pow_succ' 2 b
  have hKr : (2 : ℝ) ^ (b + 1) ≠ 0 := by positivity
  have hB : 0 < 2 ^ b := by positivity
  set B := 2 ^ b with hBdef
  -- Every spectrum is the DFT of a real buffer.
  set X : ℕ → ℕ → ℝ := fun p => if p ≤ j then frame 0 B x (j - p) else fun _ => 0 with hXdef
  set H : ℕ → ℕ → ℝ := fun p q => partitionTime 0 B h p q * (1 / 2 ^ (b + 1)) with hHdef
  have eX : ∀ r ≤ P - 1, ∀ k < 2 * B, pastSpectrum (forward (√2 / 2) trig (b + 1)) 0 B x j r k =
      dftLayout_real (2 * B) (X r) k := by
    intro r _ k hk
    rw [pastSpectrum, hXdef]
    beta_reduce
    split_ifs
    · rw [forward_real_eq_dft _ _ _ ht k (by omega), hK]
    · rw [dftLayout_real_zero]
  have eH : ∀ r ≤ P - 1, ∀ k < 2 * B,
      filterSpectra (forward (√2 / 2) trig (b + 1)) (1 / 2 ^ (b + 1)) 0 B h r k =
        dftLayout_real (2 * B) (H r) k := by
    intro r _ k hk
    rw [filterSpectra, forward_real_eq_dft _ _ _ ht k (by omega), hK, dftLayout_real_mul, ← hK]
  have hlt : B + i < 2 ^ (b + 1) := by omega
  rw [filterOut, inverse_congr _ _ _ _ (fun k hk => (spectrumSum_congr _ _ _ eX eH k
    (by omega)).trans (spectrumSum_real_dft hB X H _ k (by omega))) _ hlt, ← hK,
    inverse_real_dft _ _ _ ht _ hlt, Nat.sub_add_cancel hP, hK]
  -- Undo the factor `1/K`, partition by partition.
  have part : ∀ p, 2 ^ (b + 1) * circular_real (2 * B) (X p) (H p) (B + i) =
      ∑ m ∈ range B, h (p * B + m) *
        if p * B + m ≤ j * B + i then x (j * B + i - (p * B + m)) else 0 := by
    intro p
    have e : 2 ^ (b + 1) * circular_real (2 * B) (X p) (H p) (B + i) =
        circular_real (2 * B) (X p) (partitionTime 0 B h p) (B + i) := by
      rw [circular_real, circular_real, mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [hHdef]
      field_simp
    rw [e, hXdef]
    beta_reduce
    split_ifs with hp
    · exact circular_real_partition h x j p i hi hp
    · have h1 : (j + 1) * B ≤ p * B := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at h1
      rw [circular_real, sum_eq_zero fun m _ => by ring, sum_eq_zero fun m _ => by
        rw [ite_eq_right (by omega), mul_zero]]
  rw [mul_sum, sum_congr rfl fun p _ => part p,
    sum_partitions B (fun n => h n * if n ≤ j * B + i then x (j * B + i - n) else 0),
    convolution_real]
  -- Both sums are over the `n` with `h n ≠ 0` and `n ≤ j·B + i`.
  rw [← sum_subset (s₁ := range (P * B) ∩ range (j * B + i + 1)) inter_subset_left,
    ← sum_subset (s₁ := range (P * B) ∩ range (j * B + i + 1)) inter_subset_right]
  · refine sum_congr rfl fun n hn => ?_
    have := mem_range.mp (mem_inter.mp hn).2
    rw [ite_eq_left (by omega)]
  · intro n hn hn'
    rw [hh n (by simp only [mem_inter, mem_range] at hn hn'; omega), zero_mul]
  · intro n hn hn'
    rw [ite_eq_right (by simp only [mem_inter, mem_range] at hn hn'; omega), mul_zero]

end conjure_dsp_lib.convolution

end
