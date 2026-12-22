module

public import ConjureDSPLib.Convolution.Exact
public import ConjureDSPLib.Convolution.TwoStage

/-!
# Two-stage partitioned convolution in exact arithmetic

`output_real_eq_convolution`: with exact transforms, the first stage's output for the filter's first
`R·B` samples plus the second stage's for the rest, applied to the input delayed by `R·B` samples,
is the convolution of the whole input with the whole filter.
-/

@[expose] public section

open Finset

namespace conjure_dsp_lib.convolution.two_stage

open conjure_dsp_lib.fft_real

/-- A table for a size serves every smaller one. -/
theorem exactTable_mono {trig : ℕ → ℝ} {m n : ℕ} (h : ExactTable trig n) (hm : m ≤ n) :
    ExactTable trig m := fun l i h1 h2 h3 => h l i h1 (by omega) h3

/-- **The split of the filter**: the convolution with `h` is the convolution with its first `L`
samples plus that of the input delayed by `L` samples with the rest. -/
theorem convolution_real_split (h x : ℕ → ℝ) (L n : ℕ) :
    convolution_real (headPart 0 L h) x n + convolution_real (tailPart L h) (delayed 0 L x) n =
      convolution_real h x n := by
  unfold convolution_real
  rcases Nat.lt_or_ge n L with hn | hn
  · rw [sum_congr (g := fun m => h m * x (n - m)) rfl fun m hm => by
      rw [headPart, ite_eq_left (by have := mem_range.mp hm; omega)]]
    rw [add_eq_left]
    exact sum_eq_zero fun m _ => by rw [delayed, ite_eq_left (by omega), mul_zero]
  · have e : n + 1 = L + (n - L + 1) := by omega
    -- The first sum stops at `L`, the second where the delayed input starts.
    have h1 : ∑ m ∈ range (n + 1), headPart 0 L h m * x (n - m) =
        ∑ m ∈ range L, h m * x (n - m) := by
      rw [e, sum_range_add, add_eq_left.mpr]
      · exact sum_congr rfl fun m hm => by rw [headPart, ite_eq_left (mem_range.mp hm)]
      · exact sum_eq_zero fun m _ => by rw [headPart, ite_eq_right (by omega), zero_mul]
    have h2 : ∑ m ∈ range (n + 1), tailPart L h m * delayed 0 L x (n - m) =
        ∑ m ∈ range (n - L + 1), h (L + m) * x (n - (L + m)) := by
      rw [show n + 1 = n - L + 1 + L by omega, sum_range_add, add_eq_left.mpr]
      · refine sum_congr rfl fun m hm => ?_
        have := mem_range.mp hm
        rw [tailPart, delayed, ite_eq_right (by omega)]
        congr 2
        omega
      · exact sum_eq_zero fun m hm => by
          have := mem_range.mp hm
          rw [delayed, ite_eq_left (by omega), mul_zero]
    rw [h1, h2, e]
    exact (sum_range_add (fun m => h m * x (n - m)) L _).symm

/-- **The output is the convolution**, in exact arithmetic. For blocks of `B = 2^b` samples, a ratio
`R = 2^r` and `Q ≥ 1` long partitions, with `√2/2` and one table of exact cosines (for the size
`2·R·B`) in the transforms, and each part of the filter prepared with the exact factor `1/K` of its
stage: starting from silence, sample `i` of the first stage's output of call `j` (counting from 0)
for the filter's first `R·B` samples, plus sample `(j mod R)·B + i` of the second stage's run
`j / R` for the rest, on the input delayed by `R·B` samples, is `Σ_{m ≤ n} h[m]·x[n - m]` at
`n = j·B + i`, for every filter `h` that is zero from `R·B + Q·R·B` on. -/
theorem output_real_eq_convolution (b r Q : ℕ) (hQ : 0 < Q) (trig h x : ℕ → ℝ)
    (ht : ExactTable trig (b + r + 1)) (hh : ∀ n, 2 ^ (b + r) + Q * 2 ^ (b + r) ≤ n → h n = 0)
    (j i : ℕ) (hi : i < 2 ^ b) :
    filterOut (inverse (√2 / 2) 2 trig (b + 1)) mulRe mulIm (2 ^ b) (2 ^ r)
        (pastSpectrum (forward (√2 / 2) trig (b + 1)) 0 (2 ^ b) x j)
        (filterSpectra (forward (√2 / 2) trig (b + 1)) (1 / 2 ^ (b + 1)) 0 (2 ^ b)
          (headPart 0 (2 ^ (b + r)) h)) i +
      filterOut (inverse (√2 / 2) 2 trig (b + r + 1)) mulRe mulIm (2 ^ (b + r)) Q
        (pastSpectrum (forward (√2 / 2) trig (b + r + 1)) 0 (2 ^ (b + r))
          (delayed 0 (2 ^ (b + r)) x) (j / 2 ^ r))
        (filterSpectra (forward (√2 / 2) trig (b + r + 1)) (1 / 2 ^ (b + r + 1)) 0 (2 ^ (b + r))
          (tailPart (2 ^ (b + r)) h)) (j % 2 ^ r * 2 ^ b + i) =
    convolution_real h x (j * 2 ^ b + i) := by
  have hL : 2 ^ (b + r) = 2 ^ r * 2 ^ b := by rw [pow_add, Nat.mul_comm]
  have hr := Nat.mod_lt j (show 0 < 2 ^ r by positivity)
  have room : j % 2 ^ r * 2 ^ b + i < 2 ^ (b + r) := by
    have := Nat.mul_le_mul_right (2 ^ b) (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at this
    omega
  have en : j / 2 ^ r * 2 ^ (b + r) + (j % 2 ^ r * 2 ^ b + i) = j * 2 ^ b + i := by
    conv_rhs => rw [← Nat.div_add_mod j (2 ^ r)]
    rw [hL]
    ring
  rw [filterOut_real_eq_convolution b (2 ^ r) (by positivity) trig _ x
      (exactTable_mono ht (by omega))
      (fun n hn => by rw [headPart, ite_eq_right (by omega)]) j i hi,
    filterOut_real_eq_convolution (b + r) Q hQ trig _ _ ht
      (fun n hn => by rw [tailPart, hh _ (by omega)]) _ _ room, en,
    convolution_real_split]

end conjure_dsp_lib.convolution.two_stage

end
