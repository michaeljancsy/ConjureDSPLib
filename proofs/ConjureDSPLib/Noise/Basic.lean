module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
# The noise generator on natural numbers and real numbers

The generator of `src/noise.rs` as whole numbers, shared by both precisions: the step
`lcgStep s = (1103515245·s + 12345) mod 2^31` and the output `s / 2^16` (rounded down). This file
proves:

1. `lcgStep_lt`, `out_lt`: the state is below `2^31` after a step, and the output of a state below
   `2^31` is below `2^15`. `lcgStep_iterate_succ_lt`, `lcgStep_iterate_lt`: after at least one
   step, or from a state below `2^31`, the state is below `2^31`. `lcgStep_mod`: the step only
   sees the state modulo `2^31`.
2. `cNext_iterate_mod`, `cRand_eq_out`, `cRand_eq_lcg`, `cRand_eq_lcg_32`, `cRand_eq_lcg_64`: the
   C standard's example `rand`, with its state `next` kept modulo any multiple of `2^31` (`2^32`,
   `2^64`), gives the same outputs as the 31-bit generator from the same seed.
3. `lcgStep_mod_pow`: the state modulo `2^j` (`j ≤ 31`) after a step depends only on the state
   modulo `2^j` before it. `lcgStep_iterate_add_mod`: the state modulo `2^j` repeats every `2^j`
   steps. Behind these and 4: `affine_iterate`, `lcgStep_iterate_mod`, `lcgStep_iterate_mod_pow`
   (`n` steps are `n` steps of `1103515245·x + 12345` without the modulus, reduced), `geom_add`,
   `pow_two_facts`, `affine_iterate_pow_two` (`2^j` steps without the modulus add `2^j` times an
   odd number).
4. `lcgStep_period`, `lcgStep_minimalPeriod`: from any state below `2^31`, the state comes back
   after `2^31` steps and after no fewer (Hull and Dobell's full period, for these constants);
   `minimalPeriod_eq_pow_two`: the general fact used.
5. `bit_period`, `bit_minimalPeriod`: bit `j` of the state (`j < 31`) repeats every `2^(j+1)`
   steps and with no shorter period (`shift_iterate`: the sequence's shift); `bit_flip`: it flips
   every `2^j` steps. `bit_eq_mod`: bit `j` depends only on the number modulo `2^(j+1)`.
6. `noise_real_range`, `noise_real_mul`: the exact noise value `(r - 16384)/16384` of an output
   `r < 2^15` is in `[-1, 1)` and a whole multiple of `1/16384`.
7. `sum_orbit`: over a period from a state below `2^31`, each state below `2^31` occurs once;
   `sum_div`, `sum_outputs`: so over `2^31` steps each output `r < 2^15` occurs `2^16` times.
   `noise_mean`, `noise_meanSquare` (with `sum_range_id_real`, `sum_range_sq_real`): over the
   first `2^31` steps from any state, the mean of the noise is exactly `-1/32768` and its mean
   square exactly `178956971/536870912`.
8. `set_append_drop`, `getElem_append_drop`, `zipWith_take_succ`: the list facts of the block
   loops.
-/

@[expose] public section

open Function

namespace conjure_dsp_lib.noise

/-! ## The step -/

/-- The step on natural numbers: `(1103515245·s + 12345) mod 2^31`. -/
def lcgStep (s : ℕ) : ℕ := (1103515245 * s + 12345) % 2 ^ 31

/-- The output of a state: `s / 2^16`, rounded down (bits 16 and up). -/
def out (s : ℕ) : ℕ := s / 2 ^ 16

/-- The state after a step is below `2^31`. -/
theorem lcgStep_lt (s : ℕ) : lcgStep s < 2 ^ 31 := Nat.mod_lt _ (by norm_num)

/-- The output of a state below `2^31` is below `2^15`. -/
theorem out_lt (s : ℕ) (h : s < 2 ^ 31) : out s < 2 ^ 15 := by
  unfold out
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]
  omega

/-- After at least one step, the state is below `2^31`. -/
theorem lcgStep_iterate_succ_lt (n s : ℕ) : lcgStep^[n + 1] s < 2 ^ 31 := by
  rw [iterate_succ_apply']
  exact lcgStep_lt _

/-- From a state below `2^31`, the state stays below `2^31`. -/
theorem lcgStep_iterate_lt (n s : ℕ) (hs : s < 2 ^ 31) : lcgStep^[n] s < 2 ^ 31 := by
  cases n with
  | zero => exact hs
  | succ n => exact lcgStep_iterate_succ_lt n s

/-- Only the state modulo `2^j` (`j ≤ 31`) matters for the next state modulo `2^j`. -/
theorem lcgStep_mod_pow (j : ℕ) (hj : j ≤ 31) (s : ℕ) :
    lcgStep s % 2 ^ j = lcgStep (s % 2 ^ j) % 2 ^ j := by
  have hd : 2 ^ j ∣ 2 ^ 31 := Nat.pow_dvd_pow 2 hj
  unfold lcgStep
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd]
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- The step only sees the state modulo `2^31`. -/
theorem lcgStep_mod (s : ℕ) : lcgStep (s % 2 ^ 31) = lcgStep s := by
  have h := lcgStep_mod_pow 31 le_rfl s
  rw [Nat.mod_eq_of_lt (lcgStep_lt _), Nat.mod_eq_of_lt (lcgStep_lt _)] at h
  exact h.symm

/-! ## The C standard's example -/

/-- The C example's step, with `next` kept modulo `m`: `(1103515245·next + 12345) mod m`. -/
def cNext (m n : ℕ) : ℕ := (1103515245 * n + 12345) % m

/-- The C example's result from its new state: `(next / 65536) % 32768`. -/
def cRand (n : ℕ) : ℕ := n / 65536 % 32768

/-- The C example's state modulo `2^31` is the 31-bit state, after any number of steps from the
same seed `k` (the 31-bit generator starting from `k mod 2^31`), when `2^31` divides `m`. -/
theorem cNext_iterate_mod (m : ℕ) (hm : 2 ^ 31 ∣ m) (k n : ℕ) :
    (cNext m)^[n] k % 2 ^ 31 = lcgStep^[n] (k % 2 ^ 31) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih, lcgStep_mod]
    unfold cNext lcgStep
    exact Nat.mod_mod_of_dvd _ hm

/-- The C example's result depends only on its state modulo `2^31`: it is that state's
output. -/
theorem cRand_eq_out (n : ℕ) : cRand n = out (n % 2 ^ 31) := by
  unfold cRand out
  rw [show (2 : ℕ) ^ 31 = 2 ^ 16 * 32768 by norm_num, Nat.mod_mul_right_div_self]
  rfl

/-- **Same outputs as the C example.** With `next` kept modulo any `m` that `2^31` divides, the
C example's result after `n` steps from the seed `k` is the output of the 31-bit generator after
`n` steps from `k mod 2^31`. -/
theorem cRand_eq_lcg (m : ℕ) (hm : 2 ^ 31 ∣ m) (k n : ℕ) :
    cRand ((cNext m)^[n] k) = out (lcgStep^[n] (k % 2 ^ 31)) := by
  rw [cRand_eq_out, cNext_iterate_mod m hm]

/-- `cRand_eq_lcg` with `next` modulo `2^32` (a 32-bit `unsigned long`). -/
theorem cRand_eq_lcg_32 (k n : ℕ) :
    cRand ((cNext (2 ^ 32))^[n] k) = out (lcgStep^[n] (k % 2 ^ 31)) :=
  cRand_eq_lcg _ (Nat.pow_dvd_pow 2 (by norm_num)) k n

/-- `cRand_eq_lcg` with `next` modulo `2^64` (a 64-bit `unsigned long`). -/
theorem cRand_eq_lcg_64 (k n : ℕ) :
    cRand ((cNext (2 ^ 64))^[n] k) = out (lcgStep^[n] (k % 2 ^ 31)) :=
  cRand_eq_lcg _ (Nat.pow_dvd_pow 2 (by norm_num)) k n

/-! ## Iterating without the modulus -/

/-- The step without the modulus: `1103515245·x + 12345`. -/
def affine (x : ℕ) : ℕ := 1103515245 * x + 12345

/-- `1 + a + … + a^(n-1)` for `a = 1103515245`. -/
def geom : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1103515245 * geom n + 1

/-- `n` steps without the modulus: `a^n·x + c·(1 + a + … + a^(n-1))`. -/
theorem affine_iterate (n x : ℕ) :
    affine^[n] x = 1103515245 ^ n * x + 12345 * geom n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    simp only [affine, geom]
    ring

/-- `n` steps of the generator, modulo `2^31`, are `n` steps without the modulus, modulo
`2^31`, from any `x`. -/
theorem lcgStep_iterate_mod (n x : ℕ) : lcgStep^[n] x % 2 ^ 31 = affine^[n] x % 2 ^ 31 := by
  induction n with
  | zero => simp only [iterate_zero_apply]
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', Nat.mod_eq_of_lt (lcgStep_lt _), ← lcgStep_mod,
      ih, lcgStep_mod]
    rfl

/-- `geom (n + m) = a^m·geom n + geom m`. -/
theorem geom_add (n m : ℕ) : geom (n + m) = 1103515245 ^ m * geom n + geom m := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    rw [← Nat.add_assoc, geom, ih, geom]
    ring

/-- For every `j`: `a^(2^j) = 1 + 2^(j+2)·t` and `geom (2^j) = 2^j·u` with `u` odd. -/
theorem pow_two_facts (j : ℕ) :
    ∃ t u, 1103515245 ^ (2 ^ j) = 1 + 2 ^ (j + 2) * t ∧ geom (2 ^ j) = 2 ^ j * u ∧ Odd u := by
  induction j with
  | zero => exact ⟨275878811, 1, by norm_num, by simp [geom], odd_one⟩
  | succ j ih =>
    obtain ⟨t, u, ht, hu, hodd⟩ := ih
    refine ⟨t + 2 ^ (j + 1) * t ^ 2, u * (1 + 2 * (2 ^ j * t)), ?_, ?_, ?_⟩
    · rw [pow_succ, pow_mul, ht]
      ring
    · rw [pow_succ, mul_two, geom_add, hu, ht]
      ring
    · exact hodd.mul (by
        rw [add_comm]
        exact odd_two_mul_add_one _)

/-- `2^j` steps without the modulus add `2^j` times an odd number. -/
theorem affine_iterate_pow_two (j x : ℕ) : ∃ w, Odd w ∧ affine^[2 ^ j] x = x + 2 ^ j * w := by
  obtain ⟨t, u, ht, hu, hodd⟩ := pow_two_facts j
  refine ⟨4 * t * x + 12345 * u, ?_, ?_⟩
  · rw [add_comm]
    have h4 : 4 * t * x = 2 * (2 * t * x) := by ring
    rw [h4]
    exact (Odd.mul (by decide) hodd).add_even (even_two_mul _)
  · rw [affine_iterate, ht, hu]
    ring

/-! ## Low bits -/

/-- The state modulo `2^j` (`j ≤ 31`) after `n` steps is that of `n` steps without the
modulus. -/
theorem lcgStep_iterate_mod_pow (j : ℕ) (hj : j ≤ 31) (n x : ℕ) :
    lcgStep^[n] x % 2 ^ j = affine^[n] x % 2 ^ j := by
  have hd : 2 ^ j ∣ 2 ^ 31 := Nat.pow_dvd_pow 2 hj
  rw [← Nat.mod_mod_of_dvd (lcgStep^[n] x) hd, ← Nat.mod_mod_of_dvd (affine^[n] x) hd,
    lcgStep_iterate_mod]

/-- **The low bits repeat quickly.** For `j ≤ 31`, the state modulo `2^j` after `n + 2^j`
steps is the same as after `n` steps, from any state. -/
theorem lcgStep_iterate_add_mod (j : ℕ) (hj : j ≤ 31) (n x : ℕ) :
    lcgStep^[n + 2 ^ j] x % 2 ^ j = lcgStep^[n] x % 2 ^ j := by
  rw [Nat.add_comm, iterate_add_apply, lcgStep_iterate_mod_pow j hj]
  obtain ⟨w, -, hw⟩ := affine_iterate_pow_two j (lcgStep^[n] x)
  rw [hw, Nat.add_mul_mod_self_left]

/-- Bit `j` of a natural number `z` (bit 0 the lowest): `(z / 2^j) mod 2`. -/
def bit (j z : ℕ) : ℕ := z / 2 ^ j % 2

/-- Bit `j` depends only on the number modulo `2^(j+1)`. -/
theorem bit_eq_mod (j z : ℕ) : bit j z = z % 2 ^ (j + 1) / 2 ^ j := by
  unfold bit
  rw [pow_succ, Nat.mod_mul_right_div_self]

/-- Bit `j` of the state after `n` steps. -/
def bitSeq (j x n : ℕ) : ℕ := bit j (lcgStep^[n] x)

/-- **Bit `j` flips every `2^j` steps**, for `j < 31`, from any state. -/
theorem bit_flip (j : ℕ) (hj : j < 31) (x n : ℕ) :
    bitSeq j x (n + 2 ^ j) ≠ bitSeq j x n := by
  unfold bitSeq
  rw [bit_eq_mod, bit_eq_mod, lcgStep_iterate_mod_pow (j + 1) hj,
    lcgStep_iterate_mod_pow (j + 1) hj,
    Nat.add_comm, iterate_add_apply]
  obtain ⟨w, hw, hw'⟩ := affine_iterate_pow_two j (affine^[n] x)
  rw [hw', ← bit_eq_mod, ← bit_eq_mod]
  unfold bit
  rw [Nat.add_mul_div_left _ _ (by positivity)]
  obtain ⟨k, rfl⟩ := hw
  omega

/-- **Bit `j` repeats every `2^(j+1)` steps**, for `j < 31`, from any state. -/
theorem bit_period (j : ℕ) (hj : j < 31) (x n : ℕ) :
    bitSeq j x (n + 2 ^ (j + 1)) = bitSeq j x n := by
  unfold bitSeq
  rw [bit_eq_mod, bit_eq_mod, lcgStep_iterate_add_mod (j + 1) hj]

/-! ## Periods -/

/-- A periodic point with period `2^(k+1)` but not `2^k` has minimal period `2^(k+1)`. -/
theorem minimalPeriod_eq_pow_two {α : Type} (f : α → α) (x : α) (k : ℕ)
    (h1 : IsPeriodicPt f (2 ^ (k + 1)) x) (h2 : ¬ IsPeriodicPt f (2 ^ k) x) :
    minimalPeriod f x = 2 ^ (k + 1) := by
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1.minimalPeriod_dvd
  rcases Nat.lt_or_ge i (k + 1) with hlt | hge
  · exfalso
    apply h2
    have hp := isPeriodicPt_minimalPeriod f x
    rw [he] at hp
    have := hp.mul_const (2 ^ (k - i))
    rwa [← pow_add, show i + (k - i) = k by omega] at this
  · rw [he, show i = k + 1 by omega]

/-- Shifting a sequence by one place. -/
def shift (b : ℕ → ℕ) : ℕ → ℕ := fun n => b (n + 1)

/-- Shifting `p` times moves the sequence `p` places. -/
theorem shift_iterate (p : ℕ) (b : ℕ → ℕ) : shift^[p] b = fun n => b (n + p) := by
  induction p generalizing b with
  | zero => rfl
  | succ p ih =>
    rw [iterate_succ_apply, ih]
    funext n
    simp only [shift]
    congr 1

/-- **Bit `j` has period exactly `2^(j+1)`**, for `j < 31`, from any state: the sequence of
bit `j` of the state (`bitSeq j x`) has minimal period `2^(j+1)` (as a periodic point of
`shift`). -/
theorem bit_minimalPeriod (j : ℕ) (hj : j < 31) (x : ℕ) :
    minimalPeriod shift (bitSeq j x) = 2 ^ (j + 1) := by
  apply minimalPeriod_eq_pow_two
  · show shift^[2 ^ (j + 1)] (bitSeq j x) = bitSeq j x
    rw [shift_iterate]
    funext n
    exact bit_period j hj x n
  · intro h
    have h' : shift^[2 ^ j] (bitSeq j x) = bitSeq j x := h
    rw [shift_iterate] at h'
    exact bit_flip j hj x 0 (congrFun h' 0)

/-- **Full period.** From any state `x < 2^31`, the state comes back after `2^31` steps, and not
after any smaller positive number of steps. -/
theorem lcgStep_period (x : ℕ) (hx : x < 2 ^ 31) :
    lcgStep^[2 ^ 31] x = x ∧ ∀ n, 0 < n → n < 2 ^ 31 → lcgStep^[n] x ≠ x := by
  have hmp : minimalPeriod lcgStep x = 2 ^ 31 := by
    apply minimalPeriod_eq_pow_two lcgStep x 30
    · show lcgStep^[2 ^ 31] x = x
      have h := lcgStep_iterate_add_mod 31 le_rfl 0 x
      rw [Nat.zero_add, iterate_zero_apply, Nat.mod_eq_of_lt hx,
        Nat.mod_eq_of_lt (lcgStep_iterate_lt _ _ hx)] at h
      exact h
    · intro h
      have h' : lcgStep^[2 ^ 30] x = x := h
      have := bit_flip 30 (by norm_num) x 0
      unfold bitSeq at this
      rw [Nat.zero_add, h'] at this
      exact this rfl
  refine ⟨?_, fun n hn hn' he => ?_⟩
  · have := isPeriodicPt_minimalPeriod lcgStep x
    rw [hmp] at this
    exact this
  · have := IsPeriodicPt.minimalPeriod_le hn he
    omega

/-- **Full period**, as a minimal period: from any state `x < 2^31`, `2^31`. -/
theorem lcgStep_minimalPeriod (x : ℕ) (hx : x < 2 ^ 31) :
    minimalPeriod lcgStep x = 2 ^ 31 := by
  obtain ⟨h1, h2⟩ := lcgStep_period x hx
  have hp : IsPeriodicPt lcgStep (2 ^ 31) x := h1
  have hpos := hp.minimalPeriod_pos (by norm_num)
  have hle := hp.minimalPeriod_le (by norm_num)
  rcases Nat.lt_or_ge (minimalPeriod lcgStep x) (2 ^ 31) with hlt | hge
  · exact absurd (isPeriodicPt_minimalPeriod lcgStep x) (h2 _ hpos hlt)
  · omega

/-! ## Sums over a period -/

/-- Over one period from `x < 2^31`, the states are `0, 1, …, 2^31 - 1` in some order: a sum of
`F` over the states equals the sum of `F` over all numbers below `2^31`. -/
theorem sum_orbit {M : Type} [AddCommMonoid M] (F : ℕ → M) (x : ℕ) (hx : x < 2 ^ 31) :
    ∑ n ∈ Finset.range (2 ^ 31), F (lcgStep^[n] x) = ∑ y ∈ Finset.range (2 ^ 31), F y := by
  have hinj : Set.InjOn (fun n => lcgStep^[n] x) (Finset.range (2 ^ 31) : Set ℕ) := by
    intro a ha b hb hab
    have h := iterate_injOn_Iio_minimalPeriod (f := lcgStep) (x := x)
    rw [lcgStep_minimalPeriod x hx] at h
    exact h (by simpa using ha) (by simpa using hb) hab
  have himg : (Finset.range (2 ^ 31)).image (fun n => lcgStep^[n] x) = Finset.range (2 ^ 31) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_range.2 (lcgStep_iterate_lt n x hx)
    · rw [Finset.card_image_of_injOn hinj]
  conv_rhs => rw [← himg]
  rw [Finset.sum_image (g := fun n => lcgStep^[n] x) (f := F) (fun a ha b hb => hinj ha hb)]

/-- Summing `F (y / q)` over `y < m·q` gives `q` times the sum of `F` over `r < m`. -/
theorem sum_div {M : Type} [AddCommMonoid M] (F : ℕ → M) (m q : ℕ) :
    ∑ y ∈ Finset.range (m * q), F (y / q) = q • ∑ r ∈ Finset.range m, F r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, nsmul_add]
    congr 1
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have : ∀ x ∈ Finset.range q, F ((m * q + x) / q) = F m := by
        intro x hx
        rw [Nat.mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt (Finset.mem_range.1 hx),
          Nat.add_zero]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range]

/-- The exact noise value of an output `r`: `(r - 16384)/16384`. -/
noncomputable def noise_real (r : ℕ) : ℝ := ((r : ℝ) - 16384) / 16384

/-- The exact noise value of an output `r < 2^15` is in `[-1, 1)`. -/
theorem noise_real_range (r : ℕ) (hr : r < 2 ^ 15) :
    -1 ≤ noise_real r ∧ noise_real r < 1 := by
  have h : (r : ℝ) < 32768 := by exact_mod_cast (show r < 32768 by simpa using hr)
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold noise_real
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- The exact noise value is a whole multiple of `1/16384`: `16384·noise = r - 16384`. -/
theorem noise_real_mul (r : ℕ) : 16384 * noise_real r = ((r : ℤ) - 16384 : ℤ) := by
  unfold noise_real
  push_cast
  ring

/-- `∑_{i<n} i = n(n-1)/2`, on real numbers. -/
theorem sum_range_id_real (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- `∑_{i<n} i² = n(n-1)(2n-1)/6`, on real numbers. -/
theorem sum_range_sq_real (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- A sum over the `2^31` states after one step each, from any `x`, is `2^16` times the sum
over all outputs `r < 2^15`. -/
theorem sum_outputs {M : Type} [AddCommMonoid M] (F : ℕ → M) (x : ℕ) :
    ∑ n ∈ Finset.range (2 ^ 31), F (out (lcgStep^[n + 1] x)) =
      (2 ^ 16 : ℕ) • ∑ r ∈ Finset.range (2 ^ 15), F r := by
  have h := sum_orbit (fun y => F (out y)) (lcgStep x) (lcgStep_lt x)
  simp only [← iterate_succ_apply] at h
  rw [h, show (2 : ℕ) ^ 31 = 2 ^ 15 * 2 ^ 16 by norm_num]
  exact sum_div F _ _

/-- **Mean over a period.** Over the first `2^31` noise values from any state `x`, the mean is
exactly `-1/32768`. -/
theorem noise_mean (x : ℕ) :
    (∑ n ∈ Finset.range (2 ^ 31), noise_real (out (lcgStep^[n + 1] x))) / 2 ^ 31 =
      -1 / 32768 := by
  rw [sum_outputs noise_real x]
  have hs : ∑ r ∈ Finset.range (2 ^ 15), noise_real r =
      ((∑ r ∈ Finset.range (2 ^ 15), (r : ℝ)) - 2 ^ 15 * 16384) / 16384 := by
    unfold noise_real
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
    simp only [nsmul_eq_mul]
    norm_num
  rw [hs, sum_range_id_real, nsmul_eq_mul]
  norm_num

/-- **Mean square over a period.** Over the first `2^31` noise values from any state `x`,
the mean square is exactly `178956971/536870912`. -/
theorem noise_meanSquare (x : ℕ) :
    (∑ n ∈ Finset.range (2 ^ 31), noise_real (out (lcgStep^[n + 1] x)) ^ 2) / 2 ^ 31 =
      178956971 / 536870912 := by
  rw [sum_outputs (fun r => noise_real r ^ 2) x]
  have hs : ∑ r ∈ Finset.range (2 ^ 15), noise_real r ^ 2 =
      ((∑ r ∈ Finset.range (2 ^ 15), (r : ℝ) ^ 2) -
        2 * 16384 * ∑ r ∈ Finset.range (2 ^ 15), (r : ℝ)
        + 2 ^ 15 * 16384 ^ 2) / 16384 ^ 2 := by
    have : ∀ r : ℕ, noise_real r ^ 2 =
        ((r : ℝ) ^ 2 - 2 * 16384 * r + 16384 ^ 2) * (16384 ^ 2)⁻¹ := fun r => by
      unfold noise_real; ring
    simp only [this, div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range]
    simp only [nsmul_eq_mul]
    norm_num
  rw [hs, sum_range_id_real, sum_range_sq_real, nsmul_eq_mul]
  norm_num

/-! ## Lists, for the block loops -/

/-- One loop iteration on plain lists: with the first `j` samples already replaced (by `A`),
replacing sample `j` by `v` gives `A`, then `v`, then the samples after `j`. -/
theorem set_append_drop {α : Type} (A b : List α) (j : ℕ) (hA : A.length = j)
    (hj : j < b.length) (v : α) :
    (A ++ b.drop j).set j v = A ++ v :: b.drop (j + 1) := by
  rw [List.set_append_right _ _ (by omega), hA, Nat.sub_self, List.drop_eq_getElem_cons hj,
    List.set_cons_zero]

/-- Sample `j` of `A ++ b.drop j`, with `A` of length `j`, is `b[j]`. -/
theorem getElem_append_drop {α : Type} (A b : List α) (j : ℕ) (hA : A.length = j)
    (hj : j < b.length) (h : j < (A ++ b.drop j).length) :
    (A ++ b.drop j)[j] = b[j] := by
  rw [List.getElem_append_right (by omega)]
  simp [hA]

/-- Adding one more element to both lists of a `zipWith` over the first `j` samples. -/
theorem zipWith_take_succ {α β γ : Type} (f : α → β → γ) (b : List α) (L : List β)
    (j : ℕ) (hL : L.length = j) (hj : j < b.length) (v : β) :
    List.zipWith f (b.take (j + 1)) (L ++ [v]) = List.zipWith f (b.take j) L ++ [f b[j] v] := by
  rw [List.take_succ_eq_append_getElem hj, List.zipWith_append (by simp [hL]; omega)]
  rfl

end conjure_dsp_lib.noise

end
