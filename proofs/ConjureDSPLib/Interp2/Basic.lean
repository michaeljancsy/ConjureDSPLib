module

public import Aeneas
public import Mathlib.Data.List.Rotate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Polyphase 2x interpolation: facts shared by every version

The formulas are written once, for any number type `α` with a zero `z`, a multiplication `mul` and
an accumulating step `mac t x s`: `s + t * x` with two roundings for the plain functions, or the
fused `t * x + s` with one, in binary64 or binary32. This file defines

* `dot`: a sum of products in the code's order, started from the first product;
* `tapCount`: how many taps of one branch the code uses;
* `outSample`: one output sample;
* `zeroStuffed`: a signal with a zero after every sample;

and proves

1. `dot_zeroStuffed`: one branch applied to the samples and the whole filter applied to the
   zero-stuffed samples are related by any relation that skipping a zero sample respects;
2. `outSample_append_left`, `outSample_append_right`: an output sample does not depend on how the
   input is split into blocks;
3. `dot_error`, `dot_error_gamma`: the error bound of a sum of products against exact real
   arithmetic, from the error of each step;
4. `previous_mod`, `getD_rotate`, `history_step`: reading and writing the circular buffer.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.interp2

variable {α : Type}

/-- The sum of the products of `t n` and `x n` for `n < K`, in the code's order: the product for
`n = 0`, then one step `mac (t n) (x n) s` for `n = 1, 2, …`, `s` being the sum so far. It is `z`
for `K = 0`. -/
def dot (z : α) (mul : α → α → α) (mac : α → α → α → α) (t x : ℕ → α) : ℕ → α
  | 0 => z
  | 1 => mul (t 0) (x 0)
  | K + 2 => mac (t (K + 1)) (x (K + 1)) (dot z mul mac t x (K + 1))

/-- The number of taps used in the branch of parity `p` (0 for the even-indexed taps, 1 for the
odd-indexed ones) of a filter of `N` taps, with a history of `L` samples:
`min ⌈(N - p) / 2⌉ L`. -/
def tapCount (N L p : ℕ) : ℕ := min ((N + 1 - p) / 2) L

/-- Output sample `k`, for the filter `h` and the signal `S`, of which the first `L` samples are
the history before the block and the rest the input: with `p = k mod 2` and `m = ⌊k/2⌋`, the sum of
`h[2n + p] · S[L + m - n]` for `n < tapCount h.length L p`, in the order of `dot`. Indices past the
end of a list would read `z`; none is used when `L + m < S.length`. -/
def outSample (z : α) (mul : α → α → α) (mac : α → α → α → α) (h S : List α) (L k : ℕ) : α :=
  dot z mul mac (fun n => h.getD (2 * n + k % 2) z) (fun n => S.getD (L + k / 2 - n) z)
    (tapCount h.length L (k % 2))

/-- The signal `x` with a zero after every sample: `x (k / 2)` at even `k`, `z` at odd `k`. -/
def zeroStuffed (z : α) (x : ℕ → α) (k : ℕ) : α := if k % 2 = 0 then x (k / 2) else z

/-- One more term. -/
theorem dot_succ (z : α) (mul : α → α → α) (mac : α → α → α → α) (t x : ℕ → α) (K : ℕ)
    (hK : 0 < K) : dot z mul mac t x (K + 1) = mac (t K) (x K) (dot z mul mac t x K) := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  rfl

/-- `dot` depends only on the first `K` taps and samples. -/
theorem dot_congr (z : α) (mul : α → α → α) (mac : α → α → α → α) (t t' x x' : ℕ → α) (K : ℕ)
    (ht : ∀ n < K, t n = t' n) (hx : ∀ n < K, x n = x' n) :
    dot z mul mac t x K = dot z mul mac t' x' K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp only [dot, ht 0 (by omega), hx 0 (by omega)]
    · rw [dot_succ _ _ _ _ _ _ hK, dot_succ _ _ _ _ _ _ hK, ht K (by omega), hx K (by omega),
        ih (fun n hn => ht n (by omega)) (fun n hn => hx n (by omega))]

/-- **One branch against the whole filter on the zero-stuffed signal.** Let `R` be a relation that
holds between `z` and `z`, that the steps respect, and that a step with the sample `z` keeps, for
taps satisfying `P`. Then for `N ≤ 2c + 1` taps that satisfy `P`, the branch of parity `p` applied
to `x c, x (c - 1), …` is related to the whole filter applied to the zero-stuffed signal at
`2c + p, 2c + p - 1, …`. -/
theorem dot_zeroStuffed (z : α) (mul : α → α → α) (mac : α → α → α → α) (R : α → α → Prop)
    (P : α → Prop) (hrefl : ∀ s, R s s) (hskip₀ : ∀ a, P a → R z (mul a z))
    (hskip : ∀ a s s', P a → R s s' → R s (mac a z s'))
    (hstep : ∀ a b s s', R s s' → R (mac a b s) (mac a b s'))
    (hfirst : ∀ a b s', R z s' → R (mul a b) (mac a b s'))
    (t x : ℕ → α) (c p N : ℕ) (hp : p < 2) (hN : N ≤ 2 * c + 1) (ht : ∀ j < N, P (t j)) :
    R (dot z mul mac (fun n => t (2 * n + p)) (fun n => x (c - n)) ((N + 1 - p) / 2))
      (dot z mul mac t (fun j => zeroStuffed z x (2 * c + p - j)) N) := by
  induction N with
  | zero =>
    rw [show (0 + 1 - p) / 2 = 0 by omega]
    exact hrefl z
  | succ N ih =>
    have ih := ih (by omega) (fun j hj => ht j (by omega))
    by_cases hj : N % 2 = p
    · -- Tap `N` belongs to the branch, and meets sample `c - n`.
      obtain ⟨n, hn⟩ : ∃ n, N = 2 * n + p := ⟨N / 2, by omega⟩
      have e1 : (N + 1 + 1 - p) / 2 = n + 1 := by omega
      have e2 : (N + 1 - p) / 2 = n := by omega
      have e3 : zeroStuffed z x (2 * c + p - N) = x (c - n) := by
        unfold zeroStuffed
        rw [ite_eq_left (by omega : (2 * c + p - N) % 2 = 0)]
        congr 1
        omega
      rw [e1]
      rw [e2] at ih
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · rcases Nat.eq_zero_or_pos N with rfl | hN0
        · obtain rfl : p = 0 := by omega
          simp only [dot]
          rw [e3]
          exact hrefl _
        · rw [dot_succ _ _ _ _ _ N hN0]
          simp only [dot] at ih ⊢
          rw [e3, show 2 * 0 + p = N by omega]
          exact hfirst _ _ _ ih
      · rw [dot_succ _ _ _ _ _ n hn0, dot_succ _ _ _ _ _ N (by omega)]
        rw [e3, ← hn]
        exact hstep _ _ _ _ ih
    · -- Tap `N` meets an inserted zero.
      have e1 : (N + 1 + 1 - p) / 2 = (N + 1 - p) / 2 := by omega
      have e3 : zeroStuffed z x (2 * c + p - N) = z := by
        unfold zeroStuffed
        rw [ite_eq_right (by omega : ¬ (2 * c + p - N) % 2 = 0)]
      rw [e1]
      rcases Nat.eq_zero_or_pos N with rfl | hN0
      · rw [show (0 + 1 - p) / 2 = 0 by omega]
        simp only [dot]
        rw [e3]
        exact hskip₀ _ (ht 0 (by omega))
      · rw [dot_succ _ _ _ _ _ N hN0]
        rw [e3]
        exact hskip _ _ _ (ht N (by omega)) ih

/-! ## Splitting the input into blocks -/

/-- An output sample does not depend on the samples after its own. -/
theorem outSample_append_left (z : α) (mul : α → α → α) (mac : α → α → α → α) (h S T : List α)
    (L k : ℕ) (hk : L + k / 2 < S.length) :
    outSample z mul mac h (S ++ T) L k = outSample z mul mac h S L k := by
  refine dot_congr _ _ _ _ _ _ _ _ (fun _ _ => rfl) fun n _ => ?_
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by omega)]

/-- Output sample `k` of a second block, whose history is what the first block of `n₁` samples
left, is output sample `2·n₁ + k` of the whole signal. -/
theorem outSample_append_right (z : α) (mul : α → α → α) (mac : α → α → α → α) (h S T : List α)
    (L n₁ k : ℕ) (hS : S.length = L + n₁) :
    outSample z mul mac h (S.drop n₁ ++ T) L k = outSample z mul mac h (S ++ T) L (2 * n₁ + k) := by
  unfold outSample
  rw [show (2 * n₁ + k) % 2 = k % 2 by omega]
  refine dot_congr _ _ _ _ _ _ _ _ (fun _ _ => rfl) fun n hn => ?_
  have hnL : n < L := lt_of_lt_of_le hn (Nat.min_le_right _ _)
  simp only [List.getD_eq_getElem?_getD]
  rw [← List.drop_append_of_le_length (by omega), List.getElem?_drop]
  congr 2
  omega

/-! ## The rounding error of a sum of products -/

open Finset in
/-- **The error of `dot`.** Let `val` give the real value of a number and `fin` say that it is
finite. Suppose that a finite product is within `u·|a·b| + η` of the exact one, and that when a step
`mac a b s` is finite, so is `s`, and the step is within
`u·|s + a·b| + (u + u²)·|a·b| + (2 + u)·η` of the exact `s + a·b`. Then a finite `dot` of `K` terms
is within `((1 + u)^K - 1)·Σ |t n · x n| + 2·K·(1 + u)^K·η` of the exact `Σ t n · x n`. -/
theorem dot_error (z : α) (mul : α → α → α) (mac : α → α → α → α) (val : α → ℝ) (fin : α → Prop)
    (u η : ℝ) (hu : 0 ≤ u) (hη : 0 ≤ η) (hz : val z = 0)
    (hmul : ∀ a b, fin (mul a b) → |val (mul a b) - val a * val b| ≤ u * |val a * val b| + η)
    (hmac : ∀ a b s, fin (mac a b s) → fin s ∧
      |val (mac a b s) - (val s + val a * val b)| ≤
        u * |val s + val a * val b| + (u + u ^ 2) * |val a * val b| + (2 + u) * η)
    (t x : ℕ → α) (K : ℕ) (hfin : fin (dot z mul mac t x K)) :
    |val (dot z mul mac t x K) - ∑ n ∈ range K, val (t n) * val (x n)| ≤
      ((1 + u) ^ K - 1) * ∑ n ∈ range K, |val (t n) * val (x n)| + 2 * K * (1 + u) ^ K * η := by
  induction K with
  | zero => simp [dot, hz]
  | succ K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have h := hmul _ _ hfin
      simp only [dot, zero_add, sum_range_one, pow_one, Nat.cast_one]
      nlinarith [mul_nonneg hu hη]
    · rw [dot_succ _ _ _ _ _ _ hK] at hfin ⊢
      obtain ⟨hs, h⟩ := hmac _ _ _ hfin
      have ih := ih hs
      rw [sum_range_succ, sum_range_succ]
      have hY := abs_sum_le_sum_abs (fun n => val (t n) * val (x n)) (range K)
      have hQ : 1 + u ≤ (1 + u) ^ K := le_self_pow₀ (by linarith) (by omega)
      have hA : 0 ≤ ∑ n ∈ range K, |val (t n) * val (x n)| :=
        sum_nonneg fun _ _ => abs_nonneg _
      generalize val (dot z mul mac t x K) = s at h ih
      generalize val (mac _ _ _) = r at h ⊢
      generalize (∑ n ∈ range K, |val (t n) * val (x n)|) = A at ih hY hA ⊢
      generalize (∑ n ∈ range K, val (t n) * val (x n)) = Y at ih hY ⊢
      generalize val (t K) * val (x K) = T at h ⊢
      rw [pow_succ]
      generalize (1 + u) ^ K = Q at hQ ih ⊢
      push_cast
      have hT := abs_nonneg T
      have h1 : |s + T| ≤ A + |T| + |s - Y| := by
        calc |s + T| = |Y + T + (s - Y)| := by ring_nf
          _ ≤ |Y| + |T| + |s - Y| := (abs_add_le _ _).trans (by linarith [abs_add_le Y T])
          _ ≤ _ := by linarith
      have h2 : |r - (Y + T)| ≤ |r - (s + T)| + |s - Y| := by
        calc |r - (Y + T)| = |(r - (s + T)) + (s - Y)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have h3 : |r - (Y + T)| ≤
          (1 + u) * |s - Y| + u * A + (2 * u + u ^ 2) * |T| + (2 + u) * η := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hu]
      have h4 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + u)
      have h5 : (2 * u + u ^ 2) * |T| ≤ (Q * (1 + u) - 1) * |T| := by
        refine mul_le_mul_of_nonneg_right ?_ hT
        nlinarith
      have h6 : (2 + u) * η ≤ 2 * (Q * (1 + u)) * η := by
        refine mul_le_mul_of_nonneg_right ?_ hη
        nlinarith
      calc |r - (Y + T)| ≤ _ := h3
        _ ≤ (1 + u) * ((Q - 1) * A + 2 * K * Q * η) + u * A + (Q * (1 + u) - 1) * |T| +
            2 * (Q * (1 + u)) * η := by linarith
        _ = _ := by ring

/-- A step `s + a·b` with two roundings: with `T` the exact product `a·b`, `p` the rounded product
and `r` the rounded sum of `s` and `p`. -/
theorem two_roundings (r s p T u η : ℝ) (hu : 0 ≤ u) (hp : |p - T| ≤ u * |T| + η)
    (hr : |r - (s + p)| ≤ u * |s + p| + η) :
    |r - (s + T)| ≤ u * |s + T| + (u + u ^ 2) * |T| + (2 + u) * η := by
  have h1 : |r - (s + T)| ≤ |r - (s + p)| + |p - T| := by
    calc |r - (s + T)| = |(r - (s + p)) + (p - T)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h2 : |s + p| ≤ |s + T| + |p - T| := by
    calc |s + p| = |(s + T) + (p - T)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  nlinarith [mul_le_mul_of_nonneg_left h2 hu, mul_le_mul_of_nonneg_left hp hu]

/-- `γ = K·u/(1 - K·u)`, the usual constant for `K` roundings of relative error `u`. -/
noncomputable def gamma_real (u : ℝ) (K : ℕ) : ℝ := K * u / (1 - K * u)

/-- `(1 + u)^K ≤ 1 + γ` with `γ = K·u/(1 - K·u)`, when `K·u < 1`. -/
theorem one_add_pow_le_gamma (u : ℝ) (K : ℕ) (hu : 0 ≤ u) (hK : K * u < 1) :
    (1 + u) ^ K ≤ 1 + gamma_real u K := by
  unfold gamma_real
  have hd : 0 < 1 - K * u := by linarith
  have h1 : 1 + K * u / (1 - K * u) = 1 / (1 - K * u) := by field_simp; ring
  rw [h1, le_div_iff₀ hd]
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · simp
  have hu1 : u < 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK0
    nlinarith
  have h2 : 1 - K * u ≤ (1 - u) ^ K := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -u) K
    rw [← sub_eq_add_neg] at this
    linarith
  calc (1 + u) ^ K * (1 - K * u) ≤ (1 + u) ^ K * (1 - u) ^ K :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (1 - u ^ 2) ^ K := by rw [← mul_pow]; ring_nf
    _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)

open Finset in
/-- `dot_error` with the usual constant: when `K·u < 1`, with `γ = K·u/(1 - K·u)`, a finite `dot` of
`K` terms is within `γ·Σ |t n · x n| + 2·K·(1 + γ)·η` of the exact `Σ t n · x n`. -/
theorem dot_error_gamma (z : α) (mul : α → α → α) (mac : α → α → α → α) (val : α → ℝ)
    (fin : α → Prop) (u η : ℝ) (hu : 0 ≤ u) (hη : 0 ≤ η) (hz : val z = 0)
    (hmul : ∀ a b, fin (mul a b) → |val (mul a b) - val a * val b| ≤ u * |val a * val b| + η)
    (hmac : ∀ a b s, fin (mac a b s) → fin s ∧
      |val (mac a b s) - (val s + val a * val b)| ≤
        u * |val s + val a * val b| + (u + u ^ 2) * |val a * val b| + (2 + u) * η)
    (t x : ℕ → α) (K : ℕ) (hK : K * u < 1) (hfin : fin (dot z mul mac t x K)) :
    |val (dot z mul mac t x K) - ∑ n ∈ range K, val (t n) * val (x n)| ≤
      gamma_real u K * ∑ n ∈ range K, |val (t n) * val (x n)| +
        2 * K * (1 + gamma_real u K) * η := by
  have h := dot_error z mul mac val fin u η hu hη hz hmul hmac t x K hfin
  have hg := one_add_pow_le_gamma u K hu hK
  refine h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => abs_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) hη

/-- Lean's unpacked fused multiply-add, in any format, is not finite when an operand is not. -/
theorem unpacked_fma_not_finite (spec : Float.Model.Format) (a b s : Float.Model.UnpackedFloat)
    (h : a.isFinite = true → b.isFinite = true → s.isFinite = false) :
    (Float.Model.UnpackedFloat.fma spec a b s).isFinite = false := by
  cases a <;> cases b <;> cases s <;>
    first
    | rfl
    | (simp [Float.Model.UnpackedFloat.isFinite] at h; done)
    | (change (ite _ _ _ : Float.Model.UnpackedFloat).isFinite = false
       split <;> rfl)

/-! ## Indices in the circular buffer -/

/-- Moving one place back in a circular buffer of `L` samples: the index before
`(p + L - n) mod L` is `(p + L - (n + 1)) mod L`. -/
theorem previous_mod (L p n : ℕ) (hL : 0 < L) (hn : n < L) :
    (p + L - (n + 1)) % L = if (p + L - n) % L = 0 then L - 1 else (p + L - n) % L - 1 := by
  obtain ⟨a, ha⟩ : ∃ a, p + L - n = a + 1 := ⟨p + L - n - 1, by omega⟩
  rw [show p + L - (n + 1) = a by omega, ha]
  have hx := Nat.mod_lt a hL
  rcases (by omega : a % L + 1 = L ∨ a % L + 1 < L) with h | h
  · have : (a + 1) % L = 0 := by
      rw [← Nat.mod_add_mod, h, Nat.mod_self]
    simp only [this, ↓reduceIte]
    omega
  · have : (a + 1) % L = a % L + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt h]
    simp [this]

/-- Reading the buffer `n + 1` places behind `p` is reading it in time order from `p`, `n` samples
before the end. -/
theorem getD_rotate (z : α) (l : List α) (p n : ℕ) (hn : n < l.length) :
    (l.rotate p).getD (l.length - 1 - n) z = l.getD ((p + l.length - (n + 1)) % l.length) z := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_rotate (by omega)]
  congr 3
  omega

/-- The new history after one more sample: with `S` the whole signal, `L` samples of history first,
the history that ends just before sample `L + m` of `S` gains that sample. -/
theorem history_step {α : Type} (S : List α) (L m : ℕ) (hm : L + m < S.length) :
    ((S.take (L + m)).drop m ++ [S[L + m]]).drop 1 = (S.take (L + (m + 1))).drop (m + 1) := by
  rw [← List.drop_append_of_le_length (by simp; omega), List.drop_drop, ← Nat.add_assoc,
    List.take_succ_eq_append_getElem hm]

end conjure_dsp_lib.interp2

end
