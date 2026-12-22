module

public import Aeneas
public import Mathlib.Tactic

/-!
# The real FFT: the passes, for any kind of number

The definitions here are the algorithm of `src/fft_real.rs`, written from its doc comments for any
type `α` with `+`, `-` and `*`, in the code's order and grouping. `SpecF64.lean` and `SpecF32.lean`
prove that the translated code computes them with `α` Lean's `Float` and `Float32`; `Exact.lean`
proves that with `α` the real numbers they are the DFT and its inverse. A buffer is a function
`ℕ → α` here, of which the first `n = 2^bits` values matter.

1. `trigLen` and `Valid`: the table's length, and the buffer sizes the functions accept.
2. `rev` and `revSucc`: the bit-reversed index, and the one after it; `rev_lt`, `rev_rev`,
   `revSucc_rev`.
3. `forward` and `inverse`, from the passes, each a function on one block (`direct4`, `direct8`,
   `directBlock`, `inverseBlock`, `inverse8`, `inverse4`) applied to every block (`blocks`).
4. That each pass, and each transform, depends only on the first `n` values (`blocks_congr`,
   `forward_congr`, `inverse_congr`), and the list and index facts of the loops.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.fft_real

/-! ## Sizes -/

/-- The number of entries of the cosine table for size `n`: `n/2 - 4` for `n ≥ 16`, else `0`. -/
def trigLen (n : ℕ) : ℕ := if 16 ≤ n then n / 2 - 4 else 0

/-- A longer transform needs a table at least as long. -/
theorem trigLen_mono {m n : ℕ} (h : m ≤ n) : trigLen m ≤ trigLen n := by
  unfold trigLen; split_ifs <;> omega

/-- `n` is a size the functions accept: `2^bits` with `bits ≤ 30`. -/
def ValidSize (n : ℕ) : Prop := ∃ bits ≤ 30, n = 2 ^ bits

/-- The sizes `forward_*` and `inverse_*` accept, for an input of `n` elements, an output of
`out`, a scratch buffer of `scratch` and a table of `trig`. -/
def Valid (n out scratch trig : ℕ) : Prop :=
  ValidSize n ∧ out = n ∧ n ≤ scratch ∧ trigLen n ≤ trig

theorem trigLen_two_pow (b : ℕ) : trigLen (2 ^ (b + 3)) = 2 ^ (b + 2) - 4 := by
  unfold trigLen
  have h : 2 ^ (b + 3) = 2 * 2 ^ (b + 2) := by ring
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · norm_num
  · have : 2 ^ 3 ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [ite_eq_left (by omega)]
    omega

/-! ## Bit reversal -/

/-- `rev bits k`: the lowest `bits` binary digits of `k` in the opposite order. -/
def rev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b + 1, k => k % 2 * 2 ^ b + rev b (k / 2)

/-- What `next_reversed` computes for `n = 2^bits`: adds 1 to `r` with the carry going from the
highest digit down. -/
def revSucc : ℕ → ℕ → ℕ
  | 0, r => r
  | b + 1, r => if 2 ^ b ≤ r then revSucc b (r - 2 ^ b) else r + 2 ^ b

theorem rev_lt (b k : ℕ) : rev b k < 2 ^ b := by
  induction b generalizing k with
  | zero => simp [rev]
  | succ b ih =>
    have := ih (k / 2)
    have h2 : k % 2 * 2 ^ b ≤ 1 * 2 ^ b := Nat.mul_le_mul_right _ (by omega)
    rw [rev, pow_succ]
    omega

theorem rev_zero (b : ℕ) : rev b 0 = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => simp [rev, ih]

theorem revSucc_lt (b r : ℕ) (hr : r < 2 ^ b) : revSucc b r < 2 ^ b := by
  induction b generalizing r with
  | zero => simpa [revSucc] using hr
  | succ b ih =>
    rw [pow_succ] at hr ⊢
    rw [revSucc]
    split_ifs with h
    · have := ih (r - 2 ^ b) (by omega)
      omega
    · omega

/-- The index after the bit-reversed `k` is the bit-reversed `k + 1`. -/
theorem revSucc_rev (b k : ℕ) (hk : k + 1 < 2 ^ b) : revSucc b (rev b k) = rev b (k + 1) := by
  induction b generalizing k with
  | zero => simp at hk
  | succ b ih =>
    rw [pow_succ] at hk
    have hlt := rev_lt b (k / 2)
    rw [rev, rev, revSucc]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [ite_eq_right (by rw [h]; omega), h, show (k + 1) % 2 = 1 by omega,
        show (k + 1) / 2 = k / 2 by omega]
      ring
    · rw [ite_eq_left (by rw [h]; omega), h, show (k + 1) % 2 = 0 by omega,
        show (k + 1) / 2 = k / 2 + 1 by omega, one_mul, Nat.add_sub_cancel_left,
        ih _ (by omega)]
      simp

/-- The bit-reversed index, with the highest digit of `k` taken first. -/
theorem rev_succ_high (b k : ℕ) (hk : k < 2 ^ (b + 1)) :
    rev (b + 1) k = 2 * rev b (k % 2 ^ b) + k / 2 ^ b := by
  induction b generalizing k with
  | zero =>
    have : k < 2 := by simpa using hk
    simp [rev, Nat.mod_eq_of_lt this]
  | succ b ih =>
    have hk2 : k / 2 < 2 ^ (b + 1) := by rw [pow_succ] at hk; omega
    rw [rev, ih _ hk2, rev, Nat.div_div_eq_div_mul, ← pow_succ',
      Nat.mod_mod_of_dvd _ (by rw [pow_succ]; exact Dvd.intro_left _ rfl)]
    have h : k / 2 % 2 ^ b = k % 2 ^ (b + 1) / 2 := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    rw [h]
    ring

/-- Reversing the digits twice gives the index back. -/
theorem rev_rev (b k : ℕ) (hk : k < 2 ^ b) : rev b (rev b k) = k := by
  induction b generalizing k with
  | zero => simp [rev]; simp at hk; omega
  | succ b ih =>
    have hlt := rev_lt b (k / 2)
    have hk2 : k / 2 < 2 ^ b := by rw [pow_succ] at hk; omega
    rw [rev_succ_high _ _ (rev_lt _ _), rev]
    rw [Nat.add_comm (k % 2 * 2 ^ b), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt,
      ih _ hk2, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt]
    omega

/-! ## The passes -/

section Passes

variable {α : Type} [Add α] [Sub α] [Mul α]

/-- One block of passes 1 and 2 of the forward transform, output `r = 0, …, 3`. -/
def direct4 (x0 x1 x2 x3 : α) : ℕ → α
  | 0 => (x0 + x1) + (x2 + x3)
  | 1 => x0 - x1
  | 2 => (x0 + x1) - (x2 + x3)
  | _ => x2 - x3

/-- One block of pass 3 of the forward transform, output `r = 0, …, 7`, with `q` for `√2/2`. -/
def direct8 (q : α) (s : ℕ → α) : ℕ → α
  | 0 => s 0 + s 4
  | 1 => s 1 + (s 5 - s 7) * q
  | 2 => s 2
  | 3 => s 1 - (s 5 - s 7) * q
  | 4 => s 0 - s 4
  | 5 => (s 5 + s 7) * q + s 3
  | 6 => s 6
  | _ => (s 5 + s 7) * q - s 3

/-- One block of a later pass of the forward transform, output `r = 0, …, 4h - 1`: `nbr = 2h`,
and `t i` is the table's level, so that `c = t i` and `s = t (h - i)` in the code. -/
def directBlock (t : ℕ → α) (h : ℕ) (s : ℕ → α) (r : ℕ) : α :=
  if r = 0 then s 0 + s (2 * h)
  else if r < h then
    s r + (s (2 * h + r) * t r - s (3 * h + r) * t (h - r))
  else if r = h then s h
  else if r < 2 * h then
    s (2 * h - r) - (s (2 * h + (2 * h - r)) * t (2 * h - r)
      - s (3 * h + (2 * h - r)) * t (h - (2 * h - r)))
  else if r = 2 * h then s 0 - s (2 * h)
  else if r < 3 * h then
    (s (2 * h + (r - 2 * h)) * t (h - (r - 2 * h)) + s (3 * h + (r - 2 * h)) * t (r - 2 * h))
      + s (h + (r - 2 * h))
  else if r = 3 * h then s (3 * h)
  else
    (s (2 * h + (4 * h - r)) * t (h - (4 * h - r)) + s (3 * h + (4 * h - r)) * t (4 * h - r))
      - s (h + (4 * h - r))

/-- One block of an earlier pass of the inverse transform, output `r = 0, …, 4h - 1`, with `two`
for `2`. -/
def inverseBlock (two : α) (t : ℕ → α) (h : ℕ) (s : ℕ → α) (r : ℕ) : α :=
  if r = 0 then s 0 + s (2 * h)
  else if r < h then s r + s (2 * h - r)
  else if r = h then s h * two
  else if r < 2 * h then s (2 * h + (r - h)) - s (4 * h - (r - h))
  else if r = 2 * h then s 0 - s (2 * h)
  else if r < 3 * h then
    (s (r - 2 * h) - s (2 * h - (r - 2 * h))) * t (r - 2 * h)
      + (s (2 * h + (r - 2 * h)) + s (4 * h - (r - 2 * h))) * t (h - (r - 2 * h))
  else if r = 3 * h then s (3 * h) * two
  else
    (s (2 * h + (r - 3 * h)) + s (4 * h - (r - 3 * h))) * t (r - 3 * h)
      - (s (r - 3 * h) - s (2 * h - (r - 3 * h))) * t (h - (r - 3 * h))

/-- One block of pass 3 of the inverse transform, output `r = 0, …, 7`. -/
def inverse8 (q two : α) (s : ℕ → α) : ℕ → α
  | 0 => s 0 + s 4
  | 1 => s 1 + s 3
  | 2 => s 2 * two
  | 3 => s 5 - s 7
  | 4 => s 0 - s 4
  | 5 => ((s 1 - s 3) + (s 5 + s 7)) * q
  | 6 => s 6 * two
  | _ => ((s 5 + s 7) - (s 1 - s 3)) * q

/-- One block of the last two passes of the inverse transform, output `r = 0, …, 3` (which goes
to the bit-reversed index). -/
def inverse4 (two : α) (s : ℕ → α) : ℕ → α
  | 0 => (s 0 + s 2) + s 1 * two
  | 1 => (s 0 + s 2) - s 1 * two
  | 2 => (s 0 - s 2) + s 3 * two
  | _ => (s 0 - s 2) - s 3 * two

/-- Applies `B` to each block of `m` values: output `k` is output `k % m` of `B` on the block
`k / m`. -/
def blocks (m : ℕ) (B : (ℕ → α) → ℕ → α) (s : ℕ → α) (k : ℕ) : α :=
  B (fun r => s (m * (k / m) + r)) (k % m)

/-- Passes 1 and 2 of the forward transform, with the bit reversal. -/
def directPass12 (bits : ℕ) (x : ℕ → α) : ℕ → α :=
  blocks 4 (fun s => direct4 (s 0) (s 1) (s 2) (s 3)) (fun k => x (rev bits k))

/-- The last two passes of the inverse transform, with the bit reversal. -/
def inversePass12 (two : α) (bits : ℕ) (s : ℕ → α) (k : ℕ) : α :=
  blocks 4 (inverse4 two) s (rev bits k)

/-- The level of the table used by the passes with `nbr = 2h`: `i ↦ trig (h - 4 + i)`. -/
def level (trig : ℕ → α) (h i : ℕ) : α := trig (h - 4 + i)

/-- The forward transform of size `2^(b+3)` after passes 1, 2, 3 and `j` later ones. -/
def directPasses (q : α) (trig : ℕ → α) (bits : ℕ) (x : ℕ → α) : ℕ → ℕ → α
  | 0 => blocks 8 (direct8 q) (directPass12 bits x)
  | j + 1 => blocks (4 * 2 ^ (j + 2)) (directBlock (level trig (2 ^ (j + 2))) (2 ^ (j + 2)))
      (directPasses q trig bits x j)

/-- The inverse transform of size `2^(b+3)` after its first `j` passes. -/
def inversePasses (two : α) (trig : ℕ → α) (b : ℕ) (f : ℕ → α) : ℕ → ℕ → α
  | 0 => f
  | j + 1 => blocks (4 * 2 ^ (b + 1 - j))
      (inverseBlock two (level trig (2 ^ (b + 1 - j))) (2 ^ (b + 1 - j)))
      (inversePasses two trig b f j)

/-- **The forward transform** of size `2^bits`: `q` is `√2/2`, `trig` the cosine table. -/
def forward (q : α) (trig : ℕ → α) (bits : ℕ) (x : ℕ → α) : ℕ → α :=
  match bits with
  | 0 => x
  | 1 => fun k => if k = 0 then x 0 + x 1 else x 0 - x 1
  | 2 => direct4 (x 0) (x 2) (x 1) (x 3)
  | b + 3 => directPasses q trig (b + 3) x b

/-- **The inverse transform** of size `2^bits`: `q` is `√2/2`, `two` is `2`, `trig` the cosine
table. -/
def inverse (q two : α) (trig : ℕ → α) (bits : ℕ) (f : ℕ → α) : ℕ → α :=
  match bits with
  | 0 => f
  | 1 => fun k => if k = 0 then f 0 + f 1 else f 0 - f 1
  | 2 => fun k => inverse4 two f (rev 2 k)
  | b + 3 => inversePass12 two (b + 3)
      (blocks 8 (inverse8 q two) (inversePasses two trig b f b))

/-! ### The outputs of a block, one by one -/

theorem directBlock_zero (t : ℕ → α) {h : ℕ} (s : ℕ → α) :
    directBlock t h s 0 =
      s 0 + s (2 * h) := by
  unfold directBlock; split_ifs <;> first | omega | rfl

theorem directBlock_h (t : ℕ → α) {h : ℕ} (s : ℕ → α) (hh : 0 < h) :
    directBlock t h s h =
      s h := by
  unfold directBlock; split_ifs <;> first | omega | rfl

theorem directBlock_two_h (t : ℕ → α) {h : ℕ} (s : ℕ → α) (hh : 0 < h) :
    directBlock t h s (2 * h) =
      s 0 - s (2 * h) := by
  unfold directBlock; split_ifs <;> first | omega | rfl

theorem directBlock_three_h (t : ℕ → α) {h : ℕ} (s : ℕ → α) (hh : 0 < h) :
    directBlock t h s (3 * h) =
      s (3 * h) := by
  unfold directBlock; split_ifs <;> first | omega | rfl

theorem directBlock_lo (t : ℕ → α) {h : ℕ} (s : ℕ → α) {i : ℕ}
    (hi : 0 < i) (hi2 : i < h) :
    directBlock t h s i =
      s i + (s (2 * h + i) * t i - s (3 * h + i) * t (h - i)) := by
  unfold directBlock; split_ifs <;> first | omega | rfl

theorem directBlock_two_h_sub (t : ℕ → α) {h : ℕ} (s : ℕ → α) {i : ℕ}
    (hi : 0 < i) (hi2 : i < h) :
    directBlock t h s (2 * h - i) =
      s i - (s (2 * h + i) * t i - s (3 * h + i) * t (h - i)) := by
  unfold directBlock
  rw [show 2 * h - (2 * h - i) = i by omega]
  split_ifs <;> first | omega | rfl

theorem directBlock_two_h_add (t : ℕ → α) {h : ℕ} (s : ℕ → α) {i : ℕ}
    (hi : 0 < i) (hi2 : i < h) :
    directBlock t h s (2 * h + i) =
      (s (2 * h + i) * t (h - i) + s (3 * h + i) * t i) + s (h + i) := by
  unfold directBlock
  rw [show 2 * h + i - 2 * h = i by omega]
  split_ifs <;> first | omega | rfl

theorem directBlock_four_h_sub (t : ℕ → α) {h : ℕ} (s : ℕ → α) {i : ℕ}
    (hi : 0 < i) (hi2 : i < h) :
    directBlock t h s (4 * h - i) =
      (s (2 * h + i) * t (h - i) + s (3 * h + i) * t i) - s (h + i) := by
  unfold directBlock
  rw [show 4 * h - (4 * h - i) = i by omega]
  split_ifs <;> first | omega | rfl

theorem inverseBlock_zero (two : α) (t : ℕ → α) {h : ℕ} (s : ℕ → α) :
    inverseBlock two t h s 0 =
      s 0 + s (2 * h) := by
  unfold inverseBlock; split_ifs <;> first | omega | rfl

theorem inverseBlock_h (two : α) (t : ℕ → α) {h : ℕ} (s : ℕ → α) (hh : 0 < h) :
    inverseBlock two t h s h =
      s h * two := by
  unfold inverseBlock; split_ifs <;> first | omega | rfl

theorem inverseBlock_two_h (two : α) (t : ℕ → α) {h : ℕ} (s : ℕ → α) (hh : 0 < h) :
    inverseBlock two t h s (2 * h) =
      s 0 - s (2 * h) := by
  unfold inverseBlock; split_ifs <;> first | omega | rfl

theorem inverseBlock_three_h (two : α) (t : ℕ → α) {h : ℕ} (s : ℕ → α) (hh : 0 < h) :
    inverseBlock two t h s (3 * h) =
      s (3 * h) * two := by
  unfold inverseBlock; split_ifs <;> first | omega | rfl

theorem inverseBlock_lo (two : α) (t : ℕ → α) {h : ℕ} (s : ℕ → α) {i : ℕ}
    (hi : 0 < i) (hi2 : i < h) :
    inverseBlock two t h s i =
      s i + s (2 * h - i) := by
  unfold inverseBlock; split_ifs <;> first | omega | rfl

theorem inverseBlock_h_add (two : α) (t : ℕ → α) {h : ℕ} (s : ℕ → α) {i : ℕ}
    (hi : 0 < i) (hi2 : i < h) :
    inverseBlock two t h s (h + i) =
      s (2 * h + i) - s (4 * h - i) := by
  unfold inverseBlock
  rw [show h + i - h = i by omega]
  split_ifs <;> first | omega | rfl

theorem inverseBlock_two_h_add (two : α) (t : ℕ → α) {h : ℕ} (s : ℕ → α) {i : ℕ}
    (hi : 0 < i) (hi2 : i < h) :
    inverseBlock two t h s (2 * h + i) =
      (s i - s (2 * h - i)) * t i + (s (2 * h + i) + s (4 * h - i)) * t (h - i) := by
  unfold inverseBlock
  rw [show 2 * h + i - 2 * h = i by omega]
  split_ifs <;> first | omega | rfl

theorem inverseBlock_three_h_add (two : α) (t : ℕ → α) {h : ℕ} (s : ℕ → α) {i : ℕ}
    (hi : 0 < i) (hi2 : i < h) :
    inverseBlock two t h s (3 * h + i) =
      (s (2 * h + i) + s (4 * h - i)) * t i - (s i - s (2 * h - i)) * t (h - i) := by
  unfold inverseBlock
  rw [show 3 * h + i - 3 * h = i by omega]
  split_ifs <;> first | omega | rfl

/-! ## Only the first `n` values matter -/

theorem block_lt {m n k r : ℕ} (hm : m ∣ n) (hk : k < n) (hr : r < m) : m * (k / m) + r < n := by
  obtain ⟨c, rfl⟩ := hm
  have h : k / m < c := Nat.div_lt_of_lt_mul hk
  have : m * (k / m) + m ≤ m * c := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ h
  omega

omit [Add α] [Sub α] [Mul α] in
/-- A pass by blocks of `m` gives the same first `n` values from buffers with the same first `n`
values, when `m` divides `n` and each block depends only on its own `m` values. -/
theorem blocks_congr {m n : ℕ} (hm : m ∣ n) (h0 : 0 < m) (B : (ℕ → α) → ℕ → α)
    (hB : ∀ s s' : ℕ → α, (∀ r < m, s r = s' r) → ∀ r < m, B s r = B s' r) {s s' : ℕ → α}
    (h : ∀ k < n, s k = s' k) : ∀ k < n, blocks m B s k = blocks m B s' k :=
  fun k hk => hB _ _ (fun _ hr => h _ (block_lt hm hk hr)) _ (Nat.mod_lt k h0)

theorem direct8_congr (q : α) (s s' : ℕ → α) (h : ∀ r < 8, s r = s' r) :
    ∀ r < 8, direct8 q s r = direct8 q s' r := by
  intro r _
  unfold direct8
  split <;> simp [h]

theorem inverse8_congr (q two : α) (s s' : ℕ → α) (h : ∀ r < 8, s r = s' r) :
    ∀ r < 8, inverse8 q two s r = inverse8 q two s' r := by
  intro r _
  unfold inverse8
  split <;> simp [h]

theorem inverse4_congr (two : α) (s s' : ℕ → α) (h : ∀ r < 4, s r = s' r) :
    ∀ r < 4, inverse4 two s r = inverse4 two s' r := by
  intro r _
  unfold inverse4
  split <;> simp [h]

theorem directBlock_congr (t : ℕ → α) (h : ℕ) (s s' : ℕ → α) (hs : ∀ r < 4 * h, s r = s' r) :
    ∀ r < 4 * h, directBlock t h s r = directBlock t h s' r := by
  intro r hr
  unfold directBlock
  split_ifs <;> (repeat rw [hs _ (by omega)])

theorem inverseBlock_congr (two : α) (t : ℕ → α) (h : ℕ) (s s' : ℕ → α)
    (hs : ∀ r < 4 * h, s r = s' r) :
    ∀ r < 4 * h, inverseBlock two t h s r = inverseBlock two t h s' r := by
  intro r hr
  unfold inverseBlock
  split_ifs <;> (repeat rw [hs _ (by omega)])

/-- The forward transform depends only on the first `n` values. -/
theorem forward_congr (q : α) (trig : ℕ → α) (bits : ℕ) {x x' : ℕ → α}
    (h : ∀ k < 2 ^ bits, x k = x' k) :
    ∀ k < 2 ^ bits, forward q trig bits x k = forward q trig bits x' k := by
  intro k hk
  match bits with
  | 0 => exact h k hk
  | 1 => simp only [forward]; rw [h 0 (by norm_num), h 1 (by norm_num)]
  | 2 =>
    simp only [forward]
    rw [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)]
  | b + 3 =>
    have h12 : directPass12 (b + 3) x = directPass12 (b + 3) x' := by
      unfold directPass12
      rw [show (fun k => x (rev (b + 3) k)) = fun k => x' (rev (b + 3) k) from
        funext fun k => h _ (rev_lt _ _)]
    have hp : ∀ j, directPasses q trig (b + 3) x j = directPasses q trig (b + 3) x' j := by
      intro j
      induction j with
      | zero => rw [directPasses, directPasses, h12]
      | succ j ih => rw [directPasses, directPasses, ih]
    exact congrFun (hp b) k

/-- The inverse transform depends only on the first `n` values. -/
theorem inverse_congr (q two : α) (trig : ℕ → α) (bits : ℕ)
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

end Passes

/-! ## Lists and slices -/

/-- A list as a function of the index (some fixed value past its end). -/
def vals {α : Type} [Inhabited α] (l : List α) (k : ℕ) : α := l[k]!

theorem vals_eq {α : Type} [Inhabited α] (l : List α) (k : ℕ) (h : k < l.length) :
    vals l k = l[k] := getElem!_pos l k h

/-- Reading a list after one write. -/
theorem vals_set {α : Type} [Inhabited α] (l : List α) (i k : ℕ) (a : α) (hi : i < l.length) :
    vals (l.set i a) k = if k = i then a else vals l k := by
  unfold vals
  split_ifs with h
  · subst h; simp [hi]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h),
      ← List.getElem!_eq_getElem?_getD]

/-- A list whose first `n` values are those of `g` and whose others are those of `l` is
`g 0, …, g (n - 1)` followed by the rest of `l`. -/
theorem eq_map_range_append {α : Type} [Inhabited α] (l' l : List α) (n : ℕ) (g : ℕ → α)
    (hl : l'.length = l.length) (hn : n ≤ l.length) (h1 : ∀ k < n, vals l' k = g k)
    (h2 : ∀ k, n ≤ k → vals l' k = vals l k) : l' = (List.range n).map g ++ l.drop n := by
  apply List.ext_getElem (by simp; omega)
  intro k hk hk'
  rw [← vals_eq l' k hk]
  rcases Nat.lt_or_ge k n with h | h
  · rw [h1 k h, List.getElem_append_left (by simpa using h)]
    simp
  · rw [h2 k h, List.getElem_append_right (by simpa using h), vals_eq l k (by omega)]
    simp [Nat.add_sub_cancel' h]

/-- The buffer positions a forward block at `b` with `nbr = 2h` has written after the butterflies
`1, …, i - 1`. -/
def DirectDone (b h i k : ℕ) : Prop :=
  (b < k ∧ k < b + i) ∨ (b + 2 * h < k + i ∧ k < b + 2 * h + i ∧ k ≠ b + 2 * h) ∨
    (b + 4 * h < k + i ∧ k < b + 4 * h)

instance (b h i k : ℕ) : Decidable (DirectDone b h i k) := by unfold DirectDone; infer_instance

theorem directDone_one (b h k : ℕ) : ¬ DirectDone b h 1 k := by unfold DirectDone; omega

theorem directDone_succ {b h i : ℕ} (hi : 0 < i) (hi2 : i < h) (k : ℕ) :
    DirectDone b h (i + 1) k ↔ DirectDone b h i k ∨ k = b + i ∨ k = b + (2 * h - i) ∨
      k = b + (2 * h + i) ∨ k = b + (4 * h - i) := by unfold DirectDone; omega

theorem directDone_h (b h k : ℕ) (hh : 0 < h) : DirectDone b h h k ↔
    (b ≤ k ∧ k < b + 4 * h) ∧ k ≠ b ∧ k ≠ b + h ∧ k ≠ b + 2 * h ∧ k ≠ b + 3 * h := by
  unfold DirectDone; omega

/-- The buffer positions an inverse block at `b` with `nbr = 2h` has written after the butterflies
`1, …, i - 1`. -/
def InverseDone (b h i k : ℕ) : Prop :=
  (b < k ∧ k < b + i) ∨ (b + h < k ∧ k < b + h + i) ∨
    (b + 2 * h < k ∧ k < b + 2 * h + i) ∨ (b + 3 * h < k ∧ k < b + 3 * h + i)

instance (b h i k : ℕ) : Decidable (InverseDone b h i k) := by unfold InverseDone; infer_instance

theorem inverseDone_one (b h k : ℕ) : ¬ InverseDone b h 1 k := by unfold InverseDone; omega

theorem inverseDone_succ {b h i : ℕ} (hi : 0 < i) (hi2 : i < h) (k : ℕ) :
    InverseDone b h (i + 1) k ↔ InverseDone b h i k ∨ k = b + i ∨ k = b + (h + i) ∨
      k = b + (2 * h + i) ∨ k = b + (3 * h + i) := by unfold InverseDone; omega

theorem inverseDone_h (b h k : ℕ) (hh : 0 < h) : InverseDone b h h k ↔
    (b ≤ k ∧ k < b + 4 * h) ∧ k ≠ b ∧ k ≠ b + h ∧ k ≠ b + 2 * h ∧ k ≠ b + 3 * h := by
  unfold InverseDone; omega

/-- Four writes add their positions to those already holding the outputs `O`. -/
theorem four_writes {α : Type} {O old : ℕ → α} {D D' : ℕ → Prop} [DecidablePred D]
    [DecidablePred D'] {p1 p2 p3 p4 : ℕ} {w1 w2 w3 w4 : α} (h1 : w1 = O p1) (h2 : w2 = O p2)
    (h3 : w3 = O p3) (h4 : w4 = O p4)
    (hD : ∀ k, D' k ↔ D k ∨ k = p1 ∨ k = p2 ∨ k = p3 ∨ k = p4) (k : ℕ) :
    (if k = p4 then w4 else if k = p3 then w3 else if k = p2 then w2 else if k = p1 then w1
      else if D k then O k else old k) = if D' k then O k else old k := by
  have := hD k
  split_ifs <;> simp_all

/-- The block loops: with the blocks before `b` done, doing the block at `b` too. -/
theorem blocks_step {α : Type} {m b : ℕ} (hb : m ∣ b) (h0 : 0 < m) (B : (ℕ → α) → ℕ → α)
    (s old : ℕ → α) (k : ℕ) :
    (if b ≤ k ∧ k < b + m then B (fun r => s (b + r)) (k - b)
      else if k < b then blocks m B s k else old k) =
    if k < b + m then blocks m B s k else old k := by
  obtain ⟨c, rfl⟩ := hb
  by_cases h : m * c ≤ k ∧ k < m * c + m
  · obtain ⟨r, rfl⟩ : ∃ r, k = m * c + r := ⟨k - m * c, by omega⟩
    have hr : r < m := by omega
    rw [ite_eq_left h, ite_eq_left h.2, blocks, Nat.mul_add_div h0, Nat.div_eq_of_lt hr,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.add_sub_cancel_left]
  · rw [ite_eq_right h]
    congr 1
    simp only [eq_iff_iff]
    omega

/-- The same for the inverse's last passes, whose block at `b` writes the bit-reversed indices of
`b, …, b + 3`. -/
theorem blocks_step_rev {α : Type} {b bits : ℕ} (hb : 4 ∣ b) (hn : b + 4 ≤ 2 ^ bits)
    (B : (ℕ → α) → ℕ → α) (s old : ℕ → α) (k : ℕ) :
    (if k = rev bits (b + 3) then B (fun r => s (b + r)) 3
      else if k = rev bits (b + 2) then B (fun r => s (b + r)) 2
      else if k = rev bits (b + 1) then B (fun r => s (b + r)) 1
      else if k = rev bits b then B (fun r => s (b + r)) 0
      else if k < 2 ^ bits ∧ rev bits k < b then blocks 4 B s (rev bits k) else old k) =
    if k < 2 ^ bits ∧ rev bits k < b + 4 then blocks 4 B s (rev bits k) else old k := by
  have key : ∀ j < 2 ^ bits, (k = rev bits j ↔ k < 2 ^ bits ∧ rev bits k = j) := fun j hj =>
    ⟨fun h => by rw [h]; exact ⟨rev_lt _ _, rev_rev _ _ hj⟩,
      fun ⟨h1, h2⟩ => by rw [← h2, rev_rev _ _ h1]⟩
  simp only [key (b + 3) (by omega), key (b + 2) (by omega), key (b + 1) (by omega),
    key b (by omega)]
  by_cases hk : k < 2 ^ bits
  · simp only [hk, true_and]
    rw [← blocks_step hb (by norm_num) B s (fun _ => old k) (rev bits k)]
    generalize rev bits k = r
    by_cases h : b ≤ r ∧ r < b + 4
    · obtain ⟨i, rfl⟩ : ∃ i, r = b + i := ⟨r - b, by omega⟩
      have hi : i < 4 := by omega
      clear h key
      interval_cases i <;> simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right h]
  · simp [hk]

theorem next_block_le {m b n : ℕ} (hb : m ∣ b) (hn : m ∣ n) (h : b < n) : b + m ≤ n := by
  obtain ⟨c, rfl⟩ := hb
  obtain ⟨d, rfl⟩ := hn
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left h)

/-- A block's outputs `0`, `h`, `2h` and `3h`, written first, and the others make up the whole
block. -/
theorem block_ends {α : Type} {b h : ℕ} (O old : ℕ → α) (hh : 0 < h) {w0 w1 w2 w3 : α}
    (h0 : O 0 = w0) (h1 : O h = w1) (h2 : O (2 * h) = w2) (h3 : O (3 * h) = w3) (k : ℕ) :
    (if (b ≤ k ∧ k < b + 4 * h) ∧ k ≠ b ∧ k ≠ b + h ∧ k ≠ b + 2 * h ∧ k ≠ b + 3 * h
      then O (k - b)
      else if k = b + 3 * h then w3 else if k = b + h then w1 else if k = b + 2 * h then w2
        else if k = b then w0 else old k) =
    if b ≤ k ∧ k < b + 4 * h then O (k - b) else old k := by
  subst h0 h1 h2 h3
  by_cases k0 : k = b
  · subst k0
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), Nat.sub_self]
  by_cases k1 : k = b + h
  · subst k1
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  by_cases k2 : k = b + 2 * h
  · subst k2
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  by_cases k3 : k = b + 3 * h
  · subst k3
    rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]
  simp [k0, k1, k2, k3]

theorem eq_map_range {α : Type} [Inhabited α] {l : List α} {n : ℕ} {g : ℕ → α}
    (hl : l.length = n) (h : ∀ k < n, vals l k = g k) : l = (List.range n).map g := by
  have := eq_map_range_append l l n g rfl hl.ge h fun _ _ => rfl
  rwa [List.drop_eq_nil_of_le hl.le, List.append_nil] at this

theorem drop_eq_drop {α : Type} [Inhabited α] {l l' : List α} {n : ℕ} (hl : l.length = l'.length)
    (h : ∀ k, n ≤ k → vals l k = vals l' k) : l.drop n = l'.drop n := by
  apply List.ext_getElem (by simp [hl])
  intro k hk hk'
  simp only [List.length_drop] at hk hk'
  rw [List.getElem_drop, List.getElem_drop, ← vals_eq, ← vals_eq, h _ (by omega)]

/-- Reading a slice in range, in terms of `vals`. -/
theorem index_spec {α : Type} [Inhabited α] (s : Slice α) (i : Std.Usize)
    (h : i.val < s.length) : Slice.index_usize s i ⦃ v => v = vals s.val i.val ⦄ := by
  step as ⟨v, hv⟩
  rw [hv, vals_eq]

/-- Writing to a slice in range, in terms of `vals`. -/
theorem update_spec {α : Type} [Inhabited α] (s : Slice α) (i : Std.Usize) (a : α)
    (h : i.val < s.length) : Slice.update s i a ⦃ s' => s'.length = s.length ∧
      vals s'.val = fun k => if k = i.val then a else vals s.val k ⦄ := by
  step as ⟨s', hs'⟩
  refine ⟨by simp [hs'], ?_⟩
  funext k
  rw [hs', Slice.set_val_eq, vals_set _ _ _ _ h]

end conjure_dsp_lib.fft_real

end
