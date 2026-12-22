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
3. `forward` and `inverse`, from the passes `directPass12`, `directPass3`, `directPass`,
   `inversePass`, `inversePass3`, `inversePass12`.
4. That each pass depends only on the first `n` values (`directPass_congr` and the others), and
   the list facts of the loops.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.fft_real

/-! ## Sizes -/

/-- The number of entries of the cosine table for size `n`: `n/2 - 4` for `n ≥ 16`, else `0`. -/
def trigLen (n : ℕ) : ℕ := if 16 ≤ n then n / 2 - 4 else 0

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

end Passes

/-! ## Lists -/

/-- Reading a list after one write. -/
theorem getElem!_set {α : Type} [Inhabited α] (l : List α) (i k : ℕ) (a : α) (hi : i < l.length) :
    (l.set i a)[k]! = if k = i then a else l[k]! := by
  split_ifs with h
  · subst h; simp [hi]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h),
      ← List.getElem!_eq_getElem?_getD]

/-- A list whose first `n` values are those of `g` and whose others are those of `l` is
`g 0, …, g (n - 1)` followed by the rest of `l`. -/
theorem eq_map_range_append {α : Type} [Inhabited α] (l' l : List α) (n : ℕ) (g : ℕ → α)
    (hl : l'.length = l.length) (hn : n ≤ l.length) (h1 : ∀ k < n, l'[k]! = g k)
    (h2 : ∀ k, n ≤ k → l'[k]! = l[k]!) : l' = (List.range n).map g ++ l.drop n := by
  apply List.ext_getElem (by simp; omega)
  intro k hk hk'
  rw [← getElem!_pos l' k hk]
  rcases Nat.lt_or_ge k n with h | h
  · rw [h1 k h, List.getElem_append_left (by simpa using h)]
    simp
  · rw [h2 k h, List.getElem_append_right (by simpa using h), getElem!_pos l k (by omega)]
    simp [Nat.add_sub_cancel' h]

end conjure_dsp_lib.fft_real

end
