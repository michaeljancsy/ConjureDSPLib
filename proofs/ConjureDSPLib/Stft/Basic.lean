module

public import ConjureDSPLib.FftReal.Basic

/-!
# Short-time Fourier analysis: the steps, for any kind of number, and the framing

`frameMag` is what `src/stft.rs` computes from the `n = 2^bits` samples of one frame, written once
for any type with `+`, `-` and `*`: `SpecF64.lean` and `SpecF32.lean` use it for floats,
`Exact.lean` for real numbers. `Valid` is the sizes the analysis accepts.

`Call` and `Run` describe a sequence of calls of `push_*` and `analyze_*`. `Holds` says which
samples the buffer holds between two calls, and `Framed` which samples the magnitudes so far come
from; `Holds.push`, `Holds.next` and the `Framed` lemmas say how each call changes them.
-/

@[expose] public section

open Aeneas Aeneas.Std conjure_dsp_lib.fft_real

namespace conjure_dsp_lib.stft

/-- The sizes `analyze_*` accepts, for a buffer of `n` samples: `n = 2^bits` with `2 ≤ bits ≤ 30`,
and the lengths of `window`, `frame`, `spectrum`, `scratch`, `trig` and `mag`. -/
def Valid (n window frame spectrum scratch trig mag : ℕ) : Prop :=
  4 ≤ n ∧ ValidSize n ∧ window = n ∧ frame = n ∧ spectrum = n ∧ n ≤ scratch ∧ trigLen n ≤ trig ∧
    mag = n / 2 + 1

/-- The code's test for a power of two: for `n > 0`, `n & (n - 1)` is 0 exactly when `n = 2^b`. -/
theorem and_pred_eq_zero_iff {n : ℕ} (hn : 0 < n) : n &&& (n - 1) = 0 ↔ ∃ b, n = 2 ^ b := by
  constructor
  · intro h
    refine ⟨n.log2, ?_⟩
    by_contra hne
    have hlo := Nat.log2_self_le hn.ne'
    have hhi := Nat.lt_log2_self (n := n)
    -- `n - 1` has the same highest binary digit 1 as `n`.
    have hl : (n - 1).log2 = n.log2 := (Nat.log2_eq_iff (by omega)).mpr (by omega)
    have h1 := Nat.testBit_log2 hn.ne'
    have h2 := Nat.testBit_log2 (n := n - 1) (by have := Nat.one_le_two_pow (n := n.log2); omega)
    rw [hl] at h2
    have h3 := Nat.testBit_and n (n - 1) n.log2
    rw [h, h1, h2, Nat.zero_testBit] at h3
    simp at h3
  · rintro ⟨b, rfl⟩
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

section Steps
variable {α : Type} [Add α] [Sub α] [Mul α]

/-- Steps 3 and 4, for frames of `n` samples: the magnitude of bin `k ≤ n/2` from the FFT's
output `f`. -/
def magnitudes (sqrt abs : α → α) (edge inner : α) (n : ℕ) (f : ℕ → α) (k : ℕ) : α :=
  if k = 0 ∨ k = n / 2 then abs (f k) * edge
  else sqrt (f k * f k + f (n / 2 + k) * f (n / 2 + k)) * inner

/-- **The magnitudes of one frame** of `n = 2^bits` samples `x`: steps 1 to 4. `q` and `trig` are
the FFT's `√2/2` and cosine table. -/
def frameMag (q : α) (sqrt abs : α → α) (edge inner : α) (trig : ℕ → α) (bits : ℕ)
    (window x : ℕ → α) : ℕ → α :=
  magnitudes sqrt abs edge inner (2 ^ bits) (forward q trig bits fun i => x i * window i)

omit [Sub α] in
/-- The magnitudes depend only on the first `n` values of `f`. -/
theorem magnitudes_congr (sqrt abs : α → α) (edge inner : α) {n : ℕ} (hn : 0 < n) {f f' : ℕ → α}
    (h : ∀ i < n, f i = f' i) {k : ℕ} (hk : k < n / 2 + 1) :
    magnitudes sqrt abs edge inner n f k = magnitudes sqrt abs edge inner n f' k := by
  unfold magnitudes
  by_cases hc : k = 0 ∨ k = n / 2
  · rw [ite_eq_left hc, ite_eq_left hc, h k (by omega)]
  · rw [ite_eq_right hc, ite_eq_right hc, h k (by omega), h (n / 2 + k) (by omega)]

/-- The magnitudes of a frame depend only on its `n` samples. -/
theorem frameMag_congr (q : α) (sqrt abs : α → α) (edge inner : α) (trig : ℕ → α) (bits : ℕ)
    (window : ℕ → α) {x x' : ℕ → α} (h : ∀ i < 2 ^ bits, x i = x' i) {k : ℕ}
    (hk : k < 2 ^ bits / 2 + 1) :
    frameMag q sqrt abs edge inner trig bits window x k =
      frameMag q sqrt abs edge inner trig bits window x' k :=
  magnitudes_congr _ _ _ _ (by positivity)
    (forward_congr q trig bits fun i hi => by rw [h i hi]) hk

end Steps

/-! ## A sequence of calls -/

/-- One call: `push_*` with an input, or `analyze_*`. -/
inductive Call (α : Type)
  | push (input : Slice α)
  | analyze

/-- Everything between two calls: the caller's buffers and `fill`, all the samples that `push_*`
has taken since the start (`taken`), and the magnitudes of each `analyze_*` that returned `true`,
in order (`frames`). -/
structure Run (α : Type) where
  buffer : Slice α
  fill : Std.Usize
  frame : Slice α
  spectrum : Slice α
  scratch : Slice α
  mag : Slice α
  taken : List α
  frames : List (List α)

section Framing
variable {α : Type} [Inhabited α]

/-- After `m` frames, with a hop of `h`, the first `fill` elements of `buffer` are the samples of
`taken` from `m * h` on, to its end. -/
def Holds (h : ℕ) (taken : List α) (m : ℕ) (buffer : List α) (fill : ℕ) : Prop :=
  m * h + fill = taken.length ∧ ∀ i < fill, vals buffer i = vals taken (m * h + i)

theorem vals_append_left (l l' : List α) {k : ℕ} (hk : k < l.length) :
    vals (l ++ l') k = vals l k := by
  rw [vals_eq _ _ (by simp; omega), vals_eq _ _ hk, List.getElem_append_left hk]

theorem vals_append_right (l l' : List α) {k : ℕ} (hk : k < l'.length) :
    vals (l ++ l') (l.length + k) = vals l' k := by
  rw [vals_eq _ _ (by simp; omega), vals_eq _ _ hk, List.getElem_append_right (by omega)]
  simp

theorem vals_take (l : List α) {t k : ℕ} (hk : k < t) (hl : k < l.length) :
    vals (l.take t) k = vals l k := by
  rw [vals_eq _ _ (by simp; omega), vals_eq _ _ hl, List.getElem_take]

/-- A list whose elements from `s` to `s + t - 1` were replaced by the first `t` of `input`. -/
theorem eq_take_append_drop {l l' input : List α} {s t : ℕ} (hl : l'.length = l.length)
    (hs : s + t ≤ l.length) (ht : t ≤ input.length)
    (h : vals l' = fun k => if s ≤ k ∧ k < s + t then vals input (k - s) else vals l k) :
    l' = l.take s ++ input.take t ++ l.drop (s + t) := by
  apply List.ext_getElem (by simp; omega)
  intro k hk hk'
  rw [← vals_eq _ _ hk, h]
  simp only
  rcases (by omega : k < s ∨ (s ≤ k ∧ k < s + t) ∨ s + t ≤ k) with h1 | h1 | h1
  · rw [ite_eq_right (by omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_take, vals_eq _ _ (by omega)]
  · rw [ite_eq_left h1, List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega), List.getElem_take, vals_eq _ _ (by omega)]
    congr 1
    simp; omega
  · rw [ite_eq_right (by omega), List.getElem_append_right (by simp; omega), List.getElem_drop,
      vals_eq _ _ (by omega)]
    congr 1
    simp; omega

/-- Writing the first `t` samples of `input` after the first `fill`. -/
theorem Holds.push {h m fill t : ℕ} {taken buffer buffer' input : List α}
    (H : Holds h taken m buffer fill) (ht : t ≤ input.length)
    (hb : ∀ k < fill + t, vals buffer' k =
      if k < fill then vals buffer k else vals input (k - fill)) :
    Holds h (taken ++ input.take t) m buffer' (fill + t) := by
  obtain ⟨hl, hv⟩ := H
  refine ⟨by simp; omega, fun i hi => ?_⟩
  rw [hb i hi]
  split_ifs with hc
  · rw [hv i hc, vals_append_left _ _ (by omega)]
  · rw [show m * h + i = taken.length + (i - fill) by omega,
      vals_append_right _ _ (by simp; omega), vals_take _ (by omega) (by omega)]

/-- Keeping the newer half of a full buffer of `2h` samples. -/
theorem Holds.next {h m : ℕ} {taken buffer buffer' : List α}
    (H : Holds h taken m buffer (2 * h)) (hb : ∀ k < h, vals buffer' k = vals buffer (h + k)) :
    Holds h taken (m + 1) buffer' h := by
  obtain ⟨hl, hv⟩ := H
  refine ⟨by rw [← hl]; ring, fun i hi => ?_⟩
  rw [hb i hi, hv _ (by omega)]
  congr 1
  ring

/-- Entry `m` of `frames` is `F` of the samples of `taken` from `m * h` on, `2h` of which had been
taken. `F` maps the samples of a frame to its magnitudes. -/
def Framed (F : (ℕ → α) → List α) (h : ℕ) (taken : List α) (frames : List (List α)) : Prop :=
  frames = (List.range frames.length).map (fun m => F fun i => vals taken (m * h + i)) ∧
    ∀ m < frames.length, m * h + 2 * h ≤ taken.length

theorem Framed.push {F : (ℕ → α) → List α} {h : ℕ} {taken : List α} {frames : List (List α)}
    (hF : ∀ x x' : ℕ → α, (∀ i < 2 * h, x i = x' i) → F x = F x') (H : Framed F h taken frames)
    (l : List α) : Framed F h (taken ++ l) frames := by
  obtain ⟨h1, h2⟩ := H
  refine ⟨h1.trans (List.map_congr_left fun m hm => hF _ _ fun i hi => ?_), fun m hm => ?_⟩
  · have := h2 m (List.mem_range.mp hm)
    rw [vals_append_left _ _ (by omega)]
  · have := h2 m hm
    simp only [List.length_append]
    omega

theorem Framed.next {F : (ℕ → α) → List α} {h : ℕ} {taken buffer : List α}
    {frames : List (List α)} (hF : ∀ x x' : ℕ → α, (∀ i < 2 * h, x i = x' i) → F x = F x')
    (H : Framed F h taken frames) (hb : Holds h taken frames.length buffer (2 * h)) :
    Framed F h taken (frames ++ [F (vals buffer)]) := by
  obtain ⟨h1, h2⟩ := H
  obtain ⟨h3, h4⟩ := hb
  refine ⟨?_, fun m hm => ?_⟩
  · rw [List.length_append, List.length_singleton, List.range_succ, List.map_append, ← h1,
      List.map_singleton, hF _ _ h4]
  · simp only [List.length_append, List.length_singleton] at hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact h2 m hm
    · omega

/-- The number of frames, when the buffer is not full. -/
theorem frames_length {h m fill L : ℕ} (hl : m * h + fill = L) (hm : m = 0 ∨ h ≤ fill)
    (hf : fill < 2 * h) : m = L / h - 1 := by
  rcases hm with rfl | hm
  · have : L / h < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  · have : L / h = m + 1 := Nat.div_eq_of_lt_le (by rw [← hl]; nlinarith) (by rw [← hl]; nlinarith)
    omega

end Framing

end conjure_dsp_lib.stft

end
