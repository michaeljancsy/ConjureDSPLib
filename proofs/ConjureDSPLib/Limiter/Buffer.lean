module

public import ConjureDSPLib.Delay.Basic

/-!
# The limiter: facts about its buffers

Facts about lists, used for the audio buffer and the buffer of detector inputs, whose first `L`
elements are used as a ring. None mentions a float. This file proves:

1. `set_take_rotate`: writing at the position moves the ring, read in time order, on by one.
2. `getD_next`: which element is where after that, counted from the new position.
-/

@[expose] public section

namespace conjure_dsp_lib.limiter

/-- Writing at `p mod L` moves the first `L` elements, read in time order, on by one. -/
theorem set_take_rotate {α : Type} (l : List α) (p L : ℕ) (v : α) (hL : 0 < L)
    (hl : L ≤ l.length) :
    ((l.set (p % L) v).take L).rotate ((p + 1) % L) = ((l.take L).rotate p ++ [v]).drop 1 := by
  have h := delay.rotate_set_eq_drop (l.take L) p v (by rw [List.length_take]; omega)
  rw [List.length_take, Nat.min_eq_left hl] at h
  rw [List.take_set]
  exact h

/-- Reading a list after a write, at the index written. -/
theorem getD_set_self {α : Type} (l : List α) (i : ℕ) (v d : α) (h : i < l.length) :
    (l.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, h]

/-- Reading a list after a write, at another index. -/
theorem getD_set_ne {α : Type} (l : List α) {i j : ℕ} (v d : α) (h : i ≠ j) :
    (l.set i v).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

/-- After a write at `p mod L`, element `i` counted from the next position is the new value for
`i = L - 1`, and element `i + 1` counted from `p` otherwise. -/
theorem getD_next {α : Type} (l : List α) (p L i : ℕ) (v d : α) (hl : L ≤ l.length) (hi : i < L) :
    (l.set (p % L) v).getD (((p + 1) % L + i) % L) d =
      if i + 1 = L then v else l.getD ((p + (i + 1)) % L) d := by
  have hL : 0 < L := by omega
  have e : ((p + 1) % L + i) % L = (p + (i + 1)) % L := by
    rw [Nat.mod_add_mod]; congr 1; omega
  rw [e]
  split_ifs with h
  · rw [h, Nat.add_mod_right]
    exact getD_set_self _ _ _ _ (lt_of_lt_of_le (Nat.mod_lt _ hL) hl)
  · apply getD_set_ne
    intro h1
    have h2 : p ≡ p + (i + 1) [MOD L] := h1
    have h3 := (Nat.modEq_iff_dvd' (by omega)).mp h2
    rw [Nat.add_sub_cancel_left] at h3
    exact h (Nat.le_antisymm hi (Nat.le_of_dvd (by omega) h3))

end conjure_dsp_lib.limiter

end
