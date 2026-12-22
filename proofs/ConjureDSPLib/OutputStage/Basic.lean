module

public import Mathlib.Data.List.Basic
public import ConjureDSPLib.Special.Jacobi

/-!
# The output stage: facts shared by both precisions

1. Lean's float model: subtracting a negated value is adding it (`unpacked_sub_neg`).
2. Lists: `scaled w n xs` (the first `n` elements multiplied by `w 0`, `w 1`, …, the rest unchanged),
one more element (`scaled_set`), reading the next one (`getElem_scaled`), and two blocks joined
(`scaled_append`).
-/

@[expose] public section

namespace conjure_dsp_lib.output_stage

/-! ## Lean's float model -/

open Float.Model (UnpackedFloat) in
/-- Subtracting a negated value is adding it, for every pair of values. -/
theorem unpacked_sub_neg (spec : Float.Model.Format) (x y : UnpackedFloat) :
    UnpackedFloat.sub spec x y.neg = UnpackedFloat.add spec x y := by
  have hs : ∀ s : UnpackedFloat.Sign, - -s = s := fun s => by cases s <;> rfl
  cases x <;> cases y <;>
    simp [UnpackedFloat.sub, UnpackedFloat.add, UnpackedFloat.neg, hs, special.sign_neg_apply]

/-! ## Lists -/

/-- The first `n` elements of `xs` multiplied by `w 0`, `w 1`, …, and the rest unchanged. -/
def scaled {α : Type} [Mul α] (w : ℕ → α) (n : ℕ) (xs : List α) : List α :=
  xs.mapIdx fun j x => if j < n then w j * x else x

@[simp] theorem length_scaled {α : Type} [Mul α] (w : ℕ → α) (n : ℕ) (xs : List α) :
    (scaled w n xs).length = xs.length := by simp [scaled]

/-- With nothing scaled, the list is unchanged. -/
theorem scaled_zero {α : Type} [Mul α] (w : ℕ → α) (xs : List α) : scaled w 0 xs = xs :=
  List.ext_getElem (by simp) (by simp [scaled])

/-- An element not scaled yet is the original one. -/
theorem getElem_scaled {α : Type} [Mul α] (w : ℕ → α) (n : ℕ) (xs : List α)
    (h : n < (scaled w n xs).length) :
    (scaled w n xs)[n] = xs[n]'(by simpa using h) := by simp [scaled]

/-- Scaling element `n` too. -/
theorem scaled_set {α : Type} [Mul α] (w : ℕ → α) (n : ℕ) (xs : List α) (h : n < xs.length) :
    (scaled w n xs).set n (w n * xs[n]) = scaled w (n + 1) xs := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  by_cases hj : j = n
  · subst hj; simp [scaled]
  · rw [List.getElem_set_ne (Ne.symm hj)]
    simp only [scaled, List.getElem_mapIdx]
    have : j < n + 1 ↔ j < n := by omega
    simp only [this]

/-- Two blocks joined: the first scaled in full, the second with the factors that follow. -/
theorem scaled_append {α : Type} [Mul α] (w : ℕ → α) (n : ℕ) (xs ys : List α) :
    scaled w (xs.length + n) (xs ++ ys) =
      scaled w xs.length xs ++ scaled (fun j => w (xs.length + j)) n ys := by
  unfold scaled
  rw [List.mapIdx_append]
  congr 1
  · apply List.ext_getElem (by simp)
    intro j h1 h2
    have hj : j < xs.length := by simpa using h1
    simp [hj, show j < xs.length + n by omega]
  · apply List.ext_getElem (by simp)
    intro j h1 h2
    simp [Nat.add_comm j]

end conjure_dsp_lib.output_stage

end
