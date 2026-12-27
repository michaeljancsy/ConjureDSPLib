module

public import Mathlib.Data.List.Basic
public import ConjureDSPLib.Clip.Basic
public import ConjureDSPLib.Crossfade.Basic

/-!
# The output stage: facts shared by both precisions

1. Lean's float model: subtracting a negated value is adding it (`unpacked_sub_neg`).
2. Real numbers: rounding the steps of `b + m·(c - b)`, with all three from 0 to 1, keeps the result
   from 0 to 1 (`blend_unit_real`).
3. Lists: `scaled w n xs` (the first `n` elements multiplied by `w 0`, `w 1`, …, the rest
   unchanged), one more element (`scaled_set`), reading the next one (`getElem_scaled`), and two
   blocks joined (`scaled_append`).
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
    simp [UnpackedFloat.sub, UnpackedFloat.add, UnpackedFloat.neg, hs, clip.sign_neg_apply]

/-! ## Real numbers -/

open FloatLib.Floats FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange in
/-- **A rounded blend stays from 0 to 1.** `b`, `c` and `m` are from 0 to 1, `d` is `c - b` rounded
and `e` is `m·d` rounded; `b` and `d` are on the grid. Then `b + e` rounded is from 0 to 1. With `p`
the precision, `hmin` says that `2^-p` is not below the format's smallest subnormal, and `hone` that
`1 + 2^-p / 2` rounds to at most `1`. -/
theorem blend_unit_real (fmt : FloatFormat) (b c m d e : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hb : Model.roundAt fmt b = b)
    (hd : d = Model.roundAt fmt (c - b)) (hdr : Model.roundAt fmt d = d)
    (he : e = Model.roundAt fmt (m * d))
    (hmin : fmt.minSubnormalExponent ≤ -((fmt.fracWidth + 1 : ℕ) : ℤ))
    (hone : Model.roundAt fmt (1 + 2 ^ (-((fmt.fracWidth + 1 : ℕ) : ℤ)) / 2) ≤ 1) :
    0 ≤ Model.roundAt fmt (b + e) ∧ Model.roundAt fmt (b + e) ≤ 1 := by
  have h0 : Model.roundAt fmt 0 = 0 := by simp
  have hdb : -b ≤ d := by
    have h := Model.roundAt_mono fmt (show -b ≤ c - b by linarith)
    have hn : Model.roundAt fmt (-b) = -Model.roundAt fmt b := Model.roundAt_neg fmt b
    rwa [hn, hb, ← hd] at h
  have hdu : d ≤ 1 - b + 2 ^ (-((fmt.fracWidth + 1 : ℕ) : ℤ)) / 2 := by
    have h := Model.roundAt_mono fmt (show c - b ≤ 1 - b by linarith)
    have h' := (abs_le.1 (crossfade.roundAt_one_sub_error fmt b hb0 hb1 hmin)).2
    rw [← hd] at h
    linarith
  rcases le_total 0 d with hs | hs
  · have e0 : 0 ≤ e := by
      have h := Model.roundAt_mono fmt (mul_nonneg hm0 hs)
      rwa [h0, ← he] at h
    have e1 : e ≤ d := by
      have h := Model.roundAt_mono fmt (mul_le_of_le_one_left hs hm1)
      rwa [hdr, ← he] at h
    have h := Model.roundAt_mono fmt (show 0 ≤ b + e by linarith)
    rw [h0] at h
    exact ⟨h, (Model.roundAt_mono fmt (by linarith)).trans hone⟩
  · have e0 : e ≤ 0 := by
      have h := Model.roundAt_mono fmt (mul_nonpos_of_nonneg_of_nonpos hm0 hs)
      rwa [h0, ← he] at h
    have e1 : d ≤ e := by
      have h := Model.roundAt_mono fmt (show d ≤ m * d by nlinarith)
      rwa [hdr, ← he] at h
    have h := Model.roundAt_mono fmt (show 0 ≤ b + e by linarith)
    have h' := Model.roundAt_mono fmt (show b + e ≤ b by linarith)
    rw [h0] at h
    rw [hb] at h'
    exact ⟨h, h'.trans hb1⟩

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
