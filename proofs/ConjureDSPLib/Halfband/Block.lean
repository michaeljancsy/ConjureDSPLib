module

public import ConjureDSPLib.Halfband.Exact
public import ConjureDSPLib.Allpass1.Block

/-!
# Rounding errors through a chain of all-pass cells: the real-number argument

Each cell adds its own rounding, bounded for a block of any length by `allpass1.errBound`, and
passes on the error of its input. On real numbers only, this file proves:

1. `cellSeq_real_lipschitz`: with `|a| < 1`, from a zero state, inputs within `δ` of each other give
   outputs within `(1 + 2·|a|)·δ`; `abs_cellSeq_real_le`: inputs at most `M` in size give outputs at
   most `(1 + 2·|a|)·M`.
2. `cellBound`, `pathBound`: how a bound on the size of a path's signal, and one on its error, grow
   from cell to cell. `CellClose` and `chain_close` carry them through a chain, given what one
   cell does.
-/

@[expose] public section

namespace conjure_dsp_lib.halfband

open conjure_dsp_lib.allpass1 (errBound errGrowth outBound)

/-- In exact arithmetic, output `n` of the all-pass filter on a list is sample `n` of the cell on
any signal that begins with that list. -/
theorem filt_real_getElem? (a : ℝ) : ∀ (l : List ℝ) (x y : ℝ) (P : ℕ → ℝ),
    (∀ n (h : n < l.length), l[n] = P n) → ∀ n < l.length,
      (allpass1.filt_real a (x, y) l).2[n]? = some (cellSeq cell_real a x y P n)
  | [], _, _, _, _, n, hn => by simp at hn
  | s :: l, x, y, P, h, n, hn => by
    have h0 : s = P 0 := h 0 (by simp)
    have hs : a * (s - y) + x = cell_real a x y (P 0) := by rw [← h0, cell_real]; ring
    simp only [allpass1.filt_real, hs]
    rcases n with _ | n
    · simp [cellSeq]
    · rw [List.getElem?_cons_succ, h0, filt_real_getElem? a l _ _ (fun k => P (k + 1))
        (fun m hm => h (m + 1) (by simpa using hm)) n (by simpa using hn), cellSeq_succ]

/-- **What a cell does to an error in its input**: with `|a| < 1`, from a zero state, two input
signals within `δ` of each other give outputs within `(1 + 2·|a|)·δ`. -/
theorem cellSeq_real_lipschitz (a δ : ℝ) (ha : |a| < 1) (s t : ℕ → ℝ)
    (h : ∀ n, |s n - t n| ≤ δ) (n : ℕ) :
    |cellSeq cell_real a 0 0 s n - cellSeq cell_real a 0 0 t n| ≤ (1 + 2 * |a|) * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h 0)
  have ha0 := abs_nonneg a
  -- The output's difference, less `a` times the input's.
  have key : ∀ n, |cellSeq cell_real a 0 0 s n - cellSeq cell_real a 0 0 t n - a * (s n - t n)| ≤
      (1 + |a|) * δ := by
    intro n
    induction n with
    | zero =>
      have : cellSeq cell_real a 0 0 s 0 - cellSeq cell_real a 0 0 t 0 - a * (s 0 - t 0) = 0 := by
        simp only [cellSeq, cell_real]; ring
      rw [this, abs_zero]; positivity
    | succ n ih =>
      set g := cellSeq cell_real a 0 0 s n - cellSeq cell_real a 0 0 t n - a * (s n - t n) with hg
      have e : cellSeq cell_real a 0 0 s (n + 1) - cellSeq cell_real a 0 0 t (n + 1) -
          a * (s (n + 1) - t (n + 1)) = (1 - a ^ 2) * (s n - t n) - a * g := by
        rw [cellSeq_real_succ, cellSeq_real_succ, hg]; ring
      have h1 : 0 ≤ 1 - a ^ 2 := by nlinarith [sq_abs a]
      rw [e]
      calc |(1 - a ^ 2) * (s n - t n) - a * g|
          ≤ |(1 - a ^ 2) * (s n - t n)| + |a * g| := abs_sub _ _
        _ = (1 - a ^ 2) * |s n - t n| + |a| * |g| := by rw [abs_mul, abs_mul, abs_of_nonneg h1]
        _ ≤ (1 - a ^ 2) * δ + |a| * ((1 + |a|) * δ) :=
          add_le_add (mul_le_mul_of_nonneg_left (h n) h1) (mul_le_mul_of_nonneg_left ih ha0)
        _ = (1 + |a|) * δ := by rw [← sq_abs a]; ring
  set d := cellSeq cell_real a 0 0 s n - cellSeq cell_real a 0 0 t n
  calc |d| = |(d - a * (s n - t n)) + a * (s n - t n)| := by ring_nf
    _ ≤ |d - a * (s n - t n)| + |a * (s n - t n)| := abs_add_le _ _
    _ ≤ (1 + |a|) * δ + |a| * δ := by
      rw [abs_mul]
      exact add_le_add (key n) (mul_le_mul_of_nonneg_left (h n) ha0)
    _ = (1 + 2 * |a|) * δ := by ring

theorem cellSeq_real_zero (a : ℝ) (n : ℕ) : cellSeq cell_real a 0 0 (fun _ => 0) n = 0 := by
  induction n with
  | zero => simp [cellSeq, cell_real]
  | succ n ih => rw [cellSeq_real_succ, ih]; ring

/-- With `|a| < 1`, from a zero state, inputs at most `M` in size give outputs at most
`(1 + 2·|a|)·M` in size. -/
theorem abs_cellSeq_real_le (a M : ℝ) (ha : |a| < 1) (s : ℕ → ℝ) (h : ∀ n, |s n| ≤ M) (n : ℕ) :
    |cellSeq cell_real a 0 0 s n| ≤ (1 + 2 * |a|) * M := by
  have := cellSeq_real_lipschitz a M ha s (fun _ => 0) (by simpa using h) n
  simpa [cellSeq_real_zero] using this

/-- How one cell changes the pair of bounds `(M, ε)` on the size and the error of a path's signal,
with `E = allpass1.errBound a u η M 0` the cell's own rounding: `((1 + 2·|a|)·M + E,
(1 + 2·|a|)·ε + E)`. -/
noncomputable def cellBound (u η : ℝ) (b : ℝ × ℝ) (a : ℝ) : ℝ × ℝ :=
  ((1 + 2 * |a|) * b.1 + errBound a u η b.1 0, (1 + 2 * |a|) * b.2 + errBound a u η b.1 0)

/-- The bounds after the cells `l` of one path, from an exact input at most `M` in size: `cellBound`
for each cell in turn, from `(M, 0)`. `.1` bounds the size of the computed signal, `.2` its
distance from the exact one. -/
noncomputable def pathBound (u η M : ℝ) (l : List ℝ) : ℝ × ℝ := l.foldl (cellBound u η) (M, 0)

/-- What the cells `l` of one path need, from the bounds `b`, for the largest finite value `F`:
each coefficient below 1 in size with room for rounding, `|a| + allpass1.errGrowth a u < 1`, and no
overflow, `M + (1 + u)·((1 + u)·(M + B + E) + η) + η ≤ F`, where `M` bounds the cell's input,
`B = allpass1.outBound a M 0` and `E = allpass1.errBound a u η M 0`. -/
def PathOk (u η F : ℝ) : ℝ × ℝ → List ℝ → Prop
  | _, [] => True
  | b, a :: l =>
    |a| + errGrowth a u < 1 ∧
      b.1 + (1 + u) * ((1 + u) * (b.1 + (outBound a b.1 0 + errBound a u η b.1 0)) + η) + η ≤ F ∧
      PathOk u η F (cellBound u η b a) l

/-- The computed signal `P`, with values `v`, is finite, at most `b.1` in size and within `b.2` of
the exact signal `S`. -/
def CellClose {β : Type} (fin : β → Prop) (v : β → ℝ) (b : ℝ × ℝ) (P : ℕ → β) (S : ℕ → ℝ) : Prop :=
  ∀ n, fin (P n) ∧ |v (P n)| ≤ b.1 ∧ |v (P n) - S n| ≤ b.2

/-- **One cell.** If a cell's computed output on `P` is finite and within
`E = allpass1.errBound a u η b.1 0` of the exact cell on the computed input, `|a| < 1`, and `P` is
close to `S` with the bounds `b`, then the output is close to the exact cell's output on `S`, with
the bounds `cellBound u η b a`. -/
theorem cellClose_step {β : Type} (fin : β → Prop) (v : β → ℝ) (u η : ℝ) (b : ℝ × ℝ) (P T : ℕ → β)
    (S : ℕ → ℝ) (a : ℝ) (ha : |a| < 1) (hP : CellClose fin v b P S) (hT : ∀ n, fin (T n) ∧
      |v (T n) - cellSeq cell_real a 0 0 (fun k => v (P k)) n| ≤ errBound a u η b.1 0) :
    CellClose fin v (cellBound u η b a) T (cellSeq cell_real a 0 0 S) := by
  intro n
  obtain ⟨hf, he⟩ := hT n
  have h1 := abs_cellSeq_real_le a b.1 ha (fun k => v (P k)) (fun k => (hP k).2.1) n
  have h2 := cellSeq_real_lipschitz a b.2 ha (fun k => v (P k)) S (fun k => (hP k).2.2) n
  set y := cellSeq cell_real a 0 0 (fun k => v (P k)) n
  refine ⟨hf, ?_, ?_⟩
  · calc |v (T n)| = |(v (T n) - y) + y| := by ring_nf
      _ ≤ |v (T n) - y| + |y| := abs_add_le _ _
      _ ≤ (cellBound u η b a).1 := by unfold cellBound; linarith
  · calc |v (T n) - cellSeq cell_real a 0 0 S n|
        = |(v (T n) - y) + (y - cellSeq cell_real a 0 0 S n)| := by ring_nf
      _ ≤ |v (T n) - y| + |y - cellSeq cell_real a 0 0 S n| := abs_add_le _ _
      _ ≤ (cellBound u η b a).2 := by unfold cellBound; linarith

/-- **The whole chain.** Suppose that every cell whose input is finite and at most `M` in size, with
the conditions of `PathOk` for `M`, has a finite output within `allpass1.errBound a u η M 0` of the
exact cell on the computed input. Then, from zero states `z`, each path's computed output is close
to the exact one, with the bounds `cellBound` gives for that path's cells in turn. -/
theorem chain_close {β : Type} (fin : β → Prop) (v : β → ℝ) (cell : β → β → β → β → β) (z : β)
    (u η F : ℝ) (hu : 0 ≤ u)
    (hcell : ∀ (a : β) (M : ℝ) (P : ℕ → β), fin a → (∀ n, fin (P n) ∧ |v (P n)| ≤ M) →
      |v a| + errGrowth (v a) u < 1 →
      M + (1 + u) * ((1 + u) * (M + (outBound (v a) M 0 + errBound (v a) u η M 0)) + η) + η ≤ F →
      ∀ n, fin (cellSeq cell a z z P n) ∧
        |v (cellSeq cell a z z P n) - cellSeq cell_real (v a) 0 0 (fun k => v (P k)) n| ≤
          errBound (v a) u η M 0) :
    ∀ (as : List β) (P Q : ℕ → β) (S T : ℕ → ℝ) (b c : ℝ × ℝ), (∀ a ∈ as, fin a) →
      CellClose fin v b P S → CellClose fin v c Q T →
      PathOk u η F b (pathCoeffs (as.map v)).1 → PathOk u η F c (pathCoeffs (as.map v)).2 →
      let r := chainSeq cell as (as.map fun _ => z) (as.map fun _ => z) P Q
      let e := chainSeq cell_real (as.map v) ((as.map v).map fun _ => 0)
        ((as.map v).map fun _ => 0) S T
      CellClose fin v ((pathCoeffs (as.map v)).1.foldl (cellBound u η) b) r.1 e.1 ∧
        CellClose fin v ((pathCoeffs (as.map v)).2.foldl (cellBound u η) c) r.2 e.2
  | [], P, Q, S, T, b, c, _, hP, hQ, _, _ => by simpa [chainSeq, pathCoeffs] using ⟨hP, hQ⟩
  | a :: as, P, Q, S, T, b, c, ha, hP, hQ, h1, h2 => by
    simp only [List.map_cons, pathCoeffs, PathOk] at h1 h2
    have hg : 0 ≤ errGrowth (v a) u := by unfold errGrowth; positivity
    have hT := cellClose_step fin v u η b P (cellSeq cell a z z P) S (v a) (by linarith [h1.1]) hP
      (hcell a b.1 P (ha a (by simp)) (fun n => ⟨(hP n).1, (hP n).2.1⟩) h1.1 h1.2.1)
    have ih := chain_close fin v cell z u η F hu hcell as Q (cellSeq cell a z z P) T
      (cellSeq cell_real (v a) 0 0 S) c (cellBound u η b (v a)) (fun x hx => ha x (by simp [hx]))
      hQ hT h2 h1.2.2
    simp only [List.map_cons, chainSeq, pathCoeffs, List.foldl_cons]
    exact ⟨ih.2, ih.1⟩

/-- The error bound of the downsampler's output, from the two paths' bounds `b` and `c`:
`(b.2 + c.2)/2 + u·(1 + u/2)·(b.1 + c.1) + (3/2 + u/2)·η`. -/
noncomputable def mixBound (u η : ℝ) (b c : ℝ × ℝ) : ℝ :=
  (b.2 + c.2) / 2 + u * (1 + u / 2) * (b.1 + c.1) + (3 / 2 + u / 2) * η

end conjure_dsp_lib.halfband

end
