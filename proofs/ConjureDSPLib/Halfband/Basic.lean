module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Linarith

/-!
# Half-band filters: the cells and blocks, for any kind of number

What the processing functions of `src/halfband.rs` compute, written once for binary64, binary32
and real numbers, with the operation of one cell as a parameter `cell a x1 y1 s`. This file has:

1. `runCells`: one pass over the cells, the even ones in turn on the first path and the odd ones on
   the second, and `runBlock`: that pass for each pair of path inputs of a block, with the state
   carried from pair to pair. `runRest` and `runRest_step`: the pass, stopped before cell `j`.
2. `pairs`, `interleave`: a list as pairs of neighbors, and pairs laid out one after the other.
3. `cellSeq`, `chainSeq` and `runBlock_getElem?`: running all cells on each sample in turn gives
   the same as running each cell on the whole signal in turn.
4. `runCells_const`: when every cell passes `v` from the state `(v, v)`, an input of `v` leaves
   the state as it is and comes out as `v`.
-/

@[expose] public section

namespace conjure_dsp_lib.halfband

variable {α : Type}

/-! ## One pass over the cells -/

/-- One pass over the cells, with coefficients `as`, previous inputs `xs` and previous outputs
`ys`: the first cell turns `p` into `t = cell a x y p`, and the rest run with the two paths
exchanged, so that cells of even index act on `p` and those of odd index on `q`. Returns the two
paths' results, then the new previous inputs and outputs. The pass ends with the shortest list;
state past it is returned unchanged. -/
def runCells (cell : α → α → α → α → α) :
    List α → List α → List α → α → α → (α × α) × (List α × List α)
  | a :: as, x :: xs, y :: ys, p, q =>
    let t := cell a x y p
    let r := runCells cell as xs ys q t
    ((r.1.2, r.1.1), (p :: r.2.1, t :: r.2.2))
  | _, xs, ys, p, q => ((p, q), (xs, ys))

/-- A block: `runCells` on each pair of path inputs in turn, carrying the state `(xs, ys)`.
Returns the pairs of path results and the final state. -/
def runBlock (cell : α → α → α → α → α) (as : List α) :
    List α → List α → List (α × α) → List (α × α) × (List α × List α)
  | xs, ys, [] => ([], (xs, ys))
  | xs, ys, u :: us =>
    let r := runCells cell as xs ys u.1 u.2
    let b := runBlock cell as r.2.1 r.2.2 us
    (r.1 :: b.1, b.2)

theorem runCells_of_nil (cell : α → α → α → α → α) (as xs ys : List α) (p q : α)
    (h : as = [] ∨ xs = [] ∨ ys = []) : runCells cell as xs ys p q = ((p, q), (xs, ys)) := by
  rcases as with _ | ⟨a, as⟩ <;> rcases xs with _ | ⟨x, xs⟩ <;> rcases ys with _ | ⟨y, ys⟩ <;>
    simp_all [runCells]

/-- The state keeps its lengths. -/
theorem length_runCells (cell : α → α → α → α → α) : ∀ (as xs ys : List α) (p q : α),
    (runCells cell as xs ys p q).2.1.length = xs.length ∧
      (runCells cell as xs ys p q).2.2.length = ys.length
  | a :: as, x :: xs, y :: ys, p, q => by
    have h := length_runCells cell as xs ys q (cell a x y p)
    simp [runCells, h.1, h.2]
  | [], xs, ys, p, q => by simp [runCells]
  | _ :: _, [], ys, p, q => by simp [runCells]
  | _ :: _, _ :: _, [], p, q => by simp [runCells]

/-- The pass from cell `j` on: the results, and the whole state, whose first `j` entries are
already final. -/
def runRest (cell : α → α → α → α → α) (as xs ys : List α) (j : ℕ) (p q : α) :
    (α × α) × (List α × List α) :=
  let r := runCells cell (as.drop j) (xs.drop j) (ys.drop j) p q
  (r.1, (xs.take j ++ r.2.1, ys.take j ++ r.2.2))

theorem runRest_zero (cell : α → α → α → α → α) (as xs ys : List α) (p q : α) :
    runRest cell as xs ys 0 p q = runCells cell as xs ys p q := by
  simp [runRest]

/-- Running cell `j` and storing its input and output, then the rest with the paths exchanged. -/
theorem runRest_step (cell : α → α → α → α → α) (as xs ys : List α) (j : ℕ) (p q : α)
    (ha : j < as.length) (hx : j < xs.length) (hy : j < ys.length) :
    runRest cell as xs ys j p q =
      let t := cell as[j] xs[j] ys[j] p
      let r := runRest cell as (xs.set j p) (ys.set j t) (j + 1) q t
      ((r.1.2, r.1.1), r.2) := by
  have hs : ∀ (l : List α) (v : α), j < l.length →
      (l.set j v).take (j + 1) = l.take j ++ [v] ∧ (l.set j v).drop (j + 1) = l.drop (j + 1) := by
    intro l v hl
    refine ⟨?_, by simp [List.drop_set]⟩
    rw [List.take_add_one]
    simp [List.take_set, List.set_eq_of_length_le, hl]
  simp only [runRest]
  rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hx, List.drop_eq_getElem_cons hy]
  simp [runCells, hs xs p hx, hs ys _ hy]

/-- Past the last cell nothing is left to do. -/
theorem runRest_end (cell : α → α → α → α → α) (as xs ys : List α) (j : ℕ) (p q : α)
    (h : as.length ≤ j ∨ xs.length ≤ j ∨ ys.length ≤ j) :
    runRest cell as xs ys j p q = ((p, q), (xs, ys)) := by
  simp only [runRest]
  rw [runCells_of_nil]
  · simp
  · simpa [List.drop_eq_nil_iff] using h

/-! ## Pairs -/

/-- A list as pairs of neighbors; an odd last element is dropped. -/
def pairs : List α → List (α × α)
  | u0 :: u1 :: l => (u0, u1) :: pairs l
  | _ => []

/-- Pairs laid out one after the other. -/
def interleave : List (α × α) → List α
  | [] => []
  | p :: l => p.1 :: p.2 :: interleave l

theorem length_pairs : ∀ l : List α, (pairs l).length = l.length / 2
  | [] => by simp [pairs]
  | [_] => by simp [pairs]
  | _ :: _ :: l => by simp [pairs, length_pairs l]; omega

theorem length_interleave : ∀ l : List (α × α), (interleave l).length = 2 * l.length
  | [] => rfl
  | _ :: l => by simp [interleave, length_interleave l]; omega

theorem pairs_getElem : ∀ (l : List α) (i : ℕ) (h : i < (pairs l).length),
    (pairs l)[i] = (l[2 * i]'(by rw [length_pairs] at h; omega),
      l[2 * i + 1]'(by rw [length_pairs] at h; omega))
  | [], _, h => by simp [pairs] at h
  | [_], _, h => by simp [pairs] at h
  | _ :: _ :: l, 0, h => by simp [pairs]
  | _ :: _ :: l, i + 1, h => by
    simp only [pairs, List.getElem_cons_succ]
    rw [pairs_getElem l i (by simpa [pairs] using h)]
    simp [Nat.mul_add]

/-- Applying a function to every entry, then pairing, is pairing first. -/
theorem pairs_map {β : Type} (f : α → β) : ∀ l : List α,
    pairs (l.map f) = (pairs l).map fun u => (f u.1, f u.2)
  | [] => by simp [pairs]
  | [_] => by simp [pairs]
  | _ :: _ :: l => by simp [pairs, pairs_map f l]

/-- The first `j + 1` pairs, second entry first, are the first `j` of them and pair `j`. -/
theorem take_pairs_succ (l : List α) (j : ℕ) (hj : j < l.length / 2) (u0 u1 : α)
    (h0 : u0 = l[2 * j]'(by omega)) (h1 : u1 = l[2 * j + 1]'(by omega)) :
    ((pairs l).take (j + 1)).map (fun u => (u.2, u.1)) =
      ((pairs l).take j).map (fun u => (u.2, u.1)) ++ [(u1, u0)] := by
  have h : j < (pairs l).length := by rwa [length_pairs]
  rw [List.take_add_one, List.map_append, List.getElem?_eq_getElem h, pairs_getElem l j h, h0, h1]
  rfl

theorem pairs_interleave : ∀ l : List (α × α), pairs (interleave l) = l
  | [] => rfl
  | _ :: l => by simp [interleave, pairs, pairs_interleave l]

/-- Entry `n` of the interleaved pairs: the first of pair `n / 2` for even `n`, the second for odd
`n`. -/
theorem interleave_getElem? : ∀ (l : List (α × α)) (n : ℕ),
    (interleave l)[n]? = (l[n / 2]?).map (fun p => if n % 2 = 0 then p.1 else p.2)
  | [], n => by simp [interleave]
  | _ :: l, 0 => by simp [interleave]
  | _ :: l, 1 => by simp [interleave]
  | _ :: l, n + 2 => by
    simp only [interleave, List.getElem?_cons_succ, interleave_getElem? l n]
    simp [Nat.add_div_right]

/-! ## Blocks -/

theorem length_runBlock (cell : α → α → α → α → α) (as : List α) :
    ∀ (us : List (α × α)) (xs ys : List α), (runBlock cell as xs ys us).1.length = us.length
  | [], _, _ => rfl
  | _ :: us, _, _ => by simp [runBlock, length_runBlock cell as us]

/-- Two blocks in a row are one block. -/
theorem runBlock_append (cell : α → α → α → α → α) (as : List α) :
    ∀ (us vs : List (α × α)) (xs ys : List α),
      runBlock cell as xs ys (us ++ vs) =
        let b := runBlock cell as xs ys us
        let c := runBlock cell as b.2.1 b.2.2 vs
        (b.1 ++ c.1, c.2)
  | [], _, _, _ => rfl
  | _ :: us, vs, _, _ => by simp [runBlock, runBlock_append cell as us vs]

/-- One more pair of inputs: one more pass, from the state the block left. -/
theorem runBlock_concat (cell : α → α → α → α → α) (as : List α) (us : List (α × α)) (u : α × α)
    (xs ys : List α) :
    runBlock cell as xs ys (us ++ [u]) =
      let b := runBlock cell as xs ys us
      let r := runCells cell as b.2.1 b.2.2 u.1 u.2
      (b.1 ++ [r.1], r.2) := by
  rw [runBlock_append]; simp [runBlock]

theorem interleave_append : ∀ l m : List (α × α), interleave (l ++ m) = interleave l ++ interleave m
  | [], _ => rfl
  | _ :: l, m => by simp [interleave, interleave_append l m]

/-! ## Constant input -/

/-- When every cell of `as` passes `v` from the state `(v, v)`, a pass with every stored value and
both paths equal to `v` returns `(v, v)` and leaves the state unchanged. -/
theorem runCells_const (cell : α → α → α → α → α) (v : α) :
    ∀ (as xs ys : List α), (∀ a ∈ as, cell a v v v = v) → (∀ x ∈ xs, x = v) → (∀ y ∈ ys, y = v) →
      runCells cell as xs ys v v = ((v, v), (xs, ys))
  | a :: as, x :: xs, y :: ys, ha, hx, hy => by
    have hx0 : x = v := hx x (by simp)
    have hy0 : y = v := hy y (by simp)
    have h := runCells_const cell v as xs ys (fun b hb => ha b (by simp [hb]))
      (fun b hb => hx b (by simp [hb])) (fun b hb => hy b (by simp [hb]))
    simp only [runCells, hx0, hy0, ha a (by simp), h]
  | [], xs, ys, _, _, _ => by simp [runCells]
  | _ :: _, [], ys, _, _, _ => by simp [runCells]
  | _ :: _, _ :: _, [], _, _, _ => by simp [runCells]

/-! ## Each cell on the whole signal in turn -/

/-- One cell on a signal `s 0, s 1, …`, from previous input `x` and output `y`. -/
def cellSeq (cell : α → α → α → α → α) (a x y : α) (s : ℕ → α) : ℕ → α
  | 0 => cell a x y (s 0)
  | n + 1 => cell a (s n) (cellSeq cell a x y s n) (s (n + 1))

/-- The cells one after the other, each on a whole signal: the first turns `P` into its output,
and the rest run with the two paths exchanged. -/
def chainSeq (cell : α → α → α → α → α) :
    List α → List α → List α → (ℕ → α) → (ℕ → α) → (ℕ → α) × (ℕ → α)
  | a :: as, x :: xs, y :: ys, P, Q =>
    let r := chainSeq cell as xs ys Q (cellSeq cell a x y P)
    (r.2, r.1)
  | _, _, _, P, Q => (P, Q)

/-- Only the first `as.length` stored values matter: when they all equal `z`, `chainSeq` is the one
from states of exactly as many `z`. -/
theorem chainSeq_of_forall_eq (cell : α → α → α → α → α) (z : α) :
    ∀ (as xs ys : List α) (P Q : ℕ → α), as.length ≤ xs.length → as.length ≤ ys.length →
      (∀ x ∈ xs, x = z) → (∀ y ∈ ys, y = z) →
      chainSeq cell as xs ys P Q = chainSeq cell as (as.map fun _ => z) (as.map fun _ => z) P Q
  | a :: as, x :: xs, y :: ys, P, Q, hx, hy, h1, h2 => by
    have h := chainSeq_of_forall_eq cell z as xs ys Q (cellSeq cell a z z P) (by simpa using hx)
      (by simpa using hy) (fun b hb => h1 b (by simp [hb])) (fun b hb => h2 b (by simp [hb]))
    simp only [List.map_cons, chainSeq, h1 x (by simp), h2 y (by simp), h]
  | [], _, _, _, _, _, _, _, _ => by simp [chainSeq]
  | _ :: _, [], _, _, _, hx, _, _, _ => by simp at hx
  | _ :: _, _ :: _, [], _, _, _, hy, _, _ => by simp at hy

/-- A cell started from the state left by sample 0 gives the rest of its output. -/
theorem cellSeq_succ (cell : α → α → α → α → α) (a x y : α) (s : ℕ → α) (n : ℕ) :
    cellSeq cell a (s 0) (cell a x y (s 0)) (fun k => s (k + 1)) n =
      cellSeq cell a x y s (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cellSeq, ih]; rfl

/-- One pass over the cells gives sample 0 of `chainSeq`, and leaves the state from which
`chainSeq` gives the rest. -/
theorem runCells_chainSeq (cell : α → α → α → α → α) :
    ∀ (as xs ys : List α) (P Q : ℕ → α),
      let r := runCells cell as xs ys (P 0) (Q 0)
      let c := chainSeq cell as xs ys P Q
      let d := chainSeq cell as r.2.1 r.2.2 (fun k => P (k + 1)) (fun k => Q (k + 1))
      r.1 = (c.1 0, c.2 0) ∧ (∀ n, d.1 n = c.1 (n + 1)) ∧ ∀ n, d.2 n = c.2 (n + 1)
  | a :: as, x :: xs, y :: ys, P, Q => by
    have h := runCells_chainSeq cell as xs ys Q (cellSeq cell a x y P)
    have e : cellSeq cell a (P 0) (cell a x y (P 0)) (fun k => P (k + 1)) =
        fun k => cellSeq cell a x y P (k + 1) := funext (cellSeq_succ cell a x y P)
    simp only [runCells, chainSeq, e]
    simp only [cellSeq] at h
    exact ⟨by rw [h.1], h.2.2, h.2.1⟩
  | [], xs, ys, P, Q => by simp [runCells, chainSeq]
  | _ :: _, [], ys, P, Q => by simp [runCells, chainSeq]
  | _ :: _, _ :: _, [], P, Q => by simp [runCells, chainSeq]

/-- **Sample by sample is cell by cell**: entry `n` of a block's output is sample `n` of `chainSeq`
on any two signals that begin with the block's inputs. -/
theorem runBlock_getElem? (cell : α → α → α → α → α) (as : List α) :
    ∀ (us : List (α × α)) (xs ys : List α) (P Q : ℕ → α),
      (∀ n (h : n < us.length), us[n] = (P n, Q n)) → ∀ n < us.length,
      (runBlock cell as xs ys us).1[n]? =
        some ((chainSeq cell as xs ys P Q).1 n, (chainSeq cell as xs ys P Q).2 n)
  | [], _, _, _, _, _, n, hn => by simp at hn
  | u :: us, xs, ys, P, Q, h, n, hn => by
    have h0 : u = (P 0, Q 0) := h 0 (by simp)
    obtain ⟨h1, h2, h3⟩ := runCells_chainSeq cell as xs ys P Q
    rw [runBlock]
    rcases n with _ | n
    · simp [h0, h1]
    · have ih := runBlock_getElem? cell as us (runCells cell as xs ys (P 0) (Q 0)).2.1
        (runCells cell as xs ys (P 0) (Q 0)).2.2 (fun k => P (k + 1)) (fun k => Q (k + 1))
        (fun m hm => h (m + 1) (by simpa using hm)) n (by simpa using hn)
      simp only [h0, List.getElem?_cons_succ, ih, h2, h3]

/-! ## The two paths' coefficients -/

/-- The coefficients of the two paths: those of even index, and those of odd index. -/
def pathCoeffs : List α → List α × List α
  | [] => ([], [])
  | a :: as => (a :: (pathCoeffs as).2, (pathCoeffs as).1)

/-- Entry `i` of the first path is coefficient `2·i`, and of the second coefficient `2·i + 1`. -/
theorem pathCoeffs_getElem? : ∀ (as : List α) (i : ℕ),
    (pathCoeffs as).1[i]? = as[2 * i]? ∧ (pathCoeffs as).2[i]? = as[2 * i + 1]?
  | [], i => by simp [pathCoeffs]
  | a :: as, i => by
    refine ⟨?_, by simp [pathCoeffs, (pathCoeffs_getElem? as i).1]⟩
    rcases i with _ | i
    · simp [pathCoeffs]
    · simp [pathCoeffs, (pathCoeffs_getElem? as i).2, Nat.mul_add]

end conjure_dsp_lib.halfband

end
