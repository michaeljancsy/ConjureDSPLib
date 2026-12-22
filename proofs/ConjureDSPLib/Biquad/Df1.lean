module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Common

/-!
# Direct form I over a block, a cascade and per-sample coefficients: facts about lists

The direct form I functions of `src/biquad.rs` run one step function over lists of samples. The
facts here hold for any step function `step : C → S → F → F × S` (coefficients, state and input
to output and new state), so they serve `f64` and `f32`, fused and unfused, alike:

- `df1Run`, `df1RunVarying`, `df1RunCascade`: a block with fixed coefficients, a block with one set
  of coefficients per sample, and a cascade of sections;
- `df1Run_append`, `df1RunVarying_append`, `df1RunCascade_append`: two blocks in turn equal their
  concatenation;
- `df1RunCascade_append_sections`: a cascade is its first sections followed by the others;
- `df1Run_eq_varying`, `df1RunVarying_const`: fixed coefficients are the same coefficients at every
  sample;
- `df1RunVarying_signal`: when the new state is `(x, old x1, y, old y1)`, every output is the
  difference equation applied to the actual previous inputs and outputs, and the final state is
  the last two of each.
-/

@[expose] public section

namespace conjure_dsp_lib.biquad

variable {C S F : Type}

/-- Overwriting entry `j` leaves the entries after it alone. -/
theorem drop_succ_set {α : Type} (l : List α) (j : ℕ) (a : α) :
    (l.set j a).drop (j + 1) = l.drop (j + 1) := by simp [List.drop_set]

/-- The first `j + 1` entries after overwriting entry `j`. -/
theorem take_succ_set {α : Type} (l : List α) (j : ℕ) (a : α) (hj : j < l.length) :
    (l.set j a).take (j + 1) = l.take j ++ [a] := by
  rw [List.take_add_one]
  simp [List.take_set, hj, List.set_eq_of_length_le (List.length_take_le j l)]

/-- Run `step` over a list of inputs from state `s`, returning the final state and the outputs. -/
def df1Run (step : S → F → F × S) : S → List F → S × List F
  | s, [] => (s, [])
  | s, x :: xs =>
    let r := df1Run step (step s x).2 xs
    (r.1, (step s x).1 :: r.2)

/-- Run `step` with the `i`-th entry of `cs` for the `i`-th input, returning the final state and
the outputs. Once `cs` runs out, the remaining samples are returned unchanged and do not enter the
state. -/
def df1RunVarying (step : C → S → F → F × S) : List C → S → List F → S × List F
  | [], s, xs => (s, xs)
  | _ :: _, s, [] => (s, [])
  | c :: cs, s, x :: xs =>
    let r := df1RunVarying step cs (step c s x).2 xs
    (r.1, (step c s x).1 :: r.2)

/-- Run a cascade: section `k`, with the `k`-th entries of `cs` and `ss` as coefficients and
state, runs over the whole output of section `k - 1` (the first over `xs`). Returns the final
states and the last section's outputs. Stops when either list runs out; the remaining states are
returned unchanged. -/
def df1RunCascade (step : C → S → F → F × S) : List C → List S → List F → List S × List F
  | [], ss, xs => (ss, xs)
  | _ :: _, [], xs => ([], xs)
  | c :: cs, s :: ss, xs =>
    let r := df1Run (step c) s xs
    let t := df1RunCascade step cs ss r.2
    (r.1 :: t.1, t.2)

@[simp] theorem df1Run_nil (step : S → F → F × S) (s : S) : df1Run step s [] = (s, []) := rfl

@[simp] theorem df1RunVarying_nil (step : C → S → F → F × S) (cs : List C) (s : S) :
    df1RunVarying step cs s [] = (s, []) := by cases cs <;> rfl

@[simp] theorem df1RunCascade_nil (step : C → S → F → F × S) (cs : List C) (xs : List F) :
    df1RunCascade step cs [] xs = ([], xs) := by cases cs <;> rfl

/-- One output per input. -/
theorem df1Run_length (step : S → F → F × S) (s : S) (xs : List F) :
    (df1Run step s xs).2.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [df1Run, ih]

/-- One output per input. -/
theorem df1RunVarying_length (step : C → S → F → F × S) (cs : List C) (s : S) (xs : List F) :
    (df1RunVarying step cs s xs).2.length = xs.length := by
  induction xs generalizing cs s with
  | nil => simp
  | cons x xs ih => cases cs <;> simp [df1RunVarying, ih]

/-- Fixed coefficients are per-sample coefficients that are all equal. -/
theorem df1Run_eq_varying (step : C → S → F → F × S) (c : C) (s : S) (xs : List F) :
    df1Run (step c) s xs = df1RunVarying step (List.replicate xs.length c) s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [df1Run, df1RunVarying, List.replicate_succ, ih]

/-- One set of coefficients per sample, all equal to `c`, is running with `c` throughout. -/
theorem df1RunVarying_const {C S F : Type} (flt : C → S → F → F × S) (c : C) (cs : List C)
    (s : S) (xs : List F) (hlen : cs.length = xs.length) (h : ∀ a ∈ cs, a = c) :
    df1RunVarying flt cs s xs = df1Run (flt c) s xs := by
  rw [df1Run_eq_varying, ← hlen, List.eq_replicate_of_mem h, List.length_replicate]

/-- Samples after the last coefficients are returned unchanged. -/
theorem df1RunVarying_drop (step : C → S → F → F × S) (cs : List C) (s : S) (xs : List F) :
    (df1RunVarying step cs s xs).2.drop cs.length = xs.drop cs.length := by
  induction cs generalizing s xs with
  | nil => rfl
  | cons c cs ih => cases xs <;> simp [df1RunVarying, ih]

/-! ## One loop iteration

Overwriting entry `j` with its filtered value and moving on to `j + 1` does not change the final
answer; the loops' invariants use it. -/

/-- One loop iteration of `df1Run`, on plain lists. -/
theorem df1Run_set_step (step : S → F → F × S) (s : S) (l : List F) (j : ℕ) (hj : j < l.length) :
    (df1Run step (step s l[j]).2 ((l.set j (step s l[j]).1).drop (j + 1))).1 =
      (df1Run step s (l.drop j)).1 ∧
    (l.set j (step s l[j]).1).take (j + 1) ++
        (df1Run step (step s l[j]).2 ((l.set j (step s l[j]).1).drop (j + 1))).2 =
      l.take j ++ (df1Run step s (l.drop j)).2 := by
  rw [List.drop_eq_getElem_cons hj, drop_succ_set, take_succ_set _ _ _ hj]
  simp [df1Run]

/-- One loop iteration of `df1RunVarying`, on plain lists. -/
theorem df1RunVarying_set_step (step : C → S → F → F × S) (cs : List C) (s : S) (l : List F)
    (j : ℕ) (hc : j < cs.length) (hj : j < l.length) :
    (df1RunVarying step (cs.drop (j + 1)) (step cs[j] s l[j]).2
        ((l.set j (step cs[j] s l[j]).1).drop (j + 1))).1 =
      (df1RunVarying step (cs.drop j) s (l.drop j)).1 ∧
    (l.set j (step cs[j] s l[j]).1).take (j + 1) ++
        (df1RunVarying step (cs.drop (j + 1)) (step cs[j] s l[j]).2
          ((l.set j (step cs[j] s l[j]).1).drop (j + 1))).2 =
      l.take j ++ (df1RunVarying step (cs.drop j) s (l.drop j)).2 := by
  rw [List.drop_eq_getElem_cons hj, List.drop_eq_getElem_cons hc, drop_succ_set,
    take_succ_set _ _ _ hj]
  simp [df1RunVarying]

/-- One loop iteration of `df1RunCascade`, on plain lists. -/
theorem df1RunCascade_set_step (step : C → S → F → F × S) (cs : List C) (ss : List S)
    (xs : List F) (k : ℕ) (hc : k < cs.length) (hk : k < ss.length) :
    let r := df1Run (step cs[k]) ss[k] xs
    (ss.set k r.1).take (k + 1) ++
        (df1RunCascade step (cs.drop (k + 1)) ((ss.set k r.1).drop (k + 1)) r.2).1 =
      ss.take k ++ (df1RunCascade step (cs.drop k) (ss.drop k) xs).1 ∧
    (df1RunCascade step (cs.drop (k + 1)) ((ss.set k r.1).drop (k + 1)) r.2).2 =
      (df1RunCascade step (cs.drop k) (ss.drop k) xs).2 := by
  intro r
  rw [List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons hc, drop_succ_set,
    take_succ_set _ _ _ hk]
  simp [df1RunCascade, r]

/-! ## Blocks join -/

/-- Two blocks in turn, the second from the state the first left, equal their concatenation. -/
theorem df1Run_append (step : S → F → F × S) (s : S) (xs₁ xs₂ : List F) :
    df1Run step s (xs₁ ++ xs₂) =
      let r₁ := df1Run step s xs₁
      let r₂ := df1Run step r₁.1 xs₂
      (r₂.1, r₁.2 ++ r₂.2) := by
  induction xs₁ generalizing s with
  | nil => rfl
  | cons x xs₁ ih => simp [df1Run, ih]

/-- With per-sample coefficients, two blocks in turn equal their concatenation, when the first
block has one set of coefficients per sample. -/
theorem df1RunVarying_append (step : C → S → F → F × S) (cs₁ cs₂ : List C) (s : S)
    (xs₁ xs₂ : List F) (h : cs₁.length = xs₁.length) :
    df1RunVarying step (cs₁ ++ cs₂) s (xs₁ ++ xs₂) =
      let r₁ := df1RunVarying step cs₁ s xs₁
      let r₂ := df1RunVarying step cs₂ r₁.1 xs₂
      (r₂.1, r₁.2 ++ r₂.2) := by
  induction xs₁ generalizing cs₁ s with
  | nil => rw [List.length_eq_zero_iff.mp h]; rfl
  | cons x xs₁ ih =>
    cases cs₁ with
    | nil => simp at h
    | cons c cs₁ => simp [df1RunVarying, ih cs₁ _ (by simpa using h)]

/-- For a cascade, two blocks in turn, the second from the states the first left, equal their
concatenation. -/
theorem df1RunCascade_append (step : C → S → F → F × S) (cs : List C) (ss : List S)
    (xs₁ xs₂ : List F) :
    df1RunCascade step cs ss (xs₁ ++ xs₂) =
      let r₁ := df1RunCascade step cs ss xs₁
      let r₂ := df1RunCascade step cs r₁.1 xs₂
      (r₂.1, r₁.2 ++ r₂.2) := by
  induction cs generalizing ss xs₁ xs₂ with
  | nil => rfl
  | cons c cs ih =>
    cases ss with
    | nil => rfl
    | cons s ss => simp [df1RunCascade, df1Run_append, ih]

/-- **A cascade is its sections one after another.** With as many states as coefficients in the
first part, a cascade of sections split in two parts is the first part, then the second part over
its output. -/
theorem df1RunCascade_append_sections (step : C → S → F → F × S) (cs₁ cs₂ : List C)
    (ss₁ ss₂ : List S) (xs : List F) (h : cs₁.length = ss₁.length) :
    df1RunCascade step (cs₁ ++ cs₂) (ss₁ ++ ss₂) xs =
      let r₁ := df1RunCascade step cs₁ ss₁ xs
      let r₂ := df1RunCascade step cs₂ ss₂ r₁.2
      (r₁.1 ++ r₂.1, r₂.2) := by
  induction cs₁ generalizing ss₁ xs with
  | nil => rw [List.length_eq_zero_iff.mp h.symm]; rfl
  | cons c cs₁ ih =>
    cases ss₁ with
    | nil => simp at h
    | cons s ss₁ => simp [df1RunCascade, ih ss₁ _ (by simpa using h)]

/-! ## The state is the signal -/

/-- A signal with the two samples before the block put in front: entry `i + 2` is sample `i` of
the block `xs`, entry 1 the sample before the block, and entry 0 the one before that. -/
def withPast (before2 before1 : F) (xs : List F) : List F := before2 :: before1 :: xs

@[simp] theorem withPast_length (p₂ p₁ : F) (xs : List F) :
    (withPast p₂ p₁ xs).length = xs.length + 2 := rfl

/-- **Every output is the difference equation on the actual signal, and the state is the
signal.** Let `x1, x2, y1, y2 : S → F` read the state, let the output of `step` be
`f c x (x1 s) (x2 s) (y1 s) (y2 s)` and its new state `(x, x1 s, output, y1 s)`. Let `X` be the
inputs and `Y` the outputs of `df1RunVarying`, each with the starting state's two past samples in
front (`withPast`). Then for every sample `i` that has coefficients, `Y[i+2]` is `f` with the
coefficients `cs[i]` applied to `X[i+2], X[i+1], X[i], Y[i+1], Y[i]`; and with `n` the number of
samples run, the final state is `X[n+1], X[n], Y[n+1], Y[n]`. -/
theorem df1RunVarying_signal (step : C → S → F → F × S) (f : C → F → F → F → F → F → F)
    (x1 x2 y1 y2 : S → F)
    (hout : ∀ c s x, (step c s x).1 = f c x (x1 s) (x2 s) (y1 s) (y2 s))
    (hstate : ∀ c s x, x1 (step c s x).2 = x ∧ x2 (step c s x).2 = x1 s ∧
      y1 (step c s x).2 = (step c s x).1 ∧ y2 (step c s x).2 = y1 s)
    (cs : List C) (s : S) (xs : List F) :
    let r := df1RunVarying step cs s xs
    let X := withPast (x2 s) (x1 s) xs
    let Y := withPast (y2 s) (y1 s) r.2
    let n := min cs.length xs.length
    ∃ hY : Y.length = X.length,
      (∀ i (hc : i < cs.length) (hx : i + 2 < X.length),
        Y[i + 2] = f cs[i] X[i + 2] X[i + 1] X[i] Y[i + 1] Y[i]) ∧
      ∃ hn : n + 1 < X.length,
        x1 r.1 = X[n + 1] ∧ x2 r.1 = X[n] ∧ y1 r.1 = Y[n + 1] ∧ y2 r.1 = Y[n] := by
  induction cs generalizing s xs with
  | nil =>
    exact ⟨rfl, fun i hc => absurd hc (by simp), by simp, by simp [df1RunVarying, withPast]⟩
  | cons c cs ih =>
    cases xs with
    | nil =>
      exact ⟨rfl, fun i _ hx => absurd hx (by simp), by simp,
        by simp [df1RunVarying, withPast]⟩
    | cons x xs =>
      obtain ⟨h1, h2, h3, h4⟩ := hstate c s x
      obtain ⟨hY, hi, hn, hs⟩ := ih (step c s x).2 xs
      simp only [h1, h2, h3, h4] at hY hi hn hs
      refine ⟨by simp [df1RunVarying, df1RunVarying_length], fun i hc hx => ?_, by simp; omega, ?_⟩
      · cases i with
        | zero => simp [df1RunVarying, withPast, hout]
        | succ i =>
          have := hi i (by simpa using hc) (by simpa using hx)
          simpa only [df1RunVarying, withPast, List.getElem_cons_succ] using this
      · simpa only [df1RunVarying, withPast, List.length_cons, Nat.add_min_add_right,
          List.getElem_cons_succ] using hs

end conjure_dsp_lib.biquad

end
