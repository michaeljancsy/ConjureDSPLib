module

public import ConjureDSPLib.Complex.BridgeF32
public import ConjureDSPLib.Compressor.SpecF32
public import ConjureDSPLib.Limiter.ModelF64

/-!
# The limiter on f32 audio: its operations as pure functions

The operations of the `f32` functions of `src/limiter.rs`, in their order, as functions that cannot
fail. `SpecF32.lean` proves that the translated Rust computes them. The detector is the binary64 one
of `ModelF64.lean`, on each sample converted to binary64; the audio and the gain are binary32.

* `narrowLevel_f32 e`: the binary64 level rounded to binary32, or the largest finite binary32 number
  where that is not finite.
* `size_f32 x`: `-x` if `x < 0`, else `x`.
* `limitOut_f32 T e x`: with `l` the larger of `e` and the size of `x`, `x * (T / l)`, or `x` where
  that is not finite, limited to `-T … T` if `l > T`, else `x`.
* `MemoryF32`: the level, the position and the two buffers; `stepMem_f32` and `runMem_f32` move it
  on by one sample and by a list of samples, and return the outputs.

Write `L ≥ 1` for the number of elements in use, `N = L - 1` for the look-ahead, and
`H = (audio.take L).rotate p ++ xs` for the audio buffer in time order, oldest first, followed by
the inputs. This file also proves:

1. `runMem_f32_append`: two blocks give what one joined block gives.
2. `runMem_f32_position`, `runMem_f32_audio`: after `n` inputs the position is `(p + n) mod L`, and
   the audio buffer in time order is `H` without its first `n` elements. `stepMem_f32_c`: a sample
   moves the buffer of detector inputs on in the same way.
3. `runMem_f32_getElem`: output `j` is `limitOut_f32` of `H[j + 1]`, the input `N` samples earlier,
   and the level after `j + 1` samples, rounded to binary32.
4. `runMem_f32_inf`: with the threshold `+∞` every output is `H[j + 1]` itself.
5. `runMem_f32_widen`: the level, the position and the detector inputs are those of the binary64
   limiter on the same samples converted to binary64, for any threshold.
-/

@[expose] public section

namespace conjure_dsp_lib.limiter

open complex (one_f32 zero_f32)
open compressor (finiteOr_f32)

/-- The size of a sample: `-x` if `x < 0`, else `x`. -/
def size_f32 (x : Float32) : Float32 := if x < zero_f32 then -x else x

/-- The level rounded to binary32, or the largest finite binary32 number where that is not finite.
-/
def narrowLevel_f32 (e : Float) : Float32 :=
  finiteOr_f32 (Aeneas.Std.Float.castToFloat32 e) Aeneas.Std.core.f32.F32.MAX

/-- The larger of the level and the size of the sample: the level itself if it is above the size,
else the size. -/
def reach_f32 (e x : Float32) : Float32 := if e > size_f32 x then e else size_f32 x

/-- `x * (T / l)`, or `x` where that is not finite. -/
def scaled_f32 (T l x : Float32) : Float32 := finiteOr_f32 (x * (T / l)) x

/-- The output for the level `e` and the delayed sample `x`: `scaled_f32 T l x` limited to `-T … T`
where `l = reach_f32 e x` is above the threshold `T`, else `x`. -/
def limitOut_f32 (T e x : Float32) : Float32 :=
  if reach_f32 e x > T then
    if scaled_f32 T (reach_f32 e x) x > T then T
    else if scaled_f32 T (reach_f32 e x) x < -T then -T
    else scaled_f32 T (reach_f32 e x) x
  else x

/-- What the limiter remembers between samples: the level, the position of the next sample, and the
two buffers in storage order. -/
structure MemoryF32 where
  /-- The detector's level. -/
  e : Float
  /-- The index the next sample goes to, taken mod the length in use. -/
  position : ℕ
  /-- The audio buffer. -/
  audio : List Float32
  /-- The buffer of detector inputs. -/
  c : List Float

/-- One sample, with the first `L` elements of each buffer in use: the output and the new memory.
With `L = 0` nothing is stored, and the sample itself is limited. -/
def stepMem_f32 (T : Float32) (a ar β : Float) (L : ℕ) (m : MemoryF32) (x : Float32) : Float32 ×
    MemoryF32 :=
  if L = 0 then
    let e' := levelStep_f64 a ar
      (clipControl_f64 (input_f64 (Aeneas.Std.Float32.castToFloat x)) m.e β) m.e
    (limitOut_f32 T (narrowLevel_f32 e') x, { m with e := e' })
  else
    let audio' := m.audio.set (m.position % L) x
    let c' := m.c.set (m.position % L)
      (clipControl_f64 (input_f64 (Aeneas.Std.Float32.castToFloat x)) m.e β)
    let next := (m.position + 1) % L
    let e' := levelStep_f64 a ar (windowMax_f64 (c'.take L)) m.e
    (limitOut_f32 T (narrowLevel_f32 e') (audio'.getD next zero_f32),
      { e := e', position := next, audio := audio', c := c' })

/-- A list of samples, one after the other: the outputs and the last memory. -/
def runMem_f32 (T : Float32) (a ar β : Float) (L : ℕ) (m : MemoryF32) :
    List Float32 → List Float32 × MemoryF32
  | [] => ([], m)
  | x :: xs =>
    ((stepMem_f32 T a ar β L m x).1 ::
        (runMem_f32 T a ar β L (stepMem_f32 T a ar β L m x).2 xs).1,
      (runMem_f32 T a ar β L (stepMem_f32 T a ar β L m x).2 xs).2)

/-- **Two blocks compose**: the outputs join, and the last memory is the same. -/
theorem runMem_f32_append (T : Float32) (a ar β : Float) (L : ℕ) (m : MemoryF32) (xs ys : List
    Float32) :
    runMem_f32 T a ar β L m (xs ++ ys) =
      ((runMem_f32 T a ar β L m xs).1 ++
          (runMem_f32 T a ar β L (runMem_f32 T a ar β L m xs).2 ys).1,
        (runMem_f32 T a ar β L (runMem_f32 T a ar β L m xs).2 ys).2) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, runMem_f32, ih]

/-- One output per input. -/
theorem runMem_f32_length (T : Float32) (a ar β : Float) (L : ℕ) (m : MemoryF32) (xs : List Float32)
    :
    (runMem_f32 T a ar β L m xs).1.length = xs.length := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => simp only [runMem_f32, List.length_cons, ih]

/-! ## Time order -/

/-- The lengths of the buffers do not change. -/
theorem stepMem_f32_length (T : Float32) (a ar β : Float) (L : ℕ) (m : MemoryF32) (x : Float32) :
    (stepMem_f32 T a ar β L m x).2.audio.length = m.audio.length ∧
      (stepMem_f32 T a ar β L m x).2.c.length = m.c.length := by
  unfold stepMem_f32
  split_ifs <;> simp

/-- **The audio buffer after one sample**: in time order, the new sample joins at the end and the
oldest leaves; the position moves on by one, mod `L`. -/
theorem stepMem_f32_audio (T : Float32) (a ar β : Float) {L : ℕ} (hL : 0 < L) (m : MemoryF32)
    (hl : L ≤ m.audio.length) (x : Float32) :
    (stepMem_f32 T a ar β L m x).2.position = (m.position + 1) % L ∧
      ((stepMem_f32 T a ar β L m x).2.audio.take L).rotate
          (stepMem_f32 T a ar β L m x).2.position =
        ((m.audio.take L).rotate m.position ++ [x]).drop 1 := by
  simp only [stepMem_f32, hL.ne', ↓reduceIte]
  exact ⟨trivial, set_take_rotate _ _ _ _ hL hl⟩

/-- **The buffer of detector inputs after one sample**: in time order, the new detector input joins
at the end and the oldest leaves. -/
theorem stepMem_f32_c (T : Float32) (a ar β : Float) {L : ℕ} (hL : 0 < L) (m : MemoryF32)
    (hl : L ≤ m.c.length) (x : Float32) :
    ((stepMem_f32 T a ar β L m x).2.c.take L).rotate (stepMem_f32 T a ar β L m x).2.position =
      ((m.c.take L).rotate m.position ++ 
        [clipControl_f64 (input_f64 (Aeneas.Std.Float32.castToFloat x)) m.e β]).drop 1 := by
  simp only [stepMem_f32, hL.ne', ↓reduceIte]
  exact set_take_rotate _ _ _ _ hL hl

/-- **The position** after `n ≥ 1` samples is `(p + n) mod L`; `n = 0` leaves it as it is. -/
theorem runMem_f32_position (T : Float32) (a ar β : Float) {L : ℕ} (hL : 0 < L) (m : MemoryF32)
    (xs : List Float32) :
    (runMem_f32 T a ar β L m xs).2.position % L = (m.position + xs.length) % L ∧
      (xs ≠ [] → (runMem_f32 T a ar β L m xs).2.position =
        (m.position + xs.length) % L) := by
  induction xs generalizing m with
  | nil => simp [runMem_f32]
  | cons x xs ih =>
    have hp : (stepMem_f32 T a ar β L m x).2.position = (m.position + 1) % L := by
      simp only [stepMem_f32, hL.ne', ↓reduceIte]
    have e : ((m.position + 1) % L + xs.length) % L = (m.position + (x :: xs).length) % L := by
      rw [Nat.mod_add_mod, List.length_cons]; congr 1; omega
    obtain ⟨h1, h2⟩ := ih (stepMem_f32 T a ar β L m x).2
    rw [hp, e] at h1 h2
    simp only [runMem_f32]
    refine ⟨h1, fun _ => ?_⟩
    rcases eq_or_ne xs [] with rfl | hne
    · simp only [runMem_f32]
      exact hp
    · exact h2 hne

/-- **The audio buffer** after `n` samples, in time order, is `H` without its first `n`
elements. -/
theorem runMem_f32_audio (T : Float32) (a ar β : Float) {L : ℕ} (hL : 0 < L) (m : MemoryF32)
    (hl : L ≤ m.audio.length) (xs : List Float32) :
    ((runMem_f32 T a ar β L m xs).2.audio.take L).rotate (runMem_f32 T a ar β L m xs).2.position =
      ((m.audio.take L).rotate m.position ++ xs).drop xs.length := by
  induction xs generalizing m with
  | nil => simp [runMem_f32]
  | cons x xs ih =>
    have h1 := (stepMem_f32_audio T a ar β hL m hl x).2
    have h2 := ih (stepMem_f32 T a ar β L m x).2
      (by rw [(stepMem_f32_length T a ar β L m x).1]; exact hl)
    simp only [runMem_f32]
    rw [h2, h1, delay.drop_append_drop _ _ _ _ (by simp), List.append_assoc, List.length_cons,
      Nat.add_comm]
    rfl

/-- **The outputs.** For `L ≥ 1`, output `j` is `limitOut_f32` of the input `N = L - 1` samples
earlier, `H[j + 1]`, and the level after `j + 1` samples, rounded to binary32. -/
theorem runMem_f32_getElem (T : Float32) (a ar β : Float) {L : ℕ} (hL : 0 < L) (m : MemoryF32)
    (hl : L ≤ m.audio.length) (xs : List Float32) (j : ℕ) (hj : j < xs.length) :
    (runMem_f32 T a ar β L m xs).1[j]? =
      some (limitOut_f32 T (narrowLevel_f32 (runMem_f32 T a ar β L m (xs.take (j + 1))).2.e)
        (((m.audio.take L).rotate m.position ++ xs).getD (j + 1) zero_f32)) := by
  induction xs generalizing m j with
  | nil => simp at hj
  | cons x xs ih =>
    obtain ⟨hp, h1⟩ := stepMem_f32_audio T a ar β hL m hl x
    have hl' : L ≤ (stepMem_f32 T a ar β L m x).2.audio.length := by
      rw [(stepMem_f32_length T a ar β L m x).1]; exact hl
    have hR : ((m.audio.take L).rotate m.position).length = L := by
      rw [List.length_rotate, List.length_take]; omega
    cases j with
    | zero =>
      simp only [runMem_f32, List.getElem?_cons_zero, List.take_succ_cons, List.take_zero]
      have h2 : (stepMem_f32 T a ar β L m x).1 =
          limitOut_f32 T (narrowLevel_f32 (stepMem_f32 T a ar β L m x).2.e)
            ((stepMem_f32 T a ar β L m x).2.audio.getD (stepMem_f32 T a ar β L m x).2.position
              zero_f32) := by
        simp only [stepMem_f32, hL.ne', ↓reduceIte]
      rw [h2]
      congr 2
      -- The oldest sample is the first element in time order.
      have hq : (stepMem_f32 T a ar β L m x).2.position < L := by
        rw [hp]; exact Nat.mod_lt _ hL
      have h3 := congrArg (fun l => l[0]?) h1
      simp only [List.getElem?_drop] at h3
      rw [List.getElem?_rotate (by rw [List.length_take]; omega), List.length_take,
        Nat.min_eq_left hl', Nat.zero_add, Nat.mod_eq_of_lt hq, List.getElem?_take_of_lt hq] at h3
      rw [List.getD_eq_getElem?_getD, h3, List.getD_eq_getElem?_getD]
      congr 1
      rcases Nat.lt_or_ge 1 L with h | h
      · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      · have hL1 : L = 1 := by omega
        rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        rw [hR, hL1]
        rfl
    | succ j =>
      have h2 := ih (stepMem_f32 T a ar β L m x).2 hl' j (by simpa using hj)
      simp only [runMem_f32, List.getElem?_cons_succ, List.take_succ_cons]
      rw [h2, h1]
      congr 2
      rw [← List.drop_append_of_le_length (by simp), List.append_assoc,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2
      omega

/-- **The outputs with no storage** (`L = 0`): `limitOut_f32` of the input itself. -/
theorem runMem_f32_getElem_zero (T : Float32) (a ar β : Float) (m : MemoryF32) (xs : List Float32)
    (j : ℕ)
    (hj : j < xs.length) :
    (runMem_f32 T a ar β 0 m xs).1[j]? = some (limitOut_f32 T
      (narrowLevel_f32 (runMem_f32 T a ar β 0 m (xs.take (j + 1))).2.e) (xs.getD j zero_f32)) := by
  induction xs generalizing m j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [runMem_f32, stepMem_f32]
    | succ j =>
      have h2 := ih (stepMem_f32 T a ar β 0 m x).2 j (by simpa using hj)
      simpa [runMem_f32] using h2

/-- With the threshold `+∞` the output is the delayed sample itself, whatever the level. -/
theorem limitOut_f32_inf {T : Float32} (hT : T.toModel.unpack = .infinity .positive)
    (e x : Float32) : limitOut_f32 T e x = x := by
  unfold limitOut_f32
  apply ite_eq_right
  change ¬ decide (T.toModel.unpack.lt (reach_f32 e x).toModel.unpack = true) = true
  rw [decide_eq_true_iff, hT]
  cases (reach_f32 e x).toModel.unpack with
  | infinity s => cases s <;> simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare]
  | _ => simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare]

/-- **With the threshold `+∞` the limiter is a pure delay** of `N = L - 1` samples: output `j` is
`H[j + 1]` exactly, for every input. -/
theorem runMem_f32_inf {T : Float32} (hT : T.toModel.unpack = .infinity .positive)
    (a ar β : Float) {L : ℕ} (hL : 0 < L) (m : MemoryF32) (hl : L ≤ m.audio.length)
    (xs : List Float32) (j : ℕ) (hj : j < xs.length) :
    (runMem_f32 T a ar β L m xs).1[j]? =
      some (((m.audio.take L).rotate m.position ++ xs).getD (j + 1) zero_f32) := by
  rw [runMem_f32_getElem T a ar β hL m hl xs j hj, limitOut_f32_inf hT]

/-! ## The detector is the binary64 one -/

/-- The memory with the audio converted to binary64. -/
def MemoryF32.widen (m : MemoryF32) : MemoryF64 :=
  { e := m.e, position := m.position, audio := m.audio.map Aeneas.Std.Float32.castToFloat, c := m.c
      }

/-- One sample moves the memory as the binary64 limiter does on the sample converted to binary64,
for
any two thresholds. -/
theorem stepMem_f32_widen (T : Float32) (T' a ar β : Float) (L : ℕ) (m : MemoryF32)
    (x : Float32) : (stepMem_f32 T a ar β L m x).2.widen =
      (stepMem_f64 T' a ar β L m.widen (Aeneas.Std.Float32.castToFloat x)).2 := by
  unfold stepMem_f32 stepMem_f64
  split_ifs <;> simp [MemoryF32.widen, List.map_set]

/-- **The detector is the binary64 one**: over any list of samples, the level, the position and the
detector inputs are those of the binary64 limiter on the samples converted to binary64, for any two
thresholds. -/
theorem runMem_f32_widen (T : Float32) (T' a ar β : Float) (L : ℕ) (m : MemoryF32)
    (xs : List Float32) : (runMem_f32 T a ar β L m xs).2.widen =
      (runMem_f64 T' a ar β L m.widen (xs.map Aeneas.Std.Float32.castToFloat)).2 := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih => simp only [runMem_f32, List.map_cons, runMem_f64, ih, stepMem_f32_widen T T']

end conjure_dsp_lib.limiter

end
