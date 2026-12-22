module

public import ConjureDSPLib.Code.Funs

/-!
# The biquad filter in f32: what the translated Rust does

About `step_f32`, `process_f32`, `CoeffsF32::bilinear` and `CoeffsF32::bilinear1` from
`src/biquad.rs`, as Aeneas translated them. This file proves:

1. `step_f32_eq`: one Rust step is exactly the transposed-direct-form-II step `tdf2_f32` in
   Lean's `Float32` (IEEE binary32), and never fails.
2. `process_f32_spec`: the Rust block loop never fails and produces exactly the outputs and final
   state of `filt_f32`, which applies `tdf2_f32` to each sample in turn.
3. `CoeffsF32.bilinear_eq`, `CoeffsF32.bilinear1_eq`: the bilinear transforms never fail and
   return exactly the coefficients of their formulas, in binary32, in the Rust code's order and
   grouping, with libm's `tanf` as the unknown function `libm.tanModel_f32`. The exact formulas'
   properties are in `Biquad/Exact.lean`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.biquad

/-- One transposed-direct-form-II step in binary32: the output and the new state, computed in
the same order as the Rust code. -/
def tdf2_f32 (c : CoeffsF32) (s : StateF32) (x : Float32) : Float32 × StateF32 :=
  let y := c.b0 * x + s.s1
  (y, { s1 := c.b1 * x - c.a1 * y + s.s2, s2 := c.b2 * x - c.a2 * y })

/-- One Rust step is exactly `tdf2_f32`, and cannot fail. -/
theorem step_f32_eq (c : CoeffsF32) (s : StateF32) (x : Float32) :
    step_f32 c s x = ok (tdf2_f32 c s x) := rfl

/-- The filter on binary32 numbers: run `tdf2_f32` over a list of input samples from state `s`,
returning the final state and the list of outputs. -/
def filt_f32 (c : CoeffsF32) : StateF32 → List Float32 → StateF32 × List Float32
  | s, [] => (s, [])
  | s, x :: xs =>
    let r := filt_f32 c (tdf2_f32 c s x).2 xs
    (r.1, (tdf2_f32 c s x).1 :: r.2)

/-- One loop iteration on plain lists: overwriting sample `j` with its filtered value and moving
on to `j + 1` doesn't change the final answer. -/
theorem filt_f32_set_step (c : CoeffsF32) (s : StateF32) (l : List Float32) (j : ℕ)
    (hj : j < l.length) :
    (l.set j (tdf2_f32 c s l[j]).1).take (j + 1) ++
        (filt_f32 c (tdf2_f32 c s l[j]).2 ((l.set j (tdf2_f32 c s l[j]).1).drop (j + 1))).2 =
      l.take j ++ (filt_f32 c s (l.drop j)).2 ∧
    (filt_f32 c (tdf2_f32 c s l[j]).2 ((l.set j (tdf2_f32 c s l[j]).1).drop (j + 1))).1 =
      (filt_f32 c s (l.drop j)).1 := by
  rw [List.drop_eq_getElem_cons hj]
  have hd : (l.set j (tdf2_f32 c s l[j]).1).drop (j + 1) = l.drop (j + 1) := by
    simp [List.drop_set]
  have ht : (l.set j (tdf2_f32 c s l[j]).1).take (j + 1) =
      l.take j ++ [(tdf2_f32 c s l[j]).1] := by
    rw [List.take_add_one]
    simp [List.take_set, List.set_eq_of_length_le, hj]
  rw [hd, ht]
  simp [filt_f32]

/-- The loop, started at position `i`, leaves the first `i` samples alone and filters the rest.
`f ⦃ P ⦄` is Aeneas's notation for "running `f` never fails, and its result satisfies `P`". -/
theorem process_f32_loop_spec (c : CoeffsF32) (state : StateF32) (buf : Slice Float32)
    (i : Std.Usize) (hi : i.val ≤ buf.length) :
    process_f32_loop c state buf i ⦃ fun r =>
      r.2.val = buf.val.take i.val ++ (filt_f32 c state (buf.val.drop i.val)).2 ∧
      r.1 = (filt_f32 c state (buf.val.drop i.val)).1 ⦄ := by
  unfold process_f32_loop
  -- Invariant on the loop state `(s, b, j)`: the buffer keeps its length, and finishing the job
  -- from here (keep `b`'s first `j` samples, filter the rest from state `s`) gives the same answer
  -- as filtering from the start.
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.1.length = buf.length ∧ x.2.2.val ≤ x.2.1.length ∧
      x.2.1.val.take x.2.2.val ++ (filt_f32 c x.1 (x.2.1.val.drop x.2.2.val)).2 =
        buf.val.take i.val ++ (filt_f32 c state (buf.val.drop i.val)).2 ∧
      (filt_f32 c x.1 (x.2.1.val.drop x.2.2.val)).1 = (filt_f32 c state (buf.val.drop i.val)).1)
  · rintro ⟨st, b, j⟩ ⟨hlen, hj, hout, hst⟩
    simp only at hlen hj hout hst
    simp only [process_f32_loop.body, step_f32_eq]
    step*
    · -- Still looping: name the step's output and new state, then rebuild the invariant one
      -- sample further on.
      subst fl_post
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := filt_f32_set_step c st b.val j.val hjl
      generalize hT : tdf2_f32 c st (↑b)[↑j] = T at h1 h2
      obtain ⟨y, s'⟩ := T
      step*
      subst s_post
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · simp only [Slice.set_length, i2_post]; omega
      · simp only [Slice.set_val_eq, i2_post]; exact h1.trans hout
      · simp only [Slice.set_val_eq, i2_post]; exact h2.trans hst
      · simp only [Slice.set_length, i2_post]; omega
    · -- Finished: the whole buffer is processed.
      have hjl : j.val = b.length := by scalar_tac
      simp [hjl, filt_f32] at hout hst
      exact ⟨hout, hst⟩
  · exact ⟨rfl, hi, rfl, rfl⟩

/-- The Rust block-processing function never fails, and its output samples and final state are
exactly those of `filt_f32`, sample by sample. -/
theorem process_f32_spec (c : CoeffsF32) (state : StateF32) (buf : Slice Float32) :
    process_f32 c state buf ⦃ fun r =>
      r.2.val = (filt_f32 c state buf.val).2 ∧ r.1 = (filt_f32 c state buf.val).1 ⦄ := by
  simpa using process_f32_loop_spec c state buf 0#usize (by simp)

/-- First-order bilinear transform: never fails, and returns exactly these coefficients, each
operation in binary32 in this order:
`k = libm.tanModel_f32 (core.f32.consts.PI * freq_hz / sample_rate_hz)`, `a0 = d1 + d0 * k`,
`b0 = (n1 + n0 * k) / a0`, `b1 = (n0 * k - n1) / a0`, `a1 = (d0 * k - d1) / a0`, and
`b2 = a2 = 0` (`+0`). It reads only `n1`, `n0`, `d1` and `d0` of `s`.
When `n1 == 0` and `d1 == 0`, a constant instead: `b0 = n0 / d0` and the others `+0`. -/
theorem CoeffsF32.bilinear1_eq (s : analog.SectionF32) (freq_hz sample_rate_hz : Float32) :
    CoeffsF32.bilinear1 s freq_hz sample_rate_hz =
      if s.n1 == 0 && s.d1 == 0 then
        ok { b0 := s.n0 / s.d0, b1 := 0, b2 := 0, a1 := 0, a2 := 0 }
      else
      let k := libm.tanModel_f32 (core.f32.consts.PI * freq_hz / sample_rate_hz)
      let a0 := s.d1 + s.d0 * k
      ok { b0 := (s.n1 + s.n0 * k) / a0,
           b1 := (s.n0 * k - s.n1) / a0,
           b2 := 0,
           a1 := (s.d0 * k - s.d1) / a0,
           a2 := 0 } := by
  unfold CoeffsF32.bilinear1
  change (if (s.n1 == (0 : Float32)) = true then (if (s.d1 == (0 : Float32)) = true then _ else _)
    else _) = _
  cases h1 : (s.n1 == (0 : Float32)) <;> cases h2 : (s.d1 == (0 : Float32)) <;>
    simp only [libm.math.tanf.tanf, bind_ok, Bool.false_and, Bool.and_false, Bool.and_self,
      ↓reduceIte, Bool.false_eq_true] <;>
    rfl

/-- Second-order bilinear transform: never fails. When `n2` and `d2` both compare equal to 0 it is
the first-order transform `bilinear1`, on the same arguments. Otherwise it returns exactly these
coefficients, each operation in binary32 in this order:
`k = libm.tanModel_f32 (core.f32.consts.PI * freq_hz / sample_rate_hz)`, `k2 = k * k`,
`a0 = (d2 + d1 * k) + d0 * k2`, `b0 = ((n2 + n1 * k) + n0 * k2) / a0`,
`b1 = (2 * (n0 * k2 - n2)) / a0`, `b2 = ((n2 - n1 * k) + n0 * k2) / a0`,
`a1 = (2 * (d0 * k2 - d2)) / a0`, `a2 = ((d2 - d1 * k) + d0 * k2) / a0`, with `n2` … `d0` the
fields of `s`. `libm.tanModel_f32` is an unknown function (`Code/FunsExternal.lean`). -/
theorem CoeffsF32.bilinear_eq (s : analog.SectionF32) (freq_hz sample_rate_hz : Float32) :
    CoeffsF32.bilinear s freq_hz sample_rate_hz =
      if s.n2 == 0 && s.d2 == 0 then CoeffsF32.bilinear1 s freq_hz sample_rate_hz else
      let k := libm.tanModel_f32 (core.f32.consts.PI * freq_hz / sample_rate_hz)
      let k2 := k * k
      let a0 := (s.d2 + s.d1 * k) + s.d0 * k2
      ok { b0 := ((s.n2 + s.n1 * k) + s.n0 * k2) / a0,
           b1 := (2 * (s.n0 * k2 - s.n2)) / a0,
           b2 := ((s.n2 - s.n1 * k) + s.n0 * k2) / a0,
           a1 := (2 * (s.d0 * k2 - s.d2)) / a0,
           a2 := ((s.d2 - s.d1 * k) + s.d0 * k2) / a0 } := by
  unfold CoeffsF32.bilinear
  change (if (s.n2 == (0 : Float32)) = true then (if (s.d2 == (0 : Float32)) = true then _ else _)
    else _) = _
  cases h1 : (s.n2 == (0 : Float32)) <;> cases h2 : (s.d2 == (0 : Float32)) <;>
    simp only [libm.math.tanf.tanf, bind_ok, Bool.false_and, Bool.and_false, Bool.and_self,
      ↓reduceIte, Bool.false_eq_true] <;>
    rfl

end conjure_dsp_lib.biquad

end
