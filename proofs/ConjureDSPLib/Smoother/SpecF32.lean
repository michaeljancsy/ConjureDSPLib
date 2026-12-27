module

public import ConjureDSPLib.Smoother.SpecF64

/-!
# The smoother on f32 audio: what the translated Rust does

About `process_f32` and `process_coeff_f32` from `src/smoother.rs`, as Aeneas translated them. Both
keep the state in `f64`. This file proves:

1. `process_f32_spec`, `process_coeff_f32_spec`: the block loops never fail. The state they leave
   is that of the binary64 smoother `filt_f64` run over the samples converted to binary64, and the
   outputs are its outputs, each rounded once to binary32.
2. `process_f32_eq_process_coeff`: `process_f32 a` is `process_coeff_f32` with `c = 1 - a` computed
   in binary64.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.smoother

/-- One loop iteration on plain lists, for any smoother `filt` on binary64 numbers that takes one
sample at a time with `step`: writing the rounded output over sample `j` and going on from `j + 1`
does not change the final answer. -/
theorem narrow_set_step (filt : Float → List Float → Float × List Float)
    (step : Float → Float → Float)
    (hcons : ∀ s x xs, filt s (x :: xs) =
      ((filt (step s x) xs).1, step s x :: (filt (step s x) xs).2))
    (s : Float) (l : List Float32) (j : ℕ) (hj : j < l.length) :
    let y := step s (Float32.castToFloat l[j])
    let l' := l.set j (Float.castToFloat32 y)
    l'.take (j + 1) ++
        (filt y ((l'.drop (j + 1)).map Float32.castToFloat)).2.map Float.castToFloat32 =
      l.take j ++ (filt s ((l.drop j).map Float32.castToFloat)).2.map Float.castToFloat32 ∧
    (filt y ((l'.drop (j + 1)).map Float32.castToFloat)).1 =
      (filt s ((l.drop j).map Float32.castToFloat)).1 := by
  intro y l'
  have hd : l'.drop (j + 1) = l.drop (j + 1) := by simp [l', List.drop_set]
  have ht : l'.take (j + 1) = l.take j ++ [Float.castToFloat32 y] := by
    rw [List.take_add_one]
    simp [l', List.take_set, List.set_eq_of_length_le, hj]
  rw [hd, ht, List.drop_eq_getElem_cons hj, List.map_cons, hcons]
  simp [y]

/-- The loop of `process_f32`, started at position `i`, leaves the first `i` samples alone and
smooths the rest. -/
theorem process_f32_loop_spec (state : Float) (buf : Slice Float32) (c : Float) (i : Std.Usize)
    (hi : i.val ≤ buf.length) :
    process_f32_loop state buf c i ⦃ fun r =>
      r.2.val = buf.val.take i.val ++ (filt_f64 c state
        ((buf.val.drop i.val).map Float32.castToFloat)).2.map Float.castToFloat32 ∧
      r.1 = (filt_f64 c state ((buf.val.drop i.val).map Float32.castToFloat)).1 ⦄ := by
  unfold process_f32_loop
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.1.length = buf.length ∧ x.2.2.val ≤ x.2.1.length ∧
      x.2.1.val.take x.2.2.val ++ (filt_f64 c x.1
          ((x.2.1.val.drop x.2.2.val).map Float32.castToFloat)).2.map Float.castToFloat32 =
        buf.val.take i.val ++ (filt_f64 c state
          ((buf.val.drop i.val).map Float32.castToFloat)).2.map Float.castToFloat32 ∧
      (filt_f64 c x.1 ((x.2.1.val.drop x.2.2.val).map Float32.castToFloat)).1 =
        (filt_f64 c state ((buf.val.drop i.val).map Float32.castToFloat)).1)
  · rintro ⟨st, b, j⟩ ⟨hlen, hj, hout, hst⟩
    simp only at hlen hj hout hst
    simp only [process_f32_loop.body, lift, bind_ok]
    step*
    · subst s_post fl_post
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := narrow_set_step (filt_f64 c) (fun s x => s + c * (x - s))
        (fun _ _ _ => rfl) st b.val j.val hjl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · simp only [Slice.set_length, i2_post]; omega
      · simp only [Slice.set_val_eq, i2_post]; exact h1.trans hout
      · simp only [Slice.set_val_eq, i2_post]; exact h2.trans hst
      · simp only [Slice.set_length, i2_post]; omega
    · have hjl : j.val = b.length := by scalar_tac
      simp [hjl, filt_f64] at hout hst
      exact ⟨by simpa using hout, by simpa using hst⟩
  · exact ⟨rfl, hi, rfl, rfl⟩

/-- The loop of `process_coeff_f32`, started at position `i`, leaves the first `i` samples alone and
smooths the rest. -/
theorem process_coeff_f32_loop_spec (c state : Float) (buf : Slice Float32) (i : Std.Usize)
    (hi : i.val ≤ buf.length) :
    process_coeff_f32_loop c state buf i ⦃ fun r =>
      r.2.val = buf.val.take i.val ++ (filt_f64 c state
        ((buf.val.drop i.val).map Float32.castToFloat)).2.map Float.castToFloat32 ∧
      r.1 = (filt_f64 c state ((buf.val.drop i.val).map Float32.castToFloat)).1 ⦄ := by
  unfold process_coeff_f32_loop
  apply loop.spec_decr_nat (fun x => x.2.1.length - x.2.2.val)
    (fun x => x.2.1.length = buf.length ∧ x.2.2.val ≤ x.2.1.length ∧
      x.2.1.val.take x.2.2.val ++ (filt_f64 c x.1
          ((x.2.1.val.drop x.2.2.val).map Float32.castToFloat)).2.map Float.castToFloat32 =
        buf.val.take i.val ++ (filt_f64 c state
          ((buf.val.drop i.val).map Float32.castToFloat)).2.map Float.castToFloat32 ∧
      (filt_f64 c x.1 ((x.2.1.val.drop x.2.2.val).map Float32.castToFloat)).1 =
        (filt_f64 c state ((buf.val.drop i.val).map Float32.castToFloat)).1)
  · rintro ⟨st, b, j⟩ ⟨hlen, hj, hout, hst⟩
    simp only at hlen hj hout hst
    simp only [process_coeff_f32_loop.body, lift, bind_ok]
    step*
    · subst s_post fl_post
      have hjl : j.val < b.length := by scalar_tac
      obtain ⟨h1, h2⟩ := narrow_set_step (filt_f64 c) (fun s x => s + c * (x - s))
        (fun _ _ _ => rfl) st b.val j.val hjl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · simp only [Slice.set_length, i2_post]; omega
      · simp only [Slice.set_val_eq, i2_post]; exact h1.trans hout
      · simp only [Slice.set_val_eq, i2_post]; exact h2.trans hst
      · simp only [Slice.set_length, i2_post]; omega
    · have hjl : j.val = b.length := by scalar_tac
      simp [hjl, filt_f64] at hout hst
      exact ⟨by simpa using hout, by simpa using hst⟩
  · exact ⟨rfl, hi, rfl, rfl⟩

/-- **`process_f32`** never fails. With `c = 1 - a` computed once in binary64, the state it leaves
is that of
`filt_f64 c` run over the samples converted to binary64, and its outputs are those of
`filt_f64 c`, each rounded once to binary32. -/
theorem process_f32_spec (a state : Float) (buf : Slice Float32) :
    process_f32 a state buf ⦃ fun r =>
      r.2.val = (filt_f64 (1 - a) state (buf.val.map Float32.castToFloat)).2.map
        Float.castToFloat32 ∧
      r.1 = (filt_f64 (1 - a) state (buf.val.map Float32.castToFloat)).1 ⦄ := by
  have h := process_f32_loop_spec state buf (1 - a) 0#usize (by simp)
  simp only [UScalar.ofNatCore_val_eq, List.take_zero, List.drop_zero, List.nil_append] at h
  exact h

/-- **`process_coeff_f32`** never fails. With `c` as given, the state it leaves is that of
`filt_f64 c` run over the samples converted to binary64, and its outputs are those of
`filt_f64 c`, each rounded once to binary32. -/
theorem process_coeff_f32_spec (c state : Float) (buf : Slice Float32) :
    process_coeff_f32 c state buf ⦃ fun r =>
      r.2.val = (filt_f64 c state (buf.val.map Float32.castToFloat)).2.map
        Float.castToFloat32 ∧
      r.1 = (filt_f64 c state (buf.val.map Float32.castToFloat)).1 ⦄ := by
  have h := process_coeff_f32_loop_spec c state buf 0#usize (by simp)
  simp only [UScalar.ofNatCore_val_eq, List.take_zero, List.drop_zero, List.nil_append] at h
  exact h

/-- `process_f32 a` is `process_coeff_f32` with the coefficient `1 - a` computed in binary64: the
same result (outputs and final state), for every `a`, state and block. -/
theorem process_f32_eq_process_coeff (a state : Float) (buf : Slice Float32) :
    process_f32 a state buf = process_coeff_f32 (1 - a) state buf := by
  obtain ⟨⟨s1, b1⟩, e1, h1a, h1b⟩ := delay.exists_ok_of_spec (process_f32_spec a state buf)
  obtain ⟨⟨s2, b2⟩, e2, h2a, h2b⟩ :=
    delay.exists_ok_of_spec (process_coeff_f32_spec (1 - a) state buf)
  rw [e1, e2]
  have hs : s1 = s2 := h1b.trans h2b.symm
  have hb : b1 = b2 := (Slice.eq_iff _ _).mpr (h1a.trans h2a.symm)
  rw [hs, hb]

end conjure_dsp_lib.smoother

end
