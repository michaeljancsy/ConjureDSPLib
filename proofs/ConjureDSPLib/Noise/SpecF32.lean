module

public import ConjureDSPLib.Noise.Spec
public import ConjureDSPLib.Gain.SpecF32

/-!
# Noise in f32: what the translated Rust does

About `next_f32`, `fill_f32` and `add_f32` from `src/noise.rs`, as Aeneas translated them. This
file proves:

1. `u32_toFloat_eq_castNat_f32`: the translation of `r as f32` for a `u32` is `castNat_f32` of
   its value.
2. `next_f32_eq`: `next_f32` never fails; it advances the state as `next_u15` does and returns
   `noise_f32 r = (castNat_f32 r - 16384) / 16384` in binary32, for the output `r` of the new
   state.
3. `fill_f32_spec`, `add_f32_spec`: the block functions never fail, for any buffer; after a block
   of `n` samples the state is `lcgStep` applied `n` times, and sample `i` becomes
   `level * v_i` (or `buf[i] + level * v_i`), with `v_i` the noise value after `i + 1` steps
   (`noiseList_f32`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.gain

namespace conjure_dsp_lib.noise

/-- The translation of Rust's `r as f32` for a `u32` is `castNat_f32` of its value. -/
theorem u32_toFloat_eq_castNat_f32 (r : Std.U32) : UScalar.toFloat32 r = castNat_f32 r.val := by
  simp only [UScalar.toFloat32, UInt32.toFloat32, castNat_f32, Float32.Model.ofUInt32,
    Float32.Model.ofNat, Float.Model.UnpackedFloat.ofUInt32, UInt32.toNat_ofBitVec]
  rfl

/-- The binary32 number 16384 (bits `0x46800000`), the constant in `next_f32`. -/
def c16384_f32 : Float32 := Float32.ofBits 0x46800000

/-- The noise value of an output `r` in binary32: `(castNat_f32 r - 16384) / 16384`, each
operation rounded. -/
def noise_f32 (r : ℕ) : Float32 := (castNat_f32 r - c16384_f32) / c16384_f32

/-- The next `n` noise values from the state `s`: value `i` is `noise_f32` of the output after
`i + 1` steps. -/
def noiseList_f32 (s n : ℕ) : List Float32 :=
  (List.range n).map (fun i => noise_f32 (out (lcgStep^[i + 1] s)))

/-- One more noise value. -/
theorem noiseList_f32_succ (s n : ℕ) :
    noiseList_f32 s (n + 1) = noiseList_f32 s n ++ [noise_f32 (out (lcgStep^[n + 1] s))] := by
  simp [noiseList_f32, List.range_succ]

/-- `noiseList_f32 s n` has `n` values. -/
theorem length_noiseList_f32 (s n : ℕ) : (noiseList_f32 s n).length = n := by
  simp [noiseList_f32]

/-- `next_f32` never fails, for any state `st`: the new state's value is `lcgStep` of the old
one's, and the result is `noise_f32` of the new state's output. -/
theorem next_f32_eq (st : LcgState) :
    ∃ st', next_f32 st = ok (noise_f32 (out (lcgStep st.s.val)), st') ∧
      st'.s.val = lcgStep st.s.val := by
  obtain ⟨r, st', h, hs, hr⟩ := next_u15_eq st
  refine ⟨st', ?_, hs⟩
  unfold next_f32
  rw [h]
  simp only [bind_ok, lift, u32_toFloat_eq_castNat_f32]
  show ok (((castNat_f32 r.val).sub c16384_f32).div c16384_f32, st') = _
  rw [hr, hs]
  rfl

/-- The fill loop, started at 0, never fails; after it the state has taken one step per sample,
and sample `i` is `level * v_i`. -/
theorem fill_f32_loop_spec (st : LcgState) (level : Float32) (buf : Slice Float32) :
    fill_f32_loop st level buf 0#usize ⦃ fun r =>
      r.1.s.val = lcgStep^[buf.length] st.s.val ∧
      r.2.val = (noiseList_f32 st.s.val buf.length).map (fun v => level * v) ⦄ := by
  unfold fill_f32_loop
  -- Invariant on the loop state `(st', b, j)`: the buffer keeps its length, the state has taken
  -- `j` steps, and the first `j` samples are done, the others as they were.
  apply loop.spec_decr_nat (fun x => buf.length - x.2.2.val)
    (fun x => x.2.1.length = buf.length ∧ x.2.2.val ≤ buf.length ∧
      x.1.s.val = lcgStep^[x.2.2.val] st.s.val ∧
      x.2.1.val = (noiseList_f32 st.s.val x.2.2.val).map (fun v => level * v) ++
        buf.val.drop x.2.2.val)
  · rintro ⟨st1, b, j⟩ ⟨hlen, hj, hs, hb⟩
    simp only at hlen hj hs hb
    simp only [fill_f32_loop.body]
    split
    · rename_i hlt
      obtain ⟨st2, hn, hs2⟩ := next_f32_eq st1
      rw [hn]
      simp only [bind_ok]
      have hjl : j.val < buf.length := by scalar_tac
      step*
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [s_post, Slice.set_length]; exact hlen
      · scalar_tac
      · rw [i2_post, hs2, hs, ← Function.iterate_succ_apply' lcgStep]
      · rw [s_post, Slice.set_val_eq, hb, i2_post, noiseList_f32_succ, List.map_append,
          set_append_drop _ _ _ (by simp [length_noiseList_f32]) (by simpa using hjl), hs,
          ← Function.iterate_succ_apply' lcgStep]
        simp
        rfl
      · scalar_tac
    · rename_i hge
      simp only [WP.spec_ok]
      have hjn : j.val = buf.length := by scalar_tac
      rw [hjn] at hs hb
      refine ⟨hs, ?_⟩
      rw [hb, List.drop_eq_nil_of_le (by simp [Slice.length]), List.append_nil]
  · simp [noiseList_f32]

/-- **`fill_f32` never fails**, for any state and buffer: after it the state has taken one step
per sample (`lcgStep` applied `buf.length` times), and sample `i` is `level * v_i` in
binary32, with `v_i = noise_f32` of the output after `i + 1` steps. An empty buffer leaves the
state unchanged. -/
theorem fill_f32_spec (st : LcgState) (level : Float32) (buf : Slice Float32) :
    fill_f32 st level buf ⦃ fun r =>
      r.1.s.val = lcgStep^[buf.length] st.s.val ∧
      r.2.val = (noiseList_f32 st.s.val buf.length).map (fun v => level * v) ⦄ :=
  fill_f32_loop_spec st level buf

/-- The add loop, started at 0, never fails; after it the state has taken one step per sample,
and sample `i` is `buf[i] + level * v_i`. -/
theorem add_f32_loop_spec (st : LcgState) (level : Float32) (buf : Slice Float32) :
    add_f32_loop st level buf 0#usize ⦃ fun r =>
      r.1.s.val = lcgStep^[buf.length] st.s.val ∧
      r.2.val = List.zipWith (fun x v => x + level * v) buf.val
        (noiseList_f32 st.s.val buf.length) ⦄ := by
  unfold add_f32_loop
  apply loop.spec_decr_nat (fun x => buf.length - x.2.2.val)
    (fun x => x.2.1.length = buf.length ∧ x.2.2.val ≤ buf.length ∧
      x.1.s.val = lcgStep^[x.2.2.val] st.s.val ∧
      x.2.1.val = List.zipWith (fun x v => x + level * v) (buf.val.take x.2.2.val)
        (noiseList_f32 st.s.val x.2.2.val) ++ buf.val.drop x.2.2.val)
  · rintro ⟨st1, b, j⟩ ⟨hlen, hj, hs, hb⟩
    simp only at hlen hj hs hb
    simp only [add_f32_loop.body]
    split
    · rename_i hlt
      obtain ⟨st2, hn, hs2⟩ := next_f32_eq st1
      rw [hn]
      simp only [bind_ok]
      have hjl : j.val < buf.length := by scalar_tac
      have hA : (List.zipWith (fun x v => x + level * v) (buf.val.take j.val)
          (noiseList_f32 st.s.val j.val)).length = j.val := by
        simp [length_noiseList_f32]; scalar_tac
      step*
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [s_post, Slice.set_length]; exact hlen
      · scalar_tac
      · rw [i2_post, hs2, hs, ← Function.iterate_succ_apply' lcgStep]
      · have hread : b.val[j.val]'(by scalar_tac) = buf.val[j.val]'(by scalar_tac) := by
          simp only [hb]
          exact getElem_append_drop _ _ _ hA (by simpa using hjl) _
        rw [s_post, Slice.set_val_eq, hb, i2_post, fl_post, noiseList_f32_succ,
          zipWith_take_succ _ _ _ _ (length_noiseList_f32 _ _) (by simpa using hjl)]
        rw [← hb, hread, hb, set_append_drop _ _ _ hA (by simpa using hjl), hs,
          ← Function.iterate_succ_apply' lcgStep]
        simp
        rfl
      · scalar_tac
    · rename_i hge
      simp only [WP.spec_ok]
      have hjn : j.val = buf.length := by scalar_tac
      rw [hjn] at hs hb
      refine ⟨hs, ?_⟩
      rw [hb, List.drop_eq_nil_of_le (by simp [Slice.length]), List.append_nil,
        List.take_of_length_le (by simp [Slice.length])]
  · simp [noiseList_f32]

/-- **`add_f32` never fails**, for any state and buffer: after it the state has taken one step
per sample, and sample `i` (`x`) is `x + level * v_i` in binary32, with `v_i` as in
`fill_f32_spec`. An empty buffer leaves the state unchanged. -/
theorem add_f32_spec (st : LcgState) (level : Float32) (buf : Slice Float32) :
    add_f32 st level buf ⦃ fun r =>
      r.1.s.val = lcgStep^[buf.length] st.s.val ∧
      r.2.val = List.zipWith (fun x v => x + level * v) buf.val
        (noiseList_f32 st.s.val buf.length) ⦄ :=
  add_f32_loop_spec st level buf

end conjure_dsp_lib.noise

end
