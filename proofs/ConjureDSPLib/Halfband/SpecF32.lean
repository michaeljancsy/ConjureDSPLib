module

public import ConjureDSPLib.Halfband.Spec
public import ConjureDSPLib.MidSide.SpecF32
public import ConjureDSPLib.Noise.Basic
public import ConjureDSPLib.Delay.Basic
public import ConjureDSPLib.FloatFacts
public import ConjureDSPLib.Complex.SpecF32

/-!
# Half-band filters in f32: what the translated Rust does

About the processing functions of `src/halfband.rs` in `f32`, as Aeneas translated them. Each
function changes the state slices `x1` and `y1`, so its result comes with their new contents. With
`cellOut_f32 a x1 y1 s = (s - y1) * a + x1` in Lean's `Float32` (IEEE binary32), and `runCells` and
`runBlock` from `Halfband/Basic.lean`, this file proves:

1. `upsample_step_f32_spec`, `downsample_step_f32_spec`, `downsample_split_step_f32_spec`: each
   never fails, for any slices, and is exactly one pass `runCells cellOut_f32`, with the paths
   started and mixed as the Rust documentation says.
2. `upsample_f32_spec`, `downsample_f32_spec`, `downsample_split_f32_spec`: the block functions
   never fail, for any slices, and are exactly `runBlock cellOut_f32` on the samples they read; the
   rest of each output is unchanged.
3. The same for the fused functions, with `cellOut_fma_f32 a x1 y1 s = a.fma (s - y1) x1`.
4. `half_mul_comm_f32`: `x * 0.5` and `0.5 * x` are the same number, so the low band of the split is
   the downsampled signal (`mixSplit_f32_fst`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.mid_side (half_f32)

namespace conjure_dsp_lib.halfband

/-- One cell in binary32: `(s - y1) * a + x1`, in that order. -/
def cellOut_f32 (a x1 y1 s : Float32) : Float32 := (s - y1) * a + x1

/-- One fused cell in binary32: `a.fma (s - y1) x1`, that is, `s - y1` rounded, then
`a·(s - y1) + x1` rounded once. -/
def cellOut_fma_f32 (a x1 y1 s : Float32) : Float32 := a.fma (s - y1) x1

/-- The downsampler's output from the two paths' results: `0.5 * (p0 + p1)`. -/
def mix_f32 (p : Float32 × Float32) : Float32 := half_f32 * (p.1 + p.2)

/-- The split's outputs from the two paths' results: `low = (p0 + p1) * 0.5`, `high = p0 - low`. -/
def mixSplit_f32 (p : Float32 × Float32) : Float32 × Float32 :=
  ((p.1 + p.2) * half_f32, p.1 - (p.1 + p.2) * half_f32)

/-- Multiplying by 0.5 on the left or on the right gives the same number. -/
theorem half_mul_comm_f32 (x : Float32) : half_f32 * x = x * half_f32 := complex.mul_comm_f32 _ _

/-- The low band of the split is the downsampler's output. -/
theorem mixSplit_f32_fst (p : Float32 × Float32) : (mixSplit_f32 p).1 = mix_f32 p :=
  (half_mul_comm_f32 _).symm

/-! ## The plain functions -/

/-- Running cell `i` never fails when the three slices have an entry `i`: it returns the cell's
output `t` and stores the input `s` in `x1[i]` and `t` in `y1[i]`. -/
theorem step_cell_f32_spec (coeffs x1 y1 : Slice Float32) (i : Std.Usize) (s : Float32)
    (ha : i.val < coeffs.val.length) (hx : i.val < x1.val.length) (hy : i.val < y1.val.length) :
    step_cell_f32 coeffs x1 y1 i s ⦃ fun r =>
      let t := cellOut_f32 coeffs.val[i.val] x1.val[i.val] y1.val[i.val] s
      r.1 = t ∧ r.2.1.val = x1.val.set i.val s ∧ r.2.2.val = y1.val.set i.val t ⦄ := by
  unfold step_cell_f32 cell_f32
  step as ⟨a, hae⟩
  step as ⟨x, hxe⟩
  step as ⟨y, hye⟩
  step as ⟨x', hx'⟩
  step as ⟨y', hy'⟩
  subst hae hxe hye
  exact ⟨rfl, by simp [hx'], by simp [hy']; rfl⟩

/-- The loop over pairs of cells, from cell `2·i`: finishing the pass from the loop's result gives
the same as finishing it from the start. -/
theorem run_cells_f32_loop_spec (coeffs x1 y1 : Slice Float32)
    (n pairs : Std.Usize) (p0 p1 : Float32)
    (hn : n.val = min (min coeffs.val.length x1.val.length) y1.val.length)
    (hp : pairs.val = n.val / 2) :
    run_cells_f32_loop coeffs x1 y1 pairs p0 p1 0#usize ⦃ fun r =>
      r.1.val.length = x1.val.length ∧ r.2.1.val.length = y1.val.length ∧
      runRest cellOut_f32 coeffs.val r.1.val r.2.1.val (2 * pairs.val) r.2.2.1 r.2.2.2 =
        runCells cellOut_f32 coeffs.val x1.val y1.val p0 p1 ⦄ := by
  unfold run_cells_f32_loop
  apply loop.spec_decr_nat (fun x => pairs.val - x.2.2.2.2.val)
    (fun x => x.1.val.length = x1.val.length ∧ x.2.1.val.length = y1.val.length ∧
      x.2.2.2.2.val ≤ pairs.val ∧
      runRest cellOut_f32 coeffs.val x.1.val x.2.1.val (2 * x.2.2.2.2.val) x.2.2.1 x.2.2.2.1 =
        runCells cellOut_f32 coeffs.val x1.val y1.val p0 p1)
  · rintro ⟨x, y, p, q, j⟩ ⟨hlx, hly, hj, hinv⟩
    simp only at hlx hly hj hinv
    simp only [run_cells_f32_loop.body]
    split
    · rename_i hlt
      have hlt' : j.val < pairs.val := by scalar_tac
      step as ⟨k, hk⟩
      obtain ⟨⟨t, x', y'⟩, h1, h1t, h1x, h1y⟩ := delay.exists_ok_of_spec
        (step_cell_f32_spec coeffs x y k p (by omega) (by omega) (by omega))
      simp only at h1t h1x h1y
      rw [h1, bind_ok]
      step as ⟨k2, hk2⟩
      obtain ⟨⟨t', x'', y''⟩, h2, h2t, h2x, h2y⟩ := delay.exists_ok_of_spec
        (step_cell_f32_spec coeffs x' y' k2 q (by omega) (by rw [h1x, List.length_set]; omega)
          (by rw [h1y, List.length_set]; omega))
      simp only at h2t h2x h2y
      rw [h2, bind_ok]
      step as ⟨j', hj'⟩
      refine ⟨by simp [h2x, h1x, hlx], by simp [h2y, h1y, hly], by omega, ?_, by omega⟩
      rw [← hinv]
      conv_rhs =>
        rw [runRest_step _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]
        dsimp only
        rw [runRest_step _ _ _ _ _ _ _ (by omega) (by rw [List.length_set]; omega)
          (by rw [List.length_set]; omega)]
      have e2 : k2.val = 2 * j.val + 1 := by omega
      have ek : k.val = 2 * j.val := by omega
      have ej : 2 * j'.val = 2 * j.val + 1 + 1 := by omega
      simp only [h2x, h2y, h2t, h1x, h1y, h1t, ek, e2, ej]
    · simp only [WP.spec_ok]
      have hjn : j.val = pairs.val := by scalar_tac
      exact ⟨hlx, hly, by rw [← hjn]; exact hinv⟩
  · exact ⟨rfl, rfl, by simp, by simp [runRest_zero]⟩

/-- **The pass over the cells** never fails, for any slices, and is exactly
`runCells cellOut_f32`: the two paths' results and the new state. -/
theorem run_cells_f32_spec (coeffs x1 y1 : Slice Float32) (p0 p1 : Float32) :
    run_cells_f32 coeffs x1 y1 p0 p1 ⦃ fun r =>
      (r.1, (r.2.1.val, r.2.2.val)) =
        runCells cellOut_f32 coeffs.val x1.val y1.val p0 p1 ⦄ := by
  unfold run_cells_f32
  dsimp only
  obtain ⟨n, hn, hnv⟩ := delay.exists_ok_of_spec
    (cell_count_eq (Slice.len coeffs) (Slice.len x1) (Slice.len y1))
  simp only [Slice.len_val, Slice.length] at hnv
  rw [hn, bind_ok]
  step as ⟨pairs, hpairs⟩
  obtain ⟨⟨x, y, p, q⟩, hl, hlx, hly, hr⟩ := delay.exists_ok_of_spec
    (run_cells_f32_loop_spec coeffs x1 y1 n pairs p0 p1 hnv hpairs)
  simp only at hlx hly hr
  rw [hl, bind_ok]
  step as ⟨m, hm⟩
  split
  · rename_i h1
    have h1' : n.val % 2 = 1 := by rw [← hm, h1]; rfl
    step as ⟨k, hk⟩
    obtain ⟨⟨t, x', y'⟩, h2, h2t, h2x, h2y⟩ := delay.exists_ok_of_spec
      (step_cell_f32_spec coeffs x y k p (by omega) (by omega) (by omega))
    simp only at h2t h2x h2y
    rw [h2, bind_ok]
    refine (WP.spec_ok _).mpr ?_
    dsimp only
    have ek : k.val = 2 * pairs.val := by omega
    rw [← hr, runRest_step _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]
    dsimp only
    rw [runRest_end _ _ _ _ _ _ _ (by simp only [List.length_set]; omega)]
    simp only [h2t, h2x, h2y, ek]
  · rename_i h1
    have h1' : n.val % 2 = 0 := by
      have : n.val % 2 ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [hm, h]; rfl))
      omega
    simp only [WP.spec_ok]
    rw [← hr, runRest_end _ _ _ _ _ _ _ (by omega)]

/-- **One upsampler step** never fails, for any slices, and is exactly one pass
`runCells cellOut_f32` with both paths started from `u`: the outputs are the first path's result,
then the second's. -/
theorem upsample_step_f32_spec (coeffs x1 y1 : Slice Float32) (u : Float32) :
    upsample_step_f32 coeffs x1 y1 u ⦃ fun r =>
      (r.1, (r.2.1.val, r.2.2.val)) =
        runCells cellOut_f32 coeffs.val x1.val y1.val u u ⦄ := by
  unfold upsample_step_f32
  exact run_cells_f32_spec coeffs x1 y1 u u

/-- **One downsampler step** never fails, for any slices: with one pass `runCells cellOut_f32`, the
first path started from `u1` and the second from `u0`, the output is `0.5 * (p0 + p1)`. -/
theorem downsample_step_f32_spec (coeffs x1 y1 : Slice Float32) (u0 u1 : Float32) :
    downsample_step_f32 coeffs x1 y1 u0 u1 ⦃ fun r =>
      let c := runCells cellOut_f32 coeffs.val x1.val y1.val u1 u0
      r.1 = mix_f32 c.1 ∧ (r.2.1.val, r.2.2.val) = c.2 ⦄ := by
  unfold downsample_step_f32
  obtain ⟨⟨⟨p, q⟩, x, y⟩, h, hr⟩ := delay.exists_ok_of_spec
    (run_cells_f32_spec coeffs x1 y1 u1 u0)
  rw [h, bind_ok]
  dsimp only
  simp only [← hr]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **One splitting step** never fails, for any slices: with the pass of `downsample_step_f32`,
`low = (p0 + p1) * 0.5` and `high = p0 - low`. -/
theorem downsample_split_step_f32_spec (coeffs x1 y1 : Slice Float32) (u0 u1 : Float32) :
    downsample_split_step_f32 coeffs x1 y1 u0 u1 ⦃ fun r =>
      let c := runCells cellOut_f32 coeffs.val x1.val y1.val u1 u0
      r.1 = mixSplit_f32 c.1 ∧ (r.2.1.val, r.2.2.val) = c.2 ⦄ := by
  unfold downsample_split_step_f32
  obtain ⟨⟨⟨p, q⟩, x, y⟩, h, hr⟩ := delay.exists_ok_of_spec
    (run_cells_f32_spec coeffs x1 y1 u1 u0)
  rw [h, bind_ok]
  dsimp only
  simp only [← hr]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- The upsampling loop, from `0`, over the first `n` input samples. -/
theorem upsample_f32_loop_spec (coeffs x1 y1 input output : Slice Float32) (n : Std.Usize)
    (hn : n.val ≤ input.val.length) (hn2 : 2 * n.val ≤ output.val.length) :
    upsample_f32_loop coeffs x1 y1 input output n 0#usize ⦃ fun r =>
      let b := runBlock cellOut_f32 coeffs.val x1.val y1.val
        ((input.val.take n.val).map fun u => (u, u))
      (r.1.val, r.2.1.val) = b.2 ∧
        r.2.2.val = interleave b.1 ++ output.val.drop (2 * n.val) ⦄ := by
  unfold upsample_f32_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ n.val ∧ x.2.2.1.val.length = output.val.length ∧
      let b := runBlock cellOut_f32 coeffs.val x1.val y1.val
        ((input.val.take x.2.2.2.val).map fun u => (u, u))
      (x.1.val, x.2.1.val) = b.2 ∧
        x.2.2.1.val = interleave b.1 ++ output.val.drop (2 * x.2.2.2.val))
  · rintro ⟨x, y, o, j⟩ ⟨hj, hlo, hst, ho⟩
    simp only at hj hlo hst ho
    simp only [upsample_f32_loop.body]
    split
    · rename_i hlt
      have hlt' : j.val < n.val := by scalar_tac
      step as ⟨u, hu⟩
      obtain ⟨⟨⟨a, b⟩, x', y'⟩, h, hr⟩ := delay.exists_ok_of_spec
        (upsample_step_f32_spec coeffs x y u)
      rw [h, bind_ok]
      step as ⟨k, hk⟩
      step as ⟨o1, ho1⟩
      step as ⟨k2, hk2⟩
      step as ⟨o2, ho2⟩
      step as ⟨j', hj'⟩
      have hb := runBlock_concat cellOut_f32 coeffs.val
        ((input.val.take j.val).map fun u => (u, u)) (u, u) x1.val y1.val
      have ht : ((input.val.take j'.val).map fun u => (u, u)) =
          ((input.val.take j.val).map fun u => (u, u)) ++ [(u, u)] := by
        rw [hj', List.take_add_one, List.map_append, hu]
        simp [show j.val < input.val.length by omega]
      have hlb := length_runBlock cellOut_f32 coeffs.val
        ((input.val.take j.val).map fun u => (u, u)) x1.val y1.val
      rw [List.length_map, List.length_take, min_eq_left (by omega)] at hlb
      dsimp only at hb
      rw [← hst] at hb
      simp only [← hr] at hb
      refine ⟨by omega, by simp [ho2, ho1, hlo], ?_, ?_, by omega⟩
      · rw [ht, hb]
      · rw [ht, hb, ho2, Slice.set_val_eq, ho1, Slice.set_val_eq, ho, interleave_append,
          show k.val = 2 * j.val by omega, show k2.val = 2 * j.val + 1 by omega,
          show 2 * j'.val = 2 * j.val + 1 + 1 by omega,
          noise.set_append_drop _ _ _ (by rw [length_interleave, hlb]) (by omega)]
        rw [show interleave (runBlock cellOut_f32 coeffs.val x1.val y1.val
              ((input.val.take j.val).map fun u => (u, u))).1 ++
              a :: output.val.drop (2 * j.val + 1) =
            (interleave (runBlock cellOut_f32 coeffs.val x1.val y1.val
              ((input.val.take j.val).map fun u => (u, u))).1 ++ [a]) ++
              output.val.drop (2 * j.val + 1) by simp,
          noise.set_append_drop _ _ _ (by rw [List.length_append, length_interleave, hlb]; rfl)
            (by omega)]
        simp [interleave]
    · simp only [WP.spec_ok]
      have hjn : j.val = n.val := by scalar_tac
      rw [hjn] at hst ho
      exact ⟨hst, ho⟩
  · exact ⟨by simp, rfl, by simp [runBlock], by simp [runBlock, interleave]⟩

/-- **The upsampler** never fails, for any slices. With `n = min(input.len(), output.len() / 2)`, it
is exactly `runBlock cellOut_f32` on the first `n` input samples, each sent to both paths: the first
`2·n` output samples are the pairs of path results in order, the rest of `output` is unchanged, and
the state slices hold the final state. -/
theorem upsample_f32_spec (coeffs x1 y1 input output : Slice Float32) :
    upsample_f32 coeffs x1 y1 input output ⦃ fun r =>
      let n := min input.val.length (output.val.length / 2)
      let b := runBlock cellOut_f32 coeffs.val x1.val y1.val
        ((input.val.take n).map fun u => (u, u))
      (r.1.val, r.2.1.val) = b.2 ∧
        r.2.2.val = interleave b.1 ++ output.val.drop (2 * n) ⦄ := by
  unfold upsample_f32
  dsimp only
  step as ⟨half, hh⟩
  have key : ∀ n : Std.Usize, n.val = min input.val.length (output.val.length / 2) →
      upsample_f32_loop coeffs x1 y1 input output n 0#usize ⦃ fun r =>
        let n := min input.val.length (output.val.length / 2)
        let b := runBlock cellOut_f32 coeffs.val x1.val y1.val
          ((input.val.take n).map fun u => (u, u))
        (r.1.val, r.2.1.val) = b.2 ∧
          r.2.2.val = interleave b.1 ++ output.val.drop (2 * n) ⦄ := by
    intro n hn
    rw [← hn]
    exact upsample_f32_loop_spec coeffs x1 y1 input output n (by omega) (by omega)
  split <;> simp only [bind_ok] <;> apply key <;> scalar_tac

/-- The downsampling loop, from `0`, over the first `n` pairs of input samples. -/
theorem downsample_f32_loop_spec (coeffs x1 y1 input output : Slice Float32) (n : Std.Usize)
    (hn : n.val ≤ input.val.length / 2) (hn2 : n.val ≤ output.val.length) :
    downsample_f32_loop coeffs x1 y1 input output n 0#usize ⦃ fun r =>
      let b := runBlock cellOut_f32 coeffs.val x1.val y1.val
        (((pairs input.val).take n.val).map fun u => (u.2, u.1))
      (r.1.val, r.2.1.val) = b.2 ∧
        r.2.2.val = b.1.map mix_f32 ++ output.val.drop n.val ⦄ := by
  unfold downsample_f32_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ n.val ∧ x.2.2.1.val.length = output.val.length ∧
      let b := runBlock cellOut_f32 coeffs.val x1.val y1.val
        (((pairs input.val).take x.2.2.2.val).map fun u => (u.2, u.1))
      (x.1.val, x.2.1.val) = b.2 ∧
        x.2.2.1.val = b.1.map mix_f32 ++ output.val.drop x.2.2.2.val)
  · rintro ⟨x, y, o, j⟩ ⟨hj, hlo, hst, ho⟩
    simp only at hj hlo hst ho
    simp only [downsample_f32_loop.body]
    split
    · rename_i hlt
      have hlt' : j.val < n.val := by scalar_tac
      step as ⟨k0, hk0⟩
      step as ⟨u0, hu0⟩
      step as ⟨k1, hk1⟩
      step as ⟨u1, hu1⟩
      obtain ⟨⟨v, x', y'⟩, h, hv, hr⟩ := delay.exists_ok_of_spec
        (downsample_step_f32_spec coeffs x y u0 u1)
      simp only at hv hr
      rw [h, bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨j', hj'⟩
      have hb := runBlock_concat cellOut_f32 coeffs.val
        (((pairs input.val).take j.val).map fun u => (u.2, u.1)) (u1, u0) x1.val y1.val
      have ht := take_pairs_succ input.val j.val (by omega) u0 u1
        (by rw [hu0]; simp only [hk0]) (by rw [hu1]; simp only [hk1, hk0])
      rw [← hj'] at ht
      have hlb := length_runBlock cellOut_f32 coeffs.val
        (((pairs input.val).take j.val).map fun u => (u.2, u.1)) x1.val y1.val
      rw [List.length_map, List.length_take, length_pairs, min_eq_left (by omega)] at hlb
      dsimp only at hb
      rw [← hst] at hb
      refine ⟨by omega, by simp [ho1, hlo], ?_, ?_, by omega⟩
      · rw [ht, hb]; exact hr
      · rw [ht, hb, ho1, Slice.set_val_eq, ho, hj',
          noise.set_append_drop _ _ _ (by rw [List.length_map, hlb]) (by omega), hv]
        simp
    · simp only [WP.spec_ok]
      have hjn : j.val = n.val := by scalar_tac
      rw [hjn] at hst ho
      exact ⟨hst, ho⟩
  · exact ⟨by simp, rfl, by simp [runBlock], by simp [runBlock]⟩

/-- **The downsampler** never fails, for any slices. With `n = min(input.len() / 2, output.len())`,
it is exactly `runBlock cellOut_f32` on the first `n` pairs of input samples, the first path started
from the second sample of each pair and the second path from the first: the first `n` output samples
are `0.5 * (p0 + p1)`, the rest of `output` is unchanged, and the state slices hold the final
state. -/
theorem downsample_f32_spec (coeffs x1 y1 input output : Slice Float32) :
    downsample_f32 coeffs x1 y1 input output ⦃ fun r =>
      let n := min (input.val.length / 2) output.val.length
      let b := runBlock cellOut_f32 coeffs.val x1.val y1.val
        (((pairs input.val).take n).map fun u => (u.2, u.1))
      (r.1.val, r.2.1.val) = b.2 ∧ r.2.2.val = b.1.map mix_f32 ++ output.val.drop n ⦄ := by
  unfold downsample_f32
  dsimp only
  step as ⟨half, hh⟩
  have key : ∀ n : Std.Usize, n.val = min (input.val.length / 2) output.val.length →
      downsample_f32_loop coeffs x1 y1 input output n 0#usize ⦃ fun r =>
        let n := min (input.val.length / 2) output.val.length
        let b := runBlock cellOut_f32 coeffs.val x1.val y1.val
          (((pairs input.val).take n).map fun u => (u.2, u.1))
        (r.1.val, r.2.1.val) = b.2 ∧ r.2.2.val = b.1.map mix_f32 ++ output.val.drop n ⦄ := by
    intro n hn
    rw [← hn]
    exact downsample_f32_loop_spec coeffs x1 y1 input output n (by omega) (by omega)
  split <;> simp only [bind_ok] <;> apply key <;> scalar_tac

/-- The splitting loop, from `0`, over the first `n` pairs of input samples. -/
theorem downsample_split_f32_loop_spec (coeffs x1 y1 input low high : Slice Float32)
    (n : Std.Usize)
    (hn : n.val ≤ input.val.length / 2) (hl : n.val ≤ low.val.length)
    (hh : n.val ≤ high.val.length) :
    downsample_split_f32_loop coeffs x1 y1 input low high n 0#usize ⦃ fun r =>
      let b := runBlock cellOut_f32 coeffs.val x1.val y1.val
        (((pairs input.val).take n.val).map fun u => (u.2, u.1))
      (r.1.val, r.2.1.val) = b.2 ∧
        r.2.2.1.val = b.1.map (fun p => (mixSplit_f32 p).1) ++ low.val.drop n.val ∧
        r.2.2.2.val = b.1.map (fun p => (mixSplit_f32 p).2) ++ high.val.drop n.val ⦄ := by
  unfold downsample_split_f32_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.2.2.2.val)
    (fun x => x.2.2.2.2.val ≤ n.val ∧ x.2.2.1.val.length = low.val.length ∧
      x.2.2.2.1.val.length = high.val.length ∧
      let b := runBlock cellOut_f32 coeffs.val x1.val y1.val
        (((pairs input.val).take x.2.2.2.2.val).map fun u => (u.2, u.1))
      (x.1.val, x.2.1.val) = b.2 ∧
        x.2.2.1.val = b.1.map (fun p => (mixSplit_f32 p).1) ++ low.val.drop x.2.2.2.2.val ∧
        x.2.2.2.1.val = b.1.map (fun p => (mixSplit_f32 p).2) ++ high.val.drop x.2.2.2.2.val)
  · rintro ⟨x, y, o, g, j⟩ ⟨hj, hlo, hlg, hst, ho, hg⟩
    simp only at hj hlo hlg hst ho hg
    simp only [downsample_split_f32_loop.body]
    split
    · rename_i hlt
      have hlt' : j.val < n.val := by scalar_tac
      step as ⟨k0, hk0⟩
      step as ⟨u0, hu0⟩
      step as ⟨k1, hk1⟩
      step as ⟨u1, hu1⟩
      obtain ⟨⟨⟨v, w⟩, x', y'⟩, h, hv, hr⟩ := delay.exists_ok_of_spec
        (downsample_split_step_f32_spec coeffs x y u0 u1)
      simp only at hv hr
      rw [h, bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨g1, hg1⟩
      step as ⟨j', hj'⟩
      have hb := runBlock_concat cellOut_f32 coeffs.val
        (((pairs input.val).take j.val).map fun u => (u.2, u.1)) (u1, u0) x1.val y1.val
      have ht := take_pairs_succ input.val j.val (by omega) u0 u1
        (by rw [hu0]; simp only [hk0]) (by rw [hu1]; simp only [hk1, hk0])
      rw [← hj'] at ht
      have hlb := length_runBlock cellOut_f32 coeffs.val
        (((pairs input.val).take j.val).map fun u => (u.2, u.1)) x1.val y1.val
      rw [List.length_map, List.length_take, length_pairs, min_eq_left (by omega)] at hlb
      dsimp only at hb
      rw [← hst] at hb
      refine ⟨by omega, by simp [ho1, hlo], by simp [hg1, hlg], ?_, ?_, ?_, by omega⟩
      · rw [ht, hb]; exact hr
      · rw [ht, hb, ho1, Slice.set_val_eq, ho, hj',
          noise.set_append_drop _ _ _ (by rw [List.length_map, hlb]) (by omega)]
        simp [← hv]
      · rw [ht, hb, hg1, Slice.set_val_eq, hg, hj',
          noise.set_append_drop _ _ _ (by rw [List.length_map, hlb]) (by omega)]
        simp [← hv]
    · simp only [WP.spec_ok]
      have hjn : j.val = n.val := by scalar_tac
      rw [hjn] at hst ho hg
      exact ⟨hst, ho, hg⟩
  · exact ⟨by simp, rfl, rfl, by simp [runBlock], by simp [runBlock], by simp [runBlock]⟩

/-- **The splitting downsampler** never fails, for any slices. With
`n = min(input.len() / 2, low.len(), high.len())`, it is exactly `runBlock cellOut_f32` on the first
`n` pairs of input samples, as in `downsample_f32_spec`: the first `n` entries of `low` and `high`
are `mixSplit_f32` of the path results, the rest are unchanged, and the state slices hold the final
state. -/
theorem downsample_split_f32_spec (coeffs x1 y1 input low high : Slice Float32) :
    downsample_split_f32 coeffs x1 y1 input low high ⦃ fun r =>
      let n := min (min (input.val.length / 2) low.val.length) high.val.length
      let b := runBlock cellOut_f32 coeffs.val x1.val y1.val
        (((pairs input.val).take n).map fun u => (u.2, u.1))
      (r.1.val, r.2.1.val) = b.2 ∧
        r.2.2.1.val = b.1.map (fun p => (mixSplit_f32 p).1) ++ low.val.drop n ∧
        r.2.2.2.val = b.1.map (fun p => (mixSplit_f32 p).2) ++ high.val.drop n ⦄ := by
  unfold downsample_split_f32
  dsimp only
  step as ⟨half, hh⟩
  obtain ⟨n, hn, hnv⟩ := delay.exists_ok_of_spec
    (cell_count_eq half (Slice.len low) (Slice.len high))
  simp only [Slice.len_val, Slice.length, hh] at hnv
  rw [hn, bind_ok, ← hnv]
  exact downsample_split_f32_loop_spec coeffs x1 y1 input low high n (by omega) (by omega)
    (by omega)

/-! ## The fused functions -/

/-- Running cell `i` never fails when the three slices have an entry `i`: it returns the cell's
output `t` and stores the input `s` in `x1[i]` and `t` in `y1[i]`. -/
theorem step_cell_fma_f32_spec (coeffs x1 y1 : Slice Float32) (i : Std.Usize) (s : Float32)
    (ha : i.val < coeffs.val.length) (hx : i.val < x1.val.length) (hy : i.val < y1.val.length) :
    step_cell_fma_f32 coeffs x1 y1 i s ⦃ fun r =>
      let t := cellOut_fma_f32 coeffs.val[i.val] x1.val[i.val] y1.val[i.val] s
      r.1 = t ∧ r.2.1.val = x1.val.set i.val s ∧ r.2.2.val = y1.val.set i.val t ⦄ := by
  unfold step_cell_fma_f32 cell_fma_f32
  step as ⟨a, hae⟩
  step as ⟨x, hxe⟩
  step as ⟨y, hye⟩
  step as ⟨x', hx'⟩
  step as ⟨y', hy'⟩
  subst hae hxe hye
  exact ⟨rfl, by simp [hx'], by simp [hy']; rfl⟩

/-- The loop over pairs of cells, from cell `2·i`: finishing the pass from the loop's result gives
the same as finishing it from the start. -/
theorem run_cells_fma_f32_loop_spec (coeffs x1 y1 : Slice Float32)
    (n pairs : Std.Usize) (p0 p1 : Float32)
    (hn : n.val = min (min coeffs.val.length x1.val.length) y1.val.length)
    (hp : pairs.val = n.val / 2) :
    run_cells_fma_f32_loop coeffs x1 y1 pairs p0 p1 0#usize ⦃ fun r =>
      r.1.val.length = x1.val.length ∧ r.2.1.val.length = y1.val.length ∧
      runRest cellOut_fma_f32 coeffs.val r.1.val r.2.1.val (2 * pairs.val) r.2.2.1 r.2.2.2 =
        runCells cellOut_fma_f32 coeffs.val x1.val y1.val p0 p1 ⦄ := by
  unfold run_cells_fma_f32_loop
  apply loop.spec_decr_nat (fun x => pairs.val - x.2.2.2.2.val)
    (fun x => x.1.val.length = x1.val.length ∧ x.2.1.val.length = y1.val.length ∧
      x.2.2.2.2.val ≤ pairs.val ∧
      runRest cellOut_fma_f32 coeffs.val x.1.val x.2.1.val (2 * x.2.2.2.2.val) x.2.2.1 x.2.2.2.1 =
        runCells cellOut_fma_f32 coeffs.val x1.val y1.val p0 p1)
  · rintro ⟨x, y, p, q, j⟩ ⟨hlx, hly, hj, hinv⟩
    simp only at hlx hly hj hinv
    simp only [run_cells_fma_f32_loop.body]
    split
    · rename_i hlt
      have hlt' : j.val < pairs.val := by scalar_tac
      step as ⟨k, hk⟩
      obtain ⟨⟨t, x', y'⟩, h1, h1t, h1x, h1y⟩ := delay.exists_ok_of_spec
        (step_cell_fma_f32_spec coeffs x y k p (by omega) (by omega) (by omega))
      simp only at h1t h1x h1y
      rw [h1, bind_ok]
      step as ⟨k2, hk2⟩
      obtain ⟨⟨t', x'', y''⟩, h2, h2t, h2x, h2y⟩ := delay.exists_ok_of_spec
        (step_cell_fma_f32_spec coeffs x' y' k2 q (by omega) (by rw [h1x, List.length_set]; omega)
          (by rw [h1y, List.length_set]; omega))
      simp only at h2t h2x h2y
      rw [h2, bind_ok]
      step as ⟨j', hj'⟩
      refine ⟨by simp [h2x, h1x, hlx], by simp [h2y, h1y, hly], by omega, ?_, by omega⟩
      rw [← hinv]
      conv_rhs =>
        rw [runRest_step _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]
        dsimp only
        rw [runRest_step _ _ _ _ _ _ _ (by omega) (by rw [List.length_set]; omega)
          (by rw [List.length_set]; omega)]
      have e2 : k2.val = 2 * j.val + 1 := by omega
      have ek : k.val = 2 * j.val := by omega
      have ej : 2 * j'.val = 2 * j.val + 1 + 1 := by omega
      simp only [h2x, h2y, h2t, h1x, h1y, h1t, ek, e2, ej]
    · simp only [WP.spec_ok]
      have hjn : j.val = pairs.val := by scalar_tac
      exact ⟨hlx, hly, by rw [← hjn]; exact hinv⟩
  · exact ⟨rfl, rfl, by simp, by simp [runRest_zero]⟩

/-- **The pass over the cells** never fails, for any slices, and is exactly
`runCells cellOut_fma_f32`: the two paths' results and the new state. -/
theorem run_cells_fma_f32_spec (coeffs x1 y1 : Slice Float32) (p0 p1 : Float32) :
    run_cells_fma_f32 coeffs x1 y1 p0 p1 ⦃ fun r =>
      (r.1, (r.2.1.val, r.2.2.val)) =
        runCells cellOut_fma_f32 coeffs.val x1.val y1.val p0 p1 ⦄ := by
  unfold run_cells_fma_f32
  dsimp only
  obtain ⟨n, hn, hnv⟩ := delay.exists_ok_of_spec
    (cell_count_eq (Slice.len coeffs) (Slice.len x1) (Slice.len y1))
  simp only [Slice.len_val, Slice.length] at hnv
  rw [hn, bind_ok]
  step as ⟨pairs, hpairs⟩
  obtain ⟨⟨x, y, p, q⟩, hl, hlx, hly, hr⟩ := delay.exists_ok_of_spec
    (run_cells_fma_f32_loop_spec coeffs x1 y1 n pairs p0 p1 hnv hpairs)
  simp only at hlx hly hr
  rw [hl, bind_ok]
  step as ⟨m, hm⟩
  split
  · rename_i h1
    have h1' : n.val % 2 = 1 := by rw [← hm, h1]; rfl
    step as ⟨k, hk⟩
    obtain ⟨⟨t, x', y'⟩, h2, h2t, h2x, h2y⟩ := delay.exists_ok_of_spec
      (step_cell_fma_f32_spec coeffs x y k p (by omega) (by omega) (by omega))
    simp only at h2t h2x h2y
    rw [h2, bind_ok]
    refine (WP.spec_ok _).mpr ?_
    dsimp only
    have ek : k.val = 2 * pairs.val := by omega
    rw [← hr, runRest_step _ _ _ _ _ _ _ (by omega) (by omega) (by omega)]
    dsimp only
    rw [runRest_end _ _ _ _ _ _ _ (by simp only [List.length_set]; omega)]
    simp only [h2t, h2x, h2y, ek]
  · rename_i h1
    have h1' : n.val % 2 = 0 := by
      have : n.val % 2 ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [hm, h]; rfl))
      omega
    simp only [WP.spec_ok]
    rw [← hr, runRest_end _ _ _ _ _ _ _ (by omega)]

/-- **One upsampler step** never fails, for any slices, and is exactly one pass `runCells
cellOut_fma_f32` with both paths started from `u`: the outputs are the first path's result, then the
second's. -/
theorem upsample_step_fma_f32_spec (coeffs x1 y1 : Slice Float32) (u : Float32) :
    upsample_step_fma_f32 coeffs x1 y1 u ⦃ fun r =>
      (r.1, (r.2.1.val, r.2.2.val)) =
        runCells cellOut_fma_f32 coeffs.val x1.val y1.val u u ⦄ := by
  unfold upsample_step_fma_f32
  exact run_cells_fma_f32_spec coeffs x1 y1 u u

/-- **One downsampler step** never fails, for any slices: with one pass `runCells cellOut_fma_f32`,
the first path started from `u1` and the second from `u0`, the output is `0.5 * (p0 + p1)`. -/
theorem downsample_step_fma_f32_spec (coeffs x1 y1 : Slice Float32) (u0 u1 : Float32) :
    downsample_step_fma_f32 coeffs x1 y1 u0 u1 ⦃ fun r =>
      let c := runCells cellOut_fma_f32 coeffs.val x1.val y1.val u1 u0
      r.1 = mix_f32 c.1 ∧ (r.2.1.val, r.2.2.val) = c.2 ⦄ := by
  unfold downsample_step_fma_f32
  obtain ⟨⟨⟨p, q⟩, x, y⟩, h, hr⟩ := delay.exists_ok_of_spec
    (run_cells_fma_f32_spec coeffs x1 y1 u1 u0)
  rw [h, bind_ok]
  dsimp only
  simp only [← hr]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- **One splitting step** never fails, for any slices: with the pass of `downsample_step_fma_f32`,
`low = (p0 + p1) * 0.5` and `high = p0 - low`. -/
theorem downsample_split_step_fma_f32_spec (coeffs x1 y1 : Slice Float32) (u0 u1 : Float32) :
    downsample_split_step_fma_f32 coeffs x1 y1 u0 u1 ⦃ fun r =>
      let c := runCells cellOut_fma_f32 coeffs.val x1.val y1.val u1 u0
      r.1 = mixSplit_f32 c.1 ∧ (r.2.1.val, r.2.2.val) = c.2 ⦄ := by
  unfold downsample_split_step_fma_f32
  obtain ⟨⟨⟨p, q⟩, x, y⟩, h, hr⟩ := delay.exists_ok_of_spec
    (run_cells_fma_f32_spec coeffs x1 y1 u1 u0)
  rw [h, bind_ok]
  dsimp only
  simp only [← hr]
  exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

/-- The upsampling loop, from `0`, over the first `n` input samples. -/
theorem upsample_fma_f32_loop_spec (coeffs x1 y1 input output : Slice Float32) (n : Std.Usize)
    (hn : n.val ≤ input.val.length) (hn2 : 2 * n.val ≤ output.val.length) :
    upsample_fma_f32_loop coeffs x1 y1 input output n 0#usize ⦃ fun r =>
      let b := runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
        ((input.val.take n.val).map fun u => (u, u))
      (r.1.val, r.2.1.val) = b.2 ∧
        r.2.2.val = interleave b.1 ++ output.val.drop (2 * n.val) ⦄ := by
  unfold upsample_fma_f32_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ n.val ∧ x.2.2.1.val.length = output.val.length ∧
      let b := runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
        ((input.val.take x.2.2.2.val).map fun u => (u, u))
      (x.1.val, x.2.1.val) = b.2 ∧
        x.2.2.1.val = interleave b.1 ++ output.val.drop (2 * x.2.2.2.val))
  · rintro ⟨x, y, o, j⟩ ⟨hj, hlo, hst, ho⟩
    simp only at hj hlo hst ho
    simp only [upsample_fma_f32_loop.body]
    split
    · rename_i hlt
      have hlt' : j.val < n.val := by scalar_tac
      step as ⟨u, hu⟩
      obtain ⟨⟨⟨a, b⟩, x', y'⟩, h, hr⟩ := delay.exists_ok_of_spec
        (upsample_step_fma_f32_spec coeffs x y u)
      rw [h, bind_ok]
      step as ⟨k, hk⟩
      step as ⟨o1, ho1⟩
      step as ⟨k2, hk2⟩
      step as ⟨o2, ho2⟩
      step as ⟨j', hj'⟩
      have hb := runBlock_concat cellOut_fma_f32 coeffs.val
        ((input.val.take j.val).map fun u => (u, u)) (u, u) x1.val y1.val
      have ht : ((input.val.take j'.val).map fun u => (u, u)) =
          ((input.val.take j.val).map fun u => (u, u)) ++ [(u, u)] := by
        rw [hj', List.take_add_one, List.map_append, hu]
        simp [show j.val < input.val.length by omega]
      have hlb := length_runBlock cellOut_fma_f32 coeffs.val
        ((input.val.take j.val).map fun u => (u, u)) x1.val y1.val
      rw [List.length_map, List.length_take, min_eq_left (by omega)] at hlb
      dsimp only at hb
      rw [← hst] at hb
      simp only [← hr] at hb
      refine ⟨by omega, by simp [ho2, ho1, hlo], ?_, ?_, by omega⟩
      · rw [ht, hb]
      · rw [ht, hb, ho2, Slice.set_val_eq, ho1, Slice.set_val_eq, ho, interleave_append,
          show k.val = 2 * j.val by omega, show k2.val = 2 * j.val + 1 by omega,
          show 2 * j'.val = 2 * j.val + 1 + 1 by omega,
          noise.set_append_drop _ _ _ (by rw [length_interleave, hlb]) (by omega)]
        rw [show interleave (runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
              ((input.val.take j.val).map fun u => (u, u))).1 ++
              a :: output.val.drop (2 * j.val + 1) =
            (interleave (runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
              ((input.val.take j.val).map fun u => (u, u))).1 ++ [a]) ++
              output.val.drop (2 * j.val + 1) by simp,
          noise.set_append_drop _ _ _ (by rw [List.length_append, length_interleave, hlb]; rfl)
            (by omega)]
        simp [interleave]
    · simp only [WP.spec_ok]
      have hjn : j.val = n.val := by scalar_tac
      rw [hjn] at hst ho
      exact ⟨hst, ho⟩
  · exact ⟨by simp, rfl, by simp [runBlock], by simp [runBlock, interleave]⟩

/-- **The upsampler** never fails, for any slices. With `n = min(input.len(), output.len() / 2)`, it
is exactly `runBlock cellOut_fma_f32` on the first `n` input samples, each sent to both paths: the
first `2·n` output samples are the pairs of path results in order, the rest of `output` is
unchanged, and the state slices hold the final state. -/
theorem upsample_fma_f32_spec (coeffs x1 y1 input output : Slice Float32) :
    upsample_fma_f32 coeffs x1 y1 input output ⦃ fun r =>
      let n := min input.val.length (output.val.length / 2)
      let b := runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
        ((input.val.take n).map fun u => (u, u))
      (r.1.val, r.2.1.val) = b.2 ∧
        r.2.2.val = interleave b.1 ++ output.val.drop (2 * n) ⦄ := by
  unfold upsample_fma_f32
  dsimp only
  step as ⟨half, hh⟩
  have key : ∀ n : Std.Usize, n.val = min input.val.length (output.val.length / 2) →
      upsample_fma_f32_loop coeffs x1 y1 input output n 0#usize ⦃ fun r =>
        let n := min input.val.length (output.val.length / 2)
        let b := runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
          ((input.val.take n).map fun u => (u, u))
        (r.1.val, r.2.1.val) = b.2 ∧
          r.2.2.val = interleave b.1 ++ output.val.drop (2 * n) ⦄ := by
    intro n hn
    rw [← hn]
    exact upsample_fma_f32_loop_spec coeffs x1 y1 input output n (by omega) (by omega)
  split <;> simp only [bind_ok] <;> apply key <;> scalar_tac

/-- The downsampling loop, from `0`, over the first `n` pairs of input samples. -/
theorem downsample_fma_f32_loop_spec (coeffs x1 y1 input output : Slice Float32) (n : Std.Usize)
    (hn : n.val ≤ input.val.length / 2) (hn2 : n.val ≤ output.val.length) :
    downsample_fma_f32_loop coeffs x1 y1 input output n 0#usize ⦃ fun r =>
      let b := runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
        (((pairs input.val).take n.val).map fun u => (u.2, u.1))
      (r.1.val, r.2.1.val) = b.2 ∧
        r.2.2.val = b.1.map mix_f32 ++ output.val.drop n.val ⦄ := by
  unfold downsample_fma_f32_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ n.val ∧ x.2.2.1.val.length = output.val.length ∧
      let b := runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
        (((pairs input.val).take x.2.2.2.val).map fun u => (u.2, u.1))
      (x.1.val, x.2.1.val) = b.2 ∧
        x.2.2.1.val = b.1.map mix_f32 ++ output.val.drop x.2.2.2.val)
  · rintro ⟨x, y, o, j⟩ ⟨hj, hlo, hst, ho⟩
    simp only at hj hlo hst ho
    simp only [downsample_fma_f32_loop.body]
    split
    · rename_i hlt
      have hlt' : j.val < n.val := by scalar_tac
      step as ⟨k0, hk0⟩
      step as ⟨u0, hu0⟩
      step as ⟨k1, hk1⟩
      step as ⟨u1, hu1⟩
      obtain ⟨⟨v, x', y'⟩, h, hv, hr⟩ := delay.exists_ok_of_spec
        (downsample_step_fma_f32_spec coeffs x y u0 u1)
      simp only at hv hr
      rw [h, bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨j', hj'⟩
      have hb := runBlock_concat cellOut_fma_f32 coeffs.val
        (((pairs input.val).take j.val).map fun u => (u.2, u.1)) (u1, u0) x1.val y1.val
      have ht := take_pairs_succ input.val j.val (by omega) u0 u1
        (by rw [hu0]; simp only [hk0]) (by rw [hu1]; simp only [hk1, hk0])
      rw [← hj'] at ht
      have hlb := length_runBlock cellOut_fma_f32 coeffs.val
        (((pairs input.val).take j.val).map fun u => (u.2, u.1)) x1.val y1.val
      rw [List.length_map, List.length_take, length_pairs, min_eq_left (by omega)] at hlb
      dsimp only at hb
      rw [← hst] at hb
      refine ⟨by omega, by simp [ho1, hlo], ?_, ?_, by omega⟩
      · rw [ht, hb]; exact hr
      · rw [ht, hb, ho1, Slice.set_val_eq, ho, hj',
          noise.set_append_drop _ _ _ (by rw [List.length_map, hlb]) (by omega), hv]
        simp
    · simp only [WP.spec_ok]
      have hjn : j.val = n.val := by scalar_tac
      rw [hjn] at hst ho
      exact ⟨hst, ho⟩
  · exact ⟨by simp, rfl, by simp [runBlock], by simp [runBlock]⟩

/-- **The downsampler** never fails, for any slices. With `n = min(input.len() / 2, output.len())`,
it is exactly `runBlock cellOut_fma_f32` on the first `n` pairs of input samples, the first path
started from the second sample of each pair and the second path from the first: the first `n` output
samples are `0.5 * (p0 + p1)`, the rest of `output` is unchanged, and the state slices hold the
final state. -/
theorem downsample_fma_f32_spec (coeffs x1 y1 input output : Slice Float32) :
    downsample_fma_f32 coeffs x1 y1 input output ⦃ fun r =>
      let n := min (input.val.length / 2) output.val.length
      let b := runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
        (((pairs input.val).take n).map fun u => (u.2, u.1))
      (r.1.val, r.2.1.val) = b.2 ∧ r.2.2.val = b.1.map mix_f32 ++ output.val.drop n ⦄ := by
  unfold downsample_fma_f32
  dsimp only
  step as ⟨half, hh⟩
  have key : ∀ n : Std.Usize, n.val = min (input.val.length / 2) output.val.length →
      downsample_fma_f32_loop coeffs x1 y1 input output n 0#usize ⦃ fun r =>
        let n := min (input.val.length / 2) output.val.length
        let b := runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
          (((pairs input.val).take n).map fun u => (u.2, u.1))
        (r.1.val, r.2.1.val) = b.2 ∧ r.2.2.val = b.1.map mix_f32 ++ output.val.drop n ⦄ := by
    intro n hn
    rw [← hn]
    exact downsample_fma_f32_loop_spec coeffs x1 y1 input output n (by omega) (by omega)
  split <;> simp only [bind_ok] <;> apply key <;> scalar_tac

/-- The splitting loop, from `0`, over the first `n` pairs of input samples. -/
theorem downsample_split_fma_f32_loop_spec (coeffs x1 y1 input low high : Slice Float32)
    (n : Std.Usize)
    (hn : n.val ≤ input.val.length / 2) (hl : n.val ≤ low.val.length)
    (hh : n.val ≤ high.val.length) :
    downsample_split_fma_f32_loop coeffs x1 y1 input low high n 0#usize ⦃ fun r =>
      let b := runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
        (((pairs input.val).take n.val).map fun u => (u.2, u.1))
      (r.1.val, r.2.1.val) = b.2 ∧
        r.2.2.1.val = b.1.map (fun p => (mixSplit_f32 p).1) ++ low.val.drop n.val ∧
        r.2.2.2.val = b.1.map (fun p => (mixSplit_f32 p).2) ++ high.val.drop n.val ⦄ := by
  unfold downsample_split_fma_f32_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.2.2.2.val)
    (fun x => x.2.2.2.2.val ≤ n.val ∧ x.2.2.1.val.length = low.val.length ∧
      x.2.2.2.1.val.length = high.val.length ∧
      let b := runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
        (((pairs input.val).take x.2.2.2.2.val).map fun u => (u.2, u.1))
      (x.1.val, x.2.1.val) = b.2 ∧
        x.2.2.1.val = b.1.map (fun p => (mixSplit_f32 p).1) ++ low.val.drop x.2.2.2.2.val ∧
        x.2.2.2.1.val = b.1.map (fun p => (mixSplit_f32 p).2) ++ high.val.drop x.2.2.2.2.val)
  · rintro ⟨x, y, o, g, j⟩ ⟨hj, hlo, hlg, hst, ho, hg⟩
    simp only at hj hlo hlg hst ho hg
    simp only [downsample_split_fma_f32_loop.body]
    split
    · rename_i hlt
      have hlt' : j.val < n.val := by scalar_tac
      step as ⟨k0, hk0⟩
      step as ⟨u0, hu0⟩
      step as ⟨k1, hk1⟩
      step as ⟨u1, hu1⟩
      obtain ⟨⟨⟨v, w⟩, x', y'⟩, h, hv, hr⟩ := delay.exists_ok_of_spec
        (downsample_split_step_fma_f32_spec coeffs x y u0 u1)
      simp only at hv hr
      rw [h, bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨g1, hg1⟩
      step as ⟨j', hj'⟩
      have hb := runBlock_concat cellOut_fma_f32 coeffs.val
        (((pairs input.val).take j.val).map fun u => (u.2, u.1)) (u1, u0) x1.val y1.val
      have ht := take_pairs_succ input.val j.val (by omega) u0 u1
        (by rw [hu0]; simp only [hk0]) (by rw [hu1]; simp only [hk1, hk0])
      rw [← hj'] at ht
      have hlb := length_runBlock cellOut_fma_f32 coeffs.val
        (((pairs input.val).take j.val).map fun u => (u.2, u.1)) x1.val y1.val
      rw [List.length_map, List.length_take, length_pairs, min_eq_left (by omega)] at hlb
      dsimp only at hb
      rw [← hst] at hb
      refine ⟨by omega, by simp [ho1, hlo], by simp [hg1, hlg], ?_, ?_, ?_, by omega⟩
      · rw [ht, hb]; exact hr
      · rw [ht, hb, ho1, Slice.set_val_eq, ho, hj',
          noise.set_append_drop _ _ _ (by rw [List.length_map, hlb]) (by omega)]
        simp [← hv]
      · rw [ht, hb, hg1, Slice.set_val_eq, hg, hj',
          noise.set_append_drop _ _ _ (by rw [List.length_map, hlb]) (by omega)]
        simp [← hv]
    · simp only [WP.spec_ok]
      have hjn : j.val = n.val := by scalar_tac
      rw [hjn] at hst ho hg
      exact ⟨hst, ho, hg⟩
  · exact ⟨by simp, rfl, rfl, by simp [runBlock], by simp [runBlock], by simp [runBlock]⟩

/-- **The splitting downsampler** never fails, for any slices. With `n = min(input.len() / 2,
low.len(), high.len())`, it is exactly `runBlock cellOut_fma_f32` on the first `n` pairs of input
samples, as in `downsample_fma_f32_spec`: the first `n` entries of `low` and `high` are
`mixSplit_f32` of the path results, the rest are unchanged, and the state slices hold the final
state. -/
theorem downsample_split_fma_f32_spec (coeffs x1 y1 input low high : Slice Float32) :
    downsample_split_fma_f32 coeffs x1 y1 input low high ⦃ fun r =>
      let n := min (min (input.val.length / 2) low.val.length) high.val.length
      let b := runBlock cellOut_fma_f32 coeffs.val x1.val y1.val
        (((pairs input.val).take n).map fun u => (u.2, u.1))
      (r.1.val, r.2.1.val) = b.2 ∧
        r.2.2.1.val = b.1.map (fun p => (mixSplit_f32 p).1) ++ low.val.drop n ∧
        r.2.2.2.val = b.1.map (fun p => (mixSplit_f32 p).2) ++ high.val.drop n ⦄ := by
  unfold downsample_split_fma_f32
  dsimp only
  step as ⟨half, hh⟩
  obtain ⟨n, hn, hnv⟩ := delay.exists_ok_of_spec
    (cell_count_eq half (Slice.len low) (Slice.len high))
  simp only [Slice.len_val, Slice.length, hh] at hnv
  rw [hn, bind_ok, ← hnv]
  exact downsample_split_fma_f32_loop_spec coeffs x1 y1 input low high n (by omega) (by omega)
    (by omega)

end conjure_dsp_lib.halfband

end
