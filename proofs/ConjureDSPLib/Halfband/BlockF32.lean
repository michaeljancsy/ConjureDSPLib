module

public import ConjureDSPLib.Halfband.SpecF32
public import ConjureDSPLib.Halfband.Block
public import ConjureDSPLib.Allpass1.BlockF32
public import ConjureDSPLib.MidSide.BridgeF32
public import ConjureDSPLib.Complex.BridgeF32

/-!
# Half-band filters in f32: rounding error of a whole block

Each cell is the first-order all-pass step of `Allpass1/SpecF32.lean`, whose whole-block error bound
applies to it; `chain_close` from `Halfband/Block.lean` adds these up along each path. From a zero
state, this file proves:

1. `cellSeq_f32_error`: one cell, on a whole signal, never overflows and is within
   `allpass1.errBound` of the exact cell on the same inputs.
2. `upsample_f32_block_error`, `downsample_f32_block_error`: every output sample is finite and
   within a stated distance of the filter in exact arithmetic, for a block of any length.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.allpass1 (errBound errGrowth outBound)
open conjure_dsp_lib.complex (zero_f32)
open conjure_dsp_lib.mid_side (half_f32)

namespace conjure_dsp_lib.halfband

/-- A cell's output is the all-pass step's, with its factors in the other order. -/
theorem cellOut_f32_eq_apStep (a x y s : Float32) :
    cellOut_f32 a x y s = (allpass1.apStep_f32 a ⟨x, y⟩ s).1 := by
  rw [cellOut_f32, complex.mul_comm_f32]; rfl

/-- Output `n` of the all-pass filter on a list is sample `n` of the cell on any signal that begins
with that list. -/
theorem filt_f32_getElem? (a : Float32) : ∀ (l : List Float32) (x y : Float32) (P : ℕ → Float32),
    (∀ n (h : n < l.length), l[n] = P n) → ∀ n < l.length,
      (allpass1.filt_f32 a ⟨x, y⟩ l).2[n]? = some (cellSeq cellOut_f32 a x y P n)
  | [], _, _, _, _, n, hn => by simp at hn
  | s :: l, x, y, P, h, n, hn => by
    have h0 : s = P 0 := h 0 (by simp)
    have hs : allpass1.apStep_f32 a ⟨x, y⟩ s =
        (cellOut_f32 a x y (P 0), ⟨P 0, cellOut_f32 a x y (P 0)⟩) := by
      rw [← h0, cellOut_f32_eq_apStep]; rfl
    simp only [allpass1.filt_f32, hs]
    rcases n with _ | n
    · simp [cellSeq]
    · rw [List.getElem?_cons_succ, filt_f32_getElem? a l _ _ (fun k => P (k + 1))
        (fun m hm => h (m + 1) (by simpa using hm)) n (by simpa using hn), cellSeq_succ]

/-- Without overflow, every output of the all-pass filter is finite. -/
theorem isFinite_filt_f32 (c : Float32) : ∀ (l : List Float32) (s : allpass1.StateF32),
    allpass1.NoOverflow_f32 c s l → ∀ y ∈ (allpass1.filt_f32 c s l).2, y.isFinite = true
  | [], _, _, y, hy => by simp [allpass1.filt_f32] at hy
  | x :: l, s, h, y, hy => by
    obtain ⟨-, -, -, hr, h⟩ := h
    simp only [allpass1.filt_f32, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hr
    · exact isFinite_filt_f32 c l _ h y hy

/-- **One cell, on a whole signal.** From a zero state, when the coefficient and every input are
finite, every input is at most `M` in size, and the two conditions of `PathOk` hold for `M`, every
output of the cell is finite and within `allpass1.errBound a u η M 0` of the exact cell's on the
same inputs. -/
theorem cellSeq_f32_error (a : Float32) (M : ℝ) (P : ℕ → Float32) (ha : a.isFinite = true)
    (hP : ∀ n, (P n).isFinite = true ∧ |real_f32 (P n)| ≤ M)
    (hstab : |real_f32 a| + errGrowth (real_f32 a) unitRoundoff_f32 < 1)
    (hcap : M + (1 + unitRoundoff_f32) * ((1 + unitRoundoff_f32) * (M + (outBound (real_f32 a) M 0 +
      errBound (real_f32 a) unitRoundoff_f32 underflowErr_f32 M 0)) + underflowErr_f32) +
      underflowErr_f32 ≤ maxFinite_f32) (n : ℕ) :
    (cellSeq cellOut_f32 a zero_f32 zero_f32 P n).isFinite = true ∧
      |real_f32 (cellSeq cellOut_f32 a zero_f32 zero_f32 P n) -
        cellSeq cell_real (real_f32 a) 0 0 (fun k => real_f32 (P k)) n| ≤
          errBound (real_f32 a) unitRoundoff_f32 underflowErr_f32 M 0 := by
  have hu : 0 ≤ unitRoundoff_f32 := (Model.unitRoundoffAt_pos _).le
  have hη : 0 ≤ underflowErr_f32 := (Model.underflowErrorAt_pos _).le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hP 0).2
  have hz := complex.zero_isFinite_f32
  have hz0 : real_f32 zero_f32 = 0 := complex.real_f32_zero
  set l := (List.range (n + 1)).map P with hl
  have hln : n < l.length := by simp [hl]
  have hlP : ∀ k (h : k < l.length), l[k] = P k := fun k h => by simp [hl]
  have hin : ∀ x ∈ l, x.isFinite = true ∧ |real_f32 x| ≤ M := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
    exact hP k
  obtain ⟨hE0, hSB, hB, hE⟩ := allpass1.block_constants (real_f32 a) unitRoundoff_f32
    underflowErr_f32 M 0 hu hη hM0 hstab
  have hC1 : |real_f32 a| ≤ 1 := by
    have : 0 ≤ errGrowth (real_f32 a) unitRoundoff_f32 := by unfold errGrowth; positivity
    linarith
  have hno := allpass1.noOverflow_f32_of_inputs a ha M _ _ hB hE hC1 hcap l ⟨zero_f32, zero_f32⟩ 0
    hz hz (by rw [hz0, abs_zero]; exact hM0) hin (by simpa [hz0] using hE0) hSB
  have hb := (allpass1.filt_f32_block_error a ⟨zero_f32, zero_f32⟩ l M ha hz hz hno hM0
    (by rw [hz0, abs_zero]; exact hM0) (fun x hx => (hin x hx).2) hstab).1
  have h1 := filt_f32_getElem? a l zero_f32 zero_f32 P hlP n hln
  have h2 := filt_real_getElem? (real_f32 a) (l.map real_f32) 0 0 (fun k => real_f32 (P k))
    (fun k h => by simp [hlP]) n (by simpa using hln)
  refine ⟨isFinite_filt_f32 a l _ hno _ (List.mem_of_getElem? h1), ?_⟩
  simp only [allpass1.realState_f32, hz0] at hb
  rw [List.forall₂_iff_get] at hb
  obtain ⟨g1, e1⟩ := List.getElem?_eq_some_iff.mp h1
  obtain ⟨g2, e2⟩ := List.getElem?_eq_some_iff.mp h2
  have h3 := hb.2 n g1 g2
  simp only [List.get_eq_getElem, e1, e2] at h3
  exact h3

/-- **Both paths of a block.** From a state of zeros, with finite coefficients that satisfy
`PathOk` on each path from `(M, 0)`, and path inputs `us` that are finite and at most `M ≥ 0` in
size, entry `n` of each path's computed output is finite, at most `.1` in size and within `.2` of
the exact one, for `pathBound u η M` of that path's coefficients. -/
theorem runBlock_f32_close (cs xs ys : List Float32) (us : List (Float32 × Float32)) (M : ℝ)
    (hM0 : 0 ≤ M)
    (ha : ∀ a ∈ cs, a.isFinite = true) (hlx : cs.length ≤ xs.length) (hly : cs.length ≤ ys.length)
    (hx : ∀ x ∈ xs, x = zero_f32) (hy : ∀ y ∈ ys, y = zero_f32)
    (h1 : ∀ u ∈ us, u.1.isFinite = true ∧ |real_f32 u.1| ≤ M)
    (h2 : ∀ u ∈ us, u.2.isFinite = true ∧ |real_f32 u.2| ≤ M)
    (hp : PathOk unitRoundoff_f32 underflowErr_f32 maxFinite_f32 (M, 0)
      (pathCoeffs (cs.map real_f32)).1)
    (hq : PathOk unitRoundoff_f32 underflowErr_f32 maxFinite_f32 (M, 0)
      (pathCoeffs (cs.map real_f32)).2) (n : ℕ) (hn : n < us.length) :
    ∃ (r : Float32 × Float32) (e : ℝ × ℝ), (runBlock cellOut_f32 cs xs ys us).1[n]? = some r ∧
      (runBlock cell_real (cs.map real_f32) ((cs.map real_f32).map fun _ => 0)
        ((cs.map real_f32).map fun _ => 0)
        (us.map fun u => (real_f32 u.1, real_f32 u.2))).1[n]? = some e ∧
      let b := pathBound unitRoundoff_f32 underflowErr_f32 M (pathCoeffs (cs.map real_f32)).1
      let c := pathBound unitRoundoff_f32 underflowErr_f32 M (pathCoeffs (cs.map real_f32)).2
      (r.1.isFinite = true ∧ |real_f32 r.1| ≤ b.1 ∧ |real_f32 r.1 - e.1| ≤ b.2) ∧
        (r.2.isFinite = true ∧ |real_f32 r.2| ≤ c.1 ∧ |real_f32 r.2 - e.2| ≤ c.2) := by
  have hz := complex.zero_isFinite_f32
  have hz0 : real_f32 zero_f32 = 0 := complex.real_f32_zero
  -- The two paths' inputs, with zeros after the block.
  let P : ℕ → Float32 := fun k => (us.getD k (zero_f32, zero_f32)).1
  let Q : ℕ → Float32 := fun k => (us.getD k (zero_f32, zero_f32)).2
  have hget : ∀ k, us.getD k (zero_f32, zero_f32) ∈ us ∨
      us.getD k (zero_f32, zero_f32) = (zero_f32, zero_f32) := by
    intro k
    rcases lt_or_ge k us.length with h | h
    · left; simp [List.getD_eq_getElem?_getD, h]
    · right; simp [List.getD_eq_getElem?_getD, h]
  have hP : CellClose (fun x : Float32 => x.isFinite = true) real_f32 (M, 0) P
      (fun k => real_f32 (P k)) := by
    intro k
    have : (P k).isFinite = true ∧ |real_f32 (P k)| ≤ M := by
      rcases hget k with h | h
      · exact h1 _ h
      · simp only [P, h, hz, hz0, abs_zero, hM0, and_self]
    exact ⟨this.1, this.2, by simp⟩
  have hQ : CellClose (fun x : Float32 => x.isFinite = true) real_f32 (M, 0) Q
      (fun k => real_f32 (Q k)) := by
    intro k
    have : (Q k).isFinite = true ∧ |real_f32 (Q k)| ≤ M := by
      rcases hget k with h | h
      · exact h2 _ h
      · simp only [Q, h, hz, hz0, abs_zero, hM0, and_self]
    exact ⟨this.1, this.2, by simp⟩
  have hc := chain_close (fun x : Float32 => x.isFinite = true) real_f32 cellOut_f32 zero_f32
    unitRoundoff_f32 underflowErr_f32 maxFinite_f32 (Model.unitRoundoffAt_pos _).le
    (fun a M P ha hP h1 h2 => cellSeq_f32_error a M P ha hP h1 h2) cs P Q _ _ (M, 0) (M, 0) ha hP hQ
    hp hq
  have e1 := runBlock_getElem? cellOut_f32 cs us xs ys P Q
    (fun k hk => by simp [P, Q, List.getD_eq_getElem?_getD, hk]) n hn
  rw [chainSeq_of_forall_eq cellOut_f32 zero_f32 cs xs ys P Q hlx hly hx hy] at e1
  have e2 := runBlock_getElem? cell_real (cs.map real_f32)
    (us.map fun u => (real_f32 u.1, real_f32 u.2)) ((cs.map real_f32).map fun _ => 0)
    ((cs.map real_f32).map fun _ => 0) (fun k => real_f32 (P k)) (fun k => real_f32 (Q k))
    (fun k hk => by
      have hk' : k < us.length := by simpa using hk
      simp [P, Q, List.getD_eq_getElem?_getD, hk']) n (by simpa using hn)
  exact ⟨_, _, e1, e2, hc.1 n, hc.2 n⟩

/-- **Whole-block error of the upsampler.** Let `u` and `η` be binary32's rounding constants, `n =
min(input.len(), output.len() / 2)`, and `(M₀, ε₀)`, `(M₁, ε₁)` the bounds `pathBound u η M` of the
coefficients of even and of odd index. When every coefficient is finite, `x1` and `y1` are at least
as long as `coeffs` and all `+0.0`, the first `n` inputs are finite and at most `M ≥ 0` in size, and
`PathOk` holds from `(M, 0)` on each path, then `upsample_f32` never fails, and for `k < 2·n` output
sample `k` is finite and within `ε₀` (even `k`) or `ε₁` (odd `k`) of sample `k` of `upsample_real`
on the values of the coefficients and inputs. -/
theorem upsample_f32_block_error (coeffs x1 y1 input output : Slice Float32) (M : ℝ) (hM0 : 0 ≤ M)
    (hc : ∀ a ∈ coeffs.val, a.isFinite = true) (hlx : coeffs.val.length ≤ x1.val.length)
    (hly : coeffs.val.length ≤ y1.val.length) (hx : ∀ x ∈ x1.val, x = zero_f32)
    (hy : ∀ y ∈ y1.val, y = zero_f32)
    (hin : ∀ s ∈ input.val.take (min input.val.length (output.val.length / 2)),
      s.isFinite = true ∧ |real_f32 s| ≤ M)
    (hp : PathOk unitRoundoff_f32 underflowErr_f32 maxFinite_f32 (M, 0)
      (pathCoeffs (coeffs.val.map real_f32)).1)
    (hq : PathOk unitRoundoff_f32 underflowErr_f32 maxFinite_f32 (M, 0)
      (pathCoeffs (coeffs.val.map real_f32)).2) :
    let n := min input.val.length (output.val.length / 2)
    let b := pathBound unitRoundoff_f32 underflowErr_f32 M (pathCoeffs (coeffs.val.map real_f32)).1
    let c := pathBound unitRoundoff_f32 underflowErr_f32 M (pathCoeffs (coeffs.val.map real_f32)).2
    upsample_f32 coeffs x1 y1 input output ⦃ fun r =>
      ∀ k < 2 * n, ∃ (y : Float32) (e : ℝ), r.2.2.val[k]? = some y ∧
        (upsample_real (coeffs.val.map real_f32) ((input.val.take n).map real_f32))[k]? = some e ∧
        y.isFinite = true ∧ |real_f32 y - e| ≤ if k % 2 = 0 then b.2 else c.2 ⦄ := by
  intro n b c
  apply WP.spec_mono (upsample_f32_spec coeffs x1 y1 input output)
  rintro ⟨x, y, o⟩ ⟨-, ho⟩ k hk
  simp only at ho ⊢
  have hln : (input.val.take n).length = n := by
    rw [List.length_take]; exact min_eq_left (min_le_left _ _)
  have hu : ∀ u ∈ (input.val.take n).map fun u => (u, u), ∃ s ∈ input.val.take n, u = (s, s) := by
    intro u hu
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
    exact ⟨s, hs, rfl⟩
  obtain ⟨r, e, h1, h2, h3, h4⟩ := runBlock_f32_close coeffs.val x1.val y1.val
    ((input.val.take n).map fun u => (u, u)) M hM0 hc hlx hly hx hy
    (fun u hu' => by obtain ⟨s, hs, rfl⟩ := hu u hu'; exact hin s hs)
    (fun u hu' => by obtain ⟨s, hs, rfl⟩ := hu u hu'; exact hin s hs) hp hq (k / 2)
    (by rw [List.length_map, hln]; omega)
  refine ⟨if k % 2 = 0 then r.1 else r.2, if k % 2 = 0 then e.1 else e.2, ?_, ?_, ?_⟩
  · rw [ho, List.getElem?_append_left (by
      rw [length_interleave, length_runBlock, List.length_map, hln]; exact hk),
      interleave_getElem?, h1]
    rfl
  · rw [upsample_real, interleave_getElem?]
    simp only [List.map_map, Function.comp_def] at h2 ⊢
    rw [h2]
    rfl
  · split
    · exact ⟨h3.1, h3.2.2⟩
    · exact ⟨h4.1, h4.2.2⟩

/-- **Rounding of `0.5 * (p0 + p1)`.** When `p0` and `p1` are finite, at most `b.1` and `c.1` in
size and within `b.2` and `c.2` of `e0` and `e1`, and `b.1 + c.1` is at most the largest finite
value, the result is finite and within `mixBound u η b c` of `(e0 + e1)/2`. -/
theorem mix_f32_error (p : Float32 × Float32) (e : ℝ × ℝ) (b c : ℝ × ℝ)
    (h0 : p.1.isFinite = true ∧ |real_f32 p.1| ≤ b.1 ∧ |real_f32 p.1 - e.1| ≤ b.2)
    (h1 : p.2.isFinite = true ∧ |real_f32 p.2| ≤ c.1 ∧ |real_f32 p.2 - e.2| ≤ c.2)
    (hcap : b.1 + c.1 ≤ maxFinite_f32) :
    (mix_f32 p).isFinite = true ∧
      |real_f32 (mix_f32 p) - (e.1 + e.2) * (1 / 2)| ≤
        mixBound unitRoundoff_f32 underflowErr_f32 b c := by
  have hu : 0 ≤ unitRoundoff_f32 := (Model.unitRoundoffAt_pos _).le
  have hS : |real_f32 p.1 + real_f32 p.2| ≤ b.1 + c.1 :=
    (abs_add_le _ _).trans (add_le_add h0.2.1 h1.2.1)
  have hs := isFinite_add_f32 p.1 p.2 h0.1 h1.1 (hS.trans hcap)
  have es := abs_real_add_sub_le_f32 p.1 p.2 h0.1 h1.1 hs
  have hsm := abs_real_le_maxFinite_f32 _ hs
  have hh := mid_side.half_isFinite_f32
  have hm : (mix_f32 p).isFinite = true := by
    refine isFinite_mul_f32 _ _ hh hs ?_
    rw [mid_side.real_f32_half, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_nonneg (real_f32 (p.1 + p.2))]
  have em := abs_real_mul_sub_le_f32 _ _ hh hs hm
  refine ⟨hm, ?_⟩
  have hmix : real_f32 (half_f32 * (p.1 + p.2)) = real_f32 (mix_f32 p) := rfl
  rw [hmix, mid_side.real_f32_half, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at em
  set S := real_f32 p.1 + real_f32 p.2
  set s := real_f32 (p.1 + p.2)
  have hsS : |s| ≤ (1 + unitRoundoff_f32) * (b.1 + c.1) + underflowErr_f32 := by
    calc |s| = |(s - S) + S| := by ring_nf
      _ ≤ |s - S| + |S| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have k1 := abs_le.mp em
  have k2 := abs_le.mp es
  have k3 := abs_le.mp h0.2.2
  have k4 := abs_le.mp h1.2.2
  have k5 := mul_le_mul_of_nonneg_left hsS hu
  have k6 := mul_le_mul_of_nonneg_left hS hu
  unfold mixBound
  rw [abs_le]
  constructor <;> nlinarith [k1.1, k1.2, k2.1, k2.2, k3.1, k3.2, k4.1, k4.2]

/-- **Whole-block error of the downsampler.** Let `u` and `η` be binary32's rounding constants, `n =
min(input.len() / 2, output.len())`, and `(M₀, ε₀)`, `(M₁, ε₁)` the bounds `pathBound u η M` of the
coefficients of even and of odd index. When every coefficient is finite, `x1` and `y1` are at least
as long as `coeffs` and all `+0.0`, every input is finite and at most `M ≥ 0` in size, `PathOk`
holds from `(M, 0)` on each path, and `M₀ + M₁` is at most the largest finite value, then
`downsample_f32` never fails, and for `k < n` output sample `k` is finite and within `mixBound u η
(M₀, ε₀) (M₁, ε₁)` of sample `k` of `downsample_real` on the values of the coefficients and inputs.
-/
theorem downsample_f32_block_error (coeffs x1 y1 input output : Slice Float32) (M : ℝ) (hM0 : 0 ≤ M)
    (hc : ∀ a ∈ coeffs.val, a.isFinite = true) (hlx : coeffs.val.length ≤ x1.val.length)
    (hly : coeffs.val.length ≤ y1.val.length) (hx : ∀ x ∈ x1.val, x = zero_f32)
    (hy : ∀ y ∈ y1.val, y = zero_f32)
    (hin : ∀ s ∈ input.val, s.isFinite = true ∧ |real_f32 s| ≤ M)
    (hp : PathOk unitRoundoff_f32 underflowErr_f32 maxFinite_f32 (M, 0)
      (pathCoeffs (coeffs.val.map real_f32)).1)
    (hq : PathOk unitRoundoff_f32 underflowErr_f32 maxFinite_f32 (M, 0)
      (pathCoeffs (coeffs.val.map real_f32)).2)
    (hcap : (pathBound unitRoundoff_f32 underflowErr_f32 M
        (pathCoeffs (coeffs.val.map real_f32)).1).1 +
      (pathBound unitRoundoff_f32 underflowErr_f32 M
        (pathCoeffs (coeffs.val.map real_f32)).2).1 ≤ maxFinite_f32) :
    let n := min (input.val.length / 2) output.val.length
    let b := pathBound unitRoundoff_f32 underflowErr_f32 M (pathCoeffs (coeffs.val.map real_f32)).1
    let c := pathBound unitRoundoff_f32 underflowErr_f32 M (pathCoeffs (coeffs.val.map real_f32)).2
    downsample_f32 coeffs x1 y1 input output ⦃ fun r =>
      ∀ k < n, ∃ (y : Float32) (e : ℝ), r.2.2.val[k]? = some y ∧
        (downsample_real (coeffs.val.map real_f32) (input.val.map real_f32))[k]? = some e ∧
        y.isFinite = true ∧
          |real_f32 y - e| ≤ mixBound unitRoundoff_f32 underflowErr_f32 b c ⦄ := by
  intro n b c
  apply WP.spec_mono (downsample_f32_spec coeffs x1 y1 input output)
  rintro ⟨x, y, o⟩ ⟨-, ho⟩ k hk
  simp only at ho ⊢
  have hkn : k < input.val.length / 2 := lt_of_lt_of_le hk (min_le_left _ _)
  set us := (pairs input.val).map fun u => (u.2, u.1) with hus
  have hlu : us.length = input.val.length / 2 := by rw [hus, List.length_map, length_pairs]
  have hu : ∀ u ∈ us, u.1 ∈ input.val ∧ u.2 ∈ input.val := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    rw [pairs_getElem]
    exact ⟨List.getElem_mem _, List.getElem_mem _⟩
  -- The block's inputs are the first `n` pairs; the outputs up to `n` are those of all pairs.
  have ht : ((pairs input.val).take n).map (fun u => (u.2, u.1)) = us.take n := by
    rw [hus, List.map_take]
  rw [ht] at ho
  obtain ⟨r, e, h1, h2, h3, h4⟩ := runBlock_f32_close coeffs.val x1.val y1.val (us.take n) M hM0 hc
    hlx hly hx hy (fun u hu' => hin _ (hu u (List.mem_of_mem_take hu')).1)
    (fun u hu' => hin _ (hu u (List.mem_of_mem_take hu')).2) hp hq k
    (by rw [List.length_take, hlu]; omega)
  obtain ⟨hf, he⟩ := mix_f32_error r e b c h3 h4 hcap
  refine ⟨mix_f32 r, (e.1 + e.2) * (1 / 2), ?_, ?_, hf, he⟩
  · rw [ho, List.getElem?_append_left (by
      rw [List.length_map, length_runBlock, List.length_take, hlu]; omega), List.getElem?_map, h1]
    rfl
  · have hall : (runBlock cell_real (coeffs.val.map real_f32)
        ((coeffs.val.map real_f32).map fun _ => 0) ((coeffs.val.map real_f32).map fun _ => 0)
        (us.map fun u => (real_f32 u.1, real_f32 u.2))).1[k]? = some e := by
      rw [← List.take_append_drop n us, List.map_append, runBlock_append]
      dsimp only
      rw [List.getElem?_append_left (by
        rw [length_runBlock, List.length_map, List.length_take, hlu]; omega)]
      exact h2
    have hpairs : (pairs (input.val.map real_f32)).map (fun u => (u.2, u.1)) =
        us.map fun u => (real_f32 u.1, real_f32 u.2) := by
      rw [pairs_map, hus]; simp
    rw [downsample_real, downsample_split_real, hpairs, List.getElem?_map, List.getElem?_map, hall]
    rfl

end conjure_dsp_lib.halfband

end
