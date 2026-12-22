module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Analog.ShelfExact
public import ConjureDSPLib.Analog.ShelfF64
public import ConjureDSPLib.Complex.BridgeF32
public import ConjureDSPLib.Gain.SpecF32
public import ConjureDSPLib.Noise.Basic

/-!
# Butterworth shelving filters in f32: what the translated Rust does

About `butterworth_low_shelf_f32` from `src/analog/shelf.rs`, as Aeneas translated it, each
operation in Lean's `Float32` (IEEE binary32), with libm's `powf` and `sinf` the unknown functions
`libm.powModel_f32` and `libm.sinModel_f32`. With `n = order as f32`,
`v = powf(10.0, gain_db / (20.0 * n))` (`shelfV_f32`) and
`d1_i = 2.0 * sinf((2i + 1) as f32 * PI / (2.0 * n))` (`shelfD1_f32`), this file proves:

1. `butterworth_low_shelf_f32_spec` (with `length_shelfSections_f32`, the number of sections):
   `butterworth_low_shelf_f32` never fails, for any arguments; it returns
   `order / 2 + order % 2`; when `out` is shorter than that, `out` is unchanged; otherwise the first
   sections of `out` become `shelfSections_f32` (`shelfPair_f32` for `i < order / 2`, then
   `shelfSingle_f32` when `order` is odd) and the rest are unchanged.
2. `butterworth_low_shelf_f32_flat`: when `powf(10.0, gain_db / (20.0 * n))` returns exactly `1.0`,
   every section's numerator coefficients equal its denominator coefficients, as Lean floats (from
   `complex.mul_one_f32` in `Complex/BridgeF32.lean`).

The section count, `shelf_sections_needed_spec`, is shared with `f64` and proved in
`Analog/ShelfF64.lean`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex conjure_dsp_lib.gain

namespace conjure_dsp_lib.analog

/-- `v = powf(10.0, gain_db / (20.0 * n))` in binary32, with `n` the order `M` converted and libm's
`powf` the unknown `libm.powModel_f32`. -/
def shelfV_f32 (gain_db : Float32) (M : ℕ) : Float32 :=
  libm.powModel_f32 10 (gain_db / (20 * castNat_f32 M))

/-- `d1_i = 2.0 * sinf((2i + 1) as f32 * PI / (2.0 * n))` in binary32, with `n` the order `M`
converted and libm's `sinf` the unknown `libm.sinModel_f32`. -/
def shelfD1_f32 (M i : ℕ) : Float32 :=
  2 * libm.sinModel_f32 (castNat_f32 (2 * i + 1) * core.f32.consts.PI / (2 * castNat_f32 M))

/-- Second-order section `i` in binary32: `n2 = 1.0`, `n1 = d1_i * v`, `n0 = v * v`, `d2 = 1.0`,
`d1 = d1_i`, `d0 = 1.0`. -/
def shelfPair_f32 (gain_db : Float32) (M i : ℕ) : SectionF32 where
  n2 := one_f32
  n1 := shelfD1_f32 M i * shelfV_f32 gain_db M
  n0 := shelfV_f32 gain_db M * shelfV_f32 gain_db M
  d2 := one_f32
  d1 := shelfD1_f32 M i
  d0 := one_f32

/-- The first-order section in binary32: `n2 = 0.0`, `n1 = 1.0`, `n0 = v`, `d2 = 0.0`, `d1 = 1.0`,
`d0 = 1.0`. -/
def shelfSingle_f32 (gain_db : Float32) (M : ℕ) : SectionF32 where
  n2 := zero_f32
  n1 := one_f32
  n0 := shelfV_f32 gain_db M
  d2 := zero_f32
  d1 := one_f32
  d0 := one_f32

/-- The sections of order `M` in binary32: `shelfPair_f32` for `i < M / 2`, then
`shelfSingle_f32` when `M` is odd. -/
def shelfSections_f32 (gain_db : Float32) (M : ℕ) : List SectionF32 :=
  (List.range (M / 2)).map (shelfPair_f32 gain_db M) ++
    (if M % 2 = 1 then [shelfSingle_f32 gain_db M] else [])

/-- `shelfSections_f32` has `M / 2 + M % 2` sections. -/
theorem length_shelfSections_f32 (gain_db : Float32) (M : ℕ) :
    (shelfSections_f32 gain_db M).length = M / 2 + M % 2 := by
  unfold shelfSections_f32
  rcases Nat.mod_two_eq_zero_or_one M with h | h <;> simp [h]

/-- The loop over the second-order sections, from `0`: never fails; with `2 * half` at most
`usize::MAX` and `half` at most the slice's length, the first `half` sections become
`shelfPair_f32` and the rest are unchanged. -/
theorem butterworth_low_shelf_f32_loop_spec (gain_db : Float32) (M : ℕ) (out : Slice SectionF32)
    (half : Std.Usize) (hhalf : 2 * half.val ≤ Std.Usize.max) (hlen : half.val ≤ out.length) :
    shelf.butterworth_low_shelf_f32_loop out (castNat_f32 M) (shelfV_f32 gain_db M) half
      0#usize ⦃ fun o =>
      o.val = (List.range half.val).map (shelfPair_f32 gain_db M) ++ out.val.drop half.val ⦄ := by
  unfold shelf.butterworth_low_shelf_f32_loop
  apply loop.spec_decr_nat (fun x => half.val - x.2.val)
    (fun x => x.1.length = out.length ∧ x.2.val ≤ half.val ∧
      x.1.val = (List.range x.2.val).map (shelfPair_f32 gain_db M) ++ out.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [shelf.butterworth_low_shelf_f32_loop.body]
    split
    · rename_i hlt
      simp only [libm.math.sinf.sinf, lift, bind_ok]
      step*
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [s_post, Slice.set_length]; exact hl
      · scalar_tac
      · have hjl : j.val < out.val.length := by scalar_tac
        rw [s_post, Slice.set_val_eq, ho, i3_post,
          noise.set_append_drop _ _ _ (by simp) hjl, List.range_succ, List.map_append,
          List.append_assoc]
        simp only [List.map_cons, List.map_nil, List.singleton_append]
        congr 2
        rw [usize_toFloat32_eq_castNat_f32, i2_post, i1_post]
        rfl
      · scalar_tac
    · rename_i hge
      simp only [WP.spec_ok]
      have hjn : j.val = half.val := by scalar_tac
      rw [ho, hjn]
  · exact ⟨rfl, by simp, by simp⟩

/-- **`butterworth_low_shelf_f32` never fails**, for any arguments: it returns
`order / 2 + order % 2`; when `out` is shorter than that, `out` comes back unchanged; otherwise
the first sections of `out` become `shelfSections_f32 gain_db order` and the rest are unchanged. -/
theorem butterworth_low_shelf_f32_spec (order : Std.Usize) (gain_db : Float32)
    (out : Slice SectionF32) :
    shelf.butterworth_low_shelf_f32 order gain_db out ⦃ fun res =>
      res.1.val = order.val / 2 + order.val % 2 ∧
      (out.length < res.1.val → res.2 = out) ∧
      (res.1.val ≤ out.length →
        res.2.val = shelfSections_f32 gain_db order.val ++ out.val.drop res.1.val) ⦄ := by
  unfold shelf.butterworth_low_shelf_f32
  obtain ⟨count, hcount, hcv⟩ := delay.exists_ok_of_spec (shelf_sections_needed_spec order)
  rw [hcount, bind_ok]
  simp only [libm.math.powf.powf, lift, bind_ok]
  split
  · rename_i hlt
    simp only [WP.spec_ok]
    exact ⟨hcv, fun _ => trivial, fun h => by scalar_tac⟩
  rename_i hge
  step*
  have hhalf : 2 * half.val ≤ Std.Usize.max := by scalar_tac
  have hlen : half.val ≤ out.length := by scalar_tac
  have hh : half.val = order.val / 2 := by scalar_tac
  obtain ⟨out1, hl1, hv1⟩ := delay.exists_ok_of_spec
    (butterworth_low_shelf_f32_loop_spec gain_db order.val out half hhalf hlen)
  rw [usize_toFloat32_eq_castNat_f32]
  have hl1' : shelf.butterworth_low_shelf_f32_loop out (castNat_f32 order.val)
      (libm.powModel_f32 (Float32.ofBits 1092616192)
        (gain_db.div ((Float32.ofBits 1101004800).mul (castNat_f32 order.val))))
      half 0#usize = ok out1 := hl1
  rw [hl1', bind_ok]
  split
  · rename_i hlt
    have hodd : order.val % 2 = 1 := by scalar_tac
    have hj : half.val < out.val.length := by scalar_tac
    have hl1len : half.val < out1.length := by
      have := congrArg List.length hv1
      simp only [List.length_append, List.length_map, List.length_range, List.length_drop] at this
      simp only [Slice.length]
      omega
    step*
    refine ⟨by scalar_tac, fun h => by scalar_tac, fun h => ?_⟩
    have hc : count.val = half.val + 1 := by scalar_tac
    rw [out2_post, Slice.set_val_eq, hv1, noise.set_append_drop _ _ _ (by simp) hj]
    unfold shelfSections_f32
    simp only [hodd, ↓reduceIte, List.append_assoc, List.singleton_append, hc, hh]
    rfl
  · rename_i hge'
    simp only [WP.spec_ok]
    refine ⟨by scalar_tac, fun h => by scalar_tac, fun h => ?_⟩
    have heven : order.val % 2 = 0 := by scalar_tac
    have hc : count.val = half.val := by scalar_tac
    rw [hv1]
    unfold shelfSections_f32
    simp only [heven, Nat.zero_ne_one, ↓reduceIte, List.append_nil, hc, hh]

/-- **Flat when `powf` returns `1.0`** (libm's `powf(10, ±0)` returns 1: a property of the code, not
proved; checked by the tests): every section's numerator coefficients equal its denominator
coefficients, as Lean floats: `n2 = d2`, `n1 = d1` and `n0 = d0`, for every order `M`. -/
theorem butterworth_low_shelf_f32_flat (gain_db : Float32) (M : ℕ)
    (hv : libm.powModel_f32 10 (gain_db / (20 * castNat_f32 M)) = one_f32) :
    ∀ s ∈ shelfSections_f32 gain_db M, s.n2 = s.d2 ∧ s.n1 = s.d1 ∧ s.n0 = s.d0 := by
  have hv' : shelfV_f32 gain_db M = one_f32 := hv
  intro s hs
  unfold shelfSections_f32 at hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    simp only [shelfPair_f32, hv', mul_one_f32]
    exact ⟨trivial, trivial, trivial⟩
  · split_ifs at h
    · rw [List.mem_singleton.mp h]
      simp only [shelfSingle_f32, hv']
      exact ⟨trivial, trivial, trivial⟩
    · simp at h

end conjure_dsp_lib.analog

end
