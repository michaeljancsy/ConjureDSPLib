module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Analog.ShelfExact
public import ConjureDSPLib.Complex.BridgeF64
public import ConjureDSPLib.Gain.SpecF64
public import ConjureDSPLib.Noise.Basic

/-!
# Butterworth shelving filters in f64: what the translated Rust does

About `butterworth_low_shelf_f64` from `src/analog/shelf.rs`, as Aeneas translated it, each
operation in Lean's `Float` (IEEE binary64), with libm's `pow` and `sin` the unknown functions
`libm.powModel_f64` and `libm.sinModel_f64`. With `n = order as f64`,
`v = pow(10.0, gain_db / (20.0 * n))` (`shelfV_f64`) and
`d1_i = 2.0 * sin((2i + 1) as f64 * PI / (2.0 * n))` (`shelfD1_f64`), this file proves:

1. `butterworth_low_shelf_f64_spec` (with `length_shelfSections_f64`, the number of sections):
   `butterworth_low_shelf_f64` never fails, for any arguments; it returns
   `order / 2 + order % 2`; when `out` is shorter than that, `out` is unchanged; otherwise the first
   sections of `out` become `shelfSections_f64` (`shelfPair_f64` for `i < order / 2`, then
   `shelfSingle_f64` when `order` is odd) and the rest are unchanged.
2. `butterworth_low_shelf_f64_flat`: when `pow(10.0, gain_db / (20.0 * n))` returns exactly `1.0`,
   every section's numerator coefficients equal its denominator coefficients, as Lean floats (from
   `complex.mul_one_f64` in `Complex/BridgeF64.lean`).
3. `shelf_sections_needed_spec`: `shelf_sections_needed` never fails and returns
   `order / 2 + order % 2`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex conjure_dsp_lib.gain

namespace conjure_dsp_lib.analog

/-- **`shelf_sections_needed` never fails** and returns `order / 2 + order % 2`. -/
theorem shelf_sections_needed_spec (order : Std.Usize) :
    shelf.shelf_sections_needed order ⦃ fun n => n.val = order.val / 2 + order.val % 2 ⦄ := by
  unfold shelf.shelf_sections_needed
  step*

/-- `v = pow(10.0, gain_db / (20.0 * n))` in binary64, with `n` the order `M` converted and libm's
`pow` the unknown `libm.powModel_f64`. -/
def shelfV_f64 (gain_db : Float) (M : ℕ) : Float :=
  libm.powModel_f64 10 (gain_db / (20 * castNat_f64 M))

/-- `d1_i = 2.0 * sin((2i + 1) as f64 * PI / (2.0 * n))` in binary64, with `n` the order `M`
converted and libm's `sin` the unknown `libm.sinModel_f64`. -/
def shelfD1_f64 (M i : ℕ) : Float :=
  2 * libm.sinModel_f64 (castNat_f64 (2 * i + 1) * core.f64.consts.PI / (2 * castNat_f64 M))

/-- Second-order section `i` in binary64: `n2 = 1.0`, `n1 = d1_i * v`, `n0 = v * v`, `d2 = 1.0`,
`d1 = d1_i`, `d0 = 1.0`. -/
def shelfPair_f64 (gain_db : Float) (M i : ℕ) : SectionF64 where
  n2 := one_f64
  n1 := shelfD1_f64 M i * shelfV_f64 gain_db M
  n0 := shelfV_f64 gain_db M * shelfV_f64 gain_db M
  d2 := one_f64
  d1 := shelfD1_f64 M i
  d0 := one_f64

/-- The first-order section in binary64: `n2 = 0.0`, `n1 = 1.0`, `n0 = v`, `d2 = 0.0`, `d1 = 1.0`,
`d0 = 1.0`. -/
def shelfSingle_f64 (gain_db : Float) (M : ℕ) : SectionF64 where
  n2 := zero_f64
  n1 := one_f64
  n0 := shelfV_f64 gain_db M
  d2 := zero_f64
  d1 := one_f64
  d0 := one_f64

/-- The sections of order `M` in binary64: `shelfPair_f64` for `i < M / 2`, then
`shelfSingle_f64` when `M` is odd. -/
def shelfSections_f64 (gain_db : Float) (M : ℕ) : List SectionF64 :=
  (List.range (M / 2)).map (shelfPair_f64 gain_db M) ++
    (if M % 2 = 1 then [shelfSingle_f64 gain_db M] else [])

/-- `shelfSections_f64` has `M / 2 + M % 2` sections. -/
theorem length_shelfSections_f64 (gain_db : Float) (M : ℕ) :
    (shelfSections_f64 gain_db M).length = M / 2 + M % 2 := by
  unfold shelfSections_f64
  rcases Nat.mod_two_eq_zero_or_one M with h | h <;> simp [h]

/-- The loop over the second-order sections, from `0`: never fails; with `2 * half` at most
`usize::MAX` and `half` at most the slice's length, the first `half` sections become
`shelfPair_f64` and the rest are unchanged. -/
theorem butterworth_low_shelf_f64_loop_spec (gain_db : Float) (M : ℕ) (out : Slice SectionF64)
    (half : Std.Usize) (hhalf : 2 * half.val ≤ Std.Usize.max) (hlen : half.val ≤ out.length) :
    shelf.butterworth_low_shelf_f64_loop out (castNat_f64 M) (shelfV_f64 gain_db M) half
      0#usize ⦃ fun o =>
      o.val = (List.range half.val).map (shelfPair_f64 gain_db M) ++ out.val.drop half.val ⦄ := by
  unfold shelf.butterworth_low_shelf_f64_loop
  apply loop.spec_decr_nat (fun x => half.val - x.2.val)
    (fun x => x.1.length = out.length ∧ x.2.val ≤ half.val ∧
      x.1.val = (List.range x.2.val).map (shelfPair_f64 gain_db M) ++ out.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [shelf.butterworth_low_shelf_f64_loop.body]
    split
    · rename_i hlt
      simp only [libm.math.sin.sin, lift, bind_ok]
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
        rw [usize_toFloat_eq_castNat_f64, i2_post, i1_post]
        rfl
      · scalar_tac
    · rename_i hge
      simp only [WP.spec_ok]
      have hjn : j.val = half.val := by scalar_tac
      rw [ho, hjn]
  · exact ⟨rfl, by simp, by simp⟩

/-- **`butterworth_low_shelf_f64` never fails**, for any arguments: it returns
`order / 2 + order % 2`; when `out` is shorter than that, `out` comes back unchanged; otherwise
the first sections of `out` become `shelfSections_f64 gain_db order` and the rest are unchanged. -/
theorem butterworth_low_shelf_f64_spec (order : Std.Usize) (gain_db : Float)
    (out : Slice SectionF64) :
    shelf.butterworth_low_shelf_f64 order gain_db out ⦃ fun res =>
      res.1.val = order.val / 2 + order.val % 2 ∧
      (out.length < res.1.val → res.2 = out) ∧
      (res.1.val ≤ out.length →
        res.2.val = shelfSections_f64 gain_db order.val ++ out.val.drop res.1.val) ⦄ := by
  unfold shelf.butterworth_low_shelf_f64
  obtain ⟨count, hcount, hcv⟩ := delay.exists_ok_of_spec (shelf_sections_needed_spec order)
  rw [hcount, bind_ok]
  simp only [libm.math.pow.pow, lift, bind_ok]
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
    (butterworth_low_shelf_f64_loop_spec gain_db order.val out half hhalf hlen)
  rw [usize_toFloat_eq_castNat_f64]
  have hl1' : shelf.butterworth_low_shelf_f64_loop out (castNat_f64 order.val)
      (libm.powModel_f64 (Float.ofBits 4621819117588971520)
        (gain_db.div ((Float.ofBits 4626322717216342016).mul (castNat_f64 order.val))))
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
    unfold shelfSections_f64
    simp only [hodd, ↓reduceIte, List.append_assoc, List.singleton_append, hc, hh]
    rfl
  · rename_i hge'
    simp only [WP.spec_ok]
    refine ⟨by scalar_tac, fun h => by scalar_tac, fun h => ?_⟩
    have heven : order.val % 2 = 0 := by scalar_tac
    have hc : count.val = half.val := by scalar_tac
    rw [hv1]
    unfold shelfSections_f64
    simp only [heven, Nat.zero_ne_one, ↓reduceIte, List.append_nil, hc, hh]

/-- **Flat when `pow` returns `1.0`** (libm's `pow(10, ±0)` returns 1: a property of the code, not
proved; checked by the tests): every section's numerator coefficients equal its denominator
coefficients, as Lean floats: `n2 = d2`, `n1 = d1` and `n0 = d0`, for every order `M`. -/
theorem butterworth_low_shelf_f64_flat (gain_db : Float) (M : ℕ)
    (hv : libm.powModel_f64 10 (gain_db / (20 * castNat_f64 M)) = one_f64) :
    ∀ s ∈ shelfSections_f64 gain_db M, s.n2 = s.d2 ∧ s.n1 = s.d1 ∧ s.n0 = s.d0 := by
  have hv' : shelfV_f64 gain_db M = one_f64 := hv
  intro s hs
  unfold shelfSections_f64 at hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    simp only [shelfPair_f64, hv', mul_one_f64]
    exact ⟨trivial, trivial, trivial⟩
  · split_ifs at h
    · rw [List.mem_singleton.mp h]
      simp only [shelfSingle_f64, hv']
      exact ⟨trivial, trivial, trivial⟩
    · simp at h

end conjure_dsp_lib.analog

end
