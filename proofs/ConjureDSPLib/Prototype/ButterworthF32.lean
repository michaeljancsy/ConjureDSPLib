module

public import ConjureDSPLib.Prototype.SpecF32
public import ConjureDSPLib.Prototype.ButterworthF64

/-!
# The Butterworth prototype in f32: what the translated Rust does

About `butterworth_f32` from `src/prototype/butterworth.rs`, as Aeneas translated it: it computes in
Lean's `Float` (IEEE binary64), as `butterworth_f64` does, and converts each finished value to
binary32 (`complex.cnarrow`, rounding to nearest, `complex.cnarrow_real`). This file proves:

1. `butterworth_f32_spec`: never fails, for any arguments. For `n ≥ 1` and at least
   `n / 2 + n % 2` entries, it returns `1`, the first entries become `butterworthPoles_f32 n`,
   those of `butterworthPoles_f64 n` converted, and the rest are unchanged; otherwise it returns `0`
   and `poles` is unchanged.
2. On the way: `length_butterworthPoles_f32` and the loop spec `butterworth_f32_loop_spec`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex

namespace conjure_dsp_lib.prototype

/-- The stored poles in binary32: `butterworthPoles_f64 n`, each converted. -/
def butterworthPoles_f32 (n : ℕ) : List ComplexF32 := (butterworthPoles_f64 n).map cnarrow

/-- There are `poleCount n = n / 2 + n % 2` of them. -/
theorem length_butterworthPoles_f32 (n : ℕ) :
    (butterworthPoles_f32 n).length = poleCount n := by
  rw [butterworthPoles_f32, List.length_map, length_butterworthPoles_f64]

/-- The loop, from `0`: never fails; the first `n / 2` entries become
`butterworthPole_f64 n i` converted and the rest are unchanged. -/
theorem butterworth_f32_loop_spec (n : Std.Usize) (poles : Slice ComplexF32) (pairs : Std.Usize)
    (hp : pairs.val = n.val / 2) (hlen : pairs.val ≤ poles.length) :
    butterworth.butterworth_f32_loop n poles pairs 0#usize ⦃ fun o =>
      o.val = (List.range pairs.val).map (cnarrow ∘ butterworthPole_f64 n.val) ++
        poles.val.drop pairs.val ⦄ := by
  unfold butterworth.butterworth_f32_loop
  apply loop.spec_decr_nat (fun x => pairs.val - x.2.val)
    (fun x => x.1.length = poles.length ∧ x.2.val ≤ pairs.val ∧
      x.1.val = (List.range x.2.val).map (cnarrow ∘ butterworthPole_f64 n.val) ++
        poles.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [butterworth.butterworth_f32_loop.body]
    split
    · rename_i hlt
      have hjp : j.val < pairs.val := by scalar_tac
      have hjl : j.val < poles.val.length := by scalar_tac
      obtain ⟨θ, hθ, hθv⟩ := delay.exists_ok_of_spec (pair_angle_f64_eq n j (by omega))
      rw [hθ, bind_ok, libm.math.sin.sin, libm.math.cos.cos, bind_ok, bind_ok, narrow_eq,
        bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨k, hk⟩
      refine ⟨by simp [ho1, hl], by scalar_tac, ?_, by scalar_tac⟩
      rw [ho1, Slice.set_val_eq, ho, hk, noise.set_append_drop _ _ _ (by simp) hjl,
        List.range_succ, List.map_append, List.append_assoc, hθv]
      rfl
    · simp only [WP.spec_ok]
      have hjn : j.val = pairs.val := by scalar_tac
      rw [ho, hjn]
  · exact ⟨rfl, by simp, by simp⟩

/-- **`butterworth_f32` never fails**, for any arguments. When `n = 0` or `poles` has fewer than
`poleCount n = n / 2 + n % 2` entries, it returns `0` and `poles` comes back unchanged; otherwise
it returns `1`, the first `poleCount n` entries become `butterworthPoles_f32 n`, and the rest are
unchanged. -/
theorem butterworth_f32_spec (n : Std.Usize) (poles : Slice ComplexF32) :
    butterworth.butterworth_f32 n poles ⦃ fun res =>
      (n.val = 0 ∨ poles.length < poleCount n.val → res.1 = zero_f32 ∧ res.2 = poles) ∧
      (0 < n.val → poleCount n.val ≤ poles.length →
        res.1 = one_f32 ∧
        res.2.val = butterworthPoles_f32 n.val ++ poles.val.drop (poleCount n.val)) ⦄ := by
  unfold butterworth.butterworth_f32
  dsimp only
  split
  · rename_i h0
    have h0' : n.val = 0 := by simp [h0]
    simp only [WP.spec_ok]
    exact ⟨fun _ => ⟨rfl, trivial⟩, fun h => by omega⟩
  · rename_i h0
    have h0' : n.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
    obtain ⟨c, hc, hcv⟩ := delay.exists_ok_of_spec (pole_count_eq n)
    rw [hc, bind_ok]
    split
    · rename_i hlt
      have hlt' : poles.length < poleCount n.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨fun _ => ⟨rfl, trivial⟩, fun _ h => by omega⟩
    · rename_i hge
      have hge' : poleCount n.val ≤ poles.length := by scalar_tac
      have hcount : poleCount n.val = n.val / 2 + n.val % 2 := rfl
      step as ⟨pairs, hpairs⟩
      obtain ⟨o, ho, hov⟩ := delay.exists_ok_of_spec
        (butterworth_f32_loop_spec n poles pairs hpairs (by omega))
      rw [ho, bind_ok]
      step as ⟨r, hr⟩
      have hol : o.val.length = poles.val.length := by
        rw [hov]; simp; scalar_tac
      split
      · rename_i h1
        have h1' : n.val % 2 = 1 := by rw [← hr, h1]; rfl
        have hpl : pairs.val < poles.val.length := by scalar_tac
        step as ⟨o1, ho1⟩
        refine ⟨fun h => by omega, fun _ _ => ⟨rfl, ?_⟩⟩
        rw [ho1, Slice.set_val_eq, hov, noise.set_append_drop _ _ _ (by simp) hpl]
        simp only [butterworthPoles_f32, butterworthPoles_f64, List.map_append, List.map_map,
          hcount, h1', hpairs, ↓reduceIte, List.append_assoc]
        rfl
      · rename_i h1
        have h1' : n.val % 2 = 0 := by
          have : n.val % 2 ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [hr, h]; rfl))
          omega
        simp only [WP.spec_ok]
        refine ⟨fun h => by omega, fun _ _ => ⟨rfl, ?_⟩⟩
        simp [hov, butterworthPoles_f32, butterworthPoles_f64, hcount, h1', hpairs]

end conjure_dsp_lib.prototype

end
