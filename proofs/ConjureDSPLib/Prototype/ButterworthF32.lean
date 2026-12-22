module

public import ConjureDSPLib.Prototype.SpecF32
public import ConjureDSPLib.Noise.Basic
public import ConjureDSPLib.Delay.Basic

/-!
# The Butterworth prototype in f32: what the translated Rust does

About `butterworth_f32` from `src/prototype/butterworth.rs`, as Aeneas translated it, each
operation in Lean's `Float32` (IEEE binary32), with libm's `sinf` and `cosf` modeled as unknown
functions. This file proves:

1. `butterworth_f32_spec`: never fails, for any arguments. For `n ≥ 1` and at least
   `n / 2 + n % 2` entries, it returns `1`, the first entries become `butterworthPoles_f32 n`,
   and the rest are unchanged; otherwise it returns `0` and `poles` is unchanged.
2. On the way: `length_butterworthPoles_f32` and the loop spec `butterworth_f32_loop_spec`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex

namespace conjure_dsp_lib.prototype

/-- The pole of pair `i` in binary32: `(-sin θ, cos θ)` with `θ = pairAngle_f32 n i`. -/
def butterworthPole_f32 (n i : ℕ) : ComplexF32 :=
  { re := -libm.sinModel_f32 (pairAngle_f32 n i), im := libm.cosModel_f32 (pairAngle_f32 n i) }

/-- The stored poles in binary32: `butterworthPole_f32 n i` for `i < n / 2`, then, for odd `n`,
the real pole, exactly `(-1, 0)`. -/
def butterworthPoles_f32 (n : ℕ) : List ComplexF32 :=
  (List.range (n / 2)).map (butterworthPole_f32 n) ++
    if n % 2 = 1 then [{ re := negOne_f32, im := zero_f32 }] else []

/-- There are `poleCount n = n / 2 + n % 2` of them. -/
theorem length_butterworthPoles_f32 (n : ℕ) :
    (butterworthPoles_f32 n).length = poleCount n := by
  unfold butterworthPoles_f32 poleCount
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- The loop, from `0`: never fails; the first `n / 2` entries become `butterworthPole_f32 n i`
and the rest are unchanged. -/
theorem butterworth_f32_loop_spec (n : Std.Usize) (poles : Slice ComplexF32) (pairs : Std.Usize)
    (hp : pairs.val = n.val / 2) (hlen : pairs.val ≤ poles.length) :
    butterworth.butterworth_f32_loop n poles pairs 0#usize ⦃ fun o =>
      o.val = (List.range pairs.val).map (butterworthPole_f32 n.val) ++
        poles.val.drop pairs.val ⦄ := by
  unfold butterworth.butterworth_f32_loop
  apply loop.spec_decr_nat (fun x => pairs.val - x.2.val)
    (fun x => x.1.length = poles.length ∧ x.2.val ≤ pairs.val ∧
      x.1.val = (List.range x.2.val).map (butterworthPole_f32 n.val) ++ poles.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [butterworth.butterworth_f32_loop.body]
    split
    · rename_i hlt
      have hjp : j.val < pairs.val := by scalar_tac
      have hjl : j.val < poles.val.length := by scalar_tac
      obtain ⟨θ, hθ, hθv⟩ := delay.exists_ok_of_spec (pair_angle_f32_eq n j (by omega))
      rw [hθ, bind_ok, libm.math.sinf.sinf, libm.math.cosf.cosf, bind_ok, bind_ok]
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
        simp only [butterworthPoles_f32, hcount, h1', hpairs, ↓reduceIte, List.append_assoc,
          List.singleton_append]
        rfl
      · rename_i h1
        have h1' : n.val % 2 = 0 := by
          have : n.val % 2 ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [hr, h]; rfl))
          omega
        simp only [WP.spec_ok]
        refine ⟨fun h => by omega, fun _ _ => ⟨rfl, ?_⟩⟩
        simp [hov, butterworthPoles_f32, hcount, h1', hpairs]

end conjure_dsp_lib.prototype

end
