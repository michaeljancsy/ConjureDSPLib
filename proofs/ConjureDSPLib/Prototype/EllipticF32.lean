module

public import ConjureDSPLib.Prototype.SpecF32
public import ConjureDSPLib.Prototype.EllipticF64

/-!
# The elliptic prototype in f32: what the translated Rust does

About `elliptic_f32` and `elliptic_selectivity_f32` from `src/prototype/elliptic.rs`, as Aeneas
translated them: they compute in Lean's `Float` (IEEE binary64), as the f64 functions do on the two
levels converted to binary64 (exactly, `castToFloat_real`), and convert each finished value to
binary32 (rounding to nearest, `castToFloat32_real`). This file proves:

1. `elliptic_f32_spec`: never fails, for any arguments. For `n ≥ 1`, at least `n / 2 + n % 2`
   entries in `poles` and `n / 2` in `zeros`, it returns `ellipticGain_f32 n ripple_db stop_db`,
   the first entries become `ellipticPoles_f32` and `ellipticZeros_f32`, and the rest are
   unchanged; otherwise it returns `0` and both slices are unchanged.
2. `elliptic_selectivity_f32_spec`: never fails, and returns `0` for `n = 0` and otherwise the
   field `k` of `ellipticDegree_f64` at the converted levels, itself converted.
3. On the way: `length_ellipticPoles_f32`, `length_ellipticZeros_f32` and the loop spec
   `elliptic_f32_loop_spec`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex
open conjure_dsp_lib.gain (castNat_f64 usize_toFloat_eq_castNat_f64)
open conjure_dsp_lib.special (jacobi_f64_eq)

namespace conjure_dsp_lib.prototype

/-! ## The formulas -/

/-- The stored poles: `ellipticPoles_f64` at the levels converted to binary64, each converted to
binary32. -/
def ellipticPoles_f32 (n : ℕ) (ripple_db stop_db : Float32) : List ComplexF32 :=
  (ellipticPoles_f64 n (Float32.castToFloat ripple_db) (Float32.castToFloat stop_db)).map cnarrow

/-- The stored zeros: `ellipticZeros_f64` at the levels converted, each converted to binary32. -/
def ellipticZeros_f32 (n : ℕ) (ripple_db stop_db : Float32) : List Float32 :=
  (ellipticZeros_f64 n (Float32.castToFloat ripple_db) (Float32.castToFloat stop_db)).map
    Float.castToFloat32

/-- The gain: `ellipticGain_f64` at the levels converted, itself converted. -/
def ellipticGain_f32 (n : ℕ) (ripple_db stop_db : Float32) : Float32 :=
  Float.castToFloat32
    (ellipticGain_f64 n (Float32.castToFloat ripple_db) (Float32.castToFloat stop_db))

/-- There are `poleCount n = n / 2 + n % 2` poles. -/
theorem length_ellipticPoles_f32 (n : ℕ) (ripple_db stop_db : Float32) :
    (ellipticPoles_f32 n ripple_db stop_db).length = poleCount n := by
  rw [ellipticPoles_f32, List.length_map, length_ellipticPoles_f64]

/-- There are `n / 2` zeros. -/
theorem length_ellipticZeros_f32 (n : ℕ) (ripple_db stop_db : Float32) :
    (ellipticZeros_f32 n ripple_db stop_db).length = n / 2 := by
  rw [ellipticZeros_f32, List.length_map, length_ellipticZeros_f64]

/-! ## The code -/

/-- **`elliptic_selectivity_f32` never fails**, for any arguments: it returns `0` for `n = 0`, and
otherwise the `k` of `ellipticDegree_f64` at the two levels converted to binary64, converted to
binary32. -/
theorem elliptic_selectivity_f32_spec (n : Std.Usize) (ripple_db stop_db : Float32) :
    elliptic.elliptic_selectivity_f32 n ripple_db stop_db ⦃ fun r =>
      (n.val = 0 → r = zero_f32) ∧
      (0 < n.val → r = Float.castToFloat32
        (ellipticDegree_f64 n.val (Float32.castToFloat ripple_db)
          (Float32.castToFloat stop_db)).k) ⦄ := by
  unfold elliptic.elliptic_selectivity_f32
  split
  · rename_i h0
    have h0' : n.val = 0 := by simp [h0]
    simp only [WP.spec_ok]
    exact ⟨fun _ => rfl, fun h => by omega⟩
  · rename_i h0
    have h0' : n.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
    simp only [lift, bind_ok, degree_f64_eq, WP.spec_ok]
    exact ⟨fun h => absurd h h0', fun _ => trivial⟩

/-- The loop over the pairs, from `0`: never fails; the first `n / 2` entries of `poles` become
`ellipticPole_f64 n t i` and those of `zeros` `ellipticZero_f64 n t i`, converted, the rest are
unchanged, and `g` is multiplied by `(re * re + im * im) / (w * w)` of each pole and zero `w`, in order. -/
theorem elliptic_f32_loop_spec (n : Std.Usize) (poles : Slice ComplexF32) (zeros : Slice Float32)
    (t : elliptic.DegreeF64) (g : Float) (pairs : Std.Usize) (hp : pairs.val = n.val / 2)
    (hlen : pairs.val ≤ poles.length) (hzlen : pairs.val ≤ zeros.length) :
    elliptic.elliptic_f32_loop n poles zeros pairs t.k t.kp t.kk (castNat_f64 n.val)
      (ellipticOffset_f64 n.val t) g 0#usize ⦃ fun o =>
      o.1.val = (List.range pairs.val).map (cnarrow ∘ ellipticPole_f64 n.val t) ++
        poles.val.drop pairs.val ∧
      o.2.1.val = (List.range pairs.val).map (Float.castToFloat32 ∘ ellipticZero_f64 n.val t) ++
        zeros.val.drop pairs.val ∧
      o.2.2 = (List.range pairs.val).foldl
        (fun g i => g * (cnormSqr_f64 (ellipticPole_f64 n.val t i) /
          (ellipticZero_f64 n.val t i * ellipticZero_f64 n.val t i))) g ⦄ := by
  unfold elliptic.elliptic_f32_loop
  apply loop.spec_decr_nat (fun x => pairs.val - x.2.2.2.val)
    (fun x => x.1.length = poles.length ∧ x.2.1.length = zeros.length ∧
      x.2.2.2.val ≤ pairs.val ∧
      x.1.val = (List.range x.2.2.2.val).map (cnarrow ∘ ellipticPole_f64 n.val t) ++
        poles.val.drop x.2.2.2.val ∧
      x.2.1.val = (List.range x.2.2.2.val).map (Float.castToFloat32 ∘ ellipticZero_f64 n.val t) ++
        zeros.val.drop x.2.2.2.val ∧
      x.2.2.1 = (List.range x.2.2.2.val).foldl
        (fun g i => g * (cnormSqr_f64 (ellipticPole_f64 n.val t i) /
          (ellipticZero_f64 n.val t i * ellipticZero_f64 n.val t i))) g)
  · rintro ⟨o, z, g1, j⟩ ⟨hl, hzl, hj, ho, hz, hg⟩
    simp only at hl hzl hj ho hz hg
    simp only [elliptic.elliptic_f32_loop.body]
    split
    · rename_i hlt
      have hjp : j.val < pairs.val := by scalar_tac
      have hjl : j.val < poles.val.length := by scalar_tac
      have hjz : j.val < zeros.val.length := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hi3' : i3.val = n.val - (2 * j.val + 1) := by omega
      simp only [lift, bind_ok, usize_toFloat_eq_castNat_f64, hi3', elliptic_pair_f64_eq, narrow_eq]
      step as ⟨o1, ho1⟩
      step as ⟨z1, hz1⟩
      step as ⟨k, hk⟩
      refine ⟨by simp [ho1, hl], by simp [hz1, hzl], by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · rw [ho1, Slice.set_val_eq, ho, hk, noise.set_append_drop _ _ _ (by simp) hjl,
          List.range_succ, List.map_append, List.append_assoc]
        rfl
      · rw [hz1, Slice.set_val_eq, hz, hk, noise.set_append_drop _ _ _ (by simp) hjz,
          List.range_succ, List.map_append, List.append_assoc]
        rfl
      · rw [hk, List.range_succ, List.foldl_append, ← hg]
        rfl
    · simp only [WP.spec_ok]
      have hjn : j.val = pairs.val := by scalar_tac
      rw [ho, hz, hg, hjn]
      exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩

/-- **`elliptic_f32` never fails**, for any arguments. When `n = 0`, or `poles` has fewer than
`poleCount n = n / 2 + n % 2` entries, or `zeros` fewer than `n / 2`, it returns `0` and both come
back unchanged; otherwise it returns `ellipticGain_f32 n ripple_db stop_db`, the first
`poleCount n` entries of `poles` become `ellipticPoles_f32 n ripple_db stop_db`, the first `n / 2`
entries of `zeros` become `ellipticZeros_f32 n ripple_db stop_db`, and the rest are unchanged. -/
theorem elliptic_f32_spec (n : Std.Usize) (ripple_db stop_db : Float32) (poles : Slice ComplexF32)
    (zeros : Slice Float32) :
    elliptic.elliptic_f32 n ripple_db stop_db poles zeros ⦃ fun res =>
      (n.val = 0 ∨ poles.length < poleCount n.val ∨ zeros.length < n.val / 2 →
        res.1 = zero_f32 ∧ res.2.1 = poles ∧ res.2.2 = zeros) ∧
      (0 < n.val → poleCount n.val ≤ poles.length → n.val / 2 ≤ zeros.length →
        res.1 = ellipticGain_f32 n.val ripple_db stop_db ∧
        res.2.1.val =
          ellipticPoles_f32 n.val ripple_db stop_db ++ poles.val.drop (poleCount n.val) ∧
        res.2.2.val =
          ellipticZeros_f32 n.val ripple_db stop_db ++ zeros.val.drop (n.val / 2)) ⦄ := by
  unfold elliptic.elliptic_f32
  dsimp only
  step as ⟨pairs, hpairs⟩
  split
  · rename_i h0
    have h0' : n.val = 0 := by simp [h0]
    simp only [WP.spec_ok]
    exact ⟨fun _ => ⟨rfl, trivial, trivial⟩, fun h => by omega⟩
  · rename_i h0
    have h0' : n.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
    obtain ⟨c, hc, hcv⟩ := delay.exists_ok_of_spec (pole_count_eq n)
    rw [hc, bind_ok]
    split
    · rename_i hlt
      have hlt' : poles.length < poleCount n.val := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨fun _ => ⟨rfl, trivial, trivial⟩, fun _ h => by omega⟩
    · rename_i hge
      have hge' : poleCount n.val ≤ poles.length := by scalar_tac
      split
      · rename_i hlt
        have hlt' : zeros.length < n.val / 2 := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨fun _ => ⟨rfl, trivial, trivial⟩, fun _ _ h => by omega⟩
      · rename_i hzge
        have hzge' : n.val / 2 ≤ zeros.length := by scalar_tac
        have hcount : poleCount n.val = n.val / 2 + n.val % 2 := rfl
        simp only [degree_f64_eq, landen_f64_eq, jacobi_f64_eq, libm.math.sqrt.sqrt, lift,
          bind_ok, usize_toFloat_eq_castNat_f64]
        step as ⟨r, hr⟩
        have hloop (g : Float) := delay.exists_ok_of_spec (elliptic_f32_loop_spec n poles zeros
          (ellipticDegree_f64 n.val (Float32.castToFloat ripple_db)
            (Float32.castToFloat stop_db)) g pairs hpairs (by omega) (by omega))
        split
        · rename_i h1
          have h1' : n.val % 2 = 1 := by rw [← hr, h1]; rfl
          rw [bind_ok]
          obtain ⟨⟨o, z, g⟩, ho, hov, hzv, hg⟩ := hloop one_f64
          simp only at hov hzv hg
          erw [ho]
          rw [bind_ok]
          have hol : o.val.length = poles.val.length := by
            rw [hov]; simp; scalar_tac
          have hpl : pairs.val < poles.val.length := by scalar_tac
          simp only [narrow_eq, bind_ok]
          step as ⟨o1, ho1⟩
          refine ⟨fun h => by omega, fun _ _ _ => ⟨?_, ?_, ?_⟩⟩
          · simp only [ellipticGain_f32, ellipticGain_f64, h1', ↓reduceIte, ← hpairs, ← hg]
            rfl
          · rw [ho1, Slice.set_val_eq, hov, noise.set_append_drop _ _ _ (by simp) hpl]
            simp only [ellipticPoles_f32, ellipticPoles_f64, List.map_append, List.map_map,
              hcount, h1', hpairs, ↓reduceIte, List.append_assoc]
            rfl
          · rw [hzv, hpairs, ellipticZeros_f32, ellipticZeros_f64, List.map_map]
        · rename_i h1
          have h1' : n.val % 2 = 0 := by
            have : n.val % 2 ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [hr, h]; rfl))
            omega
          rw [bind_ok]
          obtain ⟨⟨o, z, g⟩, ho, hov, hzv, hg⟩ := hloop (one_f64 / libm.sqrtModel_f64 (one_f64 +
            (ellipticDegree_f64 n.val (Float32.castToFloat ripple_db)
            (Float32.castToFloat stop_db)).ep *
              (ellipticDegree_f64 n.val (Float32.castToFloat ripple_db)
            (Float32.castToFloat stop_db)).ep))
          simp only at hov hzv hg
          erw [ho]
          rw [bind_ok]
          simp only [bind_ok]
          change (ok _) ⦃ _ ⦄
          rw [WP.spec_ok]
          refine ⟨fun h => by omega, fun _ _ _ => ⟨?_, ?_, ?_⟩⟩
          · simp [ellipticGain_f32, ellipticGain_f64, h1', ← hpairs, ← hg]
          · simp [hov, ellipticPoles_f32, ellipticPoles_f64, hcount, h1', hpairs]
          · rw [hzv, hpairs, ellipticZeros_f32, ellipticZeros_f64, List.map_map]

end conjure_dsp_lib.prototype

end
