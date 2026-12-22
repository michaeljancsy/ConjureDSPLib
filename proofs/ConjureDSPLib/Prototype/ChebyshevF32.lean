module

public import ConjureDSPLib.Prototype.SpecF32
public import ConjureDSPLib.Prototype.ChebyshevF64

/-!
# The Chebyshev prototypes in f32: what the translated Rust does

About `chebyshev1_f32` and `chebyshev2_f32` from `src/prototype/chebyshev.rs`, as Aeneas translated
them: they compute in Lean's `Float` (IEEE binary64), as the f64 functions do on the level converted
to binary64 (exactly, `castToFloat_real`), and convert each finished value to binary32 (rounding to
nearest, `castToFloat32_real`). This file proves:

1. `chebyshev1_f32_spec`: never fails, for any arguments. For `n ≥ 1` and at least
   `n / 2 + n % 2` entries, it returns `chebyshev1Gain_f32 n ripple_db`, the first entries become
   `chebyshev1Poles_f32 n ripple_db`, and the rest are unchanged; otherwise it returns `0` and
   `poles` is unchanged.
2. `chebyshev2_f32_spec`: the same for type II, with `chebyshev2Poles_f32`, `chebyshev2Zeros_f32`
   and `chebyshev2Gain_f32`, when `zeros` has at least `n / 2` entries.
3. On the way: `length_chebyshev1Poles_f32`, `length_chebyshev2Poles_f32`,
   `length_chebyshev2Zeros_f32` and the loop specs `chebyshev1_f32_loop_spec` and
   `chebyshev2_f32_loop_spec`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex
open conjure_dsp_lib.gain (castNat_f64 usize_toFloat_eq_castNat_f64)

namespace conjure_dsp_lib.prototype

/-! ## The formulas -/

/-- The stored type I poles: `chebyshev1Poles_f64` at the ripple converted to binary64, each
converted to binary32. -/
def chebyshev1Poles_f32 (n : ℕ) (ripple_db : Float32) : List ComplexF32 :=
  (chebyshev1Poles_f64 n (Float32.castToFloat ripple_db)).map cnarrow

/-- The type I gain: `chebyshev1Gain_f64` at the ripple converted, itself converted. -/
def chebyshev1Gain_f32 (n : ℕ) (ripple_db : Float32) : Float32 :=
  Float.castToFloat32 (chebyshev1Gain_f64 n (Float32.castToFloat ripple_db))

/-- The stored type II poles: `chebyshev2Poles_f64` at the level converted to binary64, each
converted to binary32. -/
def chebyshev2Poles_f32 (n : ℕ) (stop_db : Float32) : List ComplexF32 :=
  (chebyshev2Poles_f64 n (Float32.castToFloat stop_db)).map cnarrow

/-- The stored type II zeros: `chebyshev2Zeros_f64`, each converted to binary32. -/
def chebyshev2Zeros_f32 (n : ℕ) : List Float32 := (chebyshev2Zeros_f64 n).map Float.castToFloat32

/-- The type II gain: `chebyshev2Gain_f64` at the level converted, itself converted. -/
def chebyshev2Gain_f32 (n : ℕ) (stop_db : Float32) : Float32 :=
  Float.castToFloat32 (chebyshev2Gain_f64 n (Float32.castToFloat stop_db))

/-- There are `poleCount n = n / 2 + n % 2` type I poles. -/
theorem length_chebyshev1Poles_f32 (n : ℕ) (ripple_db : Float32) :
    (chebyshev1Poles_f32 n ripple_db).length = poleCount n := by
  rw [chebyshev1Poles_f32, List.length_map, length_chebyshev1Poles_f64]

/-- There are `poleCount n = n / 2 + n % 2` type II poles. -/
theorem length_chebyshev2Poles_f32 (n : ℕ) (stop_db : Float32) :
    (chebyshev2Poles_f32 n stop_db).length = poleCount n := by
  rw [chebyshev2Poles_f32, List.length_map, length_chebyshev2Poles_f64]

/-- There are `n / 2` type II zeros. -/
theorem length_chebyshev2Zeros_f32 (n : ℕ) : (chebyshev2Zeros_f32 n).length = n / 2 := by
  rw [chebyshev2Zeros_f32, List.length_map, length_chebyshev2Zeros_f64]

/-! ## The code -/

/-- The type I loop, from `0`: never fails; the first `n / 2` entries become
`chebyshevPole_f64 n a i` converted, the rest are unchanged, and `g` is multiplied by
`re * re + im * im` of each, in order. -/
theorem chebyshev1_f32_loop_spec (n : Std.Usize) (poles : Slice ComplexF32) (a g : Float)
    (pairs : Std.Usize) (hp : pairs.val = n.val / 2) (hlen : pairs.val ≤ poles.length) :
    chebyshev.chebyshev1_f32_loop n poles (libm.sinhModel_f64 a) (libm.coshModel_f64 a) g pairs
      0#usize ⦃ fun o =>
      o.1.val = (List.range pairs.val).map (cnarrow ∘ chebyshevPole_f64 n.val a) ++
        poles.val.drop pairs.val ∧
      o.2 = (List.range pairs.val).foldl
        (fun g i => g * cnormSqr_f64 (chebyshevPole_f64 n.val a i)) g ⦄ := by
  unfold chebyshev.chebyshev1_f32_loop
  apply loop.spec_decr_nat (fun x => pairs.val - x.2.2.val)
    (fun x => x.1.length = poles.length ∧ x.2.2.val ≤ pairs.val ∧
      x.1.val = (List.range x.2.2.val).map (cnarrow ∘ chebyshevPole_f64 n.val a) ++
        poles.val.drop x.2.2.val ∧
      x.2.1 = (List.range x.2.2.val).foldl
        (fun g i => g * cnormSqr_f64 (chebyshevPole_f64 n.val a i)) g)
  · rintro ⟨o, g1, j⟩ ⟨hl, hj, ho, hg⟩
    simp only at hl hj ho hg
    simp only [chebyshev.chebyshev1_f32_loop.body]
    split
    · rename_i hlt
      have hjp : j.val < pairs.val := by scalar_tac
      have hjl : j.val < poles.val.length := by scalar_tac
      obtain ⟨θ, hθ, hθv⟩ := delay.exists_ok_of_spec (pair_angle_f64_eq n j (by omega))
      rw [hθ, bind_ok, libm.math.sin.sin, libm.math.cos.cos, bind_ok, bind_ok, narrow_eq,
        bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨k, hk⟩
      refine ⟨by simp [ho1, hl], by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [ho1, Slice.set_val_eq, ho, hk, noise.set_append_drop _ _ _ (by simp) hjl,
          List.range_succ, List.map_append, List.append_assoc, hθv]
        rfl
      · rw [hk, List.range_succ, List.foldl_append, ← hg, hθv]
        rfl
    · simp only [WP.spec_ok]
      have hjn : j.val = pairs.val := by scalar_tac
      rw [ho, hg, hjn]
      exact ⟨rfl, rfl⟩
  · exact ⟨rfl, by simp, by simp, by simp⟩

/-- **`chebyshev1_f32` never fails**, for any arguments. When `n = 0` or `poles` has fewer than
`poleCount n = n / 2 + n % 2` entries, it returns `0` and `poles` comes back unchanged; otherwise
it returns `chebyshev1Gain_f32 n ripple_db`, the first `poleCount n` entries become
`chebyshev1Poles_f32 n ripple_db`, and the rest are unchanged. -/
theorem chebyshev1_f32_spec (n : Std.Usize) (ripple_db : Float32) (poles : Slice ComplexF32) :
    chebyshev.chebyshev1_f32 n ripple_db poles ⦃ fun res =>
      (n.val = 0 ∨ poles.length < poleCount n.val → res.1 = zero_f32 ∧ res.2 = poles) ∧
      (0 < n.val → poleCount n.val ≤ poles.length →
        res.1 = chebyshev1Gain_f32 n.val ripple_db ∧
        res.2.val =
          chebyshev1Poles_f32 n.val ripple_db ++ poles.val.drop (poleCount n.val)) ⦄ := by
  unfold chebyshev.chebyshev1_f32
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
      simp only [ripple_factor_f64_eq, libm.math.asinh.asinh, libm.math.sinh.sinh,
        libm.math.cosh.cosh, libm.math.sqrt.sqrt, lift, bind_ok, usize_toFloat_eq_castNat_f64]
      step as ⟨r, hr⟩
      have hloop (g : Float) (pairs : Std.Usize) (hpairs : pairs.val = n.val / 2) :=
        delay.exists_ok_of_spec (chebyshev1_f32_loop_spec n poles
          (chebyshev1A_f64 n.val (Float32.castToFloat ripple_db)) g pairs hpairs (by omega))
      split
      · rename_i h1
        have h1' : n.val % 2 = 1 := by rw [← hr, h1]; rfl
        rw [bind_ok]
        step as ⟨pairs, hpairs⟩
        obtain ⟨⟨o, g1⟩, ho, hov, hg⟩ := hloop one_f64 pairs hpairs
        simp only at hov hg
        erw [ho]
        rw [bind_ok]
        have hol : o.val.length = poles.val.length := by
          rw [hov]; simp; scalar_tac
        have hpl : pairs.val < poles.val.length := by scalar_tac
        simp only [narrow_eq, bind_ok]
        step as ⟨o1, ho1⟩
        refine ⟨fun h => by omega, fun _ _ => ⟨?_, ?_⟩⟩
        · simp only [chebyshev1Gain_f32, chebyshev1Gain_f64, h1', ↓reduceIte, ← hpairs, ← hg]
          rfl
        · rw [ho1, Slice.set_val_eq, hov, noise.set_append_drop _ _ _ (by simp) hpl]
          simp only [chebyshev1Poles_f32, chebyshev1Poles_f64, List.map_append, List.map_map,
            hcount, h1', hpairs, ↓reduceIte, List.append_assoc]
          rfl
      · rename_i h1
        have h1' : n.val % 2 = 0 := by
          have : n.val % 2 ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [hr, h]; rfl))
          omega
        rw [bind_ok]
        step as ⟨pairs, hpairs⟩
        obtain ⟨⟨o, g1⟩, ho, hov, hg⟩ := hloop (one_f64 / libm.sqrtModel_f64 (one_f64 +
          rippleFactor_f64 (Float32.castToFloat ripple_db) *
            rippleFactor_f64 (Float32.castToFloat ripple_db))) pairs hpairs
        simp only at hov hg
        erw [ho]
        rw [bind_ok]
        change (ok _) ⦃ _ ⦄
        rw [WP.spec_ok]
        refine ⟨fun h => by omega, fun _ _ => ⟨?_, ?_⟩⟩
        · simp [chebyshev1Gain_f32, chebyshev1Gain_f64, h1', ← hpairs, ← hg]
        · simp [hov, chebyshev1Poles_f32, chebyshev1Poles_f64, hcount, h1', hpairs]

/-- The type II loop, from `0`: never fails; the first `n / 2` entries of `poles` become
`chebyshev2Pole_f64 n a i` and those of `zeros` `chebyshev2Zero_f64 n i`, the rest are unchanged,
and `g` is multiplied by `(re * re + im * im) / (w * w)` of each pole and zero `w`, in order. -/
theorem chebyshev2_f32_loop_spec (n : Std.Usize) (poles : Slice ComplexF32) (zeros : Slice Float32)
    (a g : Float) (pairs : Std.Usize) (hp : pairs.val = n.val / 2)
    (hlen : pairs.val ≤ poles.length) (hzlen : pairs.val ≤ zeros.length) :
    chebyshev.chebyshev2_f32_loop n poles zeros pairs (libm.sinhModel_f64 a)
      (libm.coshModel_f64 a) g 0#usize ⦃ fun o =>
      o.1.val = (List.range pairs.val).map (cnarrow ∘ chebyshev2Pole_f64 n.val a) ++
        poles.val.drop pairs.val ∧
      o.2.1.val = (List.range pairs.val).map (Float.castToFloat32 ∘ chebyshev2Zero_f64 n.val) ++
        zeros.val.drop pairs.val ∧
      o.2.2 = (List.range pairs.val).foldl
        (fun g i => g * (cnormSqr_f64 (chebyshev2Pole_f64 n.val a i) /
          (chebyshev2Zero_f64 n.val i * chebyshev2Zero_f64 n.val i))) g ⦄ := by
  unfold chebyshev.chebyshev2_f32_loop
  apply loop.spec_decr_nat (fun x => pairs.val - x.2.2.2.val)
    (fun x => x.1.length = poles.length ∧ x.2.1.length = zeros.length ∧
      x.2.2.2.val ≤ pairs.val ∧
      x.1.val = (List.range x.2.2.2.val).map (cnarrow ∘ chebyshev2Pole_f64 n.val a) ++
        poles.val.drop x.2.2.2.val ∧
      x.2.1.val = (List.range x.2.2.2.val).map (Float.castToFloat32 ∘ chebyshev2Zero_f64 n.val) ++
        zeros.val.drop x.2.2.2.val ∧
      x.2.2.1 = (List.range x.2.2.2.val).foldl
        (fun g i => g * (cnormSqr_f64 (chebyshev2Pole_f64 n.val a i) /
          (chebyshev2Zero_f64 n.val i * chebyshev2Zero_f64 n.val i))) g)
  · rintro ⟨o, z, g1, j⟩ ⟨hl, hzl, hj, ho, hz, hg⟩
    simp only at hl hzl hj ho hz hg
    simp only [chebyshev.chebyshev2_f32_loop.body]
    split
    · rename_i hlt
      have hjp : j.val < pairs.val := by scalar_tac
      have hjl : j.val < poles.val.length := by scalar_tac
      have hjz : j.val < zeros.val.length := by scalar_tac
      obtain ⟨θ, hθ, hθv⟩ := delay.exists_ok_of_spec (pair_angle_f64_eq n j (by omega))
      rw [hθ, bind_ok, libm.math.sin.sin, libm.math.cos.cos, bind_ok, bind_ok, narrow_eq,
        bind_ok]
      step as ⟨o1, ho1⟩
      simp only [lift, bind_ok]
      step as ⟨z1, hz1⟩
      step as ⟨k, hk⟩
      refine ⟨by simp [ho1, hl], by simp [hz1, hzl], by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · rw [ho1, Slice.set_val_eq, ho, hk, noise.set_append_drop _ _ _ (by simp) hjl,
          List.range_succ, List.map_append, List.append_assoc, hθv]
        rfl
      · rw [hz1, Slice.set_val_eq, hz, hk, noise.set_append_drop _ _ _ (by simp) hjz,
          List.range_succ, List.map_append, List.append_assoc, hθv]
        rfl
      · rw [hk, List.range_succ, List.foldl_append, ← hg, hθv]
        rfl
    · simp only [WP.spec_ok]
      have hjn : j.val = pairs.val := by scalar_tac
      rw [ho, hz, hg, hjn]
      exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, by simp, by simp, by simp, by simp⟩

/-- **`chebyshev2_f32` never fails**, for any arguments. When `n = 0`, or `poles` has fewer than
`poleCount n = n / 2 + n % 2` entries, or `zeros` fewer than `n / 2`, it returns `0` and both come
back unchanged; otherwise it returns `chebyshev2Gain_f32 n stop_db`, the first `poleCount n`
entries of `poles` become `chebyshev2Poles_f32 n stop_db`, the first `n / 2` entries of `zeros`
become `chebyshev2Zeros_f32 n`, and the rest are unchanged. -/
theorem chebyshev2_f32_spec (n : Std.Usize) (stop_db : Float32) (poles : Slice ComplexF32)
    (zeros : Slice Float32) :
    chebyshev.chebyshev2_f32 n stop_db poles zeros ⦃ fun res =>
      (n.val = 0 ∨ poles.length < poleCount n.val ∨ zeros.length < n.val / 2 →
        res.1 = zero_f32 ∧ res.2.1 = poles ∧ res.2.2 = zeros) ∧
      (0 < n.val → poleCount n.val ≤ poles.length → n.val / 2 ≤ zeros.length →
        res.1 = chebyshev2Gain_f32 n.val stop_db ∧
        res.2.1.val =
          chebyshev2Poles_f32 n.val stop_db ++ poles.val.drop (poleCount n.val) ∧
        res.2.2.val = chebyshev2Zeros_f32 n.val ++ zeros.val.drop (n.val / 2)) ⦄ := by
  unfold chebyshev.chebyshev2_f32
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
        simp only [ripple_factor_f64_eq, libm.math.asinh.asinh, libm.math.sinh.sinh,
          libm.math.cosh.cosh, lift, bind_ok, usize_toFloat_eq_castNat_f64]
        obtain ⟨⟨o, z, g⟩, ho, hov, hzv, hg⟩ := delay.exists_ok_of_spec
          (chebyshev2_f32_loop_spec n poles zeros
            (chebyshev2A_f64 n.val (Float32.castToFloat stop_db))
            one_f64 pairs hpairs (by omega) (by omega))
        simp only at hov hzv hg
        erw [ho]
        rw [bind_ok]
        step as ⟨r, hr⟩
        have hzeros : z.val = chebyshev2Zeros_f32 n.val ++ zeros.val.drop (n.val / 2) := by
          rw [hzv, hpairs, chebyshev2Zeros_f32, chebyshev2Zeros_f64, List.map_map]
        have hol : o.val.length = poles.val.length := by
          rw [hov]; simp; scalar_tac
        split
        · rename_i h1
          have h1' : n.val % 2 = 1 := by rw [← hr, h1]; rfl
          have hpl : pairs.val < poles.val.length := by scalar_tac
          simp only [narrow_eq, bind_ok]
          step as ⟨o1, ho1⟩
          refine ⟨fun h => by omega, fun _ _ _ => ⟨?_, ?_, hzeros⟩⟩
          · simp only [chebyshev2Gain_f32, chebyshev2Gain_f64, h1', ↓reduceIte, ← hpairs, ← hg]
            rfl
          · rw [ho1, Slice.set_val_eq, hov, noise.set_append_drop _ _ _ (by simp) hpl]
            simp only [chebyshev2Poles_f32, chebyshev2Poles_f64, List.map_append, List.map_map,
            hcount, h1', hpairs, ↓reduceIte, List.append_assoc]
            rfl
        · rename_i h1
          have h1' : n.val % 2 = 0 := by
            have : n.val % 2 ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [hr, h]; rfl))
            omega
          simp only [bind_ok]
          change (ok _) ⦃ _ ⦄
          rw [WP.spec_ok]
          refine ⟨fun h => by omega, fun _ _ _ => ⟨?_, ?_, hzeros⟩⟩
          · simp [chebyshev2Gain_f32, chebyshev2Gain_f64, h1', ← hpairs, ← hg]
          · simp [hov, chebyshev2Poles_f32, chebyshev2Poles_f64, hcount, h1', hpairs]

end conjure_dsp_lib.prototype

end
