module

public import ConjureDSPLib.Prototype.SpecF32
public import ConjureDSPLib.Noise.Basic
public import ConjureDSPLib.Delay.Basic

/-!
# The Chebyshev prototypes in f32: what the translated Rust does

About `chebyshev1_f32`, `chebyshev2_f32` and `ripple_factor_f32` from
`src/prototype/chebyshev.rs`, as Aeneas translated them, each operation in Lean's `Float32` (IEEE
binary32), with libm's `sinf`, `cosf`, `sinhf`, `coshf`, `asinhf`, `expm1f` and `sqrtf` modeled as
unknown functions. This file proves:

1. `ripple_factor_f32_eq`: never fails, and returns exactly `rippleFactor_f32 db`.
2. `chebyshev1_f32_spec`: never fails, for any arguments. For `n ≥ 1` and at least
   `n / 2 + n % 2` entries, it returns `chebyshev1Gain_f32 n ripple_db`, the first entries become
   `chebyshev1Poles_f32 n ripple_db`, and the rest are unchanged; otherwise it returns `0` and
   `poles` is unchanged.
3. `chebyshev2_f32_spec`: the same for type II, with `chebyshev2Poles_f32`, `chebyshev2Zeros_f32`
   and `chebyshev2Gain_f32`, when `zeros` has at least `n / 2` entries.
4. On the way: `length_chebyshev1Poles_f32`, `length_chebyshev2Poles_f32`,
   `length_chebyshev2Zeros_f32` and the loop specs `chebyshev1_f32_loop_spec` and
   `chebyshev2_f32_loop_spec`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex
open conjure_dsp_lib.gain (castNat_f32 usize_toFloat32_eq_castNat_f32)

namespace conjure_dsp_lib.prototype

/-! ## The formulas -/

/-- The binary32 number 10 (bits `0x41200000`). -/
def ten_f32 : Float32 := Float32.ofBits 0x41200000

/-- The ripple factor of `db` decibels in binary32: `sqrt(expm1(db * LN_10 / 10))`,
multiplication first. -/
def rippleFactor_f32 (db : Float32) : Float32 :=
  libm.sqrtModel_f32 (libm.expm1Model_f32 (db * core.f32.consts.LN_10 / ten_f32))

/-- `(-(sinh a * sin θ), cosh a * cos θ)` in binary32, with `θ = pairAngle_f32 n i`: the type I
pole of pair `i`, and the reciprocal of the type II one before the division. -/
def chebyshevPole_f32 (n : ℕ) (a : Float32) (i : ℕ) : ComplexF32 :=
  { re := -(libm.sinhModel_f32 a * libm.sinModel_f32 (pairAngle_f32 n i)),
    im := libm.coshModel_f32 a * libm.cosModel_f32 (pairAngle_f32 n i) }

/-- Type I: `a = asinh(1 / eps) / n`, with `eps = rippleFactor_f32 ripple_db`. -/
def chebyshev1A_f32 (n : ℕ) (ripple_db : Float32) : Float32 :=
  libm.asinhModel_f32 (one_f32 / rippleFactor_f32 ripple_db) / castNat_f32 n

/-- The stored type I poles: `chebyshevPole_f32 n a i` for `i < n / 2`, then, for odd `n`, the
real pole `(-(sinh a), 0)`. -/
def chebyshev1Poles_f32 (n : ℕ) (ripple_db : Float32) : List ComplexF32 :=
  (List.range (n / 2)).map (chebyshevPole_f32 n (chebyshev1A_f32 n ripple_db)) ++
    if n % 2 = 1 then
      [{ re := -libm.sinhModel_f32 (chebyshev1A_f32 n ripple_db), im := zero_f32 }] else []

/-- The type I gain: starting from `1` for odd `n` and `1 / sqrt(1 + eps * eps)` for even `n`,
multiplied by `re * re + im * im` of each pair's pole, in index order, then, for odd `n`, by minus
the real pole's real part. -/
def chebyshev1Gain_f32 (n : ℕ) (ripple_db : Float32) : Float32 :=
  let eps := rippleFactor_f32 ripple_db
  let a := chebyshev1A_f32 n ripple_db
  let g := (List.range (n / 2)).foldl (fun g i => g * cnormSqr_f32 (chebyshevPole_f32 n a i))
    (if n % 2 = 1 then one_f32 else one_f32 / libm.sqrtModel_f32 (one_f32 + eps * eps))
  if n % 2 = 1 then g * -(-libm.sinhModel_f32 a) else g

/-- Type II: `a = asinh(es) / n`, with `es = rippleFactor_f32 stop_db`. -/
def chebyshev2A_f32 (n : ℕ) (stop_db : Float32) : Float32 :=
  libm.asinhModel_f32 (rippleFactor_f32 stop_db) / castNat_f32 n

/-- The type II pole of pair `i`: `(pr / m, pi / m)`, with `(pr, pi) = chebyshevPole_f32 n a i` and
`m = pr * pr + pi * pi`. -/
def chebyshev2Pole_f32 (n : ℕ) (a : Float32) (i : ℕ) : ComplexF32 :=
  { re := (chebyshevPole_f32 n a i).re / cnormSqr_f32 (chebyshevPole_f32 n a i),
    im := (chebyshevPole_f32 n a i).im / cnormSqr_f32 (chebyshevPole_f32 n a i) }

/-- The type II zero of pair `i`: `1 / cos θ`, with `θ = pairAngle_f32 n i`. -/
def chebyshev2Zero_f32 (n i : ℕ) : Float32 := one_f32 / libm.cosModel_f32 (pairAngle_f32 n i)

/-- The stored type II poles: `chebyshev2Pole_f32 n a i` for `i < n / 2`, then, for odd `n`, the
real pole `(-(1 / sinh a), 0)`. -/
def chebyshev2Poles_f32 (n : ℕ) (stop_db : Float32) : List ComplexF32 :=
  (List.range (n / 2)).map (chebyshev2Pole_f32 n (chebyshev2A_f32 n stop_db)) ++
    if n % 2 = 1 then
      [{ re := -(one_f32 / libm.sinhModel_f32 (chebyshev2A_f32 n stop_db)), im := zero_f32 }]
    else []

/-- The stored type II zeros: `chebyshev2Zero_f32 n i` for `i < n / 2`. -/
def chebyshev2Zeros_f32 (n : ℕ) : List Float32 := (List.range (n / 2)).map (chebyshev2Zero_f32 n)

/-- The type II gain: starting from `1`, multiplied by `(re * re + im * im) / (w * w)` of each
pair's pole and zero `w`, in index order, then, for odd `n`, by minus the real pole's real part. -/
def chebyshev2Gain_f32 (n : ℕ) (stop_db : Float32) : Float32 :=
  let a := chebyshev2A_f32 n stop_db
  let g := (List.range (n / 2)).foldl (fun g i => g * (cnormSqr_f32 (chebyshev2Pole_f32 n a i) /
    (chebyshev2Zero_f32 n i * chebyshev2Zero_f32 n i))) one_f32
  if n % 2 = 1 then g * -(-(one_f32 / libm.sinhModel_f32 a)) else g

/-- There are `poleCount n = n / 2 + n % 2` type I poles. -/
theorem length_chebyshev1Poles_f32 (n : ℕ) (ripple_db : Float32) :
    (chebyshev1Poles_f32 n ripple_db).length = poleCount n := by
  unfold chebyshev1Poles_f32 poleCount
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- There are `poleCount n = n / 2 + n % 2` type II poles. -/
theorem length_chebyshev2Poles_f32 (n : ℕ) (stop_db : Float32) :
    (chebyshev2Poles_f32 n stop_db).length = poleCount n := by
  unfold chebyshev2Poles_f32 poleCount
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- There are `n / 2` type II zeros. -/
theorem length_chebyshev2Zeros_f32 (n : ℕ) : (chebyshev2Zeros_f32 n).length = n / 2 := by
  simp [chebyshev2Zeros_f32]

/-! ## The code -/

/-- `ripple_factor_f32` never fails, and returns exactly `rippleFactor_f32 db`. -/
theorem ripple_factor_f32_eq (db : Float32) :
    chebyshev.ripple_factor_f32 db = ok (rippleFactor_f32 db) := by
  unfold chebyshev.ripple_factor_f32
  rw [libm.math.expm1f.expm1f, bind_ok]
  rfl

/-- The type I loop, from `0`: never fails; the first `n / 2` entries become
`chebyshevPole_f32 n a i`, the rest are unchanged, and `g` is multiplied by
`re * re + im * im` of each, in order. -/
theorem chebyshev1_f32_loop_spec (n : Std.Usize) (poles : Slice ComplexF32) (a g : Float32)
    (pairs : Std.Usize) (hp : pairs.val = n.val / 2) (hlen : pairs.val ≤ poles.length) :
    chebyshev.chebyshev1_f32_loop n poles (libm.sinhModel_f32 a) (libm.coshModel_f32 a) g pairs
      0#usize ⦃ fun o =>
      o.1.val = (List.range pairs.val).map (chebyshevPole_f32 n.val a) ++
        poles.val.drop pairs.val ∧
      o.2 = (List.range pairs.val).foldl
        (fun g i => g * cnormSqr_f32 (chebyshevPole_f32 n.val a i)) g ⦄ := by
  unfold chebyshev.chebyshev1_f32_loop
  apply loop.spec_decr_nat (fun x => pairs.val - x.2.2.val)
    (fun x => x.1.length = poles.length ∧ x.2.2.val ≤ pairs.val ∧
      x.1.val = (List.range x.2.2.val).map (chebyshevPole_f32 n.val a) ++
        poles.val.drop x.2.2.val ∧
      x.2.1 = (List.range x.2.2.val).foldl
        (fun g i => g * cnormSqr_f32 (chebyshevPole_f32 n.val a i)) g)
  · rintro ⟨o, g1, j⟩ ⟨hl, hj, ho, hg⟩
    simp only at hl hj ho hg
    simp only [chebyshev.chebyshev1_f32_loop.body]
    split
    · rename_i hlt
      have hjp : j.val < pairs.val := by scalar_tac
      have hjl : j.val < poles.val.length := by scalar_tac
      obtain ⟨θ, hθ, hθv⟩ := delay.exists_ok_of_spec (pair_angle_f32_eq n j (by omega))
      rw [hθ, bind_ok, libm.math.sinf.sinf, libm.math.cosf.cosf, bind_ok, bind_ok]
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
      simp only [ripple_factor_f32_eq, libm.math.asinhf.asinhf, libm.math.sinhf.sinhf,
        libm.math.coshf.coshf, libm.math.sqrt.sqrtf, lift, bind_ok, usize_toFloat32_eq_castNat_f32]
      step as ⟨r, hr⟩
      have hloop (g : Float32) (pairs : Std.Usize) (hpairs : pairs.val = n.val / 2) :=
        delay.exists_ok_of_spec (chebyshev1_f32_loop_spec n poles
          (chebyshev1A_f32 n.val ripple_db) g pairs hpairs (by omega))
      split
      · rename_i h1
        have h1' : n.val % 2 = 1 := by rw [← hr, h1]; rfl
        rw [bind_ok]
        step as ⟨pairs, hpairs⟩
        obtain ⟨⟨o, g1⟩, ho, hov, hg⟩ := hloop one_f32 pairs hpairs
        simp only at hov hg
        erw [ho]
        rw [bind_ok]
        have hol : o.val.length = poles.val.length := by
          rw [hov]; simp; scalar_tac
        have hpl : pairs.val < poles.val.length := by scalar_tac
        step as ⟨o1, ho1⟩
        refine ⟨fun h => by omega, fun _ _ => ⟨?_, ?_⟩⟩
        · simp only [chebyshev1Gain_f32, h1', ↓reduceIte, ← hpairs, ← hg]
          rfl
        · rw [ho1, Slice.set_val_eq, hov, noise.set_append_drop _ _ _ (by simp) hpl]
          simp only [chebyshev1Poles_f32, hcount, h1', hpairs, ↓reduceIte, List.append_assoc,
            List.singleton_append]
          rfl
      · rename_i h1
        have h1' : n.val % 2 = 0 := by
          have : n.val % 2 ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [hr, h]; rfl))
          omega
        rw [bind_ok]
        step as ⟨pairs, hpairs⟩
        obtain ⟨⟨o, g1⟩, ho, hov, hg⟩ := hloop (one_f32 / libm.sqrtModel_f32 (one_f32 +
          rippleFactor_f32 ripple_db * rippleFactor_f32 ripple_db)) pairs hpairs
        simp only at hov hg
        erw [ho]
        rw [bind_ok]
        change (ok _) ⦃ _ ⦄
        rw [WP.spec_ok]
        refine ⟨fun h => by omega, fun _ _ => ⟨?_, ?_⟩⟩
        · simp [chebyshev1Gain_f32, h1', ← hpairs, ← hg]
        · simp [hov, chebyshev1Poles_f32, hcount, h1', hpairs]

/-- The type II loop, from `0`: never fails; the first `n / 2` entries of `poles` become
`chebyshev2Pole_f32 n a i` and those of `zeros` `chebyshev2Zero_f32 n i`, the rest are unchanged,
and `g` is multiplied by `(re * re + im * im) / (w * w)` of each pole and zero `w`, in order. -/
theorem chebyshev2_f32_loop_spec (n : Std.Usize) (poles : Slice ComplexF32) (zeros : Slice Float32)
    (a g : Float32) (pairs : Std.Usize) (hp : pairs.val = n.val / 2)
    (hlen : pairs.val ≤ poles.length) (hzlen : pairs.val ≤ zeros.length) :
    chebyshev.chebyshev2_f32_loop n poles zeros pairs (libm.sinhModel_f32 a)
      (libm.coshModel_f32 a) g 0#usize ⦃ fun o =>
      o.1.val = (List.range pairs.val).map (chebyshev2Pole_f32 n.val a) ++
        poles.val.drop pairs.val ∧
      o.2.1.val = (List.range pairs.val).map (chebyshev2Zero_f32 n.val) ++
        zeros.val.drop pairs.val ∧
      o.2.2 = (List.range pairs.val).foldl
        (fun g i => g * (cnormSqr_f32 (chebyshev2Pole_f32 n.val a i) /
          (chebyshev2Zero_f32 n.val i * chebyshev2Zero_f32 n.val i))) g ⦄ := by
  unfold chebyshev.chebyshev2_f32_loop
  apply loop.spec_decr_nat (fun x => pairs.val - x.2.2.2.val)
    (fun x => x.1.length = poles.length ∧ x.2.1.length = zeros.length ∧
      x.2.2.2.val ≤ pairs.val ∧
      x.1.val = (List.range x.2.2.2.val).map (chebyshev2Pole_f32 n.val a) ++
        poles.val.drop x.2.2.2.val ∧
      x.2.1.val = (List.range x.2.2.2.val).map (chebyshev2Zero_f32 n.val) ++
        zeros.val.drop x.2.2.2.val ∧
      x.2.2.1 = (List.range x.2.2.2.val).foldl
        (fun g i => g * (cnormSqr_f32 (chebyshev2Pole_f32 n.val a i) /
          (chebyshev2Zero_f32 n.val i * chebyshev2Zero_f32 n.val i))) g)
  · rintro ⟨o, z, g1, j⟩ ⟨hl, hzl, hj, ho, hz, hg⟩
    simp only at hl hzl hj ho hz hg
    simp only [chebyshev.chebyshev2_f32_loop.body]
    split
    · rename_i hlt
      have hjp : j.val < pairs.val := by scalar_tac
      have hjl : j.val < poles.val.length := by scalar_tac
      have hjz : j.val < zeros.val.length := by scalar_tac
      obtain ⟨θ, hθ, hθv⟩ := delay.exists_ok_of_spec (pair_angle_f32_eq n j (by omega))
      rw [hθ, bind_ok, libm.math.sinf.sinf, libm.math.cosf.cosf, bind_ok, bind_ok]
      step as ⟨o1, ho1⟩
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
        simp only [ripple_factor_f32_eq, libm.math.asinhf.asinhf, libm.math.sinhf.sinhf,
          libm.math.coshf.coshf, lift, bind_ok, usize_toFloat32_eq_castNat_f32]
        obtain ⟨⟨o, z, g⟩, ho, hov, hzv, hg⟩ := delay.exists_ok_of_spec
          (chebyshev2_f32_loop_spec n poles zeros (chebyshev2A_f32 n.val stop_db) one_f32 pairs
            hpairs (by omega) (by omega))
        simp only at hov hzv hg
        erw [ho]
        rw [bind_ok]
        step as ⟨r, hr⟩
        have hzeros : z.val = chebyshev2Zeros_f32 n.val ++ zeros.val.drop (n.val / 2) := by
          rw [hzv, hpairs]; rfl
        have hol : o.val.length = poles.val.length := by
          rw [hov]; simp; scalar_tac
        split
        · rename_i h1
          have h1' : n.val % 2 = 1 := by rw [← hr, h1]; rfl
          have hpl : pairs.val < poles.val.length := by scalar_tac
          step as ⟨o1, ho1⟩
          refine ⟨fun h => by omega, fun _ _ _ => ⟨?_, ?_, hzeros⟩⟩
          · simp only [chebyshev2Gain_f32, h1', ↓reduceIte, ← hpairs, ← hg]
            rfl
          · rw [ho1, Slice.set_val_eq, hov, noise.set_append_drop _ _ _ (by simp) hpl]
            simp only [chebyshev2Poles_f32, hcount, h1', hpairs, ↓reduceIte, List.append_assoc,
              List.singleton_append]
            rfl
        · rename_i h1
          have h1' : n.val % 2 = 0 := by
            have : n.val % 2 ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [hr, h]; rfl))
            omega
          simp only [WP.spec_ok]
          refine ⟨fun h => by omega, fun _ _ _ => ⟨?_, ?_, hzeros⟩⟩
          · simp [chebyshev2Gain_f32, h1', ← hpairs, ← hg]
          · simp [hov, chebyshev2Poles_f32, hcount, h1', hpairs]

end conjure_dsp_lib.prototype

end
