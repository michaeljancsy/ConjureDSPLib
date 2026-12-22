module

public import ConjureDSPLib.Prototype.SpecF64
public import ConjureDSPLib.Noise.Basic
public import ConjureDSPLib.Delay.Basic
public import ConjureDSPLib.Special.JacobiF64

/-!
# The elliptic prototype in f64: what the translated Rust does

About `elliptic_f64` and `elliptic_selectivity_f64` from `src/prototype/elliptic.rs`, as Aeneas
translated them, each operation in Lean's `Float` (IEEE binary64), with libm's functions modeled
as unknown functions. This file proves:

1. `elliptic_f64_spec`: never fails, for any arguments. For `n ≥ 1`, at least `n / 2 + n % 2`
   entries in `poles` and `n / 2` in `zeros`, it returns `ellipticGain_f64 n ripple_db stop_db`,
   the first entries become `ellipticPoles_f64` and `ellipticZeros_f64`, and the rest are
   unchanged; otherwise it returns `0` and both slices are unchanged.
2. `elliptic_selectivity_f64_spec`: never fails, and returns `0` for `n = 0` and otherwise the
   field `k` of `ellipticDegree_f64 n ripple_db stop_db`, the same `k` that `elliptic_f64` uses.
3. `thetaSteps_f64_le`, `landenSteps_f64_le`: the loop over the theta series runs at most 32 times
   and the Landen loop at most 16 times.
4. On the way: `theta_sums_f64_eq`, `degree_f64_eq`, `landen_f64_eq`, `elliptic_pair_f64_eq`,
   `length_ellipticPoles_f64`, `length_ellipticZeros_f64` and the loop specs
   `theta_sums_f64_loop_spec`, `landen_f64_loop_spec` and `elliptic_f64_loop_spec`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex
open conjure_dsp_lib.mid_side (half_f64)
open conjure_dsp_lib.gain (castNat_f64 usize_toFloat_eq_castNat_f64)
open conjure_dsp_lib.special (ellipkKpVal_f64 ellipk_kp_f64_eq eq_ok_of_spec jacobiVal_f64
  jacobi_f64_eq)

namespace conjure_dsp_lib.prototype

/-! ## The theta series -/

/-- The variables of the loop over the theta series. -/
structure Theta_f64 where
  /-- The sum of `q^(m(m+1))` from `m = 0`. -/
  s2 : Float
  /-- The sum of `q^(m²)` from `m = 1`. -/
  s3 : Float
  /-- The sum of `(-1)^m·q^(m²)` from `m = 1`. -/
  s4 : Float
  /-- `q^(m(m+1))`. -/
  p2 : Float
  /-- `q^(m²)`. -/
  p3 : Float
  /-- `q^(2m)`. -/
  r2 : Float
  /-- `q^(2m+1)`. -/
  r3 : Float

/-- The loop's step `m`, in binary64, with `q2 = q * q`. -/
def thetaStep_f64 (q2 : Float) (m : ℕ) (t : Theta_f64) : Theta_f64 where
  r2 := t.r2 * q2
  p2 := t.p2 * (t.r2 * q2)
  p3 := t.p3 * t.r3
  r3 := t.r3 * q2
  s2 := t.s2 + t.p2 * (t.r2 * q2)
  s3 := t.s3 + t.p3 * t.r3
  s4 := if m % 2 = 1 then t.s4 - t.p3 * t.r3 else t.s4 + t.p3 * t.r3

/-- The variables after `m` steps. -/
def theta_f64 (q : Float) : ℕ → Theta_f64
  | 0 => ⟨one_f64, zero_f64, zero_f64, one_f64, one_f64, one_f64, q⟩
  | m + 1 => thetaStep_f64 (q * q) (m + 1) (theta_f64 q m)

/-- The loop ends after step `m`: `m ≥ 32`, or `p3` is a zero. -/
def ThetaEnds_f64 (q : Float) (m : ℕ) : Prop :=
  32 ≤ m ∨ ¬ ((theta_f64 q m).p3 != zero_f64) = true

instance (q : Float) : DecidablePred (ThetaEnds_f64 q) := fun m => by
  unfold ThetaEnds_f64; infer_instance

/-- The number of steps the loop takes: the first at which it ends. -/
def thetaSteps_f64 (q : Float) : ℕ :=
  Nat.find (⟨32, Or.inl le_rfl⟩ : ∃ m, ThetaEnds_f64 q m)

/-- **At most 32 terms.** -/
theorem thetaSteps_f64_le (q : Float) : thetaSteps_f64 q ≤ 32 := Nat.find_min' _ (Or.inl le_rfl)

/-- The loop never fails, and leaves the sums after `thetaSteps_f64 q` steps. -/
theorem theta_sums_f64_loop_spec (q : Float) :
    elliptic.theta_sums_f64_loop (q * q) one_f64 zero_f64 zero_f64 one_f64 one_f64 one_f64 q
      1#usize ⦃ fun r => r = ((theta_f64 q (thetaSteps_f64 q)).s2,
        (theta_f64 q (thetaSteps_f64 q)).s3, (theta_f64 q (thetaSteps_f64 q)).s4) ⦄ := by
  have hdone : ∀ m, ThetaEnds_f64 q m → (∀ j < m, ¬ ThetaEnds_f64 q j) → thetaSteps_f64 q = m :=
    fun m h1 h2 => (Nat.find_eq_iff _).mpr ⟨h1, fun j hj => h2 j hj⟩
  unfold elliptic.theta_sums_f64_loop
  apply loop.spec_decr_nat (fun x => 33 - x.2.2.2.2.2.2.2.val)
    (fun x => ∃ m : ℕ, x.2.2.2.2.2.2.2.val = m + 1 ∧ m ≤ 32 ∧ (∀ j < m, ¬ ThetaEnds_f64 q j) ∧
      (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1⟩ : Theta_f64) =
        theta_f64 q m)
  · rintro ⟨s2, s3, s4, p2, p3, r2, r3, i⟩ ⟨m, hi, hm, hlt, ht⟩
    simp only at hi ht
    simp only [elliptic.theta_sums_f64_loop.body]
    split
    · rename_i h32
      have h32' : m < 32 := by scalar_tac
      split
      · -- One more step.
        rename_i hp
        have hs : ¬ ThetaEnds_f64 q m := by
          unfold ThetaEnds_f64
          rw [← ht]
          exact fun h => h.elim (by omega) (fun h => h hp)
        step as ⟨r, hr⟩
        have key : theta_f64 q (m + 1) = thetaStep_f64 (q * q) (m + 1)
            ⟨s2, s3, s4, p2, p3, r2, r3⟩ := by rw [ht]; rfl
        split
        · rename_i h1
          have h1' : (m + 1) % 2 = 1 := by rw [← hi, ← hr, h1]; rfl
          rw [bind_ok]
          step as ⟨i1, hi1⟩
          refine ⟨⟨m + 1, by omega, by omega, fun j hj => ?_, ?_⟩, by omega⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
            · exact hlt j h
            · exact hs
          · rw [key, thetaStep_f64, h1']; rfl
        · rename_i h1
          have h1' : (m + 1) % 2 ≠ 1 := fun h =>
            h1 (UScalar.eq_of_val_eq (by rw [hr, hi, h]; rfl))
          rw [bind_ok]
          step as ⟨i1, hi1⟩
          refine ⟨⟨m + 1, by omega, by omega, fun j hj => ?_, ?_⟩, by omega⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
            · exact hlt j h
            · exact hs
          · rw [key, thetaStep_f64]; simp only [h1', ↓reduceIte]; rfl
      · -- The last term was a zero.
        rename_i hp
        simp only [WP.spec_ok]
        rw [hdone m (Or.inr (by rw [← ht]; exact hp)) hlt, ← ht]
    · -- After step 32.
      rename_i h32
      simp only [WP.spec_ok]
      rw [hdone m (Or.inl (by scalar_tac)) hlt, ← ht]
  · exact ⟨0, rfl, by omega, fun j hj => by omega, rfl⟩

/-- `theta_sums_f64` never fails, and returns the sums after `thetaSteps_f64 q` steps. -/
theorem theta_sums_f64_eq (q : Float) :
    elliptic.theta_sums_f64 q = ok ((theta_f64 q (thetaSteps_f64 q)).s2,
      (theta_f64 q (thetaSteps_f64 q)).s3, (theta_f64 q (thetaSteps_f64 q)).s4) :=
  eq_ok_of_spec (theta_sums_f64_loop_spec q)

/-! ## The moduli and the quarter periods -/

/-- `sqrt((1 - k1) * (1 + k1))` in binary64. -/
def ellipticK1p_f64 (k1 : Float) : Float :=
  libm.sqrtModel_f64 ((one_f64 - k1) * (one_f64 + k1))

/-- The nome `exp(-(PI * (ellipk_kp(k1) / (n * ellipk_kp(k1p)))))` in binary64. -/
def ellipticNome_f64 (n : ℕ) (k1 : Float) : Float :=
  libm.expModel_f64 (-(core.f64.consts.PI *
    (ellipkKpVal_f64 k1 / (castNat_f64 n * ellipkKpVal_f64 (ellipticK1p_f64 k1)))))

/-- What steps 1 and 2 compute, in binary64: `ep` and `es` are the ripple factors of `ripple_db`
and `stop_db`, `k1 = ep / es`, `q` is `ellipticNome_f64 n k1`, and `s2`, `s3`, `s4` are the sums of
the theta series at `q`. -/
def ellipticDegree_f64 (n : ℕ) (ripple_db stop_db : Float) : elliptic.DegreeF64 :=
  let ep := rippleFactor_f64 ripple_db
  let k1 := ep / rippleFactor_f64 stop_db
  let q := ellipticNome_f64 n k1
  let t := theta_f64 q (thetaSteps_f64 q)
  let th3 := one_f64 + two_f64 * t.s3
  let th4 := one_f64 + two_f64 * t.s4
  { ep := ep
    k1 := k1
    k1p := ellipticK1p_f64 k1
    kk1 := ellipkKpVal_f64 (ellipticK1p_f64 k1)
    k := four_f64 * libm.sqrtModel_f64 q * (t.s2 / th3 * (t.s2 / th3))
    kp := th4 / th3 * (th4 / th3)
    kk := core.f64.consts.FRAC_PI_2 * (th3 * th3) }

/-- `degree_f64` never fails, and returns exactly `ellipticDegree_f64 n ripple_db stop_db`. -/
theorem degree_f64_eq (n : Std.Usize) (ripple_db stop_db : Float) :
    elliptic.degree_f64 n ripple_db stop_db = ok (ellipticDegree_f64 n.val ripple_db stop_db) := by
  unfold elliptic.degree_f64
  simp only [ripple_factor_f64_eq, libm.math.sqrt.sqrt, libm.math.exp.exp, ellipk_kp_f64_eq,
    lift, bind_ok, usize_toFloat_eq_castNat_f64, theta_sums_f64_eq]
  rfl

/-! ## The Landen steps -/

/-- The variables of the Landen loop. -/
structure Landen_f64 where
  /-- The angle. -/
  phi : Float
  /-- The factor so far. -/
  f : Float
  /-- The modulus. -/
  m : Float
  /-- The complementary modulus. -/
  mp : Float

/-- One ascending Landen step, in binary64. -/
def landenStep_f64 (t : Landen_f64) : Landen_f64 where
  phi := half_f64 * (t.phi + libm.asinModel_f64 (t.m * libm.sinModel_f64 t.phi))
  f := t.f * (two_f64 / (one_f64 + t.m))
  m := two_f64 * libm.sqrtModel_f64 t.m / (one_f64 + t.m)
  mp := t.mp / (one_f64 + t.m) * (t.mp / (one_f64 + t.m))

/-- The variables after `j` steps from the angle `phi`, the modulus `k1p` and its complementary
modulus `k1`. -/
def landen_f64 (phi k1 k1p : Float) : ℕ → Landen_f64
  | 0 => ⟨phi, one_f64, k1p, k1⟩
  | j + 1 => landenStep_f64 (landen_f64 phi k1 k1p j)

/-- The Landen loop ends after step `j`: `j ≥ 16`, or `mp * mp <= 0.5 * EPSILON`. -/
def LandenEnds_f64 (phi k1 k1p : Float) (j : ℕ) : Prop :=
  16 ≤ j ∨ (landen_f64 phi k1 k1p j).mp * (landen_f64 phi k1 k1p j).mp ≤
    half_f64 * core.f64.F64.EPSILON

instance (phi k1 k1p : Float) : DecidablePred (LandenEnds_f64 phi k1 k1p) := fun j => by
  unfold LandenEnds_f64; infer_instance

/-- The number of Landen steps: the first at which the loop ends. -/
def landenSteps_f64 (phi k1 k1p : Float) : ℕ :=
  Nat.find (⟨16, Or.inl le_rfl⟩ : ∃ j, LandenEnds_f64 phi k1 k1p j)

/-- **At most 16 Landen steps.** -/
theorem landenSteps_f64_le (phi k1 k1p : Float) : landenSteps_f64 phi k1 k1p ≤ 16 :=
  Nat.find_min' _ (Or.inl le_rfl)

/-- The Landen loop never fails, and leaves the angle and the factor after
`landenSteps_f64 phi k1 k1p` steps. -/
theorem landen_f64_loop_spec (phi k1 k1p : Float) :
    elliptic.landen_f64_loop phi one_f64 k1p k1 0#usize ⦃ fun r =>
      r = ((landen_f64 phi k1 k1p (landenSteps_f64 phi k1 k1p)).phi,
        (landen_f64 phi k1 k1p (landenSteps_f64 phi k1 k1p)).f) ⦄ := by
  have hdone : ∀ j, LandenEnds_f64 phi k1 k1p j → (∀ i < j, ¬ LandenEnds_f64 phi k1 k1p i) →
      landenSteps_f64 phi k1 k1p = j :=
    fun j h1 h2 => (Nat.find_eq_iff _).mpr ⟨h1, fun i hi => h2 i hi⟩
  unfold elliptic.landen_f64_loop
  apply loop.spec_decr_nat (fun x => 16 - x.2.2.2.2.val)
    (fun x => x.2.2.2.2.val ≤ 16 ∧ (∀ i < x.2.2.2.2.val, ¬ LandenEnds_f64 phi k1 k1p i) ∧
      (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩ : Landen_f64) = landen_f64 phi k1 k1p x.2.2.2.2.val)
  · rintro ⟨φ, f, m, mp, j⟩ ⟨hj, hlt, ht⟩
    simp only at hj hlt ht
    simp only [elliptic.landen_f64_loop.body, libm.math.sin.sin, libm.math.asin.asin,
      libm.math.sqrt.sqrt, bind_ok]
    split
    · rename_i h16
      have h16' : j.val < 16 := by scalar_tac
      split
      · -- The test passed.
        rename_i hstop
        simp only [WP.spec_ok]
        rw [hdone j.val (Or.inr (by rw [← ht]; exact hstop)) hlt, ← ht]
      · -- One more step.
        rename_i hstop
        have hs : ¬ LandenEnds_f64 phi k1 k1p j.val := by
          unfold LandenEnds_f64
          rw [← ht]
          exact fun h => h.elim (by omega) hstop
        step as ⟨j1, hj1⟩
        rw [hj1]
        refine ⟨by omega, fun i hi => ?_, ?_, by omega⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
          · exact hlt i h
          · exact hs
        · rw [landen_f64, ← ht]; rfl
    · -- After step 16.
      rename_i h16
      simp only [WP.spec_ok]
      rw [hdone j.val (Or.inl (by scalar_tac)) hlt, ← ht]
  · exact ⟨by simp, by simp, rfl⟩

/-- The integral of step 3, in binary64: `f * asinh(tan(phi))` after the Landen steps from
`phi = atan(1 / ep)`. -/
def landenVal_f64 (ep k1 k1p : Float) : Float :=
  let phi := libm.atanModel_f64 (one_f64 / ep)
  let t := landen_f64 phi k1 k1p (landenSteps_f64 phi k1 k1p)
  t.f * libm.asinhModel_f64 (libm.tanModel_f64 t.phi)

/-- `landen_f64` never fails, and returns exactly `landenVal_f64 ep k1 k1p`. -/
theorem landen_f64_eq (ep k1 k1p : Float) :
    elliptic.landen_f64 ep k1 k1p = ok (landenVal_f64 ep k1 k1p) := by
  have h (phi : Float) := eq_ok_of_spec (landen_f64_loop_spec phi k1 k1p)
  unfold elliptic.landen_f64
  unfold one_f64 at h
  simp only [libm.math.atan.atan, libm.math.tan.tan, libm.math.asinh.asinh, bind_ok, h]
  rfl

/-! ## The formulas -/

/-- The Jacobi functions of the offset, in binary64: at
`landenVal_f64 ep k1 k1p * (kk / (n * kk1))`, with modulus `kp` and complementary modulus `k`. -/
def ellipticOffset_f64 (n : ℕ) (t : elliptic.DegreeF64) : special.jacobi.SnCnDnF64 :=
  jacobiVal_f64 (landenVal_f64 t.ep t.k1 t.k1p * (t.kk / (castNat_f64 n * t.kk1))) t.kp t.k

/-- The pole from the Jacobi functions `v` at the pair's point and `o` at the offset, in binary64:
`(-(cn * dn * (sn1 * cn1) / den), sn * dn1 / den)`, with `sn1`, `cn1`, `dn1` those of `o` and
`den = cn1 * cn1 + (k * sn * sn1) * (k * sn * sn1)`. -/
def ellipticPoleOf_f64 (k : Float) (v o : special.jacobi.SnCnDnF64) : ComplexF64 :=
  let den := o.cn * o.cn + k * v.sn * o.sn * (k * v.sn * o.sn)
  { re := -(v.cn * v.dn * (o.sn * o.cn) / den), im := v.sn * o.dn / den }

/-- `elliptic_pair_f64` never fails, and returns `ellipticPoleOf_f64 k v o` and
`1 / (k * sn)`, with `v = (sn, cn, dn)` from `jacobi_f64` at `x`. -/
theorem elliptic_pair_f64_eq (x k kp : Float) (o : special.jacobi.SnCnDnF64) :
    elliptic.elliptic_pair_f64 x k kp o =
      ok (ellipticPoleOf_f64 k (jacobiVal_f64 x k kp) o,
        one_f64 / (k * (jacobiVal_f64 x k kp).sn)) := by
  unfold elliptic.elliptic_pair_f64
  rw [jacobi_f64_eq, bind_ok]
  rfl

/-- The Jacobi functions of pair `i`, at `kk * (n - (2 * i + 1)) / n`, in binary64, with the integer
`n - (2 * i + 1)` exact. -/
def ellipticPoint_f64 (n : ℕ) (t : elliptic.DegreeF64) (i : ℕ) : special.jacobi.SnCnDnF64 :=
  jacobiVal_f64 (t.kk * castNat_f64 (n - (2 * i + 1)) / castNat_f64 n) t.k t.kp

/-- The pole of pair `i`, in binary64. -/
def ellipticPole_f64 (n : ℕ) (t : elliptic.DegreeF64) (i : ℕ) : ComplexF64 :=
  ellipticPoleOf_f64 t.k (ellipticPoint_f64 n t i) (ellipticOffset_f64 n t)

/-- The zero of pair `i`, in binary64: `1 / (k * sn)`. -/
def ellipticZero_f64 (n : ℕ) (t : elliptic.DegreeF64) (i : ℕ) : Float :=
  one_f64 / (t.k * (ellipticPoint_f64 n t i).sn)

/-- The stored poles: `ellipticPole_f64` for `i < n / 2`, then, for odd `n`, the real pole
`(-(sn / cn), 0)` of the offset. -/
def ellipticPoles_f64 (n : ℕ) (ripple_db stop_db : Float) : List ComplexF64 :=
  let t := ellipticDegree_f64 n ripple_db stop_db
  (List.range (n / 2)).map (ellipticPole_f64 n t) ++
    if n % 2 = 1 then
      [{ re := -((ellipticOffset_f64 n t).sn / (ellipticOffset_f64 n t).cn), im := zero_f64 }]
    else []

/-- The stored zeros: `ellipticZero_f64` for `i < n / 2`. -/
def ellipticZeros_f64 (n : ℕ) (ripple_db stop_db : Float) : List Float :=
  (List.range (n / 2)).map (ellipticZero_f64 n (ellipticDegree_f64 n ripple_db stop_db))

/-- The gain: starting from `1` for odd `n` or `1 / sqrt(1 + ep * ep)` for even `n`, multiplied by
`(re * re + im * im) / (w * w)` of each pair's pole and zero `w`, in index order, then, for odd `n`,
by minus the real pole's real part. -/
def ellipticGain_f64 (n : ℕ) (ripple_db stop_db : Float) : Float :=
  let t := ellipticDegree_f64 n ripple_db stop_db
  let g := (List.range (n / 2)).foldl
    (fun g i => g * (cnormSqr_f64 (ellipticPole_f64 n t i) /
      (ellipticZero_f64 n t i * ellipticZero_f64 n t i)))
    (if n % 2 = 1 then one_f64 else one_f64 / libm.sqrtModel_f64 (one_f64 + t.ep * t.ep))
  if n % 2 = 1 then g * -(-((ellipticOffset_f64 n t).sn / (ellipticOffset_f64 n t).cn)) else g

/-- There are `poleCount n = n / 2 + n % 2` poles. -/
theorem length_ellipticPoles_f64 (n : ℕ) (ripple_db stop_db : Float) :
    (ellipticPoles_f64 n ripple_db stop_db).length = poleCount n := by
  unfold ellipticPoles_f64 poleCount
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- There are `n / 2` zeros. -/
theorem length_ellipticZeros_f64 (n : ℕ) (ripple_db stop_db : Float) :
    (ellipticZeros_f64 n ripple_db stop_db).length = n / 2 := by
  simp [ellipticZeros_f64]

/-! ## The code -/

/-- **`elliptic_selectivity_f64` never fails**, for any arguments: it returns `0` for `n = 0`, and
otherwise the `k` of `ellipticDegree_f64 n ripple_db stop_db`, from which `elliptic_f64` computes
the poles and zeros (`elliptic_f64_spec`). -/
theorem elliptic_selectivity_f64_spec (n : Std.Usize) (ripple_db stop_db : Float) :
    elliptic.elliptic_selectivity_f64 n ripple_db stop_db ⦃ fun r =>
      (n.val = 0 → r = zero_f64) ∧
      (0 < n.val → r = (ellipticDegree_f64 n.val ripple_db stop_db).k) ⦄ := by
  unfold elliptic.elliptic_selectivity_f64
  split
  · rename_i h0
    have h0' : n.val = 0 := by simp [h0]
    simp only [WP.spec_ok]
    exact ⟨fun _ => rfl, fun h => by omega⟩
  · rename_i h0
    have h0' : n.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq (by simpa using h))
    rw [degree_f64_eq, bind_ok, WP.spec_ok]
    exact ⟨fun h => absurd h h0', fun _ => rfl⟩

/-- The loop over the pairs, from `0`: never fails; the first `n / 2` entries of `poles` become
`ellipticPole_f64 n t i` and those of `zeros` `ellipticZero_f64 n t i`, the rest are unchanged, and
`g` is multiplied by `(re * re + im * im) / (w * w)` of each pole and zero `w`, in order. -/
theorem elliptic_f64_loop_spec (n : Std.Usize) (poles : Slice ComplexF64) (zeros : Slice Float)
    (t : elliptic.DegreeF64) (g : Float) (pairs : Std.Usize) (hp : pairs.val = n.val / 2)
    (hlen : pairs.val ≤ poles.length) (hzlen : pairs.val ≤ zeros.length) :
    elliptic.elliptic_f64_loop n poles zeros pairs t.k t.kp t.kk (castNat_f64 n.val)
      (ellipticOffset_f64 n.val t) g 0#usize ⦃ fun o =>
      o.1.val = (List.range pairs.val).map (ellipticPole_f64 n.val t) ++
        poles.val.drop pairs.val ∧
      o.2.1.val = (List.range pairs.val).map (ellipticZero_f64 n.val t) ++
        zeros.val.drop pairs.val ∧
      o.2.2 = (List.range pairs.val).foldl
        (fun g i => g * (cnormSqr_f64 (ellipticPole_f64 n.val t i) /
          (ellipticZero_f64 n.val t i * ellipticZero_f64 n.val t i))) g ⦄ := by
  unfold elliptic.elliptic_f64_loop
  apply loop.spec_decr_nat (fun x => pairs.val - x.2.2.2.val)
    (fun x => x.1.length = poles.length ∧ x.2.1.length = zeros.length ∧
      x.2.2.2.val ≤ pairs.val ∧
      x.1.val = (List.range x.2.2.2.val).map (ellipticPole_f64 n.val t) ++
        poles.val.drop x.2.2.2.val ∧
      x.2.1.val = (List.range x.2.2.2.val).map (ellipticZero_f64 n.val t) ++
        zeros.val.drop x.2.2.2.val ∧
      x.2.2.1 = (List.range x.2.2.2.val).foldl
        (fun g i => g * (cnormSqr_f64 (ellipticPole_f64 n.val t i) /
          (ellipticZero_f64 n.val t i * ellipticZero_f64 n.val t i))) g)
  · rintro ⟨o, z, g1, j⟩ ⟨hl, hzl, hj, ho, hz, hg⟩
    simp only at hl hzl hj ho hz hg
    simp only [elliptic.elliptic_f64_loop.body]
    split
    · rename_i hlt
      have hjp : j.val < pairs.val := by scalar_tac
      have hjl : j.val < poles.val.length := by scalar_tac
      have hjz : j.val < zeros.val.length := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have hi3' : i3.val = n.val - (2 * j.val + 1) := by omega
      simp only [lift, bind_ok, usize_toFloat_eq_castNat_f64, hi3', elliptic_pair_f64_eq]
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

/-- **`elliptic_f64` never fails**, for any arguments. When `n = 0`, or `poles` has fewer than
`poleCount n = n / 2 + n % 2` entries, or `zeros` fewer than `n / 2`, it returns `0` and both come
back unchanged; otherwise it returns `ellipticGain_f64 n ripple_db stop_db`, the first
`poleCount n` entries of `poles` become `ellipticPoles_f64 n ripple_db stop_db`, the first `n / 2`
entries of `zeros` become `ellipticZeros_f64 n ripple_db stop_db`, and the rest are unchanged. -/
theorem elliptic_f64_spec (n : Std.Usize) (ripple_db stop_db : Float) (poles : Slice ComplexF64)
    (zeros : Slice Float) :
    elliptic.elliptic_f64 n ripple_db stop_db poles zeros ⦃ fun res =>
      (n.val = 0 ∨ poles.length < poleCount n.val ∨ zeros.length < n.val / 2 →
        res.1 = zero_f64 ∧ res.2.1 = poles ∧ res.2.2 = zeros) ∧
      (0 < n.val → poleCount n.val ≤ poles.length → n.val / 2 ≤ zeros.length →
        res.1 = ellipticGain_f64 n.val ripple_db stop_db ∧
        res.2.1.val =
          ellipticPoles_f64 n.val ripple_db stop_db ++ poles.val.drop (poleCount n.val) ∧
        res.2.2.val =
          ellipticZeros_f64 n.val ripple_db stop_db ++ zeros.val.drop (n.val / 2)) ⦄ := by
  unfold elliptic.elliptic_f64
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
        have hloop (g : Float) := delay.exists_ok_of_spec (elliptic_f64_loop_spec n poles zeros
          (ellipticDegree_f64 n.val ripple_db stop_db) g pairs hpairs (by omega) (by omega))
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
          step as ⟨o1, ho1⟩
          refine ⟨fun h => by omega, fun _ _ _ => ⟨?_, ?_, ?_⟩⟩
          · simp only [ellipticGain_f64, h1', ↓reduceIte, ← hpairs, ← hg]
            rfl
          · rw [ho1, Slice.set_val_eq, hov, noise.set_append_drop _ _ _ (by simp) hpl]
            simp only [ellipticPoles_f64, hcount, h1', hpairs, ↓reduceIte, List.append_assoc,
              List.singleton_append]
            rfl
          · rw [hzv, hpairs]; rfl
        · rename_i h1
          have h1' : n.val % 2 = 0 := by
            have : n.val % 2 ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [hr, h]; rfl))
            omega
          rw [bind_ok]
          obtain ⟨⟨o, z, g⟩, ho, hov, hzv, hg⟩ := hloop (one_f64 / libm.sqrtModel_f64 (one_f64 +
            (ellipticDegree_f64 n.val ripple_db stop_db).ep *
              (ellipticDegree_f64 n.val ripple_db stop_db).ep))
          simp only at hov hzv hg
          erw [ho]
          rw [bind_ok]
          change (ok _) ⦃ _ ⦄
          rw [WP.spec_ok]
          refine ⟨fun h => by omega, fun _ _ _ => ⟨?_, ?_, ?_⟩⟩
          · simp [ellipticGain_f64, h1', ← hpairs, ← hg]
          · simp [hov, ellipticPoles_f64, hcount, h1', hpairs]
          · rw [hzv, hpairs]; rfl

end conjure_dsp_lib.prototype

end
