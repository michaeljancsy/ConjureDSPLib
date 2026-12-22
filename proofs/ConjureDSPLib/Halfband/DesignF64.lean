module

public import ConjureDSPLib.Halfband.Spec
public import ConjureDSPLib.MidSide.SpecF64
public import ConjureDSPLib.Noise.Basic
public import ConjureDSPLib.Delay.Basic
public import ConjureDSPLib.Gain.SpecF64
public import ConjureDSPLib.Special.Basic
public import ConjureDSPLib.Special.JacobiF64

/-!
# The half-band designer: what the translated Rust does

About the design functions of `src/halfband.rs`, which are `f64` only, as Aeneas translated them,
each operation in Lean's `Float` (IEEE binary64), with libm's `sin`, `tan`, `pow`, `cos`, `sqrt`,
`exp`, `log10` and `ceil` modeled as unknown functions. This file proves that each never fails and
returns exactly the operations written here (the same formulas on real numbers are in
`DesignExact.lean`):

1. `log_nome_f64_eq`, `modulus_f64_eq`: the logarithm of the nome of a transition width, and the
   modulus with a given nome.
2. `coeff_count_f64_eq`, `attenuation_f64_eq`, `cell_group_delay_f64_eq`.
3. `agm_table_f64_spec`, `descend_f64_eq`, `coeff_f64_eq`: one coefficient, `coeffOut_f64`.
4. `design_f64_spec`, `design_for_count_f64_spec`: the coefficients written, and the rest of the
   slice unchanged.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.gain (castNat_f64 usize_toFloat_eq_castNat_f64)
open conjure_dsp_lib.mid_side (half_f64)
open conjure_dsp_lib.complex (zero_f64 one_f64)
open conjure_dsp_lib.special (agmVal_f64 agm_f64_eq AgmStops_f64 jacobiA_f64 jacobiB_f64
  Holds_f64)
open core.f64.consts (LN_10 LN_2 PI)

namespace conjure_dsp_lib.halfband

/-! ## The nome and the modulus -/

/-- The logarithm of the nome of a transition width `tb`, in binary64:
`-2 * PI * agm(1, sin(PI * tb)) / agm(1, sin(PI * (0.5 - tb)))`. -/
def logNome_f64 (tb : Float) : Float :=
  Float.neg 2 * PI * agmVal_f64 1 (libm.sinModel_f64 (PI * tb)) /
    agmVal_f64 1 (libm.sinModel_f64 (PI * (half_f64 - tb)))

/-- The Rust `log_nome_f64` never fails and returns exactly `logNome_f64`. -/
theorem log_nome_f64_eq (tb : Float) : log_nome_f64 tb = ok (logNome_f64 tb) := by
  simp only [log_nome_f64, libm.math.sin.sin, agm_f64_eq, bind_ok]
  rfl

/-- The code's first loop on the logarithm of a nome, from `m` doublings: while `m < 32` and
`L > -40`, `L ← L * 2` and `m ← m + 1`; the last `L` and `m`. -/
def doubleLoop_f64 (L : Float) (m : ℕ) : Float × ℕ :=
  if m < 32 ∧ L > Float.neg 40 then doubleLoop_f64 (L * 2) (m + 1) else (L, m)
termination_by 32 - m

/-- `m` times `k ← 2 * sqrt(k) / (1 + k)`. -/
def ascend_f64 : ℕ → Float → Float
  | 0, k => k
  | m + 1, k => ascend_f64 m (2 * libm.sqrtModel_f64 k / (1 + k))

/-- The modulus whose nome has the logarithm `L`, in binary64: with `(L', m)` the result of
`doubleLoop_f64 L 0`, `ascend_f64 m (4 * exp(0.5 * L'))`. -/
def modulusOf_f64 (L : Float) : Float :=
  ascend_f64 (doubleLoop_f64 L 0).2 (4 * libm.expModel_f64 (half_f64 * (doubleLoop_f64 L 0).1))

theorem modulus_f64_loop0_spec (L : Float) :
    modulus_f64_loop0 L 0#usize ⦃ fun r => (r.1, r.2.val) = doubleLoop_f64 L 0 ⦄ := by
  unfold modulus_f64_loop0
  apply loop.spec_decr_nat (fun s => 32 - s.2.val)
    (fun s => doubleLoop_f64 s.1 s.2.val = doubleLoop_f64 L 0)
  · rintro ⟨x, m⟩ hinv
    simp only at hinv
    simp only [modulus_f64_loop0.body]
    split
    · rename_i hm
      have hm' : m.val < 32 := by scalar_tac
      split
      · rename_i hx
        step as ⟨m1, hm1⟩
        refine ⟨?_, by omega⟩
        rw [← hinv, hm1]
        conv_rhs => rw [doubleLoop_f64, ite_eq_left ⟨hm', hx⟩]
        rfl
      · rename_i hx
        simp only [WP.spec_ok]
        rw [← hinv, doubleLoop_f64, ite_eq_right (fun h => hx h.2)]
    · rename_i hm
      have hm' : ¬ m.val < 32 := by scalar_tac
      simp only [WP.spec_ok]
      rw [← hinv, doubleLoop_f64, ite_eq_right (fun h => hm' h.1)]
  · rfl

theorem modulus_f64_loop1_eq (m : Std.Usize) (k : Float) :
    modulus_f64_loop1 m k = ok (ascend_f64 m.val k) := by
  apply special.eq_ok_of_spec
  unfold modulus_f64_loop1
  apply loop.spec_decr_nat (fun s => s.1.val)
    (fun s => ascend_f64 s.1.val s.2 = ascend_f64 m.val k)
  · rintro ⟨n, x⟩ hinv
    simp only at hinv
    simp only [modulus_f64_loop1.body, libm.math.sqrt.sqrt, bind_ok]
    split
    · rename_i hn
      have hn' : 0 < n.val := by scalar_tac
      step as ⟨n1, hn1⟩
      refine ⟨?_, by omega⟩
      rw [← hinv, show n.val = n1.val + 1 by omega]
      rfl
    · rename_i hn
      have hn' : n.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rw [← hinv, hn']
      rfl
  · rfl

/-- **The Rust `modulus_f64` never fails** and returns exactly `modulusOf_f64`. -/
theorem modulus_f64_eq (L : Float) : modulus_f64 L = ok (modulusOf_f64 L) := by
  obtain ⟨⟨x, m⟩, h, hr⟩ := delay.exists_ok_of_spec (modulus_f64_loop0_spec L)
  simp only at hr
  unfold modulus_f64 modulusOf_f64
  rw [h, ← hr]
  simp only [bind_ok, libm.math.exp.exp, modulus_f64_loop1_eq]
  rfl

/-! ## The count and the attenuation -/

/-- The order of a filter of `count` coefficients, as computed in binary64: `2 * count + 1`. -/
def orderOfCount_f64 (count : ℕ) : Float := 2 * castNat_f64 count + 1

/-- The attenuation in dB of `count` coefficients, in binary64, from the logarithm `L` of the nome:
with `Ld = (2 * count + 1) * L`, `-10 / LN_10 * (2 * LN_2 + 0.5 * Ld)` if `Ld < -80`, and otherwise,
with `kd = modulus(Ld)`, `-10 * log10(kd / (1 + kd))`. -/
def attenuationOf_f64 (count : ℕ) (L : Float) : Float :=
  let Ld := orderOfCount_f64 count * L
  if Ld < Float.neg 80 then Float.neg 10 / LN_10 * (2 * LN_2 + half_f64 * Ld)
  else Float.neg 10 * libm.log10Model_f64 (modulusOf_f64 Ld / (1 + modulusOf_f64 Ld))

/-- The Rust `attenuation_from_log_nome_f64` never fails and returns exactly
`attenuationOf_f64`. -/
theorem attenuation_from_log_nome_f64_eq (count : Std.Usize) (L : Float) :
    attenuation_from_log_nome_f64 count L = ok (attenuationOf_f64 count.val L) := by
  unfold attenuation_from_log_nome_f64 attenuationOf_f64
  simp only [modulus_f64_eq, libm.math.log10.log10, lift, bind_ok, usize_toFloat_eq_castNat_f64]
  exact (apply_ite ok _ _ _).symm

/-- **`attenuation_f64` never fails** and returns `attenuationOf_f64` of the count and the logarithm
of the nome. -/
theorem attenuation_f64_eq (count : Std.Usize) (tb : Float) :
    attenuation_f64 count tb = ok (attenuationOf_f64 count.val (logNome_f64 tb)) := by
  unfold attenuation_f64
  rw [log_nome_f64_eq, bind_ok, attenuation_from_log_nome_f64_eq]

/-- The order asked for, in binary64, before it is rounded up, from the logarithm `L` of the nome:
`Ld / L`, where `Ld = -2 * (attenuation_db * LN_10 / 10 + 2 * LN_2)` if `attenuation_db > 170`, and
otherwise, with `p = pow(10, -attenuation_db / 10)`, `kd = p / (1 - p)` and
`kdp = sqrt((1 - kd) * (1 + kd))`, `Ld = -PI * agm(1, kdp) / agm(1, kd)`. -/
def orderOf_f64 (attenuation_db L : Float) : Float :=
  let p := libm.powModel_f64 10 (-attenuation_db / 10)
  let kd := p / (1 - p)
  let kdp := libm.sqrtModel_f64 ((1 - kd) * (1 + kd))
  (if attenuation_db > 170 then Float.neg 2 * (attenuation_db * LN_10 / 10 + 2 * LN_2)
    else Float.neg PI * agmVal_f64 1 kdp / agmVal_f64 1 kd) / L

/-- The Rust `order_f64` never fails and returns exactly `orderOf_f64`. -/
theorem order_f64_eq (attenuation_db L : Float) :
    order_f64 attenuation_db L = ok (orderOf_f64 attenuation_db L) := by
  unfold order_f64 orderOf_f64
  simp only [libm.math.pow.pow, libm.math.sqrt.sqrt, agm_f64_eq, bind_ok]
  split
  · rename_i h
    rw [bind_ok, ite_eq_left (show attenuation_db > 170 from h)]
    rfl
  · rename_i h
    rw [bind_ok, ite_eq_right (show ¬ attenuation_db > 170 from h)]
    rfl

/-- The first estimate of the coefficient count: the order rounded up, as Rust's `as usize` converts
it, divided by 2, or 1 if that is 0. -/
def countEstimate_f64 (attenuation_db L : Float) : ℕ :=
  max 1 ((Float.toUScalar .Usize (libm.ceilModel_f64 (orderOf_f64 attenuation_db L))).val / 2)

/-- The coefficient count: with `c = countEstimate_f64`, `c - 1` if `c > 1` and the attenuation of
`c - 1` coefficients is at least `attenuation_db`; otherwise `c + 1` if that of `c` is below it, and
`c` if not. -/
def countOf_f64 (attenuation_db L : Float) : ℕ :=
  let c := countEstimate_f64 attenuation_db L
  if 1 < c ∧ attenuationOf_f64 (c - 1) L ≥ attenuation_db then c - 1
  else if attenuationOf_f64 c L < attenuation_db then c + 1
  else c

/-- The count is at least 1. -/
theorem one_le_countOf_f64 (attenuation_db L : Float) : 1 ≤ countOf_f64 attenuation_db L := by
  have h : 1 ≤ countEstimate_f64 attenuation_db L := le_max_left _ _
  unfold countOf_f64
  dsimp only
  split_ifs <;> omega

theorem count_from_log_nome_f64_spec (attenuation_db L : Float) :
    count_from_log_nome_f64 attenuation_db L ⦃ fun r => r.val = countOf_f64 attenuation_db L ⦄ := by
  unfold count_from_log_nome_f64
  simp only [order_f64_eq, libm.math.ceil.ceil, lift, bind_ok]
  step as ⟨count, hcount⟩
  have he : ∃ c : Std.Usize, (if count = 0#usize then ok 1#usize else ok count) = ok c ∧
      c.val = countEstimate_f64 attenuation_db L ∧ c.val < Std.Usize.max := by
    unfold countEstimate_f64
    rw [← hcount]
    split
    · exact ⟨1#usize, rfl, by scalar_tac, by scalar_tac⟩
    · exact ⟨count, rfl, by scalar_tac, by scalar_tac⟩
  obtain ⟨c, hc, hv, hmax⟩ := he
  rw [hc, bind_ok]
  unfold countOf_f64
  rw [← hv]
  dsimp only
  have hrest : (if attenuationOf_f64 c.val L < attenuation_db then c + 1#usize else ok c)
      ⦃ fun r => r.val =
        if attenuationOf_f64 c.val L < attenuation_db then c.val + 1 else c.val ⦄ := by
    split
    · step as ⟨r, hr⟩
      exact hr
    · simp only [WP.spec_ok]
  simp only [attenuation_from_log_nome_f64_eq, bind_ok]
  split
  · rename_i h1
    have h1' : 1 < c.val := by scalar_tac
    step as ⟨i, hi⟩
    have hi' : i.val = c.val - 1 := by omega
    rw [← hi']
    split
    · rename_i h2
      rw [ite_eq_left ⟨h1', h2⟩]
      simp only [WP.spec_ok]
    · rename_i h2
      have h3 : ¬ (1 < c.val ∧ attenuationOf_f64 i.val L ≥ attenuation_db) := fun h => h2 h.2
      rw [ite_eq_right h3]
      exact hrest
  · rename_i h1
    have h1' : ¬ 1 < c.val := by scalar_tac
    have h3 : ¬ (1 < c.val ∧ attenuationOf_f64 (c.val - 1) L ≥ attenuation_db) :=
      fun h => h1' h.1
    rw [ite_eq_right h3]
    exact hrest

/-- **`coeff_count_f64` never fails** and returns `countOf_f64` of the attenuation and the logarithm
of the nome. -/
theorem coeff_count_f64_eq (attenuation_db tb : Float) :
    coeff_count_f64 attenuation_db tb ⦃ fun r =>
      r.val = countOf_f64 attenuation_db (logNome_f64 tb) ⦄ := by
  unfold coeff_count_f64
  rw [log_nome_f64_eq, bind_ok]
  exact count_from_log_nome_f64_spec _ _

/-- The group delay formula of one cell, in binary64:
`2 * (1 - a * a) / (a * a + 2 * a * cos(2 * (2 * PI * f_fs)) + 1)`. -/
def groupDelayOf_f64 (a f_fs : Float) : Float :=
  2 * (1 - a * a) / (a * a + 2 * a * libm.cosModel_f64 (2 * (2 * PI * f_fs)) + 1)

/-- **`cell_group_delay_f64` never fails** and returns `groupDelayOf_f64`. -/
theorem cell_group_delay_f64_eq (a f_fs : Float) :
    cell_group_delay_f64 a f_fs = ok (groupDelayOf_f64 a f_fs) := by
  simp only [cell_group_delay_f64, libm.math.cos.cos, bind_ok]
  rfl

/-! ## The coefficients -/

/-- The first loop of the design ends after step `n`: `n ≥ 16`, or `a_n - b_n ≤ EPSILON * a_n`, with
`a_n` and `b_n` the arithmetic-geometric mean iteration from `(1, kp)` in binary64
(`special.jacobiA_f64 kp n`, `special.jacobiB_f64 kp n`). -/
def TableEnds_f64 (kp : Float) (n : ℕ) : Prop :=
  16 ≤ n ∨ AgmStops_f64 (jacobiA_f64 kp n) (jacobiB_f64 kp n)

instance (kp : Float) : DecidablePred (TableEnds_f64 kp) := fun n => by
  unfold TableEnds_f64; infer_instance

/-- **The number of steps** `N` of that loop: the first at which it ends. -/
def tableSteps_f64 (kp : Float) : ℕ :=
  Nat.find (⟨16, Or.inl le_rfl⟩ : ∃ n, TableEnds_f64 kp n)

/-- **At most 16 steps.** -/
theorem tableSteps_f64_le (kp : Float) : tableSteps_f64 kp ≤ 16 := Nat.find_min' _ (Or.inl le_rfl)

/-- **The first loop never fails**: it returns the number of steps `N` and leaves `a_0, …, a_N` and
`b_0, …, b_N` at the start of the two arrays. -/
theorem agm_table_f64_spec (tb : Float) (a b : Aeneas.Std.Array Float 17#usize) :
    agm_table_f64 tb a b ⦃ fun r =>
      let kp := libm.sinModel_f64 (PI * tb)
      r.1.val = tableSteps_f64 kp ∧ Holds_f64 r.2.1 (jacobiA_f64 kp) (tableSteps_f64 kp + 1) ∧
        Holds_f64 r.2.2 (jacobiB_f64 kp) (tableSteps_f64 kp + 1) ⦄ := by
  have hz : ∀ (y : Aeneas.Std.Array Float 17#usize) (x : Float) (f : ℕ → Float), f 0 = x →
      Holds_f64 (y.set 0#usize x) f 1 := by
    intro y x f h j hj
    obtain rfl : j = 0 := by omega
    have hl : y.val.length = 17 := by scalar_tac
    rw [h, Aeneas.Std.Array.set_val_eq, List.getElem?_set]
    simp [hl]
  unfold agm_table_f64
  simp only [libm.math.sin.sin, bind_ok]
  step with Array.update_spec as ⟨a', ha'⟩
  step with Array.update_spec as ⟨b', hb'⟩
  change agm_table_f64_loop a' b' one_f64 (libm.sinModel_f64 (PI * tb)) 0#usize ⦃ _ ⦄
  have hA0 := hz a one_f64 (jacobiA_f64 (libm.sinModel_f64 (PI * tb))) rfl
  have hB0 := hz b (libm.sinModel_f64 (PI * tb)) (jacobiB_f64 (libm.sinModel_f64 (PI * tb))) rfl
  change a' = a.set 0#usize one_f64 at ha'
  change b' = b.set 0#usize (libm.sinModel_f64 (PI * tb)) at hb'
  rw [← ha'] at hA0
  rw [← hb'] at hB0
  generalize libm.sinModel_f64 (PI * tb) = kp at *
  have hdone : ∀ n, TableEnds_f64 kp n → (∀ j < n, ¬ TableEnds_f64 kp j) →
      tableSteps_f64 kp = n := fun n h1 h2 => (Nat.find_eq_iff _).mpr ⟨h1, fun j hj => h2 j hj⟩
  unfold agm_table_f64_loop
  apply loop.spec_decr_nat (fun x => 16 - x.2.2.2.2.val)
    (fun x => x.2.2.2.2.val ≤ 16 ∧ (∀ j < x.2.2.2.2.val, ¬ TableEnds_f64 kp j) ∧
      x.2.2.1 = jacobiA_f64 kp x.2.2.2.2.val ∧ x.2.2.2.1 = jacobiB_f64 kp x.2.2.2.2.val ∧
      Holds_f64 x.1 (jacobiA_f64 kp) (x.2.2.2.2.val + 1) ∧
      Holds_f64 x.2.1 (jacobiB_f64 kp) (x.2.2.2.2.val + 1))
  · rintro ⟨a1, b1, an, bn, n⟩ ⟨hn, hlt, han, hbn, hA, hB⟩
    simp only at hn hlt han hbn hA hB
    simp only [agm_table_f64_loop.body, MAX_STEPS, libm.math.sqrt.sqrt, bind_ok]
    split
    · rename_i h16
      have h16' : n.val < 16 := by scalar_tac
      split
      · rename_i hstop
        have hs : AgmStops_f64 (jacobiA_f64 kp n.val) (jacobiB_f64 kp n.val) := by
          unfold AgmStops_f64; rw [← hbn, ← han]; exact hstop
        simp only [WP.spec_ok]
        rw [hdone n.val (Or.inr hs) hlt]
        exact ⟨rfl, hA, hB⟩
      · rename_i hstop
        have hs : ¬ TableEnds_f64 kp n.val := by
          unfold TableEnds_f64 AgmStops_f64
          rw [← hbn, ← han]
          exact fun h => h.elim (by omega) hstop
        step as ⟨n1, hn1⟩
        step with Array.update_spec as ⟨a2, ha2⟩
        step with Array.update_spec as ⟨b2, hb2⟩
        subst han hbn ha2 hb2
        rw [hn1]
        refine ⟨by omega, fun j hj => ?_, rfl, rfl, hA.set n1 hn1 (by omega),
          hB.set n1 hn1 (by omega), by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact hlt j h
        · exact hs
    · rename_i h16
      simp only [WP.spec_ok]
      rw [hdone n.val (Or.inl (by scalar_tac)) hlt]
      exact ⟨rfl, hA, hB⟩
  · exact ⟨by simp, by simp, rfl, rfl, hA0, hB0⟩

/-- One step of the recursion, in binary64: `t * sqrt((t * t + b * b) / (t * t + a * a))`. -/
def descendStep_f64 (a b t : Float) : Float :=
  t * libm.sqrtModel_f64 ((t * t + b * b) / (t * t + a * a))

/-- `t_0` from `t_n = t`: the steps with `a_n, b_n`, then `a_{n-1}, b_{n-1}`, down to `a_1, b_1`. -/
def descendOf_f64 (kp : Float) : ℕ → Float → Float
  | 0, t => t
  | n + 1, t =>
    descendOf_f64 kp n (descendStep_f64 (jacobiA_f64 kp (n + 1)) (jacobiB_f64 kp (n + 1)) t)

/-- The Rust `descend_f64`, given arrays that hold `a_0, …, a_n` and `b_0, …, b_n`, never fails and
returns exactly `descendOf_f64`. -/
theorem descend_f64_eq (kp t : Float) (n : Std.Usize) (a b : Aeneas.Std.Array Float 17#usize)
    (hn : n.val ≤ 16) (ha : Holds_f64 a (jacobiA_f64 kp) (n.val + 1))
    (hb : Holds_f64 b (jacobiB_f64 kp) (n.val + 1)) :
    descend_f64 t n a b = ok (descendOf_f64 kp n.val t) := by
  apply special.eq_ok_of_spec
  unfold descend_f64 descend_f64_loop
  apply loop.spec_decr_nat (fun x => x.2.val)
    (fun x => x.2.val ≤ n.val ∧ descendOf_f64 kp x.2.val x.1 = descendOf_f64 kp n.val t)
  · rintro ⟨x, m⟩ ⟨hm, hinv⟩
    simp only at hm hinv
    simp only [descend_f64_loop.body, libm.math.sqrt.sqrt, bind_ok]
    split
    · rename_i h0
      have h0' : 0 < m.val := by scalar_tac
      have h1 : m.val - 1 + 1 = m.val := by omega
      step as ⟨bm, hbm⟩
      step as ⟨am, ham⟩
      step as ⟨m1, hm1⟩
      rw [show m1.val = m.val - 1 by omega]
      refine ⟨by omega, ?_, by omega⟩
      rw [← hinv, ← h1, hbm, ham, ha.getElem _ (by omega), hb.getElem _ (by omega)]
      conv_rhs => rw [descendOf_f64, h1]
      rfl
    · rename_i h0
      have h0' : m.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      rw [← hinv, h0']
      rfl
  · exact ⟨le_rfl, rfl⟩

/-- The cotangent of `c * π / n` as the code computes it, in binary64: `1 / tan(c * PI / n)` if
`4 * c < n`, and `tan((n - 2 * c) * PI / (2 * n))` otherwise. -/
def cotOf_f64 (c n : Float) : Float :=
  if 4 * c < n then 1 / libm.tanModel_f64 (c * PI / n)
  else libm.tanModel_f64 ((n - 2 * c) * PI / (2 * n))

/-- Coefficient `i` of a filter of order `n` for the transition `tb`, in binary64: with
`kp = sin(PI * tb)`, `N = tableSteps_f64 kp`, `t = descendOf_f64 kp N (a_N * cot)`, `cot` of
`c = i + 1`, and `s = t + sqrt(1 + t * t)`, the coefficient `1 / (s * s)`. -/
def coeffOut_f64 (tb n : Float) (i : ℕ) : Float :=
  let kp := libm.sinModel_f64 (PI * tb)
  let N := tableSteps_f64 kp
  let t := descendOf_f64 kp N (jacobiA_f64 kp N * cotOf_f64 (castNat_f64 (i + 1)) n)
  let s := t + libm.sqrtModel_f64 (1 + t * t)
  1 / (s * s)

/-- The Rust `coeff_f64`, given what `agm_table_f64` returns for `tb`, never fails, for an index
below the largest `usize`, and returns exactly `coeffOut_f64`. -/
theorem coeff_f64_eq (i : Std.Usize) (tb n : Float) (steps : Std.Usize)
    (a b : Aeneas.Std.Array Float 17#usize) (hi : i.val + 1 ≤ Std.Usize.max)
    (hs : steps.val = tableSteps_f64 (libm.sinModel_f64 (PI * tb)))
    (ha : Holds_f64 a (jacobiA_f64 (libm.sinModel_f64 (PI * tb))) (steps.val + 1))
    (hb : Holds_f64 b (jacobiB_f64 (libm.sinModel_f64 (PI * tb))) (steps.val + 1)) :
    coeff_f64 i n steps a b = ok (coeffOut_f64 tb n i.val) := by
  apply special.eq_ok_of_spec
  have hN : steps.val ≤ 16 := hs ▸ tableSteps_f64_le _
  unfold coeff_f64
  step as ⟨i1, hi1⟩
  simp only [lift, bind_ok, usize_toFloat_eq_castNat_f64, libm.math.tan.tan, libm.math.sqrt.sqrt]
  have hcot : (if Float.mul (Float.ofBits 4616189618054758400) (castNat_f64 i1.val) < n then
      ok (Float.div (Float.ofBits 4607182418800017408) (libm.tanModel_f64
        (Float.div (Float.mul (castNat_f64 i1.val) PI) n)))
      else ok (libm.tanModel_f64 (Float.div (Float.mul (Float.sub n (Float.mul
        (Float.ofBits 4611686018427387904) (castNat_f64 i1.val))) PI) (Float.mul
        (Float.ofBits 4611686018427387904) n)))) =
      ok (cotOf_f64 (castNat_f64 (i.val + 1)) n) := by
    rw [hi1]
    unfold cotOf_f64
    exact (apply_ite ok _ _ _).symm
  rw [hcot]
  simp only [bind_ok]
  step as ⟨aN, haN⟩
  rw [descend_f64_eq _ _ steps a b hN ha hb, haN, ha.getElem _ (Nat.lt_succ_self _)]
  simp only [bind_ok, WP.spec_ok]
  rw [hs]
  rfl

/-- The filling loop writes `coeffOut_f64` at each index below `filled`, and leaves the rest. -/
theorem fill_f64_loop_spec (coeffs : Slice Float) (filled steps : Std.Usize) (tb n : Float)
    (a b : Aeneas.Std.Array Float 17#usize) (hf : filled.val ≤ coeffs.val.length)
    (hs : steps.val = tableSteps_f64 (libm.sinModel_f64 (PI * tb)))
    (ha : Holds_f64 a (jacobiA_f64 (libm.sinModel_f64 (PI * tb))) (steps.val + 1))
    (hb : Holds_f64 b (jacobiB_f64 (libm.sinModel_f64 (PI * tb))) (steps.val + 1)) :
    fill_f64_loop coeffs filled a b steps n 0#usize ⦃ fun r =>
      r.val = (List.range filled.val).map (coeffOut_f64 tb n) ++
        coeffs.val.drop filled.val ⦄ := by
  unfold fill_f64_loop
  apply loop.spec_decr_nat (fun s => filled.val - s.2.val)
    (fun s => s.2.val ≤ filled.val ∧
      s.1.val = (List.range s.2.val).map (coeffOut_f64 tb n) ++ coeffs.val.drop s.2.val)
  · rintro ⟨cs, j⟩ ⟨hj, hcs⟩
    simp only at hj hcs
    simp only [fill_f64_loop.body]
    split
    · rename_i hlt
      have hlt' : j.val < filled.val := by scalar_tac
      have hlen : cs.val.length = coeffs.val.length := by
        rw [hcs]; simp; omega
      rw [coeff_f64_eq j tb n steps a b (by scalar_tac) hs ha hb, bind_ok]
      step as ⟨cs', hcs'⟩
      step as ⟨j', hj'⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hcs', Slice.set_val_eq, hcs, hj',
        noise.set_append_drop _ _ _ (by simp) (by omega), List.range_succ]
      simp
    · simp only [WP.spec_ok]
      have hjn : j.val = filled.val := by scalar_tac
      rw [hcs, hjn]
  · exact ⟨by simp, by simp⟩

theorem fill_f64_spec (coeffs : Slice Float) (filled count : Std.Usize) (tb : Float)
    (hf : filled.val ≤ coeffs.val.length) :
    fill_f64 coeffs filled count tb ⦃ fun r =>
      r.val = (List.range filled.val).map (coeffOut_f64 tb (orderOfCount_f64 count.val)) ++
        coeffs.val.drop filled.val ⦄ := by
  unfold fill_f64
  obtain ⟨⟨steps, a, b⟩, h, hs, ha, hb⟩ := delay.exists_ok_of_spec
    (agm_table_f64_spec tb (Array.repeat 17#usize (Float.ofBits 0))
      (Array.repeat 17#usize (Float.ofBits 0)))
  simp only at hs ha hb
  rw [← hs] at ha hb
  simp only [h, lift, bind_ok, usize_toFloat_eq_castNat_f64]
  exact fill_f64_loop_spec coeffs filled steps tb _ a b hf hs ha hb

/-- **`design_f64` never fails**, for any arguments. It returns the count of `coeff_count_f64`; the
first `min(count, coeffs.len())` entries of `coeffs` become `coeffOut_f64` with the order
`2 * count + 1`, and the rest are unchanged. -/
theorem design_f64_spec (attenuation_db tb : Float) (coeffs : Slice Float) :
    design_f64 attenuation_db tb coeffs ⦃ fun r =>
      let count := countOf_f64 attenuation_db (logNome_f64 tb)
      let m := min count coeffs.val.length
      r.1.val = count ∧
        r.2.val = (List.range m).map (coeffOut_f64 tb (orderOfCount_f64 count)) ++
          coeffs.val.drop m ⦄ := by
  unfold design_f64
  obtain ⟨count, hc, hcv⟩ := delay.exists_ok_of_spec (coeff_count_f64_eq attenuation_db tb)
  rw [hc, bind_ok]
  have key : ∀ filled : Std.Usize, filled.val = min count.val coeffs.val.length →
      (do
        let coeffs1 ← fill_f64 coeffs filled count tb
        ok (count, coeffs1)) ⦃ fun r =>
      let count := countOf_f64 attenuation_db (logNome_f64 tb)
      let m := min count coeffs.val.length
      r.1.val = count ∧
        r.2.val = (List.range m).map (coeffOut_f64 tb (orderOfCount_f64 count)) ++
          coeffs.val.drop m ⦄ := by
    intro filled hf
    obtain ⟨cs, h, hr⟩ := delay.exists_ok_of_spec
      (fill_f64_spec coeffs filled count tb (by omega))
    rw [h, bind_ok]
    simp only [WP.spec_ok, ← hcv, ← hf]
    exact ⟨trivial, hr⟩
  dsimp only
  split <;> simp only [bind_ok] <;> apply key <;> scalar_tac

/-- **`design_for_count_f64` never fails**, for any arguments: every entry of `coeffs` becomes
`coeffOut_f64` with the order `2 * coeffs.len() + 1`. -/
theorem design_for_count_f64_spec (tb : Float) (coeffs : Slice Float) :
    design_for_count_f64 tb coeffs ⦃ fun r =>
      r.val = (List.range coeffs.val.length).map
        (coeffOut_f64 tb (orderOfCount_f64 coeffs.val.length)) ⦄ := by
  unfold design_for_count_f64
  obtain ⟨cs, h, hr⟩ := delay.exists_ok_of_spec
    (fill_f64_spec coeffs (Slice.len coeffs) (Slice.len coeffs) tb (by simp))
  change fill_f64 coeffs (Slice.len coeffs) (Slice.len coeffs) tb ⦃ _ ⦄
  rw [h]
  simp only [WP.spec_ok]
  simpa using hr

end conjure_dsp_lib.halfband

end
