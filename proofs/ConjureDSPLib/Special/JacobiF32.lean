module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Special.AgmF32
public import ConjureDSPLib.Special.Jacobi

/-!
# The Jacobi elliptic functions in f32

About `jacobi_f32` from `src/special/jacobi.rs`, as Aeneas translated it (into
`ConjureDSPLib/Code/Funs.lean`), with libm's functions the unknown functions `libm.sqrtModel_f32`,
`libm.sinModel_f32`, `libm.cosModel_f32`, `libm.tanhModel_f32` and `libm.coshModel_f32`. This file
proves:

1. What the code computes, for all arguments: `jacobi_f32_eq` (the Rust function never fails and
   returns `jacobiVal_f32 u k kp`: for `kp = 0` (of either sign) `tanh u`, `1/cosh u` and
   `1/cosh u`; otherwise the numbers `aₙ`, `bₙ` (`jacobiA_f32`, `jacobiB_f32`) for
   `N = jacobiSteps_f32 k kp ≤ 16` steps, then the values from `sin (a_N·u)`, `cos (a_N·u)` and 1
   at step `N` down to step 0 (`jacobiDescend_f32`)). The numbers `aₙ`, `bₙ` and the number of
   steps are functions of `k` and `kp` alone.
2. Exact facts in binary32: with `k ≤ 2⁻²⁴` and `kp ≠ 0` no step is taken, `sn`, `cn` are libm's
   `sin u` and `cos u`, and `dn` is 1 (`jacobi_f32_of_le`; `jacobi_f32_zero` for `k = 0`), and,
   given that libm's `sin` and `tanh` are odd and its `cos` and `cosh` are even, `sn(-u)` is
   `-sn(u)`, and `cn` and `dn` are the same at `-u` (`jacobi_f32_neg`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.complex (zero_f32 one_f32)
open conjure_dsp_lib.mid_side (half_f32)

namespace conjure_dsp_lib.special

/-! ## What the code computes -/

/-- One step of the arithmetic-geometric mean: `(a, b) ↦ (0.5·(a + b), sqrt(a·b))`, in binary32. -/
def jacobiStep_f32 (p : Float32 × Float32) : Float32 × Float32 :=
  (half_f32 * (p.1 + p.2), libm.sqrtModel_f32 (p.1 * p.2))

/-- The pair after `n` steps from `(1, kp)`. -/
def jacobiSeq_f32 (kp : Float32) : ℕ → Float32 × Float32
  | 0 => (one_f32, kp)
  | n + 1 => jacobiStep_f32 (jacobiSeq_f32 kp n)

/-- `aₙ`, the first number of the pair after `n` steps. -/
def jacobiA_f32 (kp : Float32) (n : ℕ) : Float32 := (jacobiSeq_f32 kp n).1

/-- `bₙ`, the second number of the same pair. -/
def jacobiB_f32 (kp : Float32) (n : ℕ) : Float32 := (jacobiSeq_f32 kp n).2

/-- `c₀ = k` and `cₙ₊₁ = 0.5·(aₙ - bₙ)`, in binary32. -/
def jacobiC_f32 (k kp : Float32) : ℕ → Float32
  | 0 => k
  | n + 1 => half_f32 * (jacobiA_f32 kp n - jacobiB_f32 kp n)

/-- The first loop's stopping test, in binary32: `cₙ ≤ (0.5·ε)·aₙ` with `ε = f32::EPSILON`. -/
def JacobiStops_f32 (k kp : Float32) (n : ℕ) : Prop :=
  jacobiC_f32 k kp n ≤ half_f32 * core.f32.F32.EPSILON * jacobiA_f32 kp n

instance (k kp : Float32) (n : ℕ) : Decidable (JacobiStops_f32 k kp n) := by
  unfold JacobiStops_f32; infer_instance

/-- The first loop ends after step `n`: `n ≥ 16`, or the test holds. -/
def JacobiEnds_f32 (k kp : Float32) (n : ℕ) : Prop := 16 ≤ n ∨ JacobiStops_f32 k kp n

instance (k kp : Float32) : DecidablePred (JacobiEnds_f32 k kp) := fun n => by
  unfold JacobiEnds_f32; infer_instance

/-- **The number `N` of steps** the first loop takes: the first at which it ends. It does not
depend on `u`. -/
def jacobiSteps_f32 (k kp : Float32) : ℕ :=
  Nat.find (⟨16, Or.inl le_rfl⟩ : ∃ n, JacobiEnds_f32 k kp n)

/-- **At most 16 steps.** -/
theorem jacobiSteps_f32_le (k kp : Float32) : jacobiSteps_f32 k kp ≤ 16 :=
  Nat.find_min' _ (Or.inl le_rfl)

/-- **One step of the second loop**: the values at step `n` from the values `v` at step `n + 1`,
with `a = aₙ`, `b = bₙ` and `A = aₙ₊₁`, in binary32. -/
def jacobiLanden_f32 (v : jacobi.SnCnDnF32) (a b A : Float32) : jacobi.SnCnDnF32 :=
  { sn := a * v.sn / (A + half_f32 * (a - b) * (v.sn * v.sn))
    cn := A * (v.cn * v.dn) / (A + half_f32 * (a - b) * (v.sn * v.sn))
    dn := (A * (v.cn * v.cn) + b * (v.sn * v.sn)) / (A * (v.cn * v.cn) + a * (v.sn * v.sn)) }

/-- The second loop: from the values at step `n` down to those at step 0. -/
def jacobiDescend_f32 (kp : Float32) : ℕ → jacobi.SnCnDnF32 → jacobi.SnCnDnF32
  | 0, v => v
  | n + 1, v => jacobiDescend_f32 kp n
      (jacobiLanden_f32 v (jacobiA_f32 kp n) (jacobiB_f32 kp n) (jacobiA_f32 kp (n + 1)))

/-- `sin φ`, `cos φ` and 1. -/
def jacobiBase_f32 (φ : Float32) : jacobi.SnCnDnF32 :=
  { sn := libm.sinModel_f32 φ, cn := libm.cosModel_f32 φ, dn := one_f32 }

/-- The values for `kp = 0`: `tanh u`, `1/cosh u` and `1/cosh u`, in binary32. -/
def jacobiOne_f32 (u : Float32) : jacobi.SnCnDnF32 :=
  { sn := libm.tanhModel_f32 u
    cn := one_f32 / libm.coshModel_f32 u
    dn := one_f32 / libm.coshModel_f32 u }

/-- **What `jacobi_f32` returns.** The test `kp == 0` is the IEEE comparison: true for both zeros,
false for a NaN. -/
def jacobiVal_f32 (u k kp : Float32) : jacobi.SnCnDnF32 :=
  if kp == zero_f32 then jacobiOne_f32 u
  else jacobiDescend_f32 kp (jacobiSteps_f32 k kp)
    (jacobiBase_f32 (jacobiA_f32 kp (jacobiSteps_f32 k kp) * u))

/-- The first `n` entries of `x` are `f 0`, …, `f (n - 1)`. -/
def Holds_f32 (x : Aeneas.Std.Array Float32 17#usize) (f : ℕ → Float32) (n : ℕ) : Prop :=
  ∀ j < n, x.val[j]? = some (f j)

/-- Writing `f n` at index `n`. -/
theorem Holds_f32.set {x : Aeneas.Std.Array Float32 17#usize} {f : ℕ → Float32} {n : ℕ}
    (h : Holds_f32 x f n) (i : Std.Usize) (hi : i.val = n) (hn : n < 17) :
    Holds_f32 (x.set i (f n)) f (n + 1) := by
  intro j hj
  rw [Aeneas.Std.Array.set_val_eq, hi, List.getElem?_set]
  have hl : x.val.length = 17 := by scalar_tac
  by_cases e : n = j
  · subst e; simp [hl, hn]
  · rw [ite_eq_right e]; exact h j (by omega)

/-- The entry at an index within the filled part. -/
theorem Holds_f32.getElem {x : Aeneas.Std.Array Float32 17#usize} {f : ℕ → Float32} {n : ℕ}
    (h : Holds_f32 x f n) (j : ℕ) (hj : j < n) (hl : j < x.val.length) : x.val[j] = f j := by
  have := h j hj
  rw [List.getElem?_eq_getElem hl] at this
  exact Option.some.inj this

/-- **The first loop** of the translated code never fails; it takes `N = jacobiSteps_f32 k kp`
steps and leaves the numbers `a₀, …, a_N` and `b₀, …, b_(N-1)`. -/
theorem scale_f32_loop_spec (k kp : Float32) (a b : Aeneas.Std.Array Float32 17#usize)
    (ha : Holds_f32 a (jacobiA_f32 kp) 1) :
    jacobi.scale_f32_loop a b one_f32 kp k 0#usize ⦃ fun r =>
      r.1.val = jacobiSteps_f32 k kp ∧
      Holds_f32 r.2.1 (jacobiA_f32 kp) (jacobiSteps_f32 k kp + 1) ∧
      Holds_f32 r.2.2 (jacobiB_f32 kp) (jacobiSteps_f32 k kp) ⦄ := by
  have hdone : ∀ n, JacobiEnds_f32 k kp n → (∀ j < n, ¬ JacobiEnds_f32 k kp j) →
      jacobiSteps_f32 k kp = n := fun n h1 h2 => (Nat.find_eq_iff _).mpr ⟨h1, fun j hj => h2 j hj⟩
  unfold jacobi.scale_f32_loop
  apply loop.spec_decr_nat (fun x => 16 - x.2.2.2.2.2.val)
    (fun x => x.2.2.2.2.2.val ≤ 16 ∧ (∀ j < x.2.2.2.2.2.val, ¬ JacobiEnds_f32 k kp j) ∧
      x.2.2.1 = jacobiA_f32 kp x.2.2.2.2.2.val ∧ x.2.2.2.1 = jacobiB_f32 kp x.2.2.2.2.2.val ∧
      x.2.2.2.2.1 = jacobiC_f32 k kp x.2.2.2.2.2.val ∧
      Holds_f32 x.1 (jacobiA_f32 kp) (x.2.2.2.2.2.val + 1) ∧
      Holds_f32 x.2.1 (jacobiB_f32 kp) x.2.2.2.2.2.val)
  · rintro ⟨a1, b1, an, bn, c, n⟩ ⟨hn, hlt, han, hbn, hc, hA, hB⟩
    simp only at hn hlt han hbn hc hA hB
    simp only [jacobi.scale_f32_loop.body, libm.math.sqrt.sqrtf]
    step*
    · -- The test passed.
      rename_i h16 hstop
      have hs : JacobiStops_f32 k kp n.val := by
        unfold JacobiStops_f32; rw [← hc, ← han]; exact hstop
      rw [hdone n.val (Or.inr hs) hlt]
      exact ⟨rfl, hA, hB⟩
    · -- One more step.
      rename_i h16 hstop _ _
      have h16' : n.val < 16 := by scalar_tac
      have hs : ¬ JacobiEnds_f32 k kp n.val := by
        unfold JacobiEnds_f32 JacobiStops_f32
        rw [← hc, ← han]
        exact fun h => h.elim (by omega) hstop
      subst han hbn hc a1_post a2_post
      rw [n1_post]
      refine ⟨by omega, fun j hj => ?_, rfl, rfl, rfl, hA.set n1 n1_post (by omega),
        hB.set n rfl (by omega), by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact hlt j h
      · exact hs
    · -- After step 16.
      rename_i h16
      rw [hdone n.val (Or.inl (by scalar_tac)) hlt]
      exact ⟨rfl, hA, hB⟩
  · exact ⟨by simp, by simp, rfl, rfl, rfl, ha, fun j hj => absurd hj (by simp)⟩

/-- One step of the second loop never fails and computes `jacobiLanden_f32`. -/
theorem landen_f32_eq (v : jacobi.SnCnDnF32) (a b A : Float32) :
    jacobi.landen_f32 v a b A = ok (jacobiLanden_f32 v a b A) := by
  unfold jacobi.landen_f32
  rfl

/-- **The second loop** of the translated code never fails and computes `jacobiDescend_f32`. -/
theorem descend_f32_eq (kp : Float32) (v : jacobi.SnCnDnF32)
    (a b : Aeneas.Std.Array Float32 17#usize) (n : Std.Usize) (hn : n.val ≤ 16)
    (ha : Holds_f32 a (jacobiA_f32 kp) (n.val + 1)) (hb : Holds_f32 b (jacobiB_f32 kp) n.val) :
    jacobi.descend_f32 v n a b = ok (jacobiDescend_f32 kp n.val v) := by
  apply eq_ok_of_spec
  unfold jacobi.descend_f32 jacobi.descend_f32_loop
  apply loop.spec_decr_nat (fun x => x.2.val)
    (fun x => x.2.val ≤ n.val ∧ jacobiDescend_f32 kp x.2.val x.1 = jacobiDescend_f32 kp n.val v)
  · rintro ⟨w, m⟩ ⟨hm, hinv⟩
    simp only at hm hinv
    simp only [jacobi.descend_f32_loop.body, landen_f32_eq]
    step*
    · -- One more step.
      have h1 : m.val = i.val + 1 := by omega
      refine ⟨by omega, ?_, by omega⟩
      rw [← hinv, fl_post, fl1_post, fl2_post, ha.getElem _ (by omega), hb.getElem _ (by omega),
        ha.getElem _ (by omega), h1]
      rfl
    · -- Step 0 is reached.
      have h0 : m.val = 0 := by scalar_tac
      rw [← hinv, h0]
      rfl
  · exact ⟨le_rfl, rfl⟩

/-- **`jacobi_f32` never fails and returns `jacobiVal_f32 u k kp`**, for all arguments: the closed
form for `kp = 0`, otherwise at most 16 steps of the first loop, then the second loop, each
operation in binary32, with libm's functions unknown functions. In particular every array index is
in bounds. -/
theorem jacobi_f32_eq (u k kp : Float32) :
    jacobi.jacobi_f32 u k kp = ok (jacobiVal_f32 u k kp) := by
  have hzero : Float32.ofBits 0 = zero_f32 := rfl
  by_cases h0 : (kp == zero_f32) = true
  · rw [jacobiVal_f32, ite_eq_left h0]
    unfold jacobi.jacobi_f32
    rw [hzero, ite_eq_left h0]
    simp only [libm.math.coshf.coshf, libm.math.tanhf.tanhf, bind_ok]
    rfl
  have hz : Holds_f32 ((Array.repeat 17#usize zero_f32).set 0#usize one_f32)
      (jacobiA_f32 kp) 1 := by
    intro j hj
    obtain rfl : j = 0 := by omega
    simp [Aeneas.Std.Array.set_val_eq, Array.repeat]
    rfl
  have hloop := scale_f32_loop_spec k kp _ (Array.repeat 17#usize zero_f32) hz
  obtain ⟨⟨n, a, b⟩, hr, hn, hA, hB⟩ := delay.exists_ok_of_spec hloop
  simp only at hn hA hB
  have hN := jacobiSteps_f32_le k kp
  rw [← hn] at hA hB hN
  have hl : n.val < a.val.length := by scalar_tac
  apply eq_ok_of_spec
  rw [jacobiVal_f32, ite_eq_right h0]
  unfold jacobi.jacobi_f32 jacobi.scale_f32
  rw [hzero, ite_eq_right h0]
  simp only [libm.math.sinf.sinf, libm.math.cosf.cosf]
  step with Array.update_spec as ⟨a', ha'⟩
  rw [ha']
  change (do let x ← jacobi.scale_f32_loop _ _ one_f32 kp k 0#usize; _) ⦃ _ ⦄
  erw [hr]
  simp only [bind_ok]
  step as ⟨an, han⟩
  rw [descend_f32_eq kp _ a b n hN hA hB, han, hA.getElem _ (by omega)]
  simp only [WP.spec_ok]
  rw [hn]
  rfl

/-! ## Values at `-u` -/

/-- Multiplying by a negated number negates the product, bit for bit, for every `x` and `y`. -/
theorem mul_neg_f32 (x y : Float32) : x * (-y) = -(x * y) := by
  apply complex.eq_of_unpack_eq_f32
  rw [complex.unpack_neg_f32]
  change (Float32.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
    (-y).toModel.unpack)).unpack = (Float32.Model.pack (Float.Model.UnpackedFloat.mul _
    x.toModel.unpack y.toModel.unpack)).unpack.neg
  rw [complex.unpack_neg_f32, unpacked_mul_neg]
  exact clip.unpack_pack_neg _ _

/-- Dividing a negated number negates the quotient, bit for bit, for every `x` and `y`. -/
theorem neg_div_f32 (x y : Float32) : -x / y = -(x / y) := by
  apply complex.eq_of_unpack_eq_f32
  rw [complex.unpack_neg_f32]
  change (Float32.Model.pack (Float.Model.UnpackedFloat.div _ (-x).toModel.unpack
    y.toModel.unpack)).unpack = (Float32.Model.pack (Float.Model.UnpackedFloat.div _
    x.toModel.unpack y.toModel.unpack)).unpack.neg
  rw [complex.unpack_neg_f32, unpacked_div_neg]
  exact clip.unpack_pack_neg _ _

/-- libm's `sin` and `tanh` are odd and its `cos` and `cosh` are even, bit for bit in Lean's float
model. A hypothesis about libm's code, not proved. -/
structure LibmParity_f32 : Prop where
  /-- `sin(-x) = -sin(x)`. -/
  sin_neg : ∀ x, libm.sinModel_f32 (-x) = -libm.sinModel_f32 x
  /-- `cos(-x) = cos(x)`. -/
  cos_neg : ∀ x, libm.cosModel_f32 (-x) = libm.cosModel_f32 x
  /-- `tanh(-x) = -tanh(x)`. -/
  tanh_neg : ∀ x, libm.tanhModel_f32 (-x) = -libm.tanhModel_f32 x
  /-- `cosh(-x) = cosh(x)`. -/
  cosh_neg : ∀ x, libm.coshModel_f32 (-x) = libm.coshModel_f32 x

/-- The same `cn` and `dn`, with `sn` negated. -/
def negSn_f32 (v : jacobi.SnCnDnF32) : jacobi.SnCnDnF32 := { v with sn := -v.sn }

/-- One step of the second loop from values with `sn` negated gives the values with `sn`
negated. -/
theorem jacobiLanden_f32_neg (v : jacobi.SnCnDnF32) (a b A : Float32) :
    jacobiLanden_f32 (negSn_f32 v) a b A = negSn_f32 (jacobiLanden_f32 v a b A) := by
  have h : -v.sn * -v.sn = v.sn * v.sn := by
    rw [mul_neg_f32, complex.mul_comm_f32, mul_neg_f32, complex.neg_neg_f32]
  simp only [jacobiLanden_f32, negSn_f32, h, mul_neg_f32, neg_div_f32]

/-- The same for the whole second loop. -/
theorem jacobiDescend_f32_neg (kp : Float32) (n : ℕ) (v : jacobi.SnCnDnF32) :
    jacobiDescend_f32 kp n (negSn_f32 v) = negSn_f32 (jacobiDescend_f32 kp n v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [jacobiDescend_f32, jacobiLanden_f32_neg, ih]; rfl

/-- The values at `-u`: `sn` is negated, `cn` and `dn` are the same. -/
theorem jacobiVal_f32_neg (h : LibmParity_f32) (u k kp : Float32) :
    jacobiVal_f32 (-u) k kp = negSn_f32 (jacobiVal_f32 u k kp) := by
  by_cases h0 : (kp == zero_f32) = true
  · simp only [jacobiVal_f32, ite_eq_left h0, jacobiOne_f32, h.tanh_neg, h.cosh_neg, negSn_f32]
  · simp only [jacobiVal_f32, ite_eq_right h0]
    rw [← jacobiDescend_f32_neg, mul_neg_f32]
    simp only [jacobiBase_f32, h.sin_neg, h.cos_neg, negSn_f32]

/-- **`jacobi_f32` is odd in `sn` and even in `cn` and `dn`**, bit for bit, for every `u`, `k` and
`kp`, given `LibmParity_f32`. -/
theorem jacobi_f32_neg (h : LibmParity_f32) (u k kp : Float32) :
    jacobi.jacobi_f32 (-u) k kp =
      ok { jacobiVal_f32 u k kp with sn := -(jacobiVal_f32 u k kp).sn } := by
  rw [jacobi_f32_eq, jacobiVal_f32_neg h]; rfl

/-! ## No step -/

/-- **With `k ≤ 0.5·ε = 2⁻²⁴`** (so also for every negative `k`), for every `u` and every `kp` that
does not compare equal to 0 (a NaN included), no step is taken: `sn` and `cn` are exactly libm's
`sin u` and `cos u`, and `dn` is exactly 1. -/
theorem jacobi_f32_of_le (u k kp : Float32) (hk : k ≤ half_f32 * core.f32.F32.EPSILON)
    (hkp : (kp == zero_f32) = false) :
    jacobiSteps_f32 k kp = 0 ∧ jacobi.jacobi_f32 u k kp =
      ok { sn := libm.sinModel_f32 u, cn := libm.cosModel_f32 u, dn := one_f32 } := by
  have h0 : jacobiSteps_f32 k kp = 0 := by
    refine (Nat.find_eq_zero _).mpr (Or.inr ?_)
    change k ≤ half_f32 * core.f32.F32.EPSILON * one_f32
    rw [complex.mul_one_f32]; exact hk
  refine ⟨h0, ?_⟩
  rw [jacobi_f32_eq, jacobiVal_f32, ite_eq_right (by simp [hkp]), h0]
  change ok (jacobiBase_f32 (one_f32 * u)) = _
  rw [complex.one_mul_f32]; rfl

/-- **`k = 0`**, for every `kp` that does not compare equal to 0: no step is taken, `sn` and `cn`
are exactly libm's `sin u` and `cos u`, and `dn` is exactly 1. -/
theorem jacobi_f32_zero (u kp : Float32) (hkp : (kp == zero_f32) = false) :
    jacobiSteps_f32 0 kp = 0 ∧ jacobi.jacobi_f32 u 0 kp =
      ok { sn := libm.sinModel_f32 u, cn := libm.cosModel_f32 u, dn := one_f32 } :=
  jacobi_f32_of_le u 0 kp (by decide) hkp

end conjure_dsp_lib.special
