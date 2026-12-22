module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Special.AgmF64
public import ConjureDSPLib.Special.Jacobi

/-!
# The Jacobi elliptic functions in f64

About `jacobi_f64` from `src/special/jacobi.rs`, as Aeneas translated it (into
`ConjureDSPLib/Code/Funs.lean`), with libm's functions the unknown functions `libm.sqrtModel_f64`,
`libm.sinModel_f64`, `libm.cosModel_f64`, `libm.asinModel_f64`, `libm.tanhModel_f64` and
`libm.coshModel_f64`. This file proves:

1. What the code computes, for all arguments: `jacobi_f64_eq` (the Rust function never fails and
   returns `jacobiVal_f64 u k kp`: for `kp = 0` (of either sign) `tanh u`, `1/cosh u` and
   `1/cosh u`; otherwise the numbers `aₙ`, `cₙ` (`jacobiA_f64`, `jacobiC_f64`) for
   `jacobiSteps_f64 k kp ≤ 16` steps, then the phase from `φ_N = (2^N·a_N)·u` down to `φ₀`). The
   numbers `aₙ`, `cₙ` and the number of steps are functions of `k` and `kp` alone.
2. Exact facts in binary64: with `k ≤ 2⁻⁵³` and `kp ≠ 0` no step is taken and `sn`, `cn` are libm's
   `sin u` and `cos u` (`jacobi_f64_of_le`; `jacobi_f64_zero` for `k = 0`), `dn = 1` for `k = 0`,
   `k' = 1` (`jacobi_f64_zero_one`), and, given that libm's `sin` and `asin` are odd and `+0` at
   `+0`, its `tanh` is odd, and its `cos` and `cosh` are even, the values at `-u` (`jacobi_f64_neg`,
   `jacobi_f64_neg_of_sn_ne_zero`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.complex (zero_f64 one_f64 two_f64)
open conjure_dsp_lib.mid_side (half_f64)

namespace conjure_dsp_lib.special

/-! ## What the code computes -/

/-- `aₙ`, from `a₀ = 1`, `b₀ = kp`: the first number of the pair after `n` steps
`(a, b) ← (0.5·(a + b), sqrt(a·b))`, in binary64. -/
def jacobiA_f64 (kp : Float) (n : ℕ) : Float := (agmSeq_f64 (one_f64, kp) n).1

/-- `bₙ`, the second number of the same pair. -/
def jacobiB_f64 (kp : Float) (n : ℕ) : Float := (agmSeq_f64 (one_f64, kp) n).2

/-- `c₀ = k` and `cₙ₊₁ = 0.5·(aₙ - bₙ)`, in binary64. -/
def jacobiC_f64 (k kp : Float) : ℕ → Float
  | 0 => k
  | n + 1 => half_f64 * (jacobiA_f64 kp n - jacobiB_f64 kp n)

/-- The first loop's stopping test, in binary64: `cₙ ≤ (0.5·ε)·aₙ` with `ε = f64::EPSILON`. -/
def JacobiStops_f64 (k kp : Float) (n : ℕ) : Prop :=
  jacobiC_f64 k kp n ≤ half_f64 * core.f64.F64.EPSILON * jacobiA_f64 kp n

instance (k kp : Float) (n : ℕ) : Decidable (JacobiStops_f64 k kp n) := by
  unfold JacobiStops_f64; infer_instance

/-- The first loop ends after step `n`: `n ≥ 16`, or the test holds. -/
def JacobiEnds_f64 (k kp : Float) (n : ℕ) : Prop := 16 ≤ n ∨ JacobiStops_f64 k kp n

instance (k kp : Float) : DecidablePred (JacobiEnds_f64 k kp) := fun n => by
  unfold JacobiEnds_f64; infer_instance

/-- **The number `N` of steps** the first loop takes: the first at which it ends. It does not
depend on `u`. -/
def jacobiSteps_f64 (k kp : Float) : ℕ :=
  Nat.find (⟨16, Or.inl le_rfl⟩ : ∃ n, JacobiEnds_f64 k kp n)

/-- **At most 16 steps.** -/
theorem jacobiSteps_f64_le (k kp : Float) : jacobiSteps_f64 k kp ≤ 16 :=
  Nat.find_min' _ (Or.inl le_rfl)

/-- `2^n` in binary64, by doubling 1 `n` times. -/
def twoPow_f64 : ℕ → Float
  | 0 => one_f64
  | n + 1 => twoPow_f64 n * two_f64

/-- One step of the second loop: `φₙ₋₁ = 0.5·(φₙ + asin((cₙ/aₙ)·sin φₙ))`, in binary64. -/
def jacobiDown_f64 (a c φ : Float) : Float :=
  half_f64 * (φ + libm.asinModel_f64 (c / a * libm.sinModel_f64 φ))

/-- The second loop: from `φₙ` down to `φ₀`. -/
def jacobiPhase_f64 (k kp : Float) : ℕ → Float → Float
  | 0, φ => φ
  | n + 1, φ =>
    jacobiPhase_f64 k kp n (jacobiDown_f64 (jacobiA_f64 kp (n + 1)) (jacobiC_f64 k kp (n + 1)) φ)

/-- `φ₀`, from `φ_N = (2^N·a_N)·u`, `N` the number of steps. -/
def jacobiPhi_f64 (u k kp : Float) : Float :=
  jacobiPhase_f64 k kp (jacobiSteps_f64 k kp)
    (twoPow_f64 (jacobiSteps_f64 k kp) * jacobiA_f64 kp (jacobiSteps_f64 k kp) * u)

/-- `sin φ`, `cos φ` and `sqrt(kp·kp + (k·cos φ)·(k·cos φ))`, in binary64. -/
def jacobiOf_f64 (k kp φ : Float) : jacobi.SnCnDnF64 :=
  { sn := libm.sinModel_f64 φ
    cn := libm.cosModel_f64 φ
    dn := libm.sqrtModel_f64
      (kp * kp + k * libm.cosModel_f64 φ * (k * libm.cosModel_f64 φ)) }

/-- The values for `kp = 0`: `tanh u`, `1/cosh u` and `1/cosh u`, in binary64. -/
def jacobiOne_f64 (u : Float) : jacobi.SnCnDnF64 :=
  { sn := libm.tanhModel_f64 u
    cn := one_f64 / libm.coshModel_f64 u
    dn := one_f64 / libm.coshModel_f64 u }

/-- **What `jacobi_f64` returns.** The test `kp == 0` is the IEEE comparison: true for both zeros,
false for a NaN. -/
def jacobiVal_f64 (u k kp : Float) : jacobi.SnCnDnF64 :=
  if kp == zero_f64 then jacobiOne_f64 u else jacobiOf_f64 k kp (jacobiPhi_f64 u k kp)

/-- The first `n + 1` entries of `x` are `f 0`, …, `f n`. -/
def Holds_f64 (x : Aeneas.Std.Array Float 17#usize) (f : ℕ → Float) (n : ℕ) : Prop :=
  ∀ j ≤ n, x.val[j]? = some (f j)

/-- Writing `f (n + 1)` at index `n + 1`. -/
theorem Holds_f64.set {x : Aeneas.Std.Array Float 17#usize} {f : ℕ → Float} {n : ℕ}
    (h : Holds_f64 x f n) (i : Std.Usize) (hi : i.val = n + 1) (hn : n + 1 < 17) :
    Holds_f64 (x.set i (f (n + 1))) f (n + 1) := by
  intro j hj
  rw [Aeneas.Std.Array.set_val_eq, hi, List.getElem?_set]
  have hl : x.val.length = 17 := by scalar_tac
  by_cases e : n + 1 = j
  · subst e; simp [hl, hn]
  · rw [ite_eq_right e]; exact h j (by omega)

/-- The entry at an index within the filled part. -/
theorem Holds_f64.getElem {x : Aeneas.Std.Array Float 17#usize} {f : ℕ → Float} {n : ℕ}
    (h : Holds_f64 x f n) (j : ℕ) (hj : j ≤ n) (hl : j < x.val.length) : x.val[j] = f j := by
  have := h j hj
  rw [List.getElem?_eq_getElem hl] at this
  exact Option.some.inj this

/-- **The first loop** of the translated code never fails; it takes `jacobiSteps_f64 k kp` steps
and leaves `2^N` and the numbers `a₀, …, a_N` and `c₀, …, c_N`. -/
theorem scale_f64_loop_spec (k kp : Float) (a c : Aeneas.Std.Array Float 17#usize)
    (ha : Holds_f64 a (jacobiA_f64 kp) 0) (hc : Holds_f64 c (jacobiC_f64 k kp) 0) :
    jacobi.scale_f64_loop a c one_f64 k kp one_f64 0#usize ⦃ fun r =>
      r.2.2.2.val = jacobiSteps_f64 k kp ∧ r.2.2.1 = twoPow_f64 (jacobiSteps_f64 k kp) ∧
      Holds_f64 r.1 (jacobiA_f64 kp) (jacobiSteps_f64 k kp) ∧
      Holds_f64 r.2.1 (jacobiC_f64 k kp) (jacobiSteps_f64 k kp) ⦄ := by
  have hdone : ∀ n, JacobiEnds_f64 k kp n → (∀ j < n, ¬ JacobiEnds_f64 k kp j) →
      jacobiSteps_f64 k kp = n := fun n h1 h2 => (Nat.find_eq_iff _).mpr ⟨h1, fun j hj => h2 j hj⟩
  unfold jacobi.scale_f64_loop
  apply loop.spec_decr_nat (fun x => 16 - x.2.2.2.2.2.2.val)
    (fun x => x.2.2.2.2.2.2.val ≤ 16 ∧ (∀ j < x.2.2.2.2.2.2.val, ¬ JacobiEnds_f64 k kp j) ∧
      x.2.2.1 = jacobiA_f64 kp x.2.2.2.2.2.2.val ∧ x.2.2.2.1 = jacobiC_f64 k kp x.2.2.2.2.2.2.val ∧
      x.2.2.2.2.1 = jacobiB_f64 kp x.2.2.2.2.2.2.val ∧
      x.2.2.2.2.2.1 = twoPow_f64 x.2.2.2.2.2.2.val ∧
      Holds_f64 x.1 (jacobiA_f64 kp) x.2.2.2.2.2.2.val ∧
      Holds_f64 x.2.1 (jacobiC_f64 k kp) x.2.2.2.2.2.2.val)
  · rintro ⟨a1, c1, an, cn, b, t, n⟩ ⟨hn, hlt, han, hcn, hb, ht, hA, hC⟩
    simp only at hn hlt han hcn hb ht hA hC
    simp only [jacobi.scale_f64_loop.body, libm.math.sqrt.sqrt]
    step*
    · -- The test passed.
      rename_i h16 hstop
      have hs : JacobiStops_f64 k kp n.val := by
        unfold JacobiStops_f64; rw [← hcn, ← han]; exact hstop
      rw [hdone n.val (Or.inr hs) hlt]
      exact ⟨rfl, ht, hA, hC⟩
    · -- One more step.
      rename_i h16 hstop _ _
      have h16' : n.val < 16 := by scalar_tac
      have hs : ¬ JacobiEnds_f64 k kp n.val := by
        unfold JacobiEnds_f64 JacobiStops_f64
        rw [← hcn, ← han]
        exact fun h => h.elim (by omega) hstop
      subst han hcn hb ht a1_post a2_post
      rw [n1_post]
      refine ⟨by omega, fun j hj => ?_, rfl, rfl, rfl, rfl, hA.set n1 n1_post (by omega),
        hC.set n1 n1_post (by omega), by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact hlt j h
      · exact hs
    · -- After step 16.
      rename_i h16
      rw [hdone n.val (Or.inl (by scalar_tac)) hlt]
      exact ⟨rfl, ht, hA, hC⟩
  · exact ⟨by simp, by simp, rfl, rfl, rfl, rfl, ha, hc⟩

/-- **The second loop** of the translated code never fails and computes `jacobiPhase_f64`. -/
theorem amplitude_f64_eq (k kp φ : Float) (a c : Aeneas.Std.Array Float 17#usize)
    (n : Std.Usize) (hn : n.val ≤ 16) (ha : Holds_f64 a (jacobiA_f64 kp) n.val)
    (hc : Holds_f64 c (jacobiC_f64 k kp) n.val) :
    jacobi.amplitude_f64 φ n a c = ok (jacobiPhase_f64 k kp n.val φ) := by
  apply eq_ok_of_spec
  unfold jacobi.amplitude_f64 jacobi.amplitude_f64_loop
  apply loop.spec_decr_nat (fun x => x.2.val)
    (fun x => x.2.val ≤ n.val ∧ jacobiPhase_f64 k kp x.2.val x.1 = jacobiPhase_f64 k kp n.val φ)
  · rintro ⟨ψ, m⟩ ⟨hm, hinv⟩
    simp only at hm hinv
    simp only [jacobi.amplitude_f64_loop.body, libm.math.sin.sin, libm.math.asin.asin]
    step*
    · -- One more step.
      have h1 : m.val - 1 + 1 = m.val := by omega
      rw [n1_post]
      refine ⟨by omega, ?_, by omega⟩
      rw [← hinv, ← h1, fl_post, fl1_post, ha.getElem _ hm, hc.getElem _ hm]
      conv_rhs => rw [jacobiPhase_f64, h1]
      rfl
    · -- `φ₀` is reached.
      have h0 : m.val = 0 := by scalar_tac
      rw [← hinv, h0]
      rfl
  · exact ⟨le_rfl, rfl⟩

/-- **`jacobi_f64` never fails and returns `jacobiVal_f64 u k kp`**, for all arguments: the closed
form for `kp = 0`, otherwise at most 16 steps of the first loop, then the second loop, each
operation in binary64, with libm's functions unknown functions. In particular every array index is
in bounds. -/
theorem jacobi_f64_eq (u k kp : Float) :
    jacobi.jacobi_f64 u k kp = ok (jacobiVal_f64 u k kp) := by
  have hzero : Float.ofBits 0 = zero_f64 := rfl
  by_cases h0 : (kp == zero_f64) = true
  · rw [jacobiVal_f64, ite_eq_left h0]
    unfold jacobi.jacobi_f64
    rw [hzero, ite_eq_left h0]
    simp only [libm.math.cosh.cosh, libm.math.tanh.tanh, bind_ok]
    rfl
  have hz : ∀ (x : Float) (f : ℕ → Float), f 0 = x →
      Holds_f64 ((Array.repeat 17#usize zero_f64).set 0#usize x) f 0 := by
    intro x f h j hj
    obtain rfl : j = 0 := by omega
    rw [h]
    simp [Aeneas.Std.Array.set_val_eq, Array.repeat]
  have hloop := scale_f64_loop_spec k kp _ _ (hz one_f64 (jacobiA_f64 kp) rfl)
    (hz k (jacobiC_f64 k kp) rfl)
  obtain ⟨⟨a, c, t, n⟩, hr, hn, ht, hA, hC⟩ := delay.exists_ok_of_spec hloop
  simp only at hn ht hA hC
  have hN := jacobiSteps_f64_le k kp
  rw [← hn] at hA hC hN
  have hl : n.val < a.val.length := by scalar_tac
  apply eq_ok_of_spec
  rw [jacobiVal_f64, ite_eq_right h0]
  unfold jacobi.jacobi_f64 jacobi.scale_f64
  rw [hzero, ite_eq_right h0]
  simp only [libm.math.sin.sin, libm.math.cos.cos, libm.math.sqrt.sqrt]
  step with Array.update_spec as ⟨a', ha'⟩
  step with Array.update_spec as ⟨c', hc'⟩
  rw [ha', hc']
  change (do let x ← jacobi.scale_f64_loop _ _ one_f64 k kp one_f64 0#usize; _) ⦃ _ ⦄
  erw [hr]
  simp only [bind_ok]
  step as ⟨an, han⟩
  rw [amplitude_f64_eq k kp _ a c n hN hA hC, han, hA.getElem _ le_rfl]
  simp only [bind_ok, WP.spec_ok]
  rw [ht, hn]
  rfl

/-! ## Signs and zeros in binary64 -/

/-- Multiplying by a negated number negates the product, bit for bit, for every `x` and `y`. -/
theorem mul_neg_f64 (x y : Float) : x * (-y) = -(x * y) := by
  apply complex.eq_of_unpack_eq_f64
  rw [complex.unpack_neg_f64]
  change (Float.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
    (-y).toModel.unpack)).unpack = (Float.Model.pack (Float.Model.UnpackedFloat.mul _
    x.toModel.unpack y.toModel.unpack)).unpack.neg
  rw [complex.unpack_neg_f64, unpacked_mul_neg]
  exact clip.unpack_pack_neg _ _

/-- Adding two negated numbers negates the sum, bit for bit, for every `x` and `y`, unless both
sums are `+0`. -/
theorem add_neg_neg_f64 (x y : Float) :
    -x + -y = -(x + y) ∨ (-x + -y = zero_f64 ∧ x + y = zero_f64) := by
  have h := unpacked_add_neg_neg Float.Model.Format.binary64 x.toModel.unpack y.toModel.unpack
  have e1 : -x + -y = Float.ofModel (Float.Model.pack (Float.Model.UnpackedFloat.add
      Float.Model.Format.binary64 x.toModel.unpack.neg y.toModel.unpack.neg)) := by
    rw [← complex.unpack_neg_f64, ← complex.unpack_neg_f64]; rfl
  have e2 : x + y = Float.ofModel (Float.Model.pack (Float.Model.UnpackedFloat.add
      Float.Model.Format.binary64 x.toModel.unpack y.toModel.unpack)) := rfl
  rcases h with h | ⟨h1, h2⟩
  · left
    apply complex.eq_of_unpack_eq_f64
    rw [complex.unpack_neg_f64, e1, e2, h]
    exact clip.unpack_pack_neg _ _
  · right
    rw [e1, e2, h1, h2]
    exact ⟨rfl, rfl⟩

/-- `x` is one of the two zeros, `+0` or `-0`. -/
def IsZero_f64 (x : Float) : Prop := x = zero_f64 ∨ x = -zero_f64

/-- A finite number of value 0 is one of the two zeros. -/
theorem isZero_of_real_f64 (x : Float) (hx : x.isFinite = true) (h : real_f64 x = 0) :
    IsZero_f64 x := by
  obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f64 x hx h
  cases s
  · right; apply complex.eq_of_unpack_eq_f64; rw [hs]; rfl
  · left; apply complex.eq_of_unpack_eq_f64; rw [hs]; rfl

/-- A zero is finite, with the value 0. -/
theorem IsZero_f64.finite {x : Float} (h : IsZero_f64 x) :
    x.isFinite = true ∧ real_f64 x = 0 := by
  have h0 := complex.zero_isFinite_f64
  rcases h with rfl | rfl
  · exact ⟨h0, complex.real_f64_zero⟩
  · exact ⟨isFinite_neg_f64 _ h0, by rw [real_neg_f64 _ h0, complex.real_f64_zero, neg_zero]⟩

/-- A zero compares equal to `+0`. -/
theorem IsZero_f64.beq {x : Float} (h : IsZero_f64 x) : (x == zero_f64) = true :=
  complex.beq_zero_f64 x h.finite.1 h.finite.2

/-- The product of a finite number and a zero is a zero. -/
theorem IsZero_f64.mul {x : Float} (h : IsZero_f64 x) (r : Float) (hr : r.isFinite = true) :
    IsZero_f64 (r * x) :=
  have h' := complex.mul_zero_f64 r x hr h.finite.1 h.finite.2
  isZero_of_real_f64 _ h'.1 h'.2

/-- The sum of two zeros is a zero. -/
theorem IsZero_f64.add {x y : Float} (hx : IsZero_f64 x) (hy : IsZero_f64 y) :
    IsZero_f64 (x + y) :=
  have h' := complex.add_zero_zero_f64 x y hx.finite.1 hx.finite.2 hy.finite.1 hy.finite.2
  isZero_of_real_f64 _ h'.1 h'.2

/-- A number that is its own negation is a NaN. -/
theorem isNaN_of_eq_neg_f64 (x : Float) (h : x = -x) : x.toModel.unpack.isNaN = true := by
  apply unpacked_isNaN_of_eq_neg
  rw [← complex.unpack_neg_f64, ← h]

/-- Two NaNs are the same number in Lean's model. -/
theorem eq_of_isNaN_f64 (x y : Float) (hx : x.toModel.unpack.isNaN = true)
    (hy : y.toModel.unpack.isNaN = true) : x = y :=
  complex.eq_of_unpack_eq_f64 _ _ (unpacked_eq_of_isNaN _ _ hx hy).1

/-- A NaN is its own negation in Lean's model. -/
theorem neg_isNaN_f64 (x : Float) (hx : x.toModel.unpack.isNaN = true) : -x = x := by
  apply complex.eq_of_unpack_eq_f64
  rw [complex.unpack_neg_f64]
  exact (unpacked_eq_of_isNaN _ _ hx hx).2

/-- A number that is not finite, times a zero, is a NaN. -/
theorem IsZero_f64.mul_isNaN {x : Float} (h : IsZero_f64 x) (r : Float)
    (hr : ¬ r.isFinite = true) : (r * x).toModel.unpack.isNaN = true := by
  obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f64 x h.finite.1 h.finite.2
  refine unpack_pack_isNaN _ _ ?_
  rw [hs]
  exact unpacked_mul_zero_isNaN _ _ s (by simpa [Float.isFinite, Float.Model.isFinite] using hr)

/-- A sum with a NaN is a NaN. -/
theorem add_isNaN_f64 (x y : Float) (hy : y.toModel.unpack.isNaN = true) :
    (x + y).toModel.unpack.isNaN = true :=
  unpack_pack_isNaN _ _ (unpacked_add_isNaN _ _ _ hy)

/-! ## Values at `-u` -/

/-- `y` is `-x`, or both are zeros. -/
def NegOrZeros_f64 (y x : Float) : Prop := y = -x ∨ (IsZero_f64 y ∧ IsZero_f64 x)

/-- libm's `sin`, `asin` and `tanh` are odd, its `sin` and `asin` are `+0` at `+0`, and its `cos`
and `cosh` are even, bit for bit in Lean's float model. A hypothesis about libm's code, not proved.
-/
structure LibmParity_f64 : Prop where
  /-- `sin(-x) = -sin(x)`. -/
  sin_neg : ∀ x, libm.sinModel_f64 (-x) = -libm.sinModel_f64 x
  /-- `asin(-x) = -asin(x)`. -/
  asin_neg : ∀ x, libm.asinModel_f64 (-x) = -libm.asinModel_f64 x
  /-- `cos(-x) = cos(x)`. -/
  cos_neg : ∀ x, libm.cosModel_f64 (-x) = libm.cosModel_f64 x
  /-- `sin(+0) = +0`. -/
  sin_zero : libm.sinModel_f64 zero_f64 = zero_f64
  /-- `asin(+0) = +0`. -/
  asin_zero : libm.asinModel_f64 zero_f64 = zero_f64
  /-- `tanh(-x) = -tanh(x)`. -/
  tanh_neg : ∀ x, libm.tanhModel_f64 (-x) = -libm.tanhModel_f64 x
  /-- `cosh(-x) = cosh(x)`. -/
  cosh_neg : ∀ x, libm.coshModel_f64 (-x) = libm.coshModel_f64 x

/-- libm's `sin` of a zero is a zero. -/
theorem LibmParity_f64.sin_isZero (h : LibmParity_f64) {x : Float} (hx : IsZero_f64 x) :
    IsZero_f64 (libm.sinModel_f64 x) := by
  rcases hx with rfl | rfl
  · exact Or.inl h.sin_zero
  · exact Or.inr (by rw [h.sin_neg, h.sin_zero])

/-- libm's `asin` of a zero is a zero. -/
theorem LibmParity_f64.asin_isZero (h : LibmParity_f64) {x : Float} (hx : IsZero_f64 x) :
    IsZero_f64 (libm.asinModel_f64 x) := by
  rcases hx with rfl | rfl
  · exact Or.inl h.asin_zero
  · exact Or.inr (by rw [h.asin_neg, h.asin_zero])

/-- libm's `cos` takes the same value at two numbers that are negated, or both zeros. -/
theorem LibmParity_f64.cos_eq (h : LibmParity_f64) {y x : Float} (hyx : NegOrZeros_f64 y x) :
    libm.cosModel_f64 y = libm.cosModel_f64 x := by
  rcases hyx with rfl | ⟨rfl | rfl, rfl | rfl⟩ <;> simp only [h.cos_neg]

/-- **One step of the second loop keeps the relation**: from phases that are negated, or both
zeros, to phases that are. -/
theorem jacobiDown_f64_neg (h : LibmParity_f64) (a c : Float) {y x : Float}
    (hyx : NegOrZeros_f64 y x) :
    NegOrZeros_f64 (jacobiDown_f64 a c y) (jacobiDown_f64 a c x) := by
  unfold jacobiDown_f64
  generalize c / a = r
  have hhalf : ∀ z, IsZero_f64 z → IsZero_f64 (half_f64 * z) := fun z hz =>
    hz.mul _ mid_side.half_isFinite_f64
  rcases hyx with rfl | ⟨hy, hx⟩
  · rw [h.sin_neg, mul_neg_f64, h.asin_neg]
    rcases add_neg_neg_f64 x (libm.asinModel_f64 (r * libm.sinModel_f64 x)) with e | ⟨e1, e2⟩
    · rw [e, mul_neg_f64]; exact Or.inl rfl
    · rw [e1, e2]; exact Or.inr ⟨hhalf _ (Or.inl rfl), hhalf _ (Or.inl rfl)⟩
  · by_cases hr : r.isFinite = true
    · have key : ∀ z, IsZero_f64 z → IsZero_f64
          (half_f64 * (z + libm.asinModel_f64 (r * libm.sinModel_f64 z))) := fun z hz =>
        hhalf _ (hz.add (h.asin_isZero ((h.sin_isZero hz).mul r hr)))
      exact Or.inr ⟨key y hy, key x hx⟩
    · -- `r·(±0)` is a NaN, and `asin` of a NaN is a NaN, because `asin` is odd.
      have key : ∀ z, IsZero_f64 z →
          (z + libm.asinModel_f64 (r * libm.sinModel_f64 z)).toModel.unpack.isNaN = true := by
        intro z hz
        have hn := (h.sin_isZero hz).mul_isNaN r hr
        refine add_isNaN_f64 _ _ (isNaN_of_eq_neg_f64 _ ?_)
        conv_lhs => rw [← neg_isNaN_f64 _ hn]
        exact h.asin_neg _
      left
      rw [eq_of_isNaN_f64 _ _ (key y hy) (key x hx), ← mul_neg_f64, neg_isNaN_f64 _ (key x hx)]

/-- The whole second loop keeps the relation. -/
theorem jacobiPhase_f64_neg (h : LibmParity_f64) (k kp : Float) (n : ℕ) {y x : Float}
    (hyx : NegOrZeros_f64 y x) :
    NegOrZeros_f64 (jacobiPhase_f64 k kp n y) (jacobiPhase_f64 k kp n x) := by
  induction n generalizing y x with
  | zero => exact hyx
  | succ n ih => exact ih (jacobiDown_f64_neg h _ _ hyx)

/-- The values at `-u`: `sn` is negated, or both values of `sn` are zeros; `cn` and `dn` are the
same. -/
theorem jacobiVal_f64_neg (h : LibmParity_f64) (u k kp : Float) :
    NegOrZeros_f64 (jacobiVal_f64 (-u) k kp).sn (jacobiVal_f64 u k kp).sn ∧
      (jacobiVal_f64 (-u) k kp).cn = (jacobiVal_f64 u k kp).cn ∧
      (jacobiVal_f64 (-u) k kp).dn = (jacobiVal_f64 u k kp).dn := by
  by_cases h0 : (kp == zero_f64) = true
  · simp only [jacobiVal_f64, ite_eq_left h0, jacobiOne_f64, h.tanh_neg, h.cosh_neg]
    exact ⟨Or.inl rfl, trivial, trivial⟩
  simp only [jacobiVal_f64, ite_eq_right h0]
  have hφ : NegOrZeros_f64 (jacobiPhi_f64 (-u) k kp) (jacobiPhi_f64 u k kp) := by
    unfold jacobiPhi_f64
    rw [mul_neg_f64]
    exact jacobiPhase_f64_neg h _ _ _ (Or.inl rfl)
  have hc := h.cos_eq hφ
  refine ⟨?_, hc, ?_⟩
  · change NegOrZeros_f64 (libm.sinModel_f64 _) (libm.sinModel_f64 _)
    rcases hφ with e | ⟨h1, h2⟩
    · rw [e, h.sin_neg]; exact Or.inl rfl
    · exact Or.inr ⟨h.sin_isZero h1, h.sin_isZero h2⟩
  · unfold jacobiOf_f64
    simp only [hc]

/-- **The Rust function at `-u`**, given `LibmParity_f64`: `cn` and `dn` are the same, bit for bit,
and `sn` is negated, or both values of `sn` are zeros (of either sign). -/
theorem jacobi_f64_neg (h : LibmParity_f64) (u k kp : Float) :
    ∃ s, jacobi.jacobi_f64 (-u) k kp = ok { jacobiVal_f64 u k kp with sn := s } ∧
      (s = -(jacobiVal_f64 u k kp).sn ∨
        ((s == zero_f64) = true ∧ ((jacobiVal_f64 u k kp).sn == zero_f64) = true)) := by
  obtain ⟨h1, h2, h3⟩ := jacobiVal_f64_neg h u k kp
  refine ⟨(jacobiVal_f64 (-u) k kp).sn, ?_, h1.imp_right fun hz => ⟨hz.1.beq, hz.2.beq⟩⟩
  rw [jacobi_f64_eq]
  simp only [← h2, ← h3]

/-- **`jacobi_f64` is odd in `sn` and even in `cn` and `dn`**, bit for bit, given
`LibmParity_f64`, whenever `sn` does not compare equal to 0. -/
theorem jacobi_f64_neg_of_sn_ne_zero (h : LibmParity_f64) (u k kp : Float)
    (hs : ((jacobiVal_f64 u k kp).sn == zero_f64) = false) :
    jacobi.jacobi_f64 (-u) k kp =
      ok { jacobiVal_f64 u k kp with sn := -(jacobiVal_f64 u k kp).sn } := by
  obtain ⟨s, h1, rfl | h2⟩ := jacobi_f64_neg h u k kp
  · exact h1
  · rw [h2.2] at hs; cases hs

/-! ## No step -/

/-- **With `k ≤ 0.5·ε = 2⁻⁵³`** (so also for every negative `k`), for every `u` and every `kp` that
does not compare equal to 0 (a NaN included), no step is taken and `φ₀ = u`: `sn` and `cn` are
exactly libm's `sin u` and `cos u`. -/
theorem jacobi_f64_of_le (u k kp : Float) (hk : k ≤ half_f64 * core.f64.F64.EPSILON)
    (hkp : (kp == zero_f64) = false) :
    jacobiSteps_f64 k kp = 0 ∧ jacobi.jacobi_f64 u k kp = ok (jacobiOf_f64 k kp u) := by
  have h0 : jacobiSteps_f64 k kp = 0 := by
    refine (Nat.find_eq_zero _).mpr (Or.inr ?_)
    change k ≤ half_f64 * core.f64.F64.EPSILON * one_f64
    rw [complex.mul_one_f64]; exact hk
  refine ⟨h0, ?_⟩
  rw [jacobi_f64_eq, jacobiVal_f64, ite_eq_right (by simp [hkp]), jacobiPhi_f64, h0]
  change ok (jacobiOf_f64 k kp (one_f64 * one_f64 * u)) = _
  rw [complex.one_mul_f64, complex.one_mul_f64]

/-- **`k = 0`**, for every `kp` that does not compare equal to 0: no step is taken, and `sn` and
`cn` are exactly libm's `sin u` and `cos u`. -/
theorem jacobi_f64_zero (u kp : Float) (hkp : (kp == zero_f64) = false) :
    jacobiSteps_f64 0 kp = 0 ∧ jacobi.jacobi_f64 u 0 kp = ok (jacobiOf_f64 0 kp u) :=
  jacobi_f64_of_le u 0 kp (by decide) hkp

/-- **`k = 0`, `k' = 1`**: if libm's `sqrt(1.0)` is `1.0` and its `cos u` is finite, the result is
exactly `(sin u, cos u, 1)`, with libm's `sin` and `cos`. -/
theorem jacobi_f64_zero_one (u : Float) (hsqrt : libm.sqrtModel_f64 one_f64 = one_f64)
    (hcos : (libm.cosModel_f64 u).isFinite = true) :
    jacobi.jacobi_f64 u 0 one_f64 =
      ok { sn := libm.sinModel_f64 u, cn := libm.cosModel_f64 u, dn := one_f64 } := by
  rw [(jacobi_f64_zero u one_f64 (by decide)).2, jacobiOf_f64]
  have hz : IsZero_f64 (0 * libm.cosModel_f64 u) := by
    rw [complex.mul_comm_f64]
    exact IsZero_f64.mul (Or.inl rfl) _ hcos
  have e : one_f64 * one_f64 + 0 * libm.cosModel_f64 u * (0 * libm.cosModel_f64 u) = one_f64 := by
    rcases hz with e | e <;> rw [e] <;> decide
  rw [e, hsqrt]

end conjure_dsp_lib.special
