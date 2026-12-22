module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Special.AgmF32
public import ConjureDSPLib.Special.Jacobi

/-!
# The Jacobi elliptic functions in f32

About `jacobi_f32` from `src/special/jacobi.rs`, as Aeneas translated it (into
`ConjureDSPLib/Code/Funs.lean`), with libm's functions the unknown functions `libm.sqrtModel_f32`,
`libm.sinModel_f32`, `libm.cosModel_f32`, `libm.asinModel_f32`, `libm.tanhModel_f32` and
`libm.coshModel_f32`. This file proves:

1. What the code computes, for all arguments: `jacobi_f32_eq` (the Rust function never fails and
   returns `jacobiVal_f32 u k kp`: for `kp = 0` (of either sign) `tanhf u`, `1/coshf u` and
   `1/coshf u`; otherwise the numbers `aₙ`, `cₙ` (`jacobiA_f32`, `jacobiC_f32`) for
   `jacobiSteps_f32 k kp ≤ 16` steps, then the phase from `φ_N = (2^N·a_N)·u` down to `φ₀`). The
   numbers `aₙ`, `cₙ` and the number of steps are functions of `k` and `kp` alone.
2. Exact facts in binary32: with `k ≤ 2⁻²⁴` and `kp ≠ 0` no step is taken and `sn`, `cn` are libm's
   `sinf u` and `cosf u` (`jacobi_f32_of_le`; `jacobi_f32_zero` for `k = 0`), `dn = 1` for `k = 0`,
   `k' = 1` (`jacobi_f32_zero_one`), and, given that libm's `sinf` and `asinf` are odd and `+0` at
   `+0`, its `tanhf` is odd, and its `cosf` and `coshf` are even, the values at `-u`
   (`jacobi_f32_neg`, `jacobi_f32_neg_of_sn_ne_zero`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.complex (zero_f32 one_f32 two_f32)
open conjure_dsp_lib.mid_side (half_f32)

namespace conjure_dsp_lib.special

/-! ## What the code computes -/

/-- `aₙ`, from `a₀ = 1`, `b₀ = kp`: the first number of the pair after `n` steps
`(a, b) ← (0.5·(a + b), sqrtf(a·b))`, in binary32. -/
def jacobiA_f32 (kp : Float32) (n : ℕ) : Float32 := (agmSeq_f32 (one_f32, kp) n).1

/-- `bₙ`, the second number of the same pair. -/
def jacobiB_f32 (kp : Float32) (n : ℕ) : Float32 := (agmSeq_f32 (one_f32, kp) n).2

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

/-- `2^n` in binary32, by doubling 1 `n` times. -/
def twoPow_f32 : ℕ → Float32
  | 0 => one_f32
  | n + 1 => twoPow_f32 n * two_f32

/-- One step of the second loop: `φₙ₋₁ = 0.5·(φₙ + asinf((cₙ/aₙ)·sinf φₙ))`, in binary32. -/
def jacobiDown_f32 (a c φ : Float32) : Float32 :=
  half_f32 * (φ + libm.asinModel_f32 (c / a * libm.sinModel_f32 φ))

/-- The second loop: from `φₙ` down to `φ₀`. -/
def jacobiPhase_f32 (k kp : Float32) : ℕ → Float32 → Float32
  | 0, φ => φ
  | n + 1, φ =>
    jacobiPhase_f32 k kp n (jacobiDown_f32 (jacobiA_f32 kp (n + 1)) (jacobiC_f32 k kp (n + 1)) φ)

/-- `φ₀`, from `φ_N = (2^N·a_N)·u`, `N` the number of steps. -/
def jacobiPhi_f32 (u k kp : Float32) : Float32 :=
  jacobiPhase_f32 k kp (jacobiSteps_f32 k kp)
    (twoPow_f32 (jacobiSteps_f32 k kp) * jacobiA_f32 kp (jacobiSteps_f32 k kp) * u)

/-- `sinf φ`, `cosf φ` and `sqrtf(kp·kp + (k·cosf φ)·(k·cosf φ))`, in binary32. -/
def jacobiOf_f32 (k kp φ : Float32) : jacobi.SnCnDnF32 :=
  { sn := libm.sinModel_f32 φ
    cn := libm.cosModel_f32 φ
    dn := libm.sqrtModel_f32
      (kp * kp + k * libm.cosModel_f32 φ * (k * libm.cosModel_f32 φ)) }

/-- The values for `kp = 0`: `tanhf u`, `1/coshf u` and `1/coshf u`, in binary32. -/
def jacobiOne_f32 (u : Float32) : jacobi.SnCnDnF32 :=
  { sn := libm.tanhModel_f32 u
    cn := one_f32 / libm.coshModel_f32 u
    dn := one_f32 / libm.coshModel_f32 u }

/-- **What `jacobi_f32` returns.** The test `kp == 0` is the IEEE comparison: true for both zeros,
false for a NaN. -/
def jacobiVal_f32 (u k kp : Float32) : jacobi.SnCnDnF32 :=
  if kp == zero_f32 then jacobiOne_f32 u else jacobiOf_f32 k kp (jacobiPhi_f32 u k kp)

/-- The first `n + 1` entries of `x` are `f 0`, …, `f n`. -/
def Holds_f32 (x : Aeneas.Std.Array Float32 17#usize) (f : ℕ → Float32) (n : ℕ) : Prop :=
  ∀ j ≤ n, x.val[j]? = some (f j)

/-- Writing `f (n + 1)` at index `n + 1`. -/
theorem Holds_f32.set {x : Aeneas.Std.Array Float32 17#usize} {f : ℕ → Float32} {n : ℕ}
    (h : Holds_f32 x f n) (i : Std.Usize) (hi : i.val = n + 1) (hn : n + 1 < 17) :
    Holds_f32 (x.set i (f (n + 1))) f (n + 1) := by
  intro j hj
  rw [Aeneas.Std.Array.set_val_eq, hi, List.getElem?_set]
  have hl : x.val.length = 17 := by scalar_tac
  by_cases e : n + 1 = j
  · subst e; simp [hl, hn]
  · rw [ite_eq_right e]; exact h j (by omega)

/-- The entry at an index within the filled part. -/
theorem Holds_f32.getElem {x : Aeneas.Std.Array Float32 17#usize} {f : ℕ → Float32} {n : ℕ}
    (h : Holds_f32 x f n) (j : ℕ) (hj : j ≤ n) (hl : j < x.val.length) : x.val[j] = f j := by
  have := h j hj
  rw [List.getElem?_eq_getElem hl] at this
  exact Option.some.inj this

/-- **The first loop** of the translated code never fails; it takes `jacobiSteps_f32 k kp` steps
and leaves `2^N` and the numbers `a₀, …, a_N` and `c₀, …, c_N`. -/
theorem scale_f32_loop_spec (k kp : Float32) (a c : Aeneas.Std.Array Float32 17#usize)
    (ha : Holds_f32 a (jacobiA_f32 kp) 0) (hc : Holds_f32 c (jacobiC_f32 k kp) 0) :
    jacobi.scale_f32_loop a c one_f32 k kp one_f32 0#usize ⦃ fun r =>
      r.2.2.2.val = jacobiSteps_f32 k kp ∧ r.2.2.1 = twoPow_f32 (jacobiSteps_f32 k kp) ∧
      Holds_f32 r.1 (jacobiA_f32 kp) (jacobiSteps_f32 k kp) ∧
      Holds_f32 r.2.1 (jacobiC_f32 k kp) (jacobiSteps_f32 k kp) ⦄ := by
  have hdone : ∀ n, JacobiEnds_f32 k kp n → (∀ j < n, ¬ JacobiEnds_f32 k kp j) →
      jacobiSteps_f32 k kp = n := fun n h1 h2 => (Nat.find_eq_iff _).mpr ⟨h1, fun j hj => h2 j hj⟩
  unfold jacobi.scale_f32_loop
  apply loop.spec_decr_nat (fun x => 16 - x.2.2.2.2.2.2.val)
    (fun x => x.2.2.2.2.2.2.val ≤ 16 ∧ (∀ j < x.2.2.2.2.2.2.val, ¬ JacobiEnds_f32 k kp j) ∧
      x.2.2.1 = jacobiA_f32 kp x.2.2.2.2.2.2.val ∧ x.2.2.2.1 = jacobiC_f32 k kp x.2.2.2.2.2.2.val ∧
      x.2.2.2.2.1 = jacobiB_f32 kp x.2.2.2.2.2.2.val ∧
      x.2.2.2.2.2.1 = twoPow_f32 x.2.2.2.2.2.2.val ∧
      Holds_f32 x.1 (jacobiA_f32 kp) x.2.2.2.2.2.2.val ∧
      Holds_f32 x.2.1 (jacobiC_f32 k kp) x.2.2.2.2.2.2.val)
  · rintro ⟨a1, c1, an, cn, b, t, n⟩ ⟨hn, hlt, han, hcn, hb, ht, hA, hC⟩
    simp only at hn hlt han hcn hb ht hA hC
    simp only [jacobi.scale_f32_loop.body, libm.math.sqrt.sqrtf]
    step*
    · -- The test passed.
      rename_i h16 hstop
      have hs : JacobiStops_f32 k kp n.val := by
        unfold JacobiStops_f32; rw [← hcn, ← han]; exact hstop
      rw [hdone n.val (Or.inr hs) hlt]
      exact ⟨rfl, ht, hA, hC⟩
    · -- One more step.
      rename_i h16 hstop _ _
      have h16' : n.val < 16 := by scalar_tac
      have hs : ¬ JacobiEnds_f32 k kp n.val := by
        unfold JacobiEnds_f32 JacobiStops_f32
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

/-- **The second loop** of the translated code never fails and computes `jacobiPhase_f32`. -/
theorem amplitude_f32_eq (k kp φ : Float32) (a c : Aeneas.Std.Array Float32 17#usize)
    (n : Std.Usize) (hn : n.val ≤ 16) (ha : Holds_f32 a (jacobiA_f32 kp) n.val)
    (hc : Holds_f32 c (jacobiC_f32 k kp) n.val) :
    jacobi.amplitude_f32 φ n a c = ok (jacobiPhase_f32 k kp n.val φ) := by
  apply eq_ok_of_spec
  unfold jacobi.amplitude_f32 jacobi.amplitude_f32_loop
  apply loop.spec_decr_nat (fun x => x.2.val)
    (fun x => x.2.val ≤ n.val ∧ jacobiPhase_f32 k kp x.2.val x.1 = jacobiPhase_f32 k kp n.val φ)
  · rintro ⟨ψ, m⟩ ⟨hm, hinv⟩
    simp only at hm hinv
    simp only [jacobi.amplitude_f32_loop.body, libm.math.sinf.sinf, libm.math.asinf.asinf]
    step*
    · -- One more step.
      have h1 : m.val - 1 + 1 = m.val := by omega
      rw [n1_post]
      refine ⟨by omega, ?_, by omega⟩
      rw [← hinv, ← h1, fl_post, fl1_post, ha.getElem _ hm, hc.getElem _ hm]
      conv_rhs => rw [jacobiPhase_f32, h1]
      rfl
    · -- `φ₀` is reached.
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
  have hz : ∀ (x : Float32) (f : ℕ → Float32), f 0 = x →
      Holds_f32 ((Array.repeat 17#usize zero_f32).set 0#usize x) f 0 := by
    intro x f h j hj
    obtain rfl : j = 0 := by omega
    rw [h]
    simp [Aeneas.Std.Array.set_val_eq, Array.repeat]
  have hloop := scale_f32_loop_spec k kp _ _ (hz one_f32 (jacobiA_f32 kp) rfl)
    (hz k (jacobiC_f32 k kp) rfl)
  obtain ⟨⟨a, c, t, n⟩, hr, hn, ht, hA, hC⟩ := delay.exists_ok_of_spec hloop
  simp only at hn ht hA hC
  have hN := jacobiSteps_f32_le k kp
  rw [← hn] at hA hC hN
  have hl : n.val < a.val.length := by scalar_tac
  apply eq_ok_of_spec
  rw [jacobiVal_f32, ite_eq_right h0]
  unfold jacobi.jacobi_f32 jacobi.scale_f32
  rw [hzero, ite_eq_right h0]
  simp only [libm.math.sinf.sinf, libm.math.cosf.cosf, libm.math.sqrt.sqrtf]
  step with Array.update_spec as ⟨a', ha'⟩
  step with Array.update_spec as ⟨c', hc'⟩
  rw [ha', hc']
  change (do let x ← jacobi.scale_f32_loop _ _ one_f32 k kp one_f32 0#usize; _) ⦃ _ ⦄
  erw [hr]
  simp only [bind_ok]
  step as ⟨an, han⟩
  rw [amplitude_f32_eq k kp _ a c n hN hA hC, han, hA.getElem _ le_rfl]
  simp only [bind_ok, WP.spec_ok]
  rw [ht, hn]
  rfl

/-! ## Signs and zeros in binary32 -/

/-- Multiplying by a negated number negates the product, bit for bit, for every `x` and `y`. -/
theorem mul_neg_f32 (x y : Float32) : x * (-y) = -(x * y) := by
  apply complex.eq_of_unpack_eq_f32
  rw [complex.unpack_neg_f32]
  change (Float32.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
    (-y).toModel.unpack)).unpack = (Float32.Model.pack (Float.Model.UnpackedFloat.mul _
    x.toModel.unpack y.toModel.unpack)).unpack.neg
  rw [complex.unpack_neg_f32, unpacked_mul_neg]
  exact clip.unpack_pack_neg _ _

/-- Adding two negated numbers negates the sum, bit for bit, for every `x` and `y`, unless both
sums are `+0`. -/
theorem add_neg_neg_f32 (x y : Float32) :
    -x + -y = -(x + y) ∨ (-x + -y = zero_f32 ∧ x + y = zero_f32) := by
  have h := unpacked_add_neg_neg Float.Model.Format.binary32 x.toModel.unpack y.toModel.unpack
  have e1 : -x + -y = Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.add
      Float.Model.Format.binary32 x.toModel.unpack.neg y.toModel.unpack.neg)) := by
    rw [← complex.unpack_neg_f32, ← complex.unpack_neg_f32]; rfl
  have e2 : x + y = Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.add
      Float.Model.Format.binary32 x.toModel.unpack y.toModel.unpack)) := rfl
  rcases h with h | ⟨h1, h2⟩
  · left
    apply complex.eq_of_unpack_eq_f32
    rw [complex.unpack_neg_f32, e1, e2, h]
    exact clip.unpack_pack_neg _ _
  · right
    rw [e1, e2, h1, h2]
    exact ⟨rfl, rfl⟩

/-- `x` is one of the two zeros, `+0` or `-0`. -/
def IsZero_f32 (x : Float32) : Prop := x = zero_f32 ∨ x = -zero_f32

/-- A finite number of value 0 is one of the two zeros. -/
theorem isZero_of_real_f32 (x : Float32) (hx : x.isFinite = true) (h : real_f32 x = 0) :
    IsZero_f32 x := by
  obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f32 x hx h
  cases s
  · right; apply complex.eq_of_unpack_eq_f32; rw [hs]; rfl
  · left; apply complex.eq_of_unpack_eq_f32; rw [hs]; rfl

/-- A zero is finite, with the value 0. -/
theorem IsZero_f32.finite {x : Float32} (h : IsZero_f32 x) :
    x.isFinite = true ∧ real_f32 x = 0 := by
  have h0 := complex.zero_isFinite_f32
  rcases h with rfl | rfl
  · exact ⟨h0, complex.real_f32_zero⟩
  · exact ⟨isFinite_neg_f32 _ h0, by rw [real_neg_f32 _ h0, complex.real_f32_zero, neg_zero]⟩

/-- A zero compares equal to `+0`. -/
theorem IsZero_f32.beq {x : Float32} (h : IsZero_f32 x) : (x == zero_f32) = true :=
  complex.beq_zero_f32 x h.finite.1 h.finite.2

/-- The product of a finite number and a zero is a zero. -/
theorem IsZero_f32.mul {x : Float32} (h : IsZero_f32 x) (r : Float32) (hr : r.isFinite = true) :
    IsZero_f32 (r * x) :=
  have h' := complex.mul_zero_f32 r x hr h.finite.1 h.finite.2
  isZero_of_real_f32 _ h'.1 h'.2

/-- The sum of two zeros is a zero. -/
theorem IsZero_f32.add {x y : Float32} (hx : IsZero_f32 x) (hy : IsZero_f32 y) :
    IsZero_f32 (x + y) :=
  have h' := complex.add_zero_zero_f32 x y hx.finite.1 hx.finite.2 hy.finite.1 hy.finite.2
  isZero_of_real_f32 _ h'.1 h'.2

/-- A number that is its own negation is a NaN. -/
theorem isNaN_of_eq_neg_f32 (x : Float32) (h : x = -x) : x.toModel.unpack.isNaN = true := by
  apply unpacked_isNaN_of_eq_neg
  rw [← complex.unpack_neg_f32, ← h]

/-- Two NaNs are the same number in Lean's model. -/
theorem eq_of_isNaN_f32 (x y : Float32) (hx : x.toModel.unpack.isNaN = true)
    (hy : y.toModel.unpack.isNaN = true) : x = y :=
  complex.eq_of_unpack_eq_f32 _ _ (unpacked_eq_of_isNaN _ _ hx hy).1

/-- A NaN is its own negation in Lean's model. -/
theorem neg_isNaN_f32 (x : Float32) (hx : x.toModel.unpack.isNaN = true) : -x = x := by
  apply complex.eq_of_unpack_eq_f32
  rw [complex.unpack_neg_f32]
  exact (unpacked_eq_of_isNaN _ _ hx hx).2

/-- A number that is not finite, times a zero, is a NaN. -/
theorem IsZero_f32.mul_isNaN {x : Float32} (h : IsZero_f32 x) (r : Float32)
    (hr : ¬ r.isFinite = true) : (r * x).toModel.unpack.isNaN = true := by
  obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f32 x h.finite.1 h.finite.2
  refine unpack_pack_isNaN _ _ ?_
  rw [hs]
  exact unpacked_mul_zero_isNaN _ _ s (by simpa [Float32.isFinite, Float32.Model.isFinite] using hr)

/-- A sum with a NaN is a NaN. -/
theorem add_isNaN_f32 (x y : Float32) (hy : y.toModel.unpack.isNaN = true) :
    (x + y).toModel.unpack.isNaN = true :=
  unpack_pack_isNaN _ _ (unpacked_add_isNaN _ _ _ hy)

/-! ## Values at `-u` -/

/-- `y` is `-x`, or both are zeros. -/
def NegOrZeros_f32 (y x : Float32) : Prop := y = -x ∨ (IsZero_f32 y ∧ IsZero_f32 x)

/-- libm's `sinf`, `asinf` and `tanhf` are odd, its `sinf` and `asinf` are `+0` at `+0`, and its
`cosf` and `coshf` are even, bit for bit in Lean's float model. A hypothesis about libm's code, not
proved. -/
structure LibmParity_f32 : Prop where
  /-- `sinf(-x) = -sinf(x)`. -/
  sin_neg : ∀ x, libm.sinModel_f32 (-x) = -libm.sinModel_f32 x
  /-- `asinf(-x) = -asinf(x)`. -/
  asin_neg : ∀ x, libm.asinModel_f32 (-x) = -libm.asinModel_f32 x
  /-- `cosf(-x) = cosf(x)`. -/
  cos_neg : ∀ x, libm.cosModel_f32 (-x) = libm.cosModel_f32 x
  /-- `sinf(+0) = +0`. -/
  sin_zero : libm.sinModel_f32 zero_f32 = zero_f32
  /-- `asinf(+0) = +0`. -/
  asin_zero : libm.asinModel_f32 zero_f32 = zero_f32
  /-- `tanhf(-x) = -tanhf(x)`. -/
  tanh_neg : ∀ x, libm.tanhModel_f32 (-x) = -libm.tanhModel_f32 x
  /-- `coshf(-x) = coshf(x)`. -/
  cosh_neg : ∀ x, libm.coshModel_f32 (-x) = libm.coshModel_f32 x

/-- libm's `sinf` of a zero is a zero. -/
theorem LibmParity_f32.sin_isZero (h : LibmParity_f32) {x : Float32} (hx : IsZero_f32 x) :
    IsZero_f32 (libm.sinModel_f32 x) := by
  rcases hx with rfl | rfl
  · exact Or.inl h.sin_zero
  · exact Or.inr (by rw [h.sin_neg, h.sin_zero])

/-- libm's `asinf` of a zero is a zero. -/
theorem LibmParity_f32.asin_isZero (h : LibmParity_f32) {x : Float32} (hx : IsZero_f32 x) :
    IsZero_f32 (libm.asinModel_f32 x) := by
  rcases hx with rfl | rfl
  · exact Or.inl h.asin_zero
  · exact Or.inr (by rw [h.asin_neg, h.asin_zero])

/-- libm's `cosf` takes the same value at two numbers that are negated, or both zeros. -/
theorem LibmParity_f32.cos_eq (h : LibmParity_f32) {y x : Float32} (hyx : NegOrZeros_f32 y x) :
    libm.cosModel_f32 y = libm.cosModel_f32 x := by
  rcases hyx with rfl | ⟨rfl | rfl, rfl | rfl⟩ <;> simp only [h.cos_neg]

/-- **One step of the second loop keeps the relation**: from phases that are negated, or both
zeros, to phases that are. -/
theorem jacobiDown_f32_neg (h : LibmParity_f32) (a c : Float32) {y x : Float32}
    (hyx : NegOrZeros_f32 y x) :
    NegOrZeros_f32 (jacobiDown_f32 a c y) (jacobiDown_f32 a c x) := by
  unfold jacobiDown_f32
  generalize c / a = r
  have hhalf : ∀ z, IsZero_f32 z → IsZero_f32 (half_f32 * z) := fun z hz =>
    hz.mul _ mid_side.half_isFinite_f32
  rcases hyx with rfl | ⟨hy, hx⟩
  · rw [h.sin_neg, mul_neg_f32, h.asin_neg]
    rcases add_neg_neg_f32 x (libm.asinModel_f32 (r * libm.sinModel_f32 x)) with e | ⟨e1, e2⟩
    · rw [e, mul_neg_f32]; exact Or.inl rfl
    · rw [e1, e2]; exact Or.inr ⟨hhalf _ (Or.inl rfl), hhalf _ (Or.inl rfl)⟩
  · by_cases hr : r.isFinite = true
    · have key : ∀ z, IsZero_f32 z → IsZero_f32
          (half_f32 * (z + libm.asinModel_f32 (r * libm.sinModel_f32 z))) := fun z hz =>
        hhalf _ (hz.add (h.asin_isZero ((h.sin_isZero hz).mul r hr)))
      exact Or.inr ⟨key y hy, key x hx⟩
    · -- `r·(±0)` is a NaN, and `asinf` of a NaN is a NaN, because `asinf` is odd.
      have key : ∀ z, IsZero_f32 z →
          (z + libm.asinModel_f32 (r * libm.sinModel_f32 z)).toModel.unpack.isNaN = true := by
        intro z hz
        have hn := (h.sin_isZero hz).mul_isNaN r hr
        refine add_isNaN_f32 _ _ (isNaN_of_eq_neg_f32 _ ?_)
        conv_lhs => rw [← neg_isNaN_f32 _ hn]
        exact h.asin_neg _
      left
      rw [eq_of_isNaN_f32 _ _ (key y hy) (key x hx), ← mul_neg_f32, neg_isNaN_f32 _ (key x hx)]

/-- The whole second loop keeps the relation. -/
theorem jacobiPhase_f32_neg (h : LibmParity_f32) (k kp : Float32) (n : ℕ) {y x : Float32}
    (hyx : NegOrZeros_f32 y x) :
    NegOrZeros_f32 (jacobiPhase_f32 k kp n y) (jacobiPhase_f32 k kp n x) := by
  induction n generalizing y x with
  | zero => exact hyx
  | succ n ih => exact ih (jacobiDown_f32_neg h _ _ hyx)

/-- The values at `-u`: `sn` is negated, or both values of `sn` are zeros; `cn` and `dn` are the
same. -/
theorem jacobiVal_f32_neg (h : LibmParity_f32) (u k kp : Float32) :
    NegOrZeros_f32 (jacobiVal_f32 (-u) k kp).sn (jacobiVal_f32 u k kp).sn ∧
      (jacobiVal_f32 (-u) k kp).cn = (jacobiVal_f32 u k kp).cn ∧
      (jacobiVal_f32 (-u) k kp).dn = (jacobiVal_f32 u k kp).dn := by
  by_cases h0 : (kp == zero_f32) = true
  · simp only [jacobiVal_f32, ite_eq_left h0, jacobiOne_f32, h.tanh_neg, h.cosh_neg]
    exact ⟨Or.inl rfl, trivial, trivial⟩
  simp only [jacobiVal_f32, ite_eq_right h0]
  have hφ : NegOrZeros_f32 (jacobiPhi_f32 (-u) k kp) (jacobiPhi_f32 u k kp) := by
    unfold jacobiPhi_f32
    rw [mul_neg_f32]
    exact jacobiPhase_f32_neg h _ _ _ (Or.inl rfl)
  have hc := h.cos_eq hφ
  refine ⟨?_, hc, ?_⟩
  · change NegOrZeros_f32 (libm.sinModel_f32 _) (libm.sinModel_f32 _)
    rcases hφ with e | ⟨h1, h2⟩
    · rw [e, h.sin_neg]; exact Or.inl rfl
    · exact Or.inr ⟨h.sin_isZero h1, h.sin_isZero h2⟩
  · unfold jacobiOf_f32
    simp only [hc]

/-- **The Rust function at `-u`**, given `LibmParity_f32`: `cn` and `dn` are the same, bit for bit,
and `sn` is negated, or both values of `sn` are zeros (of either sign). -/
theorem jacobi_f32_neg (h : LibmParity_f32) (u k kp : Float32) :
    ∃ s, jacobi.jacobi_f32 (-u) k kp = ok { jacobiVal_f32 u k kp with sn := s } ∧
      (s = -(jacobiVal_f32 u k kp).sn ∨
        ((s == zero_f32) = true ∧ ((jacobiVal_f32 u k kp).sn == zero_f32) = true)) := by
  obtain ⟨h1, h2, h3⟩ := jacobiVal_f32_neg h u k kp
  refine ⟨(jacobiVal_f32 (-u) k kp).sn, ?_, h1.imp_right fun hz => ⟨hz.1.beq, hz.2.beq⟩⟩
  rw [jacobi_f32_eq]
  simp only [← h2, ← h3]

/-- **`jacobi_f32` is odd in `sn` and even in `cn` and `dn`**, bit for bit, given
`LibmParity_f32`, whenever `sn` does not compare equal to 0. -/
theorem jacobi_f32_neg_of_sn_ne_zero (h : LibmParity_f32) (u k kp : Float32)
    (hs : ((jacobiVal_f32 u k kp).sn == zero_f32) = false) :
    jacobi.jacobi_f32 (-u) k kp =
      ok { jacobiVal_f32 u k kp with sn := -(jacobiVal_f32 u k kp).sn } := by
  obtain ⟨s, h1, rfl | h2⟩ := jacobi_f32_neg h u k kp
  · exact h1
  · rw [h2.2] at hs; cases hs

/-! ## No step -/

/-- **With `k ≤ 0.5·ε = 2⁻²⁴`** (so also for every negative `k`), for every `u` and every `kp` that
does not compare equal to 0 (a NaN included), no step is taken and `φ₀ = u`: `sn` and `cn` are
exactly libm's `sinf u` and `cosf u`. -/
theorem jacobi_f32_of_le (u k kp : Float32) (hk : k ≤ half_f32 * core.f32.F32.EPSILON)
    (hkp : (kp == zero_f32) = false) :
    jacobiSteps_f32 k kp = 0 ∧ jacobi.jacobi_f32 u k kp = ok (jacobiOf_f32 k kp u) := by
  have h0 : jacobiSteps_f32 k kp = 0 := by
    refine (Nat.find_eq_zero _).mpr (Or.inr ?_)
    change k ≤ half_f32 * core.f32.F32.EPSILON * one_f32
    rw [complex.mul_one_f32]; exact hk
  refine ⟨h0, ?_⟩
  rw [jacobi_f32_eq, jacobiVal_f32, ite_eq_right (by simp [hkp]), jacobiPhi_f32, h0]
  change ok (jacobiOf_f32 k kp (one_f32 * one_f32 * u)) = _
  rw [complex.one_mul_f32, complex.one_mul_f32]

/-- **`k = 0`**, for every `kp` that does not compare equal to 0: no step is taken, and `sn` and
`cn` are exactly libm's `sinf u` and `cosf u`. -/
theorem jacobi_f32_zero (u kp : Float32) (hkp : (kp == zero_f32) = false) :
    jacobiSteps_f32 0 kp = 0 ∧ jacobi.jacobi_f32 u 0 kp = ok (jacobiOf_f32 0 kp u) :=
  jacobi_f32_of_le u 0 kp (by decide) hkp

/-- **`k = 0`, `k' = 1`**: if libm's `sqrtf(1.0)` is `1.0` and its `cosf u` is finite, the result is
exactly `(sinf u, cosf u, 1)`, with libm's `sinf` and `cosf`. -/
theorem jacobi_f32_zero_one (u : Float32) (hsqrt : libm.sqrtModel_f32 one_f32 = one_f32)
    (hcos : (libm.cosModel_f32 u).isFinite = true) :
    jacobi.jacobi_f32 u 0 one_f32 =
      ok { sn := libm.sinModel_f32 u, cn := libm.cosModel_f32 u, dn := one_f32 } := by
  rw [(jacobi_f32_zero u one_f32 (by decide)).2, jacobiOf_f32]
  have hz : IsZero_f32 (0 * libm.cosModel_f32 u) := by
    rw [complex.mul_comm_f32]
    exact IsZero_f32.mul (Or.inl rfl) _ hcos
  have e : one_f32 * one_f32 + 0 * libm.cosModel_f32 u * (0 * libm.cosModel_f32 u) = one_f32 := by
    rcases hz with e | e <;> rw [e] <;> decide
  rw [e, hsqrt]

end conjure_dsp_lib.special
