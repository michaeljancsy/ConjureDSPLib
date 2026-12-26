module

public import ConjureDSPLib.Svf.Tan
public import ConjureDSPLib.Svf.BlockF32
public import ConjureDSPLib.Special.BesselF32
public import ConjureDSPLib.Delay.InterpF32
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The stored f32 coefficients against the exact ones

One binary32 operation on positive numbers, with an exact result between `2⁻¹⁰⁰` and `2¹⁰⁰`, is
`Near` that result with `r = 1 + 2⁻²³` and exponent 1 (`near_add_f32`, `near_mul_f32`,
`near_div_f32`). `near_tan_f32` and `near_d_f32` add those up for the formulas of `src/svf.rs`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.svf

/-- `r = 1 + 2⁻²³`: one binary32 rounding changes a number in the normal range by at most this
factor, either way. -/
noncomputable def r_f32 : ℝ := 1 + 2 ^ (-23 : ℤ)

/-- `1 ≤ 1 + 2⁻²³`. -/
theorem one_le_r_f32 : 1 ≤ r_f32 := by unfold r_f32; norm_num

/-- `2⁻¹⁰⁰`. -/
noncomputable def small_f32 : ℝ := 2 ^ (-100 : ℤ)
/-- `2¹⁰⁰`. -/
noncomputable def large_f32 : ℝ := 2 ^ (100 : ℤ)
/-- `2⁻²⁰`. -/
noncomputable def low_f32 : ℝ := 2 ^ (-20 : ℤ)
/-- `2²⁰`. -/
noncomputable def high_f32 : ℝ := 2 ^ (20 : ℤ)

/-- How the four powers compare. -/
theorem sizes_f32 : 0 < small_f32 ∧ 0 < low_f32 ∧ small_f32 ≤ low_f32 * low_f32 ∧
    small_f32 ≤ low_f32 ∧ 1 ≤ high_f32 ∧ 32 * (high_f32 * high_f32) ≤ large_f32 ∧
    small_f32 * large_f32 = 1 ∧ small_f32 * high_f32 ≤ low_f32 / 2 ∧
    16 * high_f32 ≤ large_f32 * low_f32 := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have h1 : (1 : ℝ) ≤ 2 := one_le_two
  unfold small_f32 large_f32 low_f32 high_f32
  refine ⟨by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← zpow_add₀ h2]; exact zpow_le_zpow_right₀ h1 (by norm_num)
  · exact zpow_le_zpow_right₀ h1 (by norm_num)
  · exact one_le_zpow₀ h1 (by norm_num)
  · rw [show (32 : ℝ) = 2 ^ (5 : ℤ) by norm_num, ← zpow_add₀ h2, ← zpow_add₀ h2]
    exact zpow_le_zpow_right₀ h1 (by norm_num)
  · rw [← zpow_add₀ h2]; norm_num
  · rw [← zpow_add₀ h2, div_eq_mul_inv, ← zpow_sub_one₀ h2]
    exact zpow_le_zpow_right₀ h1 (by norm_num)
  · rw [show (16 : ℝ) = 2 ^ (4 : ℤ) by norm_num, ← zpow_add₀ h2, ← zpow_add₀ h2]
    exact zpow_le_zpow_right₀ h1 (by norm_num)

/-- The `Float32` `x` is finite with a value between `2⁻²⁰` and `2²⁰`. -/
def InRange_f32 (x : Float32) : Prop :=
  x.isFinite = true ∧ low_f32 ≤ real_f32 x ∧ real_f32 x ≤ high_f32

/-- A number in range is positive. -/
theorem InRange_f32.pos {x : Float32} (h : InRange_f32 x) : 0 < real_f32 x :=
  sizes_f32.2.1.trans_le h.2.1

/-- `2¹⁰⁰` is at most the largest finite binary32 value. -/
theorem large_le_f32 : large_f32 ≤ maxFinite_f32 := by
  refine le_trans ?_ maxFinite_f32_ge
  have h : large_f32 ≤ 2 ^ 124 := by
    unfold large_f32
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h0 : (0 : ℝ) < 2 ^ 124 := by positivity
  exact h.trans (le_mul_of_one_le_left h0.le (by norm_num))

/-- A number within one rounding of an exact value between `2⁻¹⁰⁰` and `2¹⁰⁰` is `Near` it with
exponent 1. -/
theorem near_of_rounded_f32 {y z : ℝ} (h1 : small_f32 ≤ z)
    (h : |y - z| ≤ unitRoundoff_f32 * |z| + underflowErr_f32) : Near r_f32 1 y z := by
  have hz : 0 < z := sizes_f32.1.trans_le h1
  have h3 : (2 : ℝ) ^ (-110 : ℤ) ≤ small_f32 := zpow_le_zpow_right₀ one_le_two (by norm_num)
  have h2 := special.rel_err_f32 (by rw [abs_of_pos hz]; exact h3.trans h1) h
  rw [abs_of_pos hz, abs_le] at h2
  have u : special.i0U_f32 ≤ 2 ^ (-23 : ℤ) / (1 + 2 ^ (-23 : ℤ)) := by
    unfold special.i0U_f32; norm_num
  have u1 : (2 : ℝ) ^ (-23 : ℤ) / (1 + 2 ^ (-23 : ℤ)) ≤ 2 ^ (-23 : ℤ) := by norm_num
  have hy : 0 < y := by nlinarith [special.i0U_f32_lt_one]
  refine ⟨hy, hz, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right (u.trans u1) hz.le
    rw [pow_one, r_f32]; linarith
  · have e : z * (1 - 2 ^ (-23 : ℤ) / (1 + 2 ^ (-23 : ℤ))) ≤ y := by nlinarith
    rw [pow_one, r_f32]
    have e2 : z * (1 - 2 ^ (-23 : ℤ) / (1 + 2 ^ (-23 : ℤ))) * (1 + 2 ^ (-23 : ℤ)) = z := by
      field_simp; ring
    calc z = _ := e2.symm
      _ ≤ y * (1 + 2 ^ (-23 : ℤ)) := by gcongr

/-- An addition with an exact sum between `2⁻¹⁰⁰` and `2¹⁰⁰` is finite and `Near` that sum. -/
theorem near_add_f32 (x y : Float32) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (h1 : small_f32 ≤ real_f32 x + real_f32 y)
    (h2 : real_f32 x + real_f32 y ≤ large_f32) :
    (x + y).isFinite = true ∧ Near r_f32 1 (real_f32 (x + y)) (real_f32 x + real_f32 y) := by
  have h0 := sizes_f32.1
  have hf := isFinite_add_f32 x y hx hy
    (by rw [abs_of_pos (h0.trans_le h1)]; exact h2.trans large_le_f32)
  exact ⟨hf, near_of_rounded_f32 h1 (abs_real_add_sub_le_f32 x y hx hy hf)⟩

/-- A multiplication with an exact product between `2⁻¹⁰⁰` and `2¹⁰⁰` is finite and `Near` that
product. -/
theorem near_mul_f32 (x y : Float32) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (h1 : small_f32 ≤ real_f32 x * real_f32 y)
    (h2 : real_f32 x * real_f32 y ≤ large_f32) :
    (x * y).isFinite = true ∧ Near r_f32 1 (real_f32 (x * y)) (real_f32 x * real_f32 y) := by
  have h0 := sizes_f32.1
  have hf := isFinite_mul_f32 x y hx hy
    (by rw [abs_of_pos (h0.trans_le h1)]; exact h2.trans large_le_f32)
  exact ⟨hf, near_of_rounded_f32 h1 (abs_real_mul_sub_le_f32 x y hx hy hf)⟩

/-- A division by a nonzero number with an exact quotient between `2⁻¹⁰⁰` and `2¹⁰⁰` is finite and
`Near` that quotient. -/
theorem near_div_f32 (x y : Float32) (hx : x.isFinite = true) (hy : y.isFinite = true)
    (hy0 : real_f32 y ≠ 0) (h1 : small_f32 ≤ real_f32 x / real_f32 y)
    (h2 : real_f32 x / real_f32 y ≤ large_f32) :
    (x / y).isFinite = true ∧ Near r_f32 1 (real_f32 (x / y)) (real_f32 x / real_f32 y) := by
  have h0 := sizes_f32.1
  have hf := isFinite_div_f32 x y hx hy hy0
    (by rw [abs_of_pos (h0.trans_le h1)]; exact h2.trans large_le_f32)
  exact ⟨hf, near_of_rounded_f32 h1 (abs_real_div_sub_le_f32 x y hx hy hf)⟩

/-- `Near r 1` keeps a number within a factor 2. -/
theorem Near.two_f32 {x y : ℝ} (h : Near r_f32 1 x y) : x ≤ 2 * y ∧ y ≤ 2 * x := by
  have hr : r_f32 ≤ 2 := by unfold r_f32; norm_num
  have h1 := h.le; have h2 := h.ge; have := h.pos_left; have := h.pos_right
  rw [pow_one] at h1 h2
  exact ⟨by nlinarith, by nlinarith⟩

/-- **The stored `d`.** For stored `g` and `k` with values between `2⁻²⁰` and `2²⁰`, each `Near`
the exact one with exponent `n`, the stored `d = 1 / (1 + g * (g + k))` is finite and `Near` the
exact `1/(1 + g·(g + k))` with exponent `2n + 4`. -/
theorem near_d_f32 (g k : Float32) (g₀ k₀ : ℝ) (n : ℕ) (hg : InRange_f32 g)
    (hk : InRange_f32 k) (ng : Near r_f32 n (real_f32 g) g₀)
    (nk : Near r_f32 n (real_f32 k) k₀) :
    (1 / (1 + g * (g + k))).isFinite = true ∧
      Near r_f32 (2 * n + 4) (real_f32 (1 / (1 + g * (g + k)))) (1 / (1 + g₀ * (g₀ + k₀))) := by
  have o1 : real_f32 (1 : Float32) = 1 := delay.real_f32_one'
  have o2 : (1 : Float32).isFinite = true := by decide
  obtain ⟨fg, g1, g2⟩ := hg
  obtain ⟨fk, k1, k2⟩ := hk
  obtain ⟨t0, a0, a2, a1, b0, b1, b2, -, -⟩ := sizes_f32
  have bb : 1 ≤ high_f32 * high_f32 := one_le_mul_of_one_le_of_one_le b0 b0
  have bh : high_f32 ≤ high_f32 * high_f32 := le_mul_of_one_le_left (by linarith) b0
  -- `g + k`
  obtain ⟨fs, ns⟩ := near_add_f32 g k fg fk (by linarith) (by linarith)
  obtain ⟨s2, s1⟩ := ns.two_f32
  -- `g * (g + k)`
  have p1 : low_f32 * low_f32 ≤ real_f32 g * real_f32 (g + k) :=
    mul_le_mul g1 (by linarith) a0.le (a0.le.trans g1)
  have p2 : real_f32 g * real_f32 (g + k) ≤ high_f32 * (4 * high_f32) :=
    mul_le_mul g2 (by linarith) ns.pos_left.le (by positivity)
  obtain ⟨fp, np⟩ := near_mul_f32 g (g + k) fg fs (by linarith) (by linarith)
  have p3 := np.two_f32.1
  have p4 := np.pos_left
  -- `1 + g * (g + k)`
  obtain ⟨ft, nt⟩ := near_add_f32 1 (g * (g + k)) o2 fp (by rw [o1]; nlinarith)
    (by rw [o1]; linarith)
  obtain ⟨t2, t1⟩ := nt.two_f32
  rw [o1] at t1 t2 nt
  have t3 := nt.pos_left
  -- `1 / (1 + g * (g + k))`
  have T0 : 0 < large_f32 := by linarith
  obtain ⟨fd, nd⟩ := near_div_f32 1 (1 + g * (g + k)) o2 ft t3.ne'
    (by rw [o1, le_div_iff₀ t3, ← b2]; gcongr; linarith)
    (by rw [o1, div_le_iff₀ t3]; nlinarith)
  rw [o1] at nd
  exact ⟨fd, near_d one_le_r_f32 ng nk ns np nt nd⟩

/-- The value of `core.f32.consts.PI` is `Near` `π` with exponent 1. -/
theorem near_pi_f32 : core.f32.consts.PI.isFinite = true ∧
    Near r_f32 1 (real_f32 core.f32.consts.PI) Real.pi := by
  have hf : core.f32.consts.PI.isFinite = true := by decide
  have h : Model.toDyadic? (toModel (ofFloat32 core.f32.consts.PI : Binary32)) =
      some ⟨false, 13176795, -22⟩ := by decide
  have e : real_f32 core.f32.consts.PI = 13176795 / 2 ^ 22 := by
    unfold real_f32 toReal
    rw [Model.toReal_eq, h]
    simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
    norm_num
  have l := Real.pi_gt_d20
  have u := Real.pi_lt_d20
  refine ⟨hf, by rw [e]; positivity, Real.pi_pos, ?_, ?_⟩ <;>
    rw [e, pow_one, r_f32] <;> norm_num at * <;> linarith

/-- The hypothesis that libm's `tan` is accurate up to the angle `W`: for a finite argument of value
between 0 and `W`, it returns a finite number `Near` the exact tangent with exponent `m`. (Not
proved here.) -/
def TanNear_f32 (W : ℝ) (m : ℕ) : Prop :=
  ∀ x : Float32, x.isFinite = true → 0 < real_f32 x → real_f32 x ≤ W →
    (libm.tanModel_f32 x).isFinite = true ∧
      Near r_f32 m (real_f32 (libm.tanModel_f32 x)) (Real.tan (real_f32 x))

/-- **The stored tangent.** For a cutoff `fc` and a rate `fs` with values between `2⁻²⁰` and
`2²⁰`, let `W < π/2` with `2W ≤ κ·sin(2W)`, and let `π·fc/fs` and its computed value be at most
`W`. Under `TanNear_f32 W m`, `tan(PI * fc / fs)` as computed is finite and `Near` `tan(π·fc/fs)`
with exponent `m + 3κ`. -/
theorem near_tan_f32 (fc fs : Float32) (W : ℝ) (m κ : ℕ) (hc : InRange_f32 fc)
    (hs : InRange_f32 fs) (hW : W < Real.pi / 2) (hκ : 2 * W ≤ κ * Real.sin (2 * W))
    (h1 : Real.pi * real_f32 fc / real_f32 fs ≤ W)
    (h2 : real_f32 (core.f32.consts.PI * fc / fs) ≤ W) (ht : TanNear_f32 W m) :
    (libm.tanModel_f32 (core.f32.consts.PI * fc / fs)).isFinite = true ∧
      Near r_f32 (m + κ * 3) (real_f32 (libm.tanModel_f32 (core.f32.consts.PI * fc / fs)))
        (Real.tan (Real.pi * real_f32 fc / real_f32 fs)) := by
  have hr := one_le_r_f32
  have hr0 : 0 ≤ r_f32 := zero_le_one.trans hr
  obtain ⟨fpi, npi⟩ := near_pi_f32
  have pc := hc.pos
  have ps := hs.pos
  obtain ⟨fc', c1, c2⟩ := hc
  obtain ⟨fs', s1, s2⟩ := hs
  obtain ⟨t0, a0, -, a1, b0, b1, -, a3, b3⟩ := sizes_f32
  have bh : high_f32 ≤ high_f32 * high_f32 := le_mul_of_one_le_left (by linarith) b0
  have T0 : 0 < large_f32 := by linarith
  obtain ⟨q1, q2⟩ := npi.two_f32
  have hp3 := Real.pi_gt_three
  have hp4 := Real.pi_le_four
  have l1 : real_f32 fc ≤ real_f32 core.f32.consts.PI * real_f32 fc := by nlinarith
  have l2 : real_f32 core.f32.consts.PI * real_f32 fc ≤ 8 * high_f32 :=
    mul_le_mul (by linarith) c2 pc.le (by norm_num)
  obtain ⟨fm, nm⟩ := near_mul_f32 _ fc fpi fc' (by linarith) (by linarith)
  obtain ⟨m1, m2⟩ := nm.two_f32
  have pi1 : 3 / 2 ≤ real_f32 core.f32.consts.PI := by linarith
  have m3 : low_f32 / 2 ≤ real_f32 (core.f32.consts.PI * fc) := by linarith
  obtain ⟨fd, nd⟩ := near_div_f32 _ fs fm fs' ps.ne'
    (by
      rw [le_div_iff₀ ps]
      exact (mul_le_mul_of_nonneg_left s2 t0.le).trans (a3.trans m3))
    (by
      rw [div_le_iff₀ ps]
      have := mul_le_mul_of_nonneg_left s1 T0.le
      linarith)
  have n3 := nd.trans hr0 ((nm.trans hr0 (npi.mul hr0 (Near.refl pc))).div hr0 (Near.refl ps))
  have n3' := n3.mono hr (show 1 + (1 + (1 + 0) + 0) ≤ 3 by norm_num)
  obtain ⟨ff, nf⟩ := ht _ fd nd.pos_left h2
  exact ⟨ff, nf.trans hr0 (near_tan hr n3' h2 h1 hW hκ)⟩

end conjure_dsp_lib.svf

end
