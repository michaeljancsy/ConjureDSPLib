module

public import ConjureDSPLib.Svf.Exact
public import ConjureDSPLib.Svf.Perturb
public import ConjureDSPLib.Svf.StoredF32
public import ConjureDSPLib.Svf.SpecF32
public import ConjureDSPLib.Complex.RootsF32
public import ConjureDSPLib.FmaFacts

/-!
# Every f32 design is close to its exact design

`design_close_f32`: under explicit hypotheses about libm's `tan`, `pow` and `sqrt`, the coefficients
that `CoeffsF32::design` stores are finite and `Close` to `design_real`, for all eight shapes, each
within the factor `r^N` that counts the roundings.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.svf

/-- The relative error after `N` roundings: `(1 + 2⁻²³)^N - 1`. -/
noncomputable def relErr_f32 (N : ℕ) : ℝ := r_f32 ^ N - 1

/-- `relErr_f32` is not negative. -/
theorem relErr_f32_nonneg (N : ℕ) : 0 ≤ relErr_f32 N :=
  sub_nonneg.2 (one_le_pow₀ one_le_r_f32)

/-- `Near` with an exponent up to `N` as a relative error. -/
theorem Near.rel_f32 {n N : ℕ} {x y : ℝ} (h : Near r_f32 n x y) (hN : n ≤ N) :
    |x - y| ≤ relErr_f32 N * |y| := by
  rw [abs_of_pos h.pos_right]; exact (h.mono one_le_r_f32 hN).abs_sub_le one_le_r_f32

/-- A result in range, one rounding from a positive exact value, is `Near` that value. -/
theorem near_of_result_f32 {y : Float32} {z : ℝ} (hy : InRange_f32 y) (hz : 0 < z)
    (h : |real_f32 y - z| ≤ unitRoundoff_f32 * |z| + underflowErr_f32) :
    Near r_f32 1 (real_f32 y) z := by
  refine near_of_rounded_f32 ?_ h
  have u : unitRoundoff_f32 ≤ 1 := by rw [unitRoundoff_f32_eq]; norm_num
  have e : underflowErr_f32 ≤ low_f32 / 2 := by
    rw [underflowErr_f32_eq, low_f32, div_eq_mul_inv, ← zpow_sub_one₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have l : small_f32 ≤ low_f32 / 4 := by
    rw [small_f32, low_f32, show (2 : ℝ) ^ (-20 : ℤ) / 4 = 2 ^ (-20 : ℤ) * 2 ^ (-2 : ℤ) by
      norm_num, ← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  rw [abs_of_pos hz] at h
  have h1 := (abs_le.1 h).2
  have h2 := hy.2.1
  nlinarith

/-- A correctly rounded square root of a number in range is finite and `Near` the exact one. -/
theorem near_sqrt_f32 (h : complex.SqrtRounded_f32) (x : Float32) (hx : InRange_f32 x) :
    (libm.sqrtModel_f32 x).isFinite = true ∧
      Near r_f32 1 (real_f32 (libm.sqrtModel_f32 x)) (Real.sqrt (real_f32 x)) := by
  obtain ⟨hf, hv⟩ := h x hx.1 hx.pos.le
  refine ⟨hf, ?_⟩
  rw [hv]
  refine near_of_rounded_f32 ?_ (Model.abs_roundAt_sub_le_unitRoundoffAt _ _)
  refine Real.le_sqrt_of_sq_le ?_
  obtain ⟨t0, a0, a2, a1, b0, b1, -, -, -⟩ := sizes_f32
  have hs : small_f32 ≤ 1 := by
    unfold small_f32; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  have := hx.2.1
  nlinarith

/-- The products of the shelves' and the bell's weights, for `k` and `A` in range: `k * A`,
`k * A * A` and `A * A` are finite and `Near` the exact ones. -/
theorem near_weights_f32 (k A : Float32) (k₀ a : ℝ) (n m : ℕ) (hk : InRange_f32 k)
    (hA : InRange_f32 A) (nk : Near r_f32 n (real_f32 k) k₀) (nA : Near r_f32 m (real_f32 A) a) :
    ((k * A).isFinite = true ∧ Near r_f32 (1 + (n + m)) (real_f32 (k * A)) (k₀ * a)) ∧
      ((k * A * A).isFinite = true ∧
        Near r_f32 (1 + (1 + (n + m) + m)) (real_f32 (k * A * A)) (k₀ * a * a)) ∧
      ((A * A).isFinite = true ∧ Near r_f32 (1 + (m + m)) (real_f32 (A * A)) (a * a)) := by
  have hr0 : 0 ≤ r_f32 := zero_le_one.trans one_le_r_f32
  have pk := hk.pos
  have pA := hA.pos
  obtain ⟨fk, k1, k2⟩ := hk
  obtain ⟨fA, A1, A2⟩ := hA
  have l3 : small_f32 ≤ low_f32 * low_f32 / 2 * low_f32 := by
    unfold small_f32 low_f32
    rw [← zpow_add₀ two_ne_zero, div_eq_mul_inv, ← zpow_sub_one₀ two_ne_zero,
      ← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  have h3 : 2 * (high_f32 * high_f32) * high_f32 ≤ large_f32 := by
    unfold high_f32 large_f32
    rw [← zpow_add₀ two_ne_zero, ← zpow_one_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by norm_num)
  obtain ⟨t0, a0, a2, a1, b0, b1, -, -, -⟩ := sizes_f32
  have bb : 0 < high_f32 * high_f32 := by positivity
  have u1 : low_f32 * low_f32 ≤ real_f32 k * real_f32 A := mul_le_mul k1 A1 a0.le pk.le
  have u2 : real_f32 k * real_f32 A ≤ high_f32 * high_f32 := mul_le_mul k2 A2 pA.le (by linarith)
  have v1 : low_f32 * low_f32 ≤ real_f32 A * real_f32 A := mul_le_mul A1 A1 a0.le pA.le
  have v2 : real_f32 A * real_f32 A ≤ high_f32 * high_f32 := mul_le_mul A2 A2 pA.le (by linarith)
  obtain ⟨f1, n1⟩ := near_mul_f32 k A fk fA (by linarith) (by linarith)
  obtain ⟨f2, n2⟩ := near_mul_f32 A A fA fA (by linarith) (by linarith)
  obtain ⟨w1, w2⟩ := n1.two_f32
  have x1 : low_f32 * low_f32 / 2 * low_f32 ≤ real_f32 (k * A) * real_f32 A :=
    mul_le_mul (by linarith) A1 a0.le n1.pos_left.le
  have x2 : real_f32 (k * A) * real_f32 A ≤ 2 * (high_f32 * high_f32) * high_f32 :=
    mul_le_mul (by linarith) A2 pA.le (by positivity)
  obtain ⟨f3, n3⟩ := near_mul_f32 (k * A) A f1 fA (by linarith) (by linarith)
  have n1' := n1.trans hr0 (nk.mul hr0 nA)
  exact ⟨⟨f1, n1'⟩, ⟨f3, n3.trans hr0 (n1'.mul hr0 nA)⟩, ⟨f2, n2.trans hr0 (nA.mul hr0 nA)⟩⟩

/-- The largest differences `δg`, `δk`, `δd` and `δm` that `design_close_f32` gives between stored
coefficients and the exact ones `e`: the relative error `relErr_f32 N` times each exact value, and
for the weights times their sizes added. -/
abbrev CloseRel_f32 (N : ℕ) (c e : CoeffsReal) : Prop :=
  Close c e (relErr_f32 N * |e.g|) (relErr_f32 N * |e.k|) (relErr_f32 N * |e.d|)
    (relErr_f32 N * (|e.m_hp| + |e.m_bp| + |e.m_lp|))

/-- Coefficients whose `g` and `k` are in range and `Near` the exact ones, and whose weights are
finite and within `relErr_f32 N`, are finite and `CloseRel_f32`, `d` included. -/
theorem close_new_f32 (g k w₁ w₂ w₃ : Float32) (g₀ k₀ m₁ m₂ m₃ : ℝ) (n N : ℕ) (hg : InRange_f32 g)
    (hk : InRange_f32 k) (ng : Near r_f32 n (real_f32 g) g₀) (nk : Near r_f32 n (real_f32 k) k₀)
    (hN : 2 * n + 4 ≤ N)
    (h₁ : w₁.isFinite = true ∧ |real_f32 w₁ - m₁| ≤ relErr_f32 N * |m₁|)
    (h₂ : w₂.isFinite = true ∧ |real_f32 w₂ - m₂| ≤ relErr_f32 N * |m₂|)
    (h₃ : w₃.isFinite = true ∧ |real_f32 w₃ - m₃| ≤ relErr_f32 N * |m₃|) :
    CoeffsFinite_f32 ⟨g, k, 1 / (1 + g * (g + k)), w₁, w₂, w₃⟩ ∧
      CloseRel_f32 N (realCoeffs_f32 ⟨g, k, 1 / (1 + g * (g + k)), w₁, w₂, w₃⟩)
        (new_real g₀ k₀ m₁ m₂ m₃) := by
  obtain ⟨fd, nd⟩ := near_d_f32 g k g₀ k₀ n hg hk ng nk
  have r0 := relErr_f32_nonneg N
  have a1 := mul_nonneg r0 (abs_nonneg m₁)
  have a2 := mul_nonneg r0 (abs_nonneg m₂)
  have a3 := mul_nonneg r0 (abs_nonneg m₃)
  refine ⟨⟨hg.1, hk.1, fd, h₁.1, h₂.1, h₃.1⟩, ng.rel_f32 (by omega), nk.rel_f32 (by omega),
    nd.rel_f32 hN, ?_, ?_, ?_⟩ <;> simp only [realCoeffs_f32, new_real]
  · linarith [h₁.2]
  · linarith [h₂.2]
  · linarith [h₃.2]

/-- **Every stored design is close to the exact one.** Write `K` for `tan(π·fc/fs)`. Suppose that
the computed tangent is `Near` `K` with exponent `t` (`near_tan_f32`), that `q` is in range and, for
the bell and the shelves, that libm's `pow(10, gain/40)` is in range and `Near` `a` with exponent
`p` and that libm's `sqrt` is correctly rounded. Then `CoeffsF32::design` never fails, and if the
`g` and `k` it returns are in range, all its coefficients are finite and within the relative error
`relErr_f32 (2t + 4p + 10)` of `design_real shape K q a` (`CloseRel_f32`). -/
theorem design_close_f32 (shape : Shape) (fc fs q gain : Float32) (K a : ℝ) (t p : ℕ)
    (hq : InRange_f32 q)
    (hK : (libm.tanModel_f32 (core.f32.consts.PI * fc / fs)).isFinite = true ∧
      Near r_f32 t (real_f32 (libm.tanModel_f32 (core.f32.consts.PI * fc / fs))) K)
    (hA : shape = .Bell ∨ shape = .LowShelf ∨ shape = .HighShelf →
      InRange_f32 (libm.powModel_f32 10 (gain / 40)) ∧
        Near r_f32 p (real_f32 (libm.powModel_f32 10 (gain / 40))) a ∧ complex.SqrtRounded_f32) :
    CoeffsF32.design shape fc fs q gain ⦃ fun c =>
      InRange_f32 c.g → InRange_f32 c.k → CoeffsFinite_f32 c ∧
        CloseRel_f32 (2 * t + 4 * p + 10) (realCoeffs_f32 c)
          (design_real shape K (real_f32 q) a) ⦄ := by
  have hr := one_le_r_f32
  have hr0 : 0 ≤ r_f32 := zero_le_one.trans hr
  have o1 : real_f32 (1 : Float32) = 1 := delay.real_f32_one'
  have o0 : real_f32 (0 : Float32) = 0 := delay.real_f32_zero
  have f1 : (1 : Float32).isFinite = true := by decide
  have f0 : (0 : Float32).isFinite = true := by decide
  have r0 := relErr_f32_nonneg (2 * t + 4 * p + 10)
  have w0 : (0 : Float32).isFinite = true ∧
      |real_f32 0 - 0| ≤ relErr_f32 (2 * t + 4 * p + 10) * |(0 : ℝ)| := ⟨f0, by simp [o0]⟩
  have w1 : (1 : Float32).isFinite = true ∧
      |real_f32 1 - 1| ≤ relErr_f32 (2 * t + 4 * p + 10) * |(1 : ℝ)| := ⟨f1, by simp [o1, r0]⟩
  generalize hT : libm.tanModel_f32 (core.f32.consts.PI * fc / fs) = T at hK
  generalize hP : libm.powModel_f32 10 (gain / 40) = A at hA
  obtain ⟨fT, nT⟩ := hK
  -- `1 / q` for a `q` in range.
  have inv : ∀ (y : Float32) (y₀ : ℝ) (m : ℕ), y.isFinite = true →
      low_f32 * low_f32 / 2 ≤ real_f32 y → real_f32 y ≤ 2 * (high_f32 * high_f32) →
      Near r_f32 m (real_f32 y) y₀ →
      (1 / y).isFinite = true ∧ Near r_f32 (1 + (0 + m)) (real_f32 (1 / y)) (1 / y₀) := by
    intro y y₀ m fy l u ny
    obtain ⟨t0, a0, -, -, b0, b1, b2, -, -⟩ := sizes_f32
    have py := ny.pos_left
    have l3 : 1 ≤ large_f32 * (low_f32 * low_f32 / 2) := by
      unfold large_f32 low_f32
      rw [← zpow_add₀ two_ne_zero, div_eq_mul_inv, ← zpow_sub_one₀ two_ne_zero,
        ← zpow_add₀ two_ne_zero]
      exact one_le_zpow₀ one_le_two (by norm_num)
    have T0 : 0 < large_f32 := by nlinarith
    have bb : 0 < high_f32 * high_f32 := by positivity
    obtain ⟨f, n⟩ := near_div_f32 1 y f1 fy py.ne'
      (by rw [o1, le_div_iff₀ py, ← b2]; gcongr; linarith)
      (by rw [o1, div_le_iff₀ py]; exact l3.trans (by gcongr))
    rw [o1] at n
    exact ⟨f, n.trans hr0 ((Near.refl one_pos).div hr0 ny)⟩
  have sz := sizes_f32
  have hql : low_f32 * low_f32 / 2 ≤ real_f32 q := by
    obtain ⟨t0, a0, -, -, b0, -, -, -, -⟩ := sz
    have l1 : low_f32 ≤ 1 := by
      unfold low_f32; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have := hq.2.1
    nlinarith
  have hqu : real_f32 q ≤ 2 * (high_f32 * high_f32) := by
    have := hq.2.2; have := sz.2.2.2.2.1
    nlinarith
  obtain ⟨-, nq⟩ := inv q _ 0 hq.1 hql hqu (Near.refl hq.pos)
  rw [CoeffsF32.design_eq]
  cases shape
  case LowPass =>
    simp only [CoeffsF32.low_pass_eq, hT, WP.spec_ok]
    intro hg hk
    exact close_new_f32 _ _ _ _ _ _ _ _ _ _ (t + 1) _ hg hk (nT.mono hr (by omega))
      (nq.mono hr (by omega)) (by omega) w0 w0 w1
  case HighPass =>
    simp only [CoeffsF32.high_pass_eq, hT, WP.spec_ok]
    intro hg hk
    exact close_new_f32 _ _ _ _ _ _ _ _ _ _ (t + 1) _ hg hk (nT.mono hr (by omega))
      (nq.mono hr (by omega)) (by omega) w1 w0 w0
  case BandPass =>
    simp only [CoeffsF32.band_pass_eq, hT, WP.spec_ok]
    intro hg hk
    exact close_new_f32 _ _ _ _ _ _ _ _ _ _ (t + 1) _ hg hk (nT.mono hr (by omega))
      (nq.mono hr (by omega)) (by omega) w0 ⟨hk.1, nq.rel_f32 (by omega)⟩ w0
  case Notch =>
    simp only [CoeffsF32.notch_eq, hT, WP.spec_ok]
    intro hg hk
    exact close_new_f32 _ _ _ _ _ _ _ _ _ _ (t + 1) _ hg hk (nT.mono hr (by omega))
      (nq.mono hr (by omega)) (by omega) w1 w0 w1
  case AllPass =>
    simp only [CoeffsF32.all_pass_eq, hT, WP.spec_ok]
    intro hg hk
    refine close_new_f32 _ _ _ _ _ _ _ _ _ _ (t + 1) _ hg hk (nT.mono hr (by omega))
      (nq.mono hr (by omega)) (by omega) w1 ⟨isFinite_neg_f32 _ hk.1, ?_⟩ w1
    rw [real_neg_f32 _ hk.1, neg_sub_neg, abs_sub_comm, abs_neg]
    exact nq.rel_f32 (by omega)
  case Bell =>
    obtain ⟨rA, nA, -⟩ := hA (by simp)
    simp only [CoeffsF32.bell_eq, hT, hP, WP.spec_ok]
    intro hg hk
    obtain ⟨⟨fm, nm⟩, -⟩ := near_weights_f32 q A _ _ 0 p hq rA (Near.refl hq.pos) nA
    have nm1 := (near_mul_f32 q A hq.1 rA.1
      (sz.2.2.1.trans (mul_le_mul hq.2.1 rA.2.1 sz.2.1.le hq.pos.le))
      ((mul_le_mul hq.2.2 rA.2.2 rA.pos.le (by linarith [sz.2.2.2.2.1])).trans
        (by nlinarith [sz.2.2.2.2.2.1, sz.2.2.2.2.1]))).2.two_f32
    have x1 := mul_le_mul hq.2.1 rA.2.1 sz.2.1.le hq.pos.le
    have x2 := mul_le_mul hq.2.2 rA.2.2 rA.pos.le (by linarith [sz.2.2.2.2.1])
    obtain ⟨-, nk⟩ := inv (q * A) _ _ fm (by linarith [nm1.2]) (by linarith [nm1.1]) nm
    obtain ⟨-, ⟨f2, n2⟩, -⟩ := near_weights_f32 _ A _ _ _ p hk rA nk nA
    exact close_new_f32 _ _ _ _ _ _ _ _ _ _ (t + p + 2) _ hg hk (nT.mono hr (by omega))
      (nk.mono hr (by omega)) (by omega) w1 ⟨f2, n2.rel_f32 (by omega)⟩ w1
  case LowShelf =>
    obtain ⟨rA, nA, hs⟩ := hA (by simp)
    simp only [CoeffsF32.low_shelf_eq, hT, hP, WP.spec_ok]
    intro hg hk
    obtain ⟨fr, nr⟩ := near_sqrt_f32 hs A rA
    have ns' := nr.trans hr0 (((nA.mono hr (show p ≤ 2 * p by omega))).sqrt hr0)
    have nd := near_of_result_f32 hg (div_pos nT.pos_left nr.pos_left)
      (abs_real_div_sub_le_f32 T _ fT fr hg.1)
    have ng := nd.trans hr0 (nT.div hr0 ns')
    obtain ⟨⟨f1', n1⟩, -, ⟨f3, n3⟩⟩ := near_weights_f32 _ A _ _ _ p hk rA nq nA
    exact close_new_f32 _ _ _ _ _ _ _ _ _ _ (t + p + 2) _ hg hk (ng.mono hr (by omega))
      (nq.mono hr (by omega)) (by omega) w1 ⟨f1', n1.rel_f32 (by omega)⟩
      ⟨f3, n3.rel_f32 (by omega)⟩
  case HighShelf =>
    obtain ⟨rA, nA, hs⟩ := hA (by simp)
    simp only [CoeffsF32.high_shelf_eq, hT, hP, WP.spec_ok]
    intro hg hk
    obtain ⟨fr, nr⟩ := near_sqrt_f32 hs A rA
    have ns' := nr.trans hr0 (((nA.mono hr (show p ≤ 2 * p by omega))).sqrt hr0)
    have nd := near_of_result_f32 hg (mul_pos nT.pos_left nr.pos_left)
      (abs_real_mul_sub_le_f32 T _ fT fr hg.1)
    have ng := nd.trans hr0 (nT.mul hr0 ns')
    obtain ⟨⟨f1', n1⟩, -, ⟨f3, n3⟩⟩ := near_weights_f32 _ A _ _ _ p hk rA nq nA
    exact close_new_f32 _ _ _ _ _ _ _ _ _ _ (t + p + 2) _ hg hk (ng.mono hr (by omega))
      (nq.mono hr (by omega)) (by omega) ⟨f3, n3.rel_f32 (by omega)⟩
      ⟨f1', n1.rel_f32 (by omega)⟩ w1

end conjure_dsp_lib.svf

end
