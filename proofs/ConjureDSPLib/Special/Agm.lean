module

public import ConjureDSPLib.Special.Basic
public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean

/-!
# The arithmetic-geometric mean on real numbers

Real numbers only, shared by both precisions. `agm_real a b` is Mathlib's arithmetic-geometric
mean (`NNReal.agm`) as a function of real numbers. This file proves:

1. For `0 < b ≤ a`, about the sequences `aₙ₊₁ = (aₙ + gₙ)/2`, `gₙ₊₁ = √(aₙ·gₙ)` from `a₀ = a`,
   `g₀ = b` (`agmSeq_real`): `b ≤ gₙ ≤ gₙ₊₁ ≤ aₙ₊₁ ≤ aₙ ≤ a` (`agmSeq_real_bounds`),
   `aₙ₊₁ - gₙ₊₁ ≤ (aₙ - gₙ)²/(8·b)` (`agmSeq_real_sub_le`), and both converge to `agm_real a b`
   (`tendsto_agmSeq_real`).
2. `agm_real` commutes, scales, never decreases when an argument grows, and is unchanged by one
   step of the iteration.
3. The rounding-error argument: one computed step is within `(1 ± u)²` of the exact one
   (`agm_step_approx`), so it changes `agm_real` by at most that factor (`approx_agm_real`), and
   32 computed steps from numbers whose ratio is at most `2^2049` leave a ratio of at most
   `1 + 6u` (`near_thirty_two`); every computed pair up to 32 stays in range (`AgmInv`,
   `agmInv_zero`, `agmInv_succ`, `agmInv_range`).
4. The error of a rounded quotient `C/G` whose divisor is within `(1 ± u)^m` of `G`
   (`abs_div_sub_le`), and the size of that bound (`div_bound_le`).
-/

@[expose] public section

open Filter
open scoped Topology NNReal

namespace conjure_dsp_lib.special

/-! ## The iteration -/

/-- One step of the iteration in exact arithmetic: `((a + g)/2, √(a·g))`. -/
noncomputable def agmStep_real (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 + p.2) / 2, √(p.1 * p.2))

/-- The pair `(aₙ, gₙ)` of the arithmetic-geometric mean iteration (DLMF eq. 19.8.1), from
`(a₀, g₀) = (a, b)`. -/
noncomputable def agmSeq_real (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 => agmStep_real (agmSeq_real a b n)

/-- **The arithmetic-geometric mean `M(a, b)`** of real numbers: Mathlib's `NNReal.agm`, of the
arguments cut off below at 0. For `0 < b ≤ a` it is the common limit of the two sequences
(`tendsto_agmSeq_real`). -/
noncomputable def agm_real (a b : ℝ) : ℝ := (NNReal.agm a.toNNReal b.toNNReal : ℝ)

/-- Both means of two positive numbers lie between them, the geometric one below the arithmetic
one. -/
theorem means_real {a g : ℝ} (hg : 0 < g) (hga : g ≤ a) :
    g ≤ √(a * g) ∧ √(a * g) ≤ (a + g) / 2 ∧ (a + g) / 2 ≤ a := by
  have ha : 0 < a := hg.trans_le hga
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith), ?_, by linarith⟩
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg (a - g)]

theorem agmSeq_real_pos {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (n : ℕ) :
    b ≤ (agmSeq_real a b n).2 ∧ (agmSeq_real a b n).2 ≤ (agmSeq_real a b n).1 ∧
      (agmSeq_real a b n).1 ≤ a := by
  induction n with
  | zero => exact ⟨le_rfl, hab, le_rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨m1, m2, m3⟩ := means_real (hb.trans_le h1) h2
    exact ⟨h1.trans m1, m2, m3.trans h3⟩

/-- **The two sequences close in on each other**: for `0 < b ≤ a`,
`b ≤ gₙ ≤ gₙ₊₁ ≤ aₙ₊₁ ≤ aₙ ≤ a`. -/
theorem agmSeq_real_bounds {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (n : ℕ) :
    b ≤ (agmSeq_real a b n).2 ∧ (agmSeq_real a b n).2 ≤ (agmSeq_real a b (n + 1)).2 ∧
      (agmSeq_real a b (n + 1)).2 ≤ (agmSeq_real a b (n + 1)).1 ∧
      (agmSeq_real a b (n + 1)).1 ≤ (agmSeq_real a b n).1 ∧ (agmSeq_real a b n).1 ≤ a := by
  obtain ⟨h1, h2, h3⟩ := agmSeq_real_pos hb hab n
  obtain ⟨m1, m2, m3⟩ := means_real (hb.trans_le h1) h2
  exact ⟨h1, m1, m2, m3, h3⟩

/-- **Quadratic convergence**: for `0 < b ≤ a`, `aₙ₊₁ - gₙ₊₁ ≤ (aₙ - gₙ)²/(8·b)`. -/
theorem agmSeq_real_sub_le {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (n : ℕ) :
    (agmSeq_real a b (n + 1)).1 - (agmSeq_real a b (n + 1)).2 ≤
      ((agmSeq_real a b n).1 - (agmSeq_real a b n).2) ^ 2 / (8 * b) := by
  obtain ⟨h1, h2, -⟩ := agmSeq_real_pos hb hab n
  show ((agmSeq_real a b n).1 + (agmSeq_real a b n).2) / 2 -
    √((agmSeq_real a b n).1 * (agmSeq_real a b n).2) ≤ _
  generalize (agmSeq_real a b n).1 = x at *
  generalize (agmSeq_real a b n).2 = y at *
  have hy : 0 < y := hb.trans_le h1
  obtain ⟨m1, m2, -⟩ := means_real hy h2
  have hs := Real.sq_sqrt (show 0 ≤ x * y by nlinarith)
  set s := √(x * y)
  -- `((x + y)/2 - s)·((x + y)/2 + s) = (x - y)²/4`, and the second factor is at least `2b`.
  have key : ((x + y) / 2 - s) * ((x + y) / 2 + s) = (x - y) ^ 2 / 4 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (show 2 * b ≤ (x + y) / 2 + s by linarith)
    (show 0 ≤ (x + y) / 2 - s by linarith)]

/-- The iteration of `agmSeq_real` is Mathlib's, with the two means in the other order. -/
theorem agmSeq_real_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    agmSeq_real a b (n + 1) = (((NNReal.agmSequences a.toNNReal b.toNNReal n).2 : ℝ),
      ((NNReal.agmSequences a.toNNReal b.toNNReal n).1 : ℝ)) := by
  induction n with
  | zero => simp [agmSeq_real, agmStep_real, ha, hb]
  | succ n ih =>
    rw [agmSeq_real, ih, NNReal.agmSequences_succ']
    simp only [agmStep_real, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat, Real.coe_sqrt,
      NNReal.coe_mul]
    rw [add_comm, mul_comm]

/-- **Convergence**: for `a, b ≥ 0`, both sequences converge to `agm_real a b`. -/
theorem tendsto_agmSeq_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n => (agmSeq_real a b n).1) atTop (𝓝 (agm_real a b)) ∧
      Tendsto (fun n => (agmSeq_real a b n).2) atTop (𝓝 (agm_real a b)) := by
  constructor <;> rw [← tendsto_add_atTop_iff_nat 1] <;> simp only [agmSeq_real_eq ha hb]
  · exact (NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_snd_agm
  · exact (NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_fst_agm

/-! ## Properties of the mean -/

theorem agm_real_nonneg (a b : ℝ) : 0 ≤ agm_real a b := NNReal.coe_nonneg _

/-- `M(a, b) = M(b, a)`. -/
theorem agm_real_comm (a b : ℝ) : agm_real a b = agm_real b a := by
  unfold agm_real; rw [NNReal.agm_comm]

/-- `M(a, b) > 0` for `a, b > 0`. -/
theorem agm_real_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < agm_real a b :=
  NNReal.coe_pos.mpr (NNReal.agm_pos (Real.toNNReal_pos.mpr ha) (Real.toNNReal_pos.mpr hb))

/-- One step of the iteration does not change `M`. -/
theorem agm_real_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    agm_real ((a + b) / 2) (√(a * b)) = agm_real a b := by
  unfold agm_real
  rw [NNReal.agm_eq_agm_gm_am (x := a.toNNReal), NNReal.agm_comm]
  congr 2
  · apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.coe_sqrt, NNReal.coe_mul,
      Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb]
  · apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_div, NNReal.coe_add,
      Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb, NNReal.coe_ofNat]

/-- `M(k·a, k·b) = k·M(a, b)` for `k ≥ 0`. -/
theorem agm_real_mul {k : ℝ} (hk : 0 ≤ k) (a b : ℝ) :
    agm_real (k * a) (k * b) = k * agm_real a b := by
  unfold agm_real
  rw [Real.toNNReal_mul hk, Real.toNNReal_mul hk, NNReal.agm_mul_distrib]
  simp [hk]

/-- The means of Mathlib's iteration never decrease when both starting numbers grow. -/
theorem agmSequences_mono (n : ℕ) {x y x' y' : ℝ≥0} (hx : x ≤ x') (hy : y ≤ y') :
    (NNReal.agmSequences x y n).2 ≤ (NNReal.agmSequences x' y' n).2 := by
  induction n generalizing x y x' y' with
  | zero => simp only [NNReal.agmSequences_zero]; gcongr
  | succ n ih =>
    rw [NNReal.agmSequences_succ, NNReal.agmSequences_succ]
    exact ih (by gcongr) (by gcongr)

/-- **`M` never decreases when an argument grows.** -/
theorem agm_real_mono {a b a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    agm_real a b ≤ agm_real a' b' :=
  NNReal.coe_le_coe.mpr (le_of_tendsto_of_tendsto' NNReal.tendsto_agmSequences_snd_agm
    NNReal.tendsto_agmSequences_snd_agm
    fun n => agmSequences_mono n (Real.toNNReal_le_toNNReal ha) (Real.toNNReal_le_toNNReal hb))

theorem agm_real_self {a : ℝ} (ha : 0 ≤ a) : agm_real a a = a := by
  unfold agm_real; rw [NNReal.agm_self]; exact Real.coe_toNNReal a ha

/-! ## The rounding-error argument -/

/-- Changing both arguments by at most the factors `(1 ± u)^n` changes `M` by at most those
factors. -/
theorem approx_agm_real {u a b A B : ℝ} {n : ℕ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (ha : Approx u a A n) (hb : Approx u b B n) : Approx u (agm_real a b) (agm_real A B) n := by
  constructor
  · rw [← agm_real_mul (pow_nonneg (by linarith) n)]; exact agm_real_mono ha.1 hb.1
  · rw [← agm_real_mul (pow_nonneg (by linarith) n)]; exact agm_real_mono ha.2 hb.2

theorem approx_trans {u a b c : ℝ} {m n : ℕ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (h : Approx u a b m)
    (h' : Approx u b c n) : Approx u a c (m + n) := by
  have hl : (0 : ℝ) ≤ (1 - u) ^ m := pow_nonneg (by linarith) m
  have hr : (0 : ℝ) ≤ (1 + u) ^ m := pow_nonneg (by linarith) m
  constructor
  · rw [pow_add, mul_assoc]; exact (mul_le_mul_of_nonneg_left h'.1 hl).trans h.1
  · rw [pow_add, mul_assoc]; exact h.2.trans (mul_le_mul_of_nonneg_left h'.2 hr)

/-- The square root of a number within `(1 ± u)^(2n)` of `P` is within `(1 ± u)^n` of `√P`. -/
theorem approx_sqrt {u p P : ℝ} {n : ℕ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (h : Approx u p P (2 * n)) : Approx u √p √P n := by
  have e : ∀ v : ℝ, 0 ≤ v → v ^ n * √P = √(v ^ (2 * n) * P) := fun v hv => by
    rw [Real.sqrt_mul (by positivity), mul_comm 2 n, pow_mul, Real.sqrt_sq (by positivity)]
  constructor
  · rw [e _ (by linarith)]; exact Real.sqrt_le_sqrt h.1
  · rw [e _ (by linarith)]; exact Real.sqrt_le_sqrt h.2

/-- **One computed step.** With `s`, `x'`, `p`, `y'` the computed `x + y`, `0.5·s`, `x·y` and
`√p`, each within a relative error `u`: `x'` and `y'` are within `(1 ± u)²` of the exact means. -/
theorem agm_step_approx {u x y s x' p y' : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hx : 0 < x) (hy : 0 < y)
    (hs : |s - (x + y)| ≤ u * |x + y|) (hx' : |x' - 1 / 2 * s| ≤ u * |1 / 2 * s|)
    (hp : |p - x * y| ≤ u * |x * y|) (hy' : |y' - √p| ≤ u * |√p|) :
    Approx u x' ((x + y) / 2) 2 ∧ Approx u y' √(x * y) 2 := by
  constructor
  · have h := approx_mul hu hu1 (by norm_num) (by positivity) (approx_refl u (1 / 2))
      (approx_round (by positivity) hs) hx'
    rwa [show 1 / 2 * (x + y) = (x + y) / 2 by ring] at h
  · have h1 : Approx u p (x * y) (2 * 1) :=
      approx_mono hu hu1 (by positivity) (by norm_num) (approx_round (by positivity) hp)
    exact approx_trans hu hu1 (approx_round (Real.sqrt_nonneg p) hy') (approx_sqrt hu hu1 h1)

/-- Two positive numbers within the factor `r` of each other. -/
def Near (r x y : ℝ) : Prop := x ≤ r * y ∧ y ≤ r * x

theorem near_mono {r r' x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : r ≤ r') (h : Near r x y) :
    Near r' x y :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hr hy), h.2.trans (mul_le_mul_of_nonneg_right hr hx)⟩

/-- **The ratio after one computed step.** If `x` and `y` are within the factor `t²`, their exact
means are within `(t² + 1)/(2t)`, and the computed ones within `1 + 5u` times that. -/
theorem near_step {u t x y x' y' : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 16) (ht : 1 ≤ t) (hx : 0 < x)
    (hy : 0 < y) (h : Near (t ^ 2) x y) (hx' : Approx u x' ((x + y) / 2) 2)
    (hy' : Approx u y' √(x * y) 2) : Near ((1 + 5 * u) * ((t ^ 2 + 1) / (2 * t))) x' y' := by
  have hxy : 0 < x * y := mul_pos hx hy
  have hg : 0 < √(x * y) := Real.sqrt_pos.mpr hxy
  have hg2 := Real.sq_sqrt hxy.le
  have hr1 : 1 ≤ (t ^ 2 + 1) / (2 * t) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg (t - 1)]
  have hgm : √(x * y) ≤ (x + y) / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg (x - y)]
  have hmg : (x + y) / 2 ≤ (t ^ 2 + 1) / (2 * t) * √(x * y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    have : (x + y) * t ≤ (t ^ 2 + 1) * √(x * y) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow (t ^ 2 + 1), hg2]
      nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
    linarith
  have hk : (1 + u) ^ 2 ≤ (1 + 5 * u) * (1 - u) ^ 2 := by nlinarith [mul_nonneg hu hu]
  set g := √(x * y)
  set m := (x + y) / 2
  set r := (t ^ 2 + 1) / (2 * t)
  have hm : 0 < m := hg.trans_le hgm
  have h5 : 0 ≤ 1 + 5 * u := by linarith
  constructor
  · calc x' ≤ (1 + u) ^ 2 * m := hx'.2
      _ ≤ (1 + 5 * u) * (1 - u) ^ 2 * (r * g) :=
          mul_le_mul hk hmg hm.le (by positivity)
      _ = (1 + 5 * u) * r * ((1 - u) ^ 2 * g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy'.1 (by positivity)
  · calc y' ≤ (1 + u) ^ 2 * g := hy'.2
      _ ≤ (1 + 5 * u) * (1 - u) ^ 2 * (r * m) :=
          mul_le_mul hk (hgm.trans (le_mul_of_one_le_left hm.le hr1)) hg.le (by positivity)
      _ = (1 + 5 * u) * r * ((1 - u) ^ 2 * m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx'.1 (by positivity)

/-- Far apart, a step about takes the square root of the ratio: from `2·2^(2^(j+1))` to
`2·2^(2^j)`. -/
theorem near_step_far {u x y x' y' : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 16) (j : ℕ) (hx : 0 < x)
    (hy : 0 < y) (hx'0 : 0 ≤ x') (hy'0 : 0 ≤ y') (h : Near (2 * 2 ^ 2 ^ (j + 1)) x y)
    (hx' : Approx u x' ((x + y) / 2) 2) (hy' : Approx u y' √(x * y) 2) :
    Near (2 * 2 ^ 2 ^ j) x' y' := by
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h1 : 1 ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have h15 : √2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hP : (2 : ℝ) ≤ 2 ^ 2 ^ j := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.one_le_two_pow (n := j))
  have e : (2 : ℝ) * 2 ^ 2 ^ (j + 1) = (√2 * 2 ^ 2 ^ j) ^ 2 := by
    rw [mul_pow, h2, ← pow_mul, pow_succ]
  rw [e] at h
  set P : ℝ := 2 ^ 2 ^ j
  have ht : 2 ≤ √2 * P := by nlinarith
  refine near_mono hx'0 hy'0 ?_ (near_step hu hu1 (by linarith) hx hy h hx' hy')
  -- `(t² + 1)/(2t) ≤ (5/8)·t` for `t ≥ 2`, and `(1 + 5u)·(5/8)·(3/2) ≤ 2`.
  set t := √2 * P
  have h58 : (t ^ 2 + 1) / (2 * t) ≤ 5 / 8 * t := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have ht' : t ≤ 3 / 2 * P := mul_le_mul_of_nonneg_right h15 (by linarith)
  calc (1 + 5 * u) * ((t ^ 2 + 1) / (2 * t)) ≤ (21 / 16) * (5 / 8 * (3 / 2 * P)) :=
        mul_le_mul (by linarith) (h58.trans (by linarith)) (by positivity) (by norm_num)
    _ ≤ 2 * P := by linarith

/-- Close together, a step about squares the distance: from `1 + d` to
`(1 + 5u)·(1 + d²/8)`. -/
theorem near_step_close {u d x y x' y' : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 16) (hd : 0 ≤ d)
    (hx : 0 < x) (hy : 0 < y) (hx'0 : 0 ≤ x') (hy'0 : 0 ≤ y') (h : Near (1 + d) x y)
    (hx' : Approx u x' ((x + y) / 2) 2) (hy' : Approx u y' √(x * y) 2) :
    Near ((1 + 5 * u) * (1 + d ^ 2 / 8)) x' y' := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + d by linarith)
  have ht : 1 ≤ √(1 + d) := by rw [Real.one_le_sqrt]; linarith
  rw [← hs] at h
  refine near_mono hx'0 hy'0 ?_ (near_step hu hu1 ht hx hy h hx' hy')
  set t := √(1 + d)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have hd' : d = t ^ 2 - 1 := by linarith
  rw [div_le_iff₀ (by linarith), hd']
  nlinarith [mul_nonneg (sq_nonneg (t - 1)) (show 0 ≤ t * (t + 1) ^ 2 - 4 by nlinarith),
    sq_nonneg (t - 1)]

/-- **32 computed steps are enough.** If `x₀`, `y₀` are within the factor `2^2049` and each pair
`(xₙ₊₁, yₙ₊₁)` is within `(1 ± u)²` of the exact means of `(xₙ, yₙ)`, then `x₃₂` and `y₃₂` are
within the factor `1 + 6u`, for `2⁻⁶⁰ ≤ u ≤ 2⁻²⁴`. -/
theorem near_thirty_two {u : ℝ} (hu0 : 2 ^ (-60 : ℤ) ≤ u) (hu1 : u ≤ 2 ^ (-24 : ℤ))
    (x y : ℕ → ℝ)
    (hpos : ∀ n ≤ 32, 0 < x n ∧ 0 < y n) (h0 : Near (2 * 2 ^ 2 ^ 11) (x 0) (y 0))
    (hstep : ∀ n < 32, Approx u (x (n + 1)) ((x n + y n) / 2) 2 ∧
      Approx u (y (n + 1)) √(x n * y n) 2) : Near (1 + 6 * u) (x 32) (y 32) := by
  have hu : 0 ≤ u := le_trans (by positivity) hu0
  have hu60 : 1 / 10 ^ 19 ≤ u := le_trans (by norm_num) hu0
  have hu' : u ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hu16 : u ≤ 1 / 16 := by linarith
  -- Steps 1 to 11.
  have hfar : ∀ n ≤ 11, Near (2 * 2 ^ 2 ^ (11 - n)) (x n) (y n) := by
    intro n
    induction n with
    | zero => exact fun _ => h0
    | succ n ih =>
      intro hn
      have h := ih (by omega)
      rw [show 11 - n = (11 - (n + 1)) + 1 by omega] at h
      exact near_step_far hu hu16 _ (hpos n (by omega)).1 (hpos n (by omega)).2
        (hpos _ (by omega)).1.le (hpos _ (by omega)).2.le h (hstep n (by omega)).1
        (hstep n (by omega)).2
  have hclose : ∀ n < 32, ∀ d d' : ℝ, 0 ≤ d → (1 + 5 * u) * (1 + d ^ 2 / 8) ≤ 1 + d' →
      Near (1 + d) (x n) (y n) → Near (1 + d') (x (n + 1)) (y (n + 1)) := by
    intro n hn d d' hd hdd h
    exact near_mono (hpos _ (by omega)).1.le (hpos _ (by omega)).2.le hdd
      (near_step_close hu hu16 hd (hpos n (by omega)).1 (hpos n (by omega)).2
        (hpos _ (by omega)).1.le (hpos _ (by omega)).2.le h (hstep n hn).1 (hstep n hn).2)
  have h11 : Near (1 + 3) (x 11) (y 11) := by
    have := hfar 11 le_rfl; norm_num at this ⊢; exact this
  -- Steps 12 to 16.
  have h12 := hclose 11 (by norm_num) 3 (13 / 10) (by norm_num) (by nlinarith) h11
  have h13 := hclose 12 (by norm_num) _ (1 / 4) (by norm_num) (by nlinarith) h12
  have h14 := hclose 13 (by norm_num) _ (1 / 100) (by norm_num) (by nlinarith) h13
  have h15 := hclose 14 (by norm_num) _ (1 / 50000) (by norm_num) (by nlinarith) h14
  have h16 := hclose 15 (by norm_num) _ (1 / 10 ^ 10 + 21 / 4 * u) (by norm_num) (by nlinarith) h15
  -- From step 17 on, the rounding errors dominate, and `1 + 6u` holds at every step.
  have hu2 : u ^ 2 ≤ u / 16000000 := by nlinarith
  have h17 : ∀ n, 17 ≤ n → n ≤ 32 → Near (1 + 6 * u) (x n) (y n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => hclose 16 (by norm_num) _ _ (by positivity) (by nlinarith) h16
    | succ n hn ih =>
      intro hn32
      exact hclose n (by omega) _ _ (by positivity) (by nlinarith) (ih (by omega))
  exact h17 32 (by norm_num) le_rfl

/-- The invariant of the computed iteration, for a mean `M`, starting numbers at most `X` with a
product at least `P`: the pair after `n` steps is positive, its mean is within `(1 ± u)^(2n)` of
`M`, it is not much above `X`, its product is not much below `P`, and its second number is at most
`1 + 5u` times its first. -/
structure AgmInv (u M X P : ℝ) (n : ℕ) (x y : ℝ) : Prop where
  fst_pos : 0 < x
  snd_pos : 0 < y
  mean : Approx u (agm_real x y) M (2 * n)
  fst_le : x ≤ (1 + u) ^ (2 * n) * X
  snd_le : y ≤ (1 + u) ^ (2 * n) * X
  prod_ge : (1 - u) ^ (4 * n) * P ≤ x * y
  snd_le_fst : y ≤ (1 + 5 * u) * x

/-- The invariant at the start, for `0 < y ≤ x`. -/
theorem agmInv_zero {u x y X P : ℝ} (hu : 0 ≤ u) (hy : 0 < y) (hyx : y ≤ x) (hx : x ≤ X)
    (hP : P ≤ x * y) : AgmInv u (agm_real x y) X P 0 x y where
  fst_pos := hy.trans_le hyx
  snd_pos := hy
  mean := approx_refl _ _
  fst_le := by simpa using hx
  snd_le := by simpa using hyx.trans hx
  prod_ge := by simpa using hP
  snd_le_fst := by nlinarith [mul_nonneg hu (hy.le.trans hyx)]

/-- The invariant passes through a computed step. -/
theorem agmInv_succ {u M X P x y x' y' : ℝ} {n : ℕ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 16)
    (h : AgmInv u M X P n x y) (hx' : Approx u x' ((x + y) / 2) 2)
    (hy' : Approx u y' √(x * y) 2) : AgmInv u M X P (n + 1) x' y' := by
  obtain ⟨hx, hy, hM, hxX, hyX, hP, -⟩ := h
  have hxy : 0 < x * y := mul_pos hx hy
  have hg : 0 < √(x * y) := Real.sqrt_pos.mpr hxy
  have hg2 := Real.sq_sqrt hxy.le
  have hgm : √(x * y) ≤ (x + y) / 2 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith [sq_nonneg (x - y)]
  have hl : (0 : ℝ) < (1 - u) ^ 2 := pow_pos (by linarith) 2
  have hr : (0 : ℝ) < (1 + u) ^ 2 := pow_pos (by linarith) 2
  set g := √(x * y)
  have hm : 0 < (x + y) / 2 := by linarith
  have hmX : (x + y) / 2 ≤ (1 + u) ^ (2 * n) * X := by linarith
  have hk : (1 + u) ^ 2 ≤ (1 + 5 * u) * (1 - u) ^ 2 := by nlinarith [mul_nonneg hu hu]
  have hx0 : 0 < x' := (mul_pos hl hm).trans_le hx'.1
  refine ⟨hx0, (mul_pos hl hg).trans_le hy'.1, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 := approx_agm_real hu (by linarith) hx' hy'
    rw [agm_real_step hx.le hy.le] at h2
    have := approx_trans hu (by linarith) h2 hM
    rwa [show 2 + 2 * n = 2 * (n + 1) by ring] at this
  · calc x' ≤ (1 + u) ^ 2 * ((x + y) / 2) := hx'.2
      _ ≤ (1 + u) ^ 2 * ((1 + u) ^ (2 * n) * X) := mul_le_mul_of_nonneg_left hmX hr.le
      _ = _ := by ring
  · calc y' ≤ (1 + u) ^ 2 * g := hy'.2
      _ ≤ (1 + u) ^ 2 * ((1 + u) ^ (2 * n) * X) :=
          mul_le_mul_of_nonneg_left (hgm.trans hmX) hr.le
      _ = _ := by ring
  · calc (1 - u) ^ (4 * (n + 1)) * P = (1 - u) ^ 4 * ((1 - u) ^ (4 * n) * P) := by ring
      _ ≤ (1 - u) ^ 4 * g ^ 2 := by
          rw [hg2]; exact mul_le_mul_of_nonneg_left hP (pow_nonneg (by linarith) 4)
      _ = ((1 - u) ^ 2 * g) * ((1 - u) ^ 2 * g) := by ring
      _ ≤ x' * y' := mul_le_mul ((mul_le_mul_of_nonneg_left hgm hl.le).trans hx'.1) hy'.1
          (by positivity) hx0.le
  · calc y' ≤ (1 + u) ^ 2 * g := hy'.2
      _ ≤ (1 + 5 * u) * (1 - u) ^ 2 * ((x + y) / 2) := mul_le_mul hk hgm hg.le (by positivity)
      _ = (1 + 5 * u) * ((1 - u) ^ 2 * ((x + y) / 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx'.1 (by linarith)

/-- Up to step 32 the numbers stay in range: at most `17/16·X`, with a product at least `P/2`. -/
theorem agmInv_range {u M X P x y : ℝ} {n : ℕ} (hu : 0 ≤ u) (hu1 : u ≤ 2 ^ (-24 : ℤ))
    (hn : n ≤ 32) (hX : 0 ≤ X) (hP : 0 ≤ P) (h : AgmInv u M X P n x y) :
    x ≤ 17 / 16 * X ∧ y ≤ 17 / 16 * X ∧ P / 2 ≤ x * y := by
  have hu' : u ≤ 1 / 16000000 := hu1.trans (by norm_num)
  have hnr : (n : ℝ) ≤ 32 := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (1 + u) ^ (2 * n) ≤ 17 / 16 := by
    have hnu : ((2 * n : ℕ) : ℝ) * u ≤ 1 / 100000 := by push_cast; nlinarith
    refine (one_add_pow_le hu (2 * n) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 1 / 2 ≤ (1 - u) ^ (4 * n) := by
    have hnu : ((4 * n : ℕ) : ℝ) * u ≤ 1 / 100000 := by push_cast; nlinarith
    linarith [one_sub_pow_ge (show u ≤ 2 by linarith) (4 * n)]
  refine ⟨h.fst_le.trans (mul_le_mul_of_nonneg_right h1 hX),
    h.snd_le.trans (mul_le_mul_of_nonneg_right h1 hX), le_trans ?_ h.prod_ge⟩
  linarith [mul_le_mul_of_nonneg_right h2 hP]

/-- Two positive numbers within the factor `1 + 6u`: the first is within `(1 ± u)^6` of their
mean. -/
theorem approx_of_near {u a b : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 16) (ha : 0 < a)
    (h : Near (1 + 6 * u) a b) : Approx u a (agm_real a b) 6 := by
  have h6 : 1 + 6 * u ≤ (1 + u) ^ 6 := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ u by linarith) 6
    push_cast at this; exact this
  have hM := agm_real_nonneg a b
  constructor
  · have h1 : agm_real a b ≤ (1 + 6 * u) * a := by
      calc agm_real a b ≤ agm_real ((1 + 6 * u) * a) ((1 + 6 * u) * a) :=
            agm_real_mono (by nlinarith [mul_nonneg hu ha.le]) h.2
        _ = _ := agm_real_self (by positivity)
    have h2 : (1 - u) ^ 6 * (1 + u) ^ 6 ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith [mul_nonneg hu hu])
    have hl : (0 : ℝ) ≤ (1 - u) ^ 6 := pow_nonneg (by linarith) 6
    calc (1 - u) ^ 6 * agm_real a b ≤ (1 - u) ^ 6 * ((1 + u) ^ 6 * a) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h6 ha.le)) hl
      _ = (1 - u) ^ 6 * (1 + u) ^ 6 * a := by ring
      _ ≤ a := mul_le_of_le_one_left ha.le h2
  · calc a = agm_real a a := (agm_real_self ha.le).symm
      _ ≤ agm_real ((1 + 6 * u) * a) ((1 + 6 * u) * b) :=
          agm_real_mono (by nlinarith [mul_nonneg hu ha.le]) h.1
      _ = (1 + 6 * u) * agm_real a b := agm_real_mul (by linarith) a b
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 hM

/-- The two sides of `Approx` as a relative error. -/
theorem abs_sub_le_of_approx {u a A : ℝ} {n : ℕ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hA : 0 ≤ A)
    (h : Approx u a A n) : |a - A| ≤ ((1 + u) ^ n - 1) * A := by
  have h2 := mul_le_mul_of_nonneg_right (two_le_pow_add_pow hu hu1 n) hA
  rw [abs_le]; constructor <;> nlinarith [h.1, h.2]

/-- **The bound on `K`.** With `c` within `(1 ± u)` of `C`, `g` within `(1 ± u)^m` of `G`, `m ≥ 2`,
and `r` within a relative error `u` of `c/g`: `r` is within
`((1 + u)²/(1 - u)^m - 1)·(C/G)` of `C/G`. -/
theorem abs_div_sub_le {u c C g G r : ℝ} {m : ℕ} (hu : 0 ≤ u) (hu1 : u < 1) (hC : 0 < C)
    (hG : 0 < G) (hm : 2 ≤ m) (hc : Approx u c C 1) (hg : Approx u g G m)
    (hr : |r - c / g| ≤ u * |c / g|) :
    |r - C / G| ≤ ((1 + u) ^ 2 / (1 - u) ^ m - 1) * (C / G) := by
  have hl : 0 < 1 - u := by linarith
  have hlm : 0 < (1 - u) ^ m := pow_pos hl m
  have hrm : 0 < (1 + u) ^ m := by positivity
  have hg0 : 0 < g := (mul_pos hlm hG).trans_le hg.1
  have hc0 : 0 < c := (mul_pos (by simpa using hl) hC).trans_le hc.1
  have hQ : 0 < C / G := div_pos hC hG
  obtain ⟨r1, r2⟩ := approx_round (div_pos hc0 hg0).le hr
  obtain ⟨c1, c2⟩ := hc
  rw [pow_one] at r1 r2 c1 c2
  have hup : r ≤ (1 + u) ^ 2 / (1 - u) ^ m * (C / G) := by
    calc r ≤ (1 + u) * (c / g) := r2
      _ ≤ (1 + u) * ((1 + u) * C / ((1 - u) ^ m * G)) := by
          have := div_le_div₀ (by positivity) c2 (by positivity) hg.1
          exact mul_le_mul_of_nonneg_left this (by linarith)
      _ = _ := by field_simp
  have hlo : (1 - u) ^ m / (1 + u) ^ 2 * (C / G) ≤ r := by
    have h1 : (1 - u) ^ m * (1 + u) ^ m ≤ (1 - u) ^ 2 * (1 + u) ^ 2 := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_of_le_one (by nlinarith) (by nlinarith [mul_nonneg hu hu]) hm
    have h2 : (1 - u) ^ m / (1 + u) ^ 2 ≤ (1 - u) ^ 2 / (1 + u) ^ m := by
      rw [div_le_div_iff₀ (by positivity) hrm]; exact h1
    calc (1 - u) ^ m / (1 + u) ^ 2 * (C / G) ≤ (1 - u) ^ 2 / (1 + u) ^ m * (C / G) :=
          mul_le_mul_of_nonneg_right h2 hQ.le
      _ = (1 - u) * ((1 - u) * C / ((1 + u) ^ m * G)) := by field_simp
      _ ≤ (1 - u) * (c / g) := by
          have := div_le_div₀ hc0.le c1 hg0 hg.2
          exact mul_le_mul_of_nonneg_left this hl.le
      _ ≤ r := r1
  set z := (1 + u) ^ 2 / (1 - u) ^ m with hz
  have hz0 : 0 < z := by positivity
  have hinv : (1 - u) ^ m / (1 + u) ^ 2 = z⁻¹ := by rw [hz, inv_div]
  have h2z : 2 - z ≤ z⁻¹ := by
    rw [← one_div, le_div_iff₀ hz0]; nlinarith [sq_nonneg (z - 1)]
  rw [hinv] at hlo
  have := mul_le_mul_of_nonneg_right h2z hQ.le
  rw [abs_le]; constructor <;> linarith

/-- The size of the bound on `K`: `(1 + u)²/(1 - u)^m - 1 ≤ (m + 2)·u/(1 - (m + 2)·u)`. -/
theorem div_bound_le {u : ℝ} (hu : 0 ≤ u) (m : ℕ) (hm : (m + 2) * u < 1) :
    (1 + u) ^ 2 / (1 - u) ^ m - 1 ≤ (m + 2) * u / (1 - (m + 2) * u) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hu1 : u < 1 := by nlinarith
  have hl : 0 < (1 - u) ^ m := pow_pos (by linarith) m
  have h := one_sub_pow_ge (show u ≤ 2 by linarith) (m + 2)
  push_cast at h
  -- `(1 + u)²·(1 - u)² ≤ 1`, so the quotient is at most `1/(1 - u)^(m+2)`.
  have h2 : (1 + u) ^ 2 * (1 - u) ^ 2 ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith [mul_nonneg hu hu])
  rw [sub_le_iff_le_add, div_add_one (by linarith), div_le_div_iff₀ hl (by linarith)]
  calc (1 + u) ^ 2 * (1 - (m + 2) * u) ≤ (1 + u) ^ 2 * (1 - u) ^ (m + 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ((1 + u) ^ 2 * (1 - u) ^ 2) * (1 - u) ^ m := by ring
    _ ≤ 1 * (1 - u) ^ m := mul_le_mul_of_nonneg_right h2 hl.le
    _ = ((m + 2) * u + (1 - (m + 2) * u)) * (1 - u) ^ m := by ring

end conjure_dsp_lib.special

end
