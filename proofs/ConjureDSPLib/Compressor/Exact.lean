module

public import ConjureDSPLib.Smoother.Exact
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The compressor's formulas in exact arithmetic

About the static curve and the two peak detectors of `src/compressor.rs`, on real numbers.
Equation numbers are those of Giannoulis, Massberg and Reiss (2012). The curve is written with the
slope `r = 1/R` above the knee, so that `r = 0` is the limiter (`R = +∞`). This file proves:

1. The static curve `gainComputer_real` (eq. 4), with threshold `T`, slope `r`, knee width `W`:
   `gainComputer_real_one_div` (with `r = 1/R` it is the formula `gain_computer_*` computes);
   `sub_gainComputer_real` and `sub_gainComputer_real_one_div` (`x` less the curve is the formula
   `gain_reduction_*` computes);
   `gainComputer_real_hard` (with `W = 0` it is eq. 3); for `W > 0`, `gainComputer_real_hasDerivAt`
   (it is differentiable everywhere, with derivative `curveSlope_real`),
   `gainComputer_real_continuous`, `curveSlope_real_continuous`, `curveSlope_real_below` and
   `curveSlope_real_above` (the slope is 1 up to and at the lower knee edge, and `r` from the upper
   one on); for `W ≥ 0` and `0 ≤ r ≤ 1`, `gainComputer_real_mono` (it never decreases) and
   `gainComputer_real_le` (it is at most its input).
2. The one-pole smoother `onePole_real` (eq. 5) and its time constant: `onePole_real_eq_smoother`,
   `stepResponse_real` (eq. 6), `stepResponse_real_time_constant` (eq. 7) and `riseTime_real`
   (eq. 8).
3. The detectors `detectorStep_real` (eq. 17) and `branchingStep_real` (eq. 16):
   `detectorStep_real_mem` and `branchingStep_real_mem` (they stay in any
   interval `[a, b]` that holds the state and the input),
   `detectorStep_real_tendsto` and `branchingStep_real_tendsto` (a constant input is reached in
   the limit, from any state).
-/

@[expose] public section

namespace conjure_dsp_lib.compressor

open Filter Topology

/-! ## The static curve -/

/-- **The static curve** in exact arithmetic (eq. 4): the output level in decibels for the input
level `x`, with threshold `T`, slope `r` above the knee (`1/R` for a ratio `R`, and 0 for an
infinite one) and knee width `W`, with the tests in the code's order. -/
noncomputable def gainComputer_real (T r W x : ℝ) : ℝ :=
  if 2 * (x - T) < -W then x
  else if W < 2 * (x - T) then T + (x - T) * r
  else if 0 < W then x + (r - 1) * (x - T + W / 2) ^ 2 / (2 * W)
  else x

/-- The slope of the static curve at the input level `x`. -/
noncomputable def curveSlope_real (T r W x : ℝ) : ℝ :=
  if 2 * (x - T) < -W then 1
  else if W < 2 * (x - T) then r
  else 1 + (r - 1) * (x - T + W / 2) / W

/-- With `r = 1/R`, the curve is the formula `gain_computer_*` computes, in exact arithmetic. -/
theorem gainComputer_real_one_div (T R W x : ℝ) :
    gainComputer_real T (1 / R) W x =
      if 2 * (x - T) < -W then x
      else if W < 2 * (x - T) then T + (x - T) / R
      else if 0 < W then x + (1 / R - 1) * (x - T + W / 2) ^ 2 / (2 * W)
      else x := by
  simp only [gainComputer_real, mul_one_div]

/-- **The gain reduction** `x - y` for the curve `y`, in exact arithmetic, with a slope `r` above
the knee: a formula that does not subtract `y` from `x`. -/
theorem sub_gainComputer_real (T r W x : ℝ) :
    x - gainComputer_real T r W x =
      if 2 * (x - T) < -W then 0
      else if W < 2 * (x - T) then (1 - r) * (x - T)
      else if 0 < W then (1 - r) * ((x - T + W / 2) * (x - T + W / 2)) / (2 * W)
      else 0 := by
  unfold gainComputer_real
  split_ifs <;> ring

/-- **The gain reduction of the code is the paper's**, in exact arithmetic: with `r = 1/R`, `x`
less the curve is the formula `gain_reduction_*` computes, for all real `T`, `R`, `W` and `x`. -/
theorem sub_gainComputer_real_one_div (T R W x : ℝ) :
    x - gainComputer_real T (1 / R) W x =
      if 2 * (x - T) < -W then 0
      else if W < 2 * (x - T) then (1 - 1 / R) * (x - T)
      else if 0 < W then (1 - 1 / R) * ((x - T + W / 2) * (x - T + W / 2)) / (2 * W)
      else 0 :=
  sub_gainComputer_real T (1 / R) W x

/-- **The hard knee.** With `W = 0` the curve is eq. (3): `x` up to the threshold and
`T + (x - T) * r` above it. -/
theorem gainComputer_real_hard (T r x : ℝ) :
    gainComputer_real T r 0 x = if x ≤ T then x else T + (x - T) * r := by
  unfold gainComputer_real
  split_ifs <;> first | rfl | (exfalso; linarith)

/-- For `W > 0`, the curve as one expression, with `max 0 v` the part of `v` above 0. -/
theorem gainComputer_real_eq_max {T r W : ℝ} (hW : 0 < W) (x : ℝ) :
    gainComputer_real T r W x =
      x + (r - 1) / (2 * W) * ((max 0 (x - T + W / 2)) ^ 2 - (max 0 (x - T - W / 2)) ^ 2) := by
  unfold gainComputer_real
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; field_simp; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

/-- For `W > 0`, the slope as one expression. -/
theorem curveSlope_real_eq_max {T r W : ℝ} (hW : 0 < W) (x : ℝ) :
    curveSlope_real T r W x =
      1 + (r - 1) / W * (max 0 (x - T + W / 2) - max 0 (x - T - W / 2)) := by
  unfold curveSlope_real
  split_ifs with h1 h2
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; field_simp; ring
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring

/-- The square of the part of `v` above 0 is differentiable, with derivative `2 * max 0 v`. -/
theorem hasDerivAt_max_zero_sq (v : ℝ) :
    HasDerivAt (fun v : ℝ => (max 0 v) ^ 2) (2 * max 0 v) v := by
  rcases lt_trichotomy v 0 with h | h | h
  · rw [max_eq_left h.le, mul_zero]
    refine (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [max_eq_left (le_of_lt hy)]; norm_num
  · subst h
    rw [max_self, mul_zero, hasDerivAt_iff_isLittleO]
    simp only [max_self, sub_zero, smul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun y : ℝ => y ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rcases le_total y 0 with hy | hy
      · rw [max_eq_left hy, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right hy]
    · simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 1 < 2)
  · rw [max_eq_right h.le]
    have h2 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [max_eq_right (le_of_lt hy)]

/-- **The knee joins smoothly.** For `W > 0`, the curve has the derivative `curveSlope_real` at
every input level, the two knee edges included. -/
theorem gainComputer_real_hasDerivAt {T r W : ℝ} (hW : 0 < W) (x : ℝ) :
    HasDerivAt (gainComputer_real T r W) (curveSlope_real T r W x) x := by
  rw [funext (gainComputer_real_eq_max (T := T) (r := r) hW), curveSlope_real_eq_max hW]
  have h1 : HasDerivAt (fun x : ℝ => (max 0 (x - T + W / 2)) ^ 2)
      (2 * max 0 (x - T + W / 2)) x := by
    have hi : HasDerivAt (fun x : ℝ => x - T + W / 2) 1 x :=
      ((hasDerivAt_id x).sub_const T).add_const (W / 2)
    have h := (hasDerivAt_max_zero_sq (x - T + W / 2)).comp x hi
    rw [mul_one] at h
    exact h
  have h2 : HasDerivAt (fun x : ℝ => (max 0 (x - T - W / 2)) ^ 2)
      (2 * max 0 (x - T - W / 2)) x := by
    have hi : HasDerivAt (fun x : ℝ => x - T - W / 2) 1 x :=
      ((hasDerivAt_id x).sub_const T).sub_const (W / 2)
    have h := (hasDerivAt_max_zero_sq (x - T - W / 2)).comp x hi
    rw [mul_one] at h
    exact h
  exact ((hasDerivAt_id x).add ((h1.sub h2).const_mul ((r - 1) / (2 * W)))).congr_deriv
    (by field_simp)

/-- For `W > 0`, the curve is continuous, at both knee edges as everywhere. -/
theorem gainComputer_real_continuous {T r W : ℝ} (hW : 0 < W) :
    Continuous (gainComputer_real T r W) :=
  continuous_iff_continuousAt.mpr fun x => (gainComputer_real_hasDerivAt hW x).continuousAt

/-- For `W > 0`, the curve's slope is continuous, at both knee edges as everywhere. -/
theorem curveSlope_real_continuous {T r W : ℝ} (hW : 0 < W) :
    Continuous (curveSlope_real T r W) := by
  rw [funext (curveSlope_real_eq_max (T := T) (r := r) hW)]
  fun_prop

/-- For `W > 0`, the slope is 1 up to the lower knee edge `T - W/2`, and at it. -/
theorem curveSlope_real_below {T r W x : ℝ} (hW : 0 < W) (h : x ≤ T - W / 2) :
    curveSlope_real T r W x = 1 := by
  rw [curveSlope_real_eq_max hW, max_eq_left (by linarith), max_eq_left (by linarith)]; ring

/-- For `W > 0`, the slope is `r` from the upper knee edge `T + W/2` on, and at it. -/
theorem curveSlope_real_above {T r W x : ℝ} (hW : 0 < W) (h : T + W / 2 ≤ x) :
    curveSlope_real T r W x = r := by
  rw [curveSlope_real_eq_max hW, max_eq_right (by linarith), max_eq_right (by linarith)]
  field_simp; ring

/-- For `W > 0` and `r ≤ 1`, the slope is between `r` and 1. -/
theorem curveSlope_real_mem {T r W : ℝ} (hW : 0 < W) (hr1 : r ≤ 1) (x : ℝ) :
    r ≤ curveSlope_real T r W x ∧ curveSlope_real T r W x ≤ 1 := by
  unfold curveSlope_real
  split_ifs with h1 h2
  · exact ⟨hr1, le_rfl⟩
  · exact ⟨le_rfl, hr1⟩
  · have h0 : 0 ≤ (x - T + W / 2) / W := div_nonneg (by linarith) hW.le
    have h3 : (x - T + W / 2) / W ≤ 1 := (div_le_one hW).mpr (by linarith)
    rw [mul_div_assoc]
    constructor <;> nlinarith

/-- **The curve never decreases.** For `W ≥ 0` and `0 ≤ r ≤ 1` (a ratio of at least 1, infinite
included), a higher input level never gives a lower output level. -/
theorem gainComputer_real_mono {T r W : ℝ} (hW : 0 ≤ W) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Monotone (gainComputer_real T r W) := by
  rcases hW.eq_or_lt with rfl | hW
  · intro x y hxy
    rw [gainComputer_real_hard, gainComputer_real_hard]
    split_ifs with h1 h2 h2
    · exact hxy
    · nlinarith
    · nlinarith
    · nlinarith
  · exact monotone_of_deriv_nonneg
      (fun x => (gainComputer_real_hasDerivAt hW x).differentiableAt)
      (fun x => by
        rw [(gainComputer_real_hasDerivAt hW x).deriv]
        exact hr0.trans (curveSlope_real_mem hW hr1 x).1)

/-- **The curve is never above its input.** For `r ≤ 1` and any `W`, the output level is at most
the input level, so the gain reduction `x - gainComputer_real T r W x` is at least 0. -/
theorem gainComputer_real_le {T r W : ℝ} (hr1 : r ≤ 1) (x : ℝ) :
    gainComputer_real T r W x ≤ x := by
  unfold gainComputer_real
  split_ifs with h1 h2 h3
  · exact le_rfl
  · nlinarith
  · have : (r - 1) * (x - T + W / 2) ^ 2 / (2 * W) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by linarith)
    linarith
  · exact le_rfl

/-! ## The one-pole smoother and its time constant -/

/-- One step of the paper's one-pole smoother in exact arithmetic (eq. 5), from the previous output
`y` and the input `x`. -/
def onePole_real (α y x : ℝ) : ℝ := α * y + (1 - α) * x

/-- In exact arithmetic, one step of eq. (5) is one step of `smoother.filt_real`. -/
theorem onePole_real_eq_smoother (α y x : ℝ) :
    smoother.filt_real α y [x] = (onePole_real α y x, [onePole_real α y x]) := by
  have e : y + (1 - α) * (x - y) = onePole_real α y x := by unfold onePole_real; ring
  simp only [smoother.filt_real, e]

/-- `n` steps of eq. (5) with a constant input `x`, from `y`: `x + α^n * (y - x)`. -/
theorem onePole_real_iterate (α y x : ℝ) (n : ℕ) :
    (fun y => onePole_real α y x)^[n] y = x + α ^ n * (y - x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih]; unfold onePole_real; ring

/-- **The step response** (eq. 6): from 0, `n` steps with input 1 give `1 - α^n`. -/
theorem stepResponse_real (α : ℝ) (n : ℕ) :
    (fun y => onePole_real α y 1)^[n] 0 = 1 - α ^ n := by
  rw [onePole_real_iterate]; ring

/-- **The time constant** (eq. 7): with `α = e^(-1/(τ·fs))` and `τ·fs = n` a whole number, at least
1, the step response is `1 - 1/e` after `n` steps. -/
theorem stepResponse_real_time_constant (τ fs : ℝ) (n : ℕ) (hn : 1 ≤ n) (h : τ * fs = n) :
    (fun y => onePole_real (Real.exp (-1 / (τ * fs))) y 1)^[n] 0 = 1 - 1 / Real.exp 1 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [stepResponse_real, h, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn0, Real.exp_neg, one_div]

/-- **The rise time** (eq. 8): for `τ ≠ 0`, the continuous curve `1 - e^(-t/τ)` goes from 10 % to
90 % in the time `τ·ln 9`. -/
theorem riseTime_real (τ t₁ t₂ : ℝ) (hτ : τ ≠ 0) (h₁ : 1 - Real.exp (-t₁ / τ) = 0.1)
    (h₂ : 1 - Real.exp (-t₂ / τ) = 0.9) : t₂ - t₁ = τ * Real.log 9 := by
  have e₁ : -t₁ / τ = Real.log 0.9 := by
    rw [← Real.log_exp (-t₁ / τ)]; congr 1; linarith
  have e₂ : -t₂ / τ = Real.log 0.1 := by
    rw [← Real.log_exp (-t₂ / τ)]; congr 1; linarith
  have h9 : Real.log 0.9 = Real.log 9 + Real.log 0.1 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have : t₂ - t₁ = τ * (-t₁ / τ - -t₂ / τ) := by field_simp; ring
  rw [this, e₁, e₂, h9]; ring

/-! ## The peak detectors -/

/-- One step of the smooth decoupled detector in exact arithmetic (eq. 17): from the state
`(y1, y_l)` and the input `x`, the new state. -/
noncomputable def detectorStep_real (αA αR : ℝ) (s : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  let y1 := max x (onePole_real αR s.1 x)
  (y1, onePole_real αA s.2 y1)

/-- One step of the smooth branching detector in exact arithmetic (eq. 16): from the state `y` and
the input `x`, the new state. -/
noncomputable def branchingStep_real (αA αR y x : ℝ) : ℝ :=
  if y < x then onePole_real αA y x else onePole_real αR y x

/-- For `0 ≤ α ≤ 1`, a smoother step stays in the interval its state and input are in. -/
theorem onePole_real_mem {α a b y x : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hy : y ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) : onePole_real α y x ∈ Set.Icc a b := by
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hx0, hx1⟩ := hx
  unfold onePole_real
  constructor <;> nlinarith

/-- **The decoupled detector stays in range.** For coefficients in `[0, 1]`, a state and an input
in an interval `[a, b]` give a state in `[a, b]`. -/
theorem detectorStep_real_mem {αA αR a b x : ℝ} {s : ℝ × ℝ} (hA0 : 0 ≤ αA) (hA1 : αA ≤ 1)
    (hR0 : 0 ≤ αR) (hR1 : αR ≤ 1) (h1 : s.1 ∈ Set.Icc a b) (h2 : s.2 ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) :
    (detectorStep_real αA αR s x).1 ∈ Set.Icc a b ∧
      (detectorStep_real αA αR s x).2 ∈ Set.Icc a b := by
  have ht := onePole_real_mem hR0 hR1 h1 hx
  have hm : max x (onePole_real αR s.1 x) ∈ Set.Icc a b :=
    ⟨hx.1.trans (le_max_left _ _), max_le hx.2 ht.2⟩
  exact ⟨hm, onePole_real_mem hA0 hA1 h2 hm⟩

/-- **The branching detector stays in range.** For coefficients in `[0, 1]`, a state and an input
in an interval `[a, b]` give a state in `[a, b]`. -/
theorem branchingStep_real_mem {αA αR a b y x : ℝ} (hA0 : 0 ≤ αA) (hA1 : αA ≤ 1)
    (hR0 : 0 ≤ αR) (hR1 : αR ≤ 1) (hy : y ∈ Set.Icc a b) (hx : x ∈ Set.Icc a b) :
    branchingStep_real αA αR y x ∈ Set.Icc a b := by
  unfold branchingStep_real
  split_ifs
  · exact onePole_real_mem hA0 hA1 hy hx
  · exact onePole_real_mem hR0 hR1 hy hx

/-- After `n` steps with the constant input `x`, the peak stage is above `x` by at most
`m^n` times its starting distance, and the smoothed value is within `(|y_l - x| + n·|y1 - x|)·m^n`
of `x`, for any `m` at least both coefficients. -/
theorem detectorStep_real_iterate_bound {αA αR m : ℝ} (hA0 : 0 ≤ αA) (hR0 : 0 ≤ αR)
    (hA1 : αA ≤ 1) (hAm : αA ≤ m) (hRm : αR ≤ m) (s : ℝ × ℝ) (x : ℝ) (n : ℕ) :
    |((fun s => detectorStep_real αA αR s x)^[n] s).1 - x| ≤ |s.1 - x| * m ^ n ∧
      |((fun s => detectorStep_real αA αR s x)^[n] s).2 - x| ≤
        (|s.2 - x| + n * |s.1 - x|) * m ^ n := by
  have hm0 : 0 ≤ m := hA0.trans hAm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨ih1, ih2⟩ := ih
    set t := (fun s => detectorStep_real αA αR s x)^[n] s
    set E := |s.1 - x|
    set D := |s.2 - x|
    have hE : 0 ≤ E := abs_nonneg _
    have hD : 0 ≤ D := abs_nonneg _
    have hp : 0 ≤ m ^ n := pow_nonneg hm0 n
    have e1 : (detectorStep_real αA αR t x).1 - x = max 0 (αR * (t.1 - x)) := by
      simp only [detectorStep_real, onePole_real]
      rw [← max_sub_sub_right]; congr 1 <;> ring
    have b1 : |(detectorStep_real αA αR t x).1 - x| ≤ E * m ^ (n + 1) := by
      rw [e1, abs_of_nonneg (le_max_left _ _)]
      refine max_le (by positivity) ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_of_nonneg hR0]
      calc αR * |t.1 - x| ≤ m * (E * m ^ n) := by gcongr
        _ = E * m ^ (n + 1) := by ring
    refine ⟨b1, ?_⟩
    have e2 : (detectorStep_real αA αR t x).2 - x =
        αA * (t.2 - x) + (1 - αA) * ((detectorStep_real αA αR t x).1 - x) := by
      simp only [detectorStep_real, onePole_real]; ring
    rw [e2]
    calc |αA * (t.2 - x) + (1 - αA) * ((detectorStep_real αA αR t x).1 - x)|
        ≤ αA * |t.2 - x| + (1 - αA) * |(detectorStep_real αA αR t x).1 - x| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg (by linarith : 0 ≤ 1 - αA)]
      _ ≤ m * ((D + n * E) * m ^ n) + 1 * (E * m ^ (n + 1)) := by
          gcongr
          linarith
      _ = (D + ((n + 1 : ℕ) : ℝ) * E) * m ^ (n + 1) := by push_cast; ring

/-- **The decoupled detector settles on a constant input.** For `0 ≤ αA, αR < 1`, from any state,
a constant input `x` makes both parts of the state tend to `x`. -/
theorem detectorStep_real_tendsto {αA αR : ℝ} (hA0 : 0 ≤ αA) (hA1 : αA < 1) (hR0 : 0 ≤ αR)
    (hR1 : αR < 1) (s : ℝ × ℝ) (x : ℝ) :
    Tendsto (fun n : ℕ => ((fun s => detectorStep_real αA αR s x)^[n] s).1) atTop (𝓝 x) ∧
      Tendsto (fun n : ℕ => ((fun s => detectorStep_real αA αR s x)^[n] s).2) atTop (𝓝 x) := by
  set m := max αA αR
  have hm0 : 0 ≤ m := hA0.trans (le_max_left _ _)
  have hm1 : m < 1 := max_lt hA1 hR1
  have hb := detectorStep_real_iterate_bound hA0 hR0 hA1.le (le_max_left αA αR)
    (le_max_right αA αR) s x
  have hp : Tendsto (fun n : ℕ => m ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hm0 hm1
  have hnp : Tendsto (fun n : ℕ => (n : ℝ) * m ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hm0 hm1
  constructor
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (hb n).1) ?_
    simpa using hp.const_mul |s.1 - x|
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (hb n).2) ?_
    have h := (hp.const_mul |s.2 - x|).add (hnp.const_mul |s.1 - x|)
    simp only [mul_zero, add_zero] at h
    refine h.congr fun n => ?_
    ring

/-- **The branching detector settles on a constant input.** For `0 ≤ αA, αR < 1`, from any state,
a constant input `x` makes the state tend to `x`. -/
theorem branchingStep_real_tendsto {αA αR : ℝ} (hA0 : 0 ≤ αA) (hA1 : αA < 1) (hR0 : 0 ≤ αR)
    (hR1 : αR < 1) (y x : ℝ) :
    Tendsto (fun n : ℕ => (fun y => branchingStep_real αA αR y x)^[n] y) atTop (𝓝 x) := by
  set m := max αA αR
  have hm0 : 0 ≤ m := hA0.trans (le_max_left _ _)
  have hm1 : m < 1 := max_lt hA1 hR1
  have hb : ∀ n : ℕ, |(fun y => branchingStep_real αA αR y x)^[n] y - x| ≤ |y - x| * m ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set t := (fun y => branchingStep_real αA αR y x)^[n] y
      have key : ∀ α, 0 ≤ α → α ≤ m → |onePole_real α t x - x| ≤ |y - x| * m ^ (n + 1) := by
        intro α h0 h1
        have e : onePole_real α t x - x = α * (t - x) := by unfold onePole_real; ring
        rw [e, abs_mul, abs_of_nonneg h0]
        calc α * |t - x| ≤ m * (|y - x| * m ^ n) := by gcongr
          _ = |y - x| * m ^ (n + 1) := by ring
      simp only [branchingStep_real]
      split_ifs
      · exact key αA hA0 (le_max_left _ _)
      · exact key αR hR0 (le_max_right _ _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hm0 hm1).const_mul |y - x|

end conjure_dsp_lib.compressor

end
