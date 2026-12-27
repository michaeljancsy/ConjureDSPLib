module

public import ConjureDSPLib.Compressor.Exact

/-!
# The compressor: the detector's rounding error, on real numbers

The rounding-error argument for the decoupled detector (eq. 17), on real numbers:
`detectorRun_real` (the detector run over a list of inputs), `poleErr` (a bound on the rounding
error of one one-pole step, `poleErr_of_roundings`), `peakErr` and `detectorErr` (the bounds for a
whole run, kept by one step: `peakErr_step`, `detectorErr_step`), and `detectorErr_le` (a simpler
bound).
-/

@[expose] public section

namespace conjure_dsp_lib.compressor

/-! ## The detector's rounding error, on real numbers -/

/-- The decoupled detector in exact arithmetic, run over a list of inputs from the state
`(y1, y_l)`: the final state, and the list of the smoothed values `y_l`. -/
noncomputable def detectorRun_real (αA αR : ℝ) : ℝ × ℝ → List ℝ → (ℝ × ℝ) × List ℝ
  | s, [] => (s, [])
  | s, x :: xs =>
    let s' := detectorStep_real αA αR s x
    let t := detectorRun_real αA αR s' xs
    (t.1, s'.2 :: t.2)

/-- A bound on the rounding error of one one-pole step `α * y + (1 - α) * x` with `|y|, |x| ≤ B`,
for the unit roundoff `u` and the underflow error `η`. -/
def poleErr (u η B : ℝ) : ℝ := 4 * (u * B + η)

/-- The bound on the peak stage's error over a whole run: `poleErr / (1 - αR)`. -/
noncomputable def peakErr (αR u η B : ℝ) : ℝ := poleErr u η B / (1 - αR)

/-- **The bound on the detector's error** over a whole run:
`4·(u·B + η)·(1/(1 - αA) + 1/(1 - αR))`. -/
noncomputable def detectorErr (αA αR u η B : ℝ) : ℝ :=
  poleErr u η B / (1 - αA) + peakErr αR u η B

/-- The four roundings of a one-pole step (`c` for `1 - α`, `p` for `α * y`, `q` for `c * x`, `z`
for `p + q`) add up to at most `poleErr`. -/
theorem poleErr_of_roundings {α y x c p q z u η B : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 16) (hη0 : 0 ≤ η) (hηu : η ≤ u / 2) (hy : |y| ≤ B)
    (hx : |x| ≤ B) (hc0 : 0 ≤ c) (hc : |c - (1 - α)| ≤ u * |1 - α| + η)
    (hp : |p - α * y| ≤ u * |α * y| + η) (hq : |q - c * x| ≤ u * |c * x| + η)
    (hz : |z - (p + q)| ≤ u * |p + q| + η) :
    |z - onePole_real α y x| ≤ poleErr u η B := by
  have hB : 0 ≤ B := (abs_nonneg y).trans hy
  have a1 : |α * y| ≤ α * B := by
    rw [abs_mul, abs_of_nonneg hα0]; exact mul_le_mul_of_nonneg_left hy hα0
  have a2 : |c * x| ≤ c * B := by
    rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left hx hc0
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 - α)] at hc
  have hc2 : c ≤ 1 - α + (3 / 2) * u := by
    have := (abs_le.mp hc).2
    nlinarith
  have a3 : |(c - (1 - α)) * x| ≤ (3 / 2) * u * B := by
    rw [abs_mul]
    exact mul_le_mul (hc.trans (by nlinarith)) hx (abs_nonneg _) (by positivity)
  have a4 : |p + q| ≤ (1 + u) * ((1 + (3 / 2) * u) * B) + 2 * η := by
    have e : p + q = (p - α * y) + (q - c * x) + α * y + c * x := by ring
    have b : |p + q| ≤ (u * (α * B) + η) + (u * (c * B) + η) + α * B + c * B := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ?_ ?_)) a1)) a2)
      · exact hp.trans (by gcongr)
      · exact hq.trans (by gcongr)
    have h : (α + c) * B ≤ (1 + (3 / 2) * u) * B := mul_le_mul_of_nonneg_right (by linarith) hB
    have h' : (1 + u) * ((α + c) * B) ≤ (1 + u) * ((1 + (3 / 2) * u) * B) :=
      mul_le_mul_of_nonneg_left h (by linarith)
    linarith
  have e : z - onePole_real α y x =
      (z - (p + q)) + (p - α * y) + (q - c * x) + (c - (1 - α)) * x := by
    unfold onePole_real; ring
  have b : |z - onePole_real α y x| ≤
      (u * |p + q| + η) + (u * (α * B) + η) + (u * (c * B) + η) + (3 / 2) * u * B := by
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hz ?_)) ?_)) a3)
    · exact hp.trans (by gcongr)
    · exact hq.trans (by gcongr)
  have huB : 0 ≤ u * B := mul_nonneg hu0 hB
  have c1 : u * |p + q| ≤ (11 / 9) * (u * B) + η / 8 := by
    have h1 := mul_le_mul_of_nonneg_left a4 hu0
    have h2 : (1 + u) * (1 + (3 / 2) * u) ≤ 11 / 9 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 huB
    nlinarith
  have c2 : u * (α * B) + u * (c * B) ≤ (1 + (3 / 2) * u) * (u * B) := by
    have : α + c ≤ 1 + (3 / 2) * u := by linarith
    nlinarith
  have c3 : (3 / 2) * u * (u * B) ≤ (3 / 32) * (u * B) := by nlinarith
  unfold poleErr
  nlinarith

/-- The bound of the peak stage is kept by one step: with the new computed value `z` within `δ` of
an exact step from the computed state, and the old state within `δ/(1 - α)` of the exact one. -/
theorem peakErr_step {α y y' x z δ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hy : |y - y'| ≤ δ / (1 - α)) (hz : |z - onePole_real α y x| ≤ δ) :
    |max x z - max x (onePole_real α y' x)| ≤ δ / (1 - α) := by
  have h1 : 0 < 1 - α := by linarith
  rw [max_comm x z, max_comm x]
  refine (abs_max_sub_max_le_abs z (onePole_real α y' x) x).trans ?_
  have e : z - onePole_real α y' x = (z - onePole_real α y x) + α * (y - y') := by
    unfold onePole_real; ring
  have e2 : δ + α * (δ / (1 - α)) = δ / (1 - α) := by field_simp; ring
  rw [e, ← e2]
  refine (abs_add_le _ _).trans (add_le_add hz ?_)
  rw [abs_mul, abs_of_nonneg hα0]
  exact mul_le_mul_of_nonneg_left hy hα0

/-- The bound of the smoothed value is kept by one step, its input being within `E` of the exact
one. -/
theorem detectorErr_step {α y y' x x' z δ E : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hx : |x - x'| ≤ E) (hy : |y - y'| ≤ δ / (1 - α) + E) (hz : |z - onePole_real α y x| ≤ δ) :
    |z - onePole_real α y' x'| ≤ δ / (1 - α) + E := by
  have h1 : 0 < 1 - α := by linarith
  have e : z - onePole_real α y' x' =
      (z - onePole_real α y x) + α * (y - y') + (1 - α) * (x - x') := by
    unfold onePole_real; ring
  have e2 : δ + α * (δ / (1 - α) + E) + (1 - α) * E = δ / (1 - α) + E := by field_simp; ring
  rw [e, ← e2]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hz ?_)) ?_)
  · rw [abs_mul, abs_of_nonneg hα0]
    exact mul_le_mul_of_nonneg_left hy hα0
  · rw [abs_mul, abs_of_nonneg h1.le]
    exact mul_le_mul_of_nonneg_left hx h1.le

/-- The error bound for coefficients at most `a < 1`: at most `8·(u·B + η)/(1 - a)`. -/
theorem detectorErr_le {αA αR a u η B : ℝ} (hA : αA ≤ a) (hR : αR ≤ a) (ha : a < 1)
    (hu : 0 ≤ u) (hη : 0 ≤ η) (hB : 0 ≤ B) :
    detectorErr αA αR u η B ≤ 8 * (u * B + η) / (1 - a) := by
  have h0 : 0 ≤ poleErr u η B := by unfold poleErr; positivity
  have h1 : 0 < 1 - a := by linarith
  unfold detectorErr peakErr
  calc poleErr u η B / (1 - αA) + poleErr u η B / (1 - αR)
      ≤ poleErr u η B / (1 - a) + poleErr u η B / (1 - a) := by gcongr
    _ = 8 * (u * B + η) / (1 - a) := by unfold poleErr; ring

end conjure_dsp_lib.compressor

end
