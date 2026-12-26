module

public import ConjureDSPLib.Svf.Block

/-!
# The state-variable filter with slightly different coefficients

One exact step (`svfStep_real`) with coefficients `c`, against the same step with coefficients `e`,
from the same state on the same input. `Close` bounds the coefficients' differences, and
`step_close` turns them into bounds on the two steps' differences. `withinLocalErr_of_close` adds
those to a filter's own rounding, so the whole-block theorems of `Svf/Block.lean` then compare the
computed output with the exact filter that has the coefficients `e`.
-/

@[expose] public section

namespace conjure_dsp_lib.svf

/-- `Close c e δg δk δd δm`: each coefficient of `c` is close to the one of `e`: `g` within `δg`,
`k` within `δk`, `d` within `δd`, and the three output weights within `δm`. -/
structure Close (c e : CoeffsReal) (δg δk δd δm : ℝ) : Prop where
  g : |c.g - e.g| ≤ δg
  k : |c.k - e.k| ≤ δk
  d : |c.d - e.d| ≤ δd
  m_hp : |c.m_hp - e.m_hp| ≤ δm
  m_bp : |c.m_bp - e.m_bp| ≤ δm
  m_lp : |c.m_lp - e.m_lp| ≤ δm

/-- `M + (|k + g| + 1)·Sb`: a bound on the step's high-pass value before its product with `d`, for
inputs at most `M` and state values at most `Sb`. -/
def sumBound (e : CoeffsReal) (M Sb : ℝ) : ℝ := M + (|e.k + e.g| + 1) * Sb

/-- A bound on `hp`: `sumBound·|d|`. -/
def hpBound (e : CoeffsReal) (M Sb : ℝ) : ℝ := sumBound e M Sb * |e.d|

/-- A bound on `bp`: `|g|·hpBound + Sb`. -/
def bpBound (e : CoeffsReal) (M Sb : ℝ) : ℝ := |e.g| * hpBound e M Sb + Sb

/-- A bound on `lp`: `|g|·bpBound + Sb`. -/
def lpBound (e : CoeffsReal) (M Sb : ℝ) : ℝ := |e.g| * bpBound e M Sb + Sb

/-- How far apart the two steps' `hp` can be: `(δk + δg)·Sb·|c.d| + sumBound e·δd`. -/
def hpDiff (c e : CoeffsReal) (δg δk δd M Sb : ℝ) : ℝ :=
  (δk + δg) * Sb * |c.d| + sumBound e M Sb * δd

/-- How far apart the two steps' `bp` can be: `|c.g|·hpDiff + δg·hpBound e`. -/
def bpDiff (c e : CoeffsReal) (δg δk δd M Sb : ℝ) : ℝ :=
  |c.g| * hpDiff c e δg δk δd M Sb + δg * hpBound e M Sb

/-- How far apart the two steps' `lp` can be: `|c.g|·bpDiff + δg·bpBound e`. -/
def lpDiff (c e : CoeffsReal) (δg δk δd M Sb : ℝ) : ℝ :=
  |c.g| * bpDiff c e δg δk δd M Sb + δg * bpBound e M Sb

/-- How far apart the two steps' outputs can be. -/
def outDiff (c e : CoeffsReal) (δg δk δd δm M Sb : ℝ) : ℝ :=
  (|c.m_hp| * hpDiff c e δg δk δd M Sb + δm * hpBound e M Sb) +
    (|c.m_bp| * bpDiff c e δg δk δd M Sb + δm * bpBound e M Sb) +
    (|c.m_lp| * lpDiff c e δg δk δd M Sb + δm * lpBound e M Sb)

/-- How far apart the two steps' new states can be, the two values' differences added:
`2·bpDiff + 2·lpDiff`. -/
def stateDiff (c e : CoeffsReal) (δg δk δd M Sb : ℝ) : ℝ :=
  2 * bpDiff c e δg δk δd M Sb + 2 * lpDiff c e δg δk δd M Sb

/-- `|a·x − b·y| ≤ |a|·Δ + δ·Y` when `|a − b| ≤ δ`, `|x − y| ≤ Δ` and `|y| ≤ Y`. -/
theorem mul_diff_le {a b x y δ Δ Y : ℝ} (hab : |a - b| ≤ δ) (hxy : |x - y| ≤ Δ) (hy : |y| ≤ Y) :
    |a * x - b * y| ≤ |a| * Δ + δ * Y := by
  have e : a * x - b * y = a * (x - y) + (a - b) * y := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := (abs_nonneg _).trans hab
  gcongr

/-- The bounds are not negative. -/
theorem diffs_nonneg (c e : CoeffsReal) {δg δk δd M Sb : ℝ} (hg : 0 ≤ δg) (hk : 0 ≤ δk)
    (hd : 0 ≤ δd) (hM : 0 ≤ M) (hSb : 0 ≤ Sb) :
    0 ≤ hpDiff c e δg δk δd M Sb ∧ 0 ≤ bpDiff c e δg δk δd M Sb ∧
      0 ≤ lpDiff c e δg δk δd M Sb ∧ 0 ≤ stateDiff c e δg δk δd M Sb := by
  have h0 : 0 ≤ sumBound e M Sb := by unfold sumBound; positivity
  have h1 : 0 ≤ hpDiff c e δg δk δd M Sb := by unfold hpDiff; positivity
  have h2 : 0 ≤ hpBound e M Sb := by unfold hpBound; positivity
  have h3 : 0 ≤ bpDiff c e δg δk δd M Sb := by unfold bpDiff; positivity
  have h4 : 0 ≤ bpBound e M Sb := by unfold bpBound; positivity
  have h5 : 0 ≤ lpDiff c e δg δk δd M Sb := by unfold lpDiff; positivity
  exact ⟨h1, h3, h5, by unfold stateDiff; positivity⟩

/-- **One step with close coefficients.** From the same state, both values at most `Sb`, on the same
input, at most `M`: the outputs are within `outDiff`, and the two new state values' differences add
up to at most `stateDiff`. -/
theorem step_close {c e : CoeffsReal} {δg δk δd δm M Sb : ℝ} (h : Close c e δg δk δd δm)
    (s : ℝ × ℝ) (x : ℝ) (h1 : |s.1| ≤ Sb) (h2 : |s.2| ≤ Sb) (hx : |x| ≤ M) :
    |(svfStep_real c s x).1 - (svfStep_real e s x).1| ≤ outDiff c e δg δk δd δm M Sb ∧
      |(svfStep_real c s x).2.1 - (svfStep_real e s x).2.1| +
          |(svfStep_real c s x).2.2 - (svfStep_real e s x).2.2| ≤
        stateDiff c e δg δk δd M Sb := by
  simp only [svfStep_real]
  -- The value before the product with `d`, for both.
  have hw : |x - (e.k + e.g) * s.1 - s.2| ≤ sumBound e M Sb := by
    have a1 := abs_sub (x - (e.k + e.g) * s.1) s.2
    have a2 := abs_sub x ((e.k + e.g) * s.1)
    have a3 : |(e.k + e.g) * s.1| ≤ |e.k + e.g| * Sb := by rw [abs_mul]; gcongr
    unfold sumBound; linarith
  have hdw : |(x - (c.k + c.g) * s.1 - s.2) - (x - (e.k + e.g) * s.1 - s.2)| ≤
      (δk + δg) * Sb := by
    have e1 : (x - (c.k + c.g) * s.1 - s.2) - (x - (e.k + e.g) * s.1 - s.2) =
        -(((c.k - e.k) + (c.g - e.g)) * s.1) := by ring
    have a := abs_add_le (c.k - e.k) (c.g - e.g)
    rw [e1, abs_neg, abs_mul]
    have := h.k; have := h.g
    have : 0 ≤ δk + δg := by linarith [abs_nonneg (c.k - e.k), abs_nonneg (c.g - e.g)]
    gcongr; linarith
  generalize x - (c.k + c.g) * s.1 - s.2 = w at hdw ⊢
  generalize x - (e.k + e.g) * s.1 - s.2 = v at hdw hw ⊢
  have hH : |v * e.d| ≤ hpBound e M Sb := by
    rw [abs_mul]; unfold hpBound; gcongr
  have dH : |w * c.d - v * e.d| ≤ hpDiff c e δg δk δd M Sb := by
    have := mul_diff_le h.d hdw hw
    unfold hpDiff
    rw [mul_comm w, mul_comm v]; linarith
  generalize w * c.d = p at dH ⊢
  generalize v * e.d = q at dH hH ⊢
  have dGH := mul_diff_le h.g dH hH
  have hB : |e.g * q + s.1| ≤ bpBound e M Sb := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]; unfold bpBound; gcongr
  have dB : |(c.g * p + s.1) - (e.g * q + s.1)| ≤ bpDiff c e δg δk δd M Sb := by
    rw [add_sub_add_right_eq_sub]; exact dGH
  have t1 : |(c.g * p + (c.g * p + s.1)) - (e.g * q + (e.g * q + s.1))| ≤
      2 * bpDiff c e δg δk δd M Sb := by
    have e1 : (c.g * p + (c.g * p + s.1)) - (e.g * q + (e.g * q + s.1)) =
        (c.g * p - e.g * q) + (c.g * p - e.g * q) := by ring
    have := abs_add_le (c.g * p - e.g * q) (c.g * p - e.g * q)
    have h3 : |c.g * p - e.g * q| ≤ bpDiff c e δg δk δd M Sb := dGH
    rw [e1]; linarith
  generalize c.g * p + s.1 = b at dB t1 ⊢
  generalize e.g * q + s.1 = r at dB hB t1 ⊢
  have dGB : |c.g * b - e.g * r| ≤ lpDiff c e δg δk δd M Sb := mul_diff_le h.g dB hB
  have hL : |e.g * r + s.2| ≤ lpBound e M Sb := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]; unfold lpBound; gcongr
  have dL : |(c.g * b + s.2) - (e.g * r + s.2)| ≤ lpDiff c e δg δk δd M Sb := by
    rw [add_sub_add_right_eq_sub]; exact dGB
  have t2 : |(c.g * b + (c.g * b + s.2)) - (e.g * r + (e.g * r + s.2))| ≤
      2 * lpDiff c e δg δk δd M Sb := by
    have e1 : (c.g * b + (c.g * b + s.2)) - (e.g * r + (e.g * r + s.2)) =
        (c.g * b - e.g * r) + (c.g * b - e.g * r) := by ring
    have := abs_add_le (c.g * b - e.g * r) (c.g * b - e.g * r)
    rw [e1]; linarith
  refine ⟨?_, by unfold stateDiff; linarith⟩
  have y1 := mul_diff_le h.m_hp dH hH
  have y2 := mul_diff_le h.m_bp dB hB
  have y3 := mul_diff_le h.m_lp dL hL
  have e1 : c.m_hp * p + c.m_bp * b + c.m_lp * (c.g * b + s.2) -
      (e.m_hp * q + e.m_bp * r + e.m_lp * (e.g * r + s.2)) =
      (c.m_hp * p - e.m_hp * q) + (c.m_bp * b - e.m_bp * r) +
        (c.m_lp * (c.g * b + s.2) - e.m_lp * (e.g * r + s.2)) := by ring
  rw [e1]
  have z1 := abs_add_le ((c.m_hp * p - e.m_hp * q) + (c.m_bp * b - e.m_bp * r))
    (c.m_lp * (c.g * b + s.2) - e.m_lp * (e.g * r + s.2))
  have z2 := abs_add_le (c.m_hp * p - e.m_hp * q) (c.m_bp * b - e.m_bp * r)
  unfold outDiff; linarith

/-- **From one set of coefficients to a close one.** A run whose steps are each within `Ly` and `Ls`
of the exact step with coefficients `c` is within `Ly + outDiff` and `Ls + stateDiff` of the exact
step with coefficients `e`. -/
theorem withinLocalErr_of_close {c e : CoeffsReal} {δg δk δd δm M Sb Ly Ls : ℝ}
    (h : Close c e δg δk δd δm) :
    ∀ (xs : List ℝ) (s f : ℝ × ℝ) (ys : List ℝ), WithinLocalErr c Sb M Ly Ls s xs f ys →
      WithinLocalErr e Sb M (Ly + outDiff c e δg δk δd δm M Sb)
        (Ls + stateDiff c e δg δk δd M Sb) s xs f ys := by
  intro xs
  induction xs with
  | nil =>
    intro s f ys hw
    cases ys with
    | nil => exact hw
    | cons => simp [WithinLocalErr] at hw
  | cons x xs ih =>
    intro s f ys hw
    cases ys with
    | nil => simp [WithinLocalErr] at hw
    | cons y ys =>
      obtain ⟨t, hloc, hrest⟩ := hw
      refine ⟨t, fun h1 h2 hx => ?_, ih t f ys hrest⟩
      obtain ⟨a, b⟩ := hloc h1 h2 hx
      obtain ⟨a', b'⟩ := step_close h s x h1 h2 hx
      refine ⟨(abs_sub_le _ _ _).trans (add_le_add a a'), ?_⟩
      have := abs_sub_le t.1 (svfStep_real c s x).2.1 (svfStep_real e s x).2.1
      have := abs_sub_le t.2 (svfStep_real c s x).2.2 (svfStep_real e s x).2.2
      linarith

end conjure_dsp_lib.svf

end
