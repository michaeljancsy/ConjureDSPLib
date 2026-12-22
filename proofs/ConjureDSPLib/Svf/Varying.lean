module

public import ConjureDSPLib.Svf.Block
public import ConjureDSPLib.Biquad.Df1

/-!
# The state-variable filter with changing coefficients, in exact arithmetic

About `svfStep_real`, on real numbers. This file proves, for coefficients with
`d·(1 + g·(g + k)) = 1`:

1. `svfStep_real_sumSq`: with zero input, one step changes `s1² + s2²` by exactly `−4·g·k·bp²`,
   with `bp` the step's band-pass value.
2. `df1RunVarying_svfStep_real_sumSq_le`: so with zero input and one set of coefficients per
   sample, each with `g ≥ 0` and `k ≥ 0`, `s1² + s2²` never ends above where it started, however
   the coefficients change.
-/

@[expose] public section

namespace conjure_dsp_lib.svf

/-- **One step without input.** When `d·(1 + g·(g + k)) = 1`, a step on input 0 from state
`(s1, s2)` changes `s1² + s2²` by exactly `−4·g·k·bp²`, with `bp = g·hp + s1` and
`hp = (−(k + g)·s1 − s2)·d` the step's band-pass and high-pass values. -/
theorem svfStep_real_sumSq (c : CoeffsReal) (s : ℝ × ℝ) (hd : c.d * (1 + c.g * (c.g + c.k)) = 1) :
    let t := (svfStep_real c s 0).2
    let bp := c.g * ((-(c.k + c.g) * s.1 - s.2) * c.d) + s.1
    t.1 ^ 2 + t.2 ^ 2 = s.1 ^ 2 + s.2 ^ 2 - 4 * c.g * c.k * bp ^ 2 := by
  obtain ⟨s1, s2⟩ := s
  simp only [svfStep_real]
  set hp := (-(c.k + c.g) * s1 - s2) * c.d with hhp
  have e : (0 - (c.k + c.g) * s1 - s2) * c.d = hp := by rw [hhp]; ring
  -- The three outputs satisfy `hp + k·bp + lp = 0`, the input.
  have h : hp + c.k * (c.g * hp + s1) + (c.g * (c.g * hp + s1) + s2) = 0 := by
    rw [hhp]; linear_combination (-(c.k + c.g) * s1 - s2) * hd
  rw [e]
  linear_combination 4 * c.g * (c.g * hp + s1) * h

/-- **Changing coefficients.** Run `svfStep_real` on zero inputs with one set of coefficients per
sample, each with `g ≥ 0`, `k ≥ 0` and `d·(1 + g·(g + k)) = 1`. The final state's `s1² + s2²` is at
most the starting state's. (For a single sample, this says it never grows from one sample to the
next.) -/
theorem df1RunVarying_svfStep_real_sumSq_le (cs : List CoeffsReal) (s : ℝ × ℝ) (xs : List ℝ)
    (hx : ∀ x ∈ xs, x = 0)
    (hc : ∀ c ∈ cs, 0 ≤ c.g ∧ 0 ≤ c.k ∧ c.d * (1 + c.g * (c.g + c.k)) = 1) :
    let t := (biquad.df1RunVarying svfStep_real cs s xs).1
    t.1 ^ 2 + t.2 ^ 2 ≤ s.1 ^ 2 + s.2 ^ 2 := by
  induction cs generalizing s xs with
  | nil => simp [biquad.df1RunVarying]
  | cons c cs ih =>
    cases xs with
    | nil => simp [biquad.df1RunVarying]
    | cons x xs =>
      obtain ⟨hg, hk, hd⟩ := hc c (by simp)
      obtain rfl : x = 0 := hx x (by simp)
      have h1 := svfStep_real_sumSq c s hd
      have h2 := ih (svfStep_real c s 0).2 xs (fun x h => hx x (by simp [h]))
        (fun c h => hc c (by simp [h]))
      simp only [biquad.df1RunVarying] at h1 h2 ⊢
      have h3 : 0 ≤ 4 * c.g * c.k * (c.g * ((-(c.k + c.g) * s.1 - s.2) * c.d) + s.1) ^ 2 := by
        positivity
      linarith

end conjure_dsp_lib.svf

end
