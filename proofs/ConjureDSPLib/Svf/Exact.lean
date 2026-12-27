module

public import ConjureDSPLib.Svf.Block
public import ConjureDSPLib.Analog.CookbookExact
public import ConjureDSPLib.Biquad.Exact
public import ConjureDSPLib.Code.Types

/-!
# The state-variable filter's response in exact arithmetic

About `svfStep_real` / `filt_real` (`Svf/Block.lean`) on real numbers, for coefficients with
`d·(1 + g·(g + k)) = 1`. Let `section_real c` be the analog section

`H(s) = (m_hp·s² + m_bp·s + m_lp) / (s² + k·s + 1)`,

`biquad.bilinear_real s K` the bilinear transform of a section `s` with `K` (`Biquad/Exact.lean`)
and `biquad.zTransfer_real` a biquad's transfer function. This file proves:

1. `filt_real_eq_biquad`: from any state, the filter's outputs are, sample for sample and for
   every input, those of the biquad `bilinear_real (section_real c) g`, started from the matching
   state (`toBiquadState`); `filt_real_eq_biquad_zero`: from the zero state, those of that biquad
   from the zero state. So the SVF and that biquad are the same filter, and
   `biquad.bilinear_real_transfer` gives its response.
2. `bilinear_real_scale`: the bilinear transform with `K/r` of a section is the one with `K` of the
   section with `s` replaced by `r·s`.
3. The eight designs of `src/svf.rs` as formulas on real numbers, from `K` (the code's
   `tan(π·cutoff/rate)`), `q` and, for the bell and the shelves, `a` (the code's `A`):
   `design_real`. For `K > 0`, `q > 0` and `a > 0`, `design_real_d` shows that
   `d·(1 + g·(g + k)) = 1`, and `design_real_bilinear` that the biquad of item 1 is the bilinear
   transform with `K` of the Audio EQ Cookbook's section of the same shape (`cookbook_real`).
4. `design_real_filt`: for `0 < w0 < π`, `q > 0` and `a > 0`, the filter designed at
   `K = tan(w0/2)` gives from the zero state, for every input, exactly the outputs of the bilinear
   transform of the Cookbook's section. `design_real_transfer`: that biquad's transfer function at
   every `z ≠ -1` is the section's at `(1/K)·(1 - z⁻¹)/(1 + z⁻¹)`; `design_real_cutoff`: at
   `z = e^{j·w0}`, the cutoff, it is the section's at `j`; `design_real_stable`: `|a2| < 1` and
   `|a1| < 1 + a2`, so it is stable.
-/

@[expose] public section

namespace conjure_dsp_lib.svf

open conjure_dsp_lib.analog Complex

/-- The analog section `(m_hp·s² + m_bp·s + m_lp)/(s² + k·s + 1)`. -/
def section_real (c : CoeffsReal) : SectionReal := ⟨c.m_hp, c.m_bp, c.m_lp, 1, c.k, 1⟩

/-- `bilinearA0_real (section_real c) g = 1 + g·(g + k)`. -/
theorem section_real_a0 (c : CoeffsReal) :
    biquad.bilinearA0_real (section_real c) c.g = 1 + c.g * (c.g + c.k) := by
  simp only [biquad.bilinearA0_real, section_real]; ring

/-- The biquad `bilinear_real (section_real c) g`, written with `d` in place of the division by
`1 + g·(g + k)`, when `d·(1 + g·(g + k)) = 1`. -/
theorem bilinear_section_real (c : CoeffsReal) (hd : c.d * (1 + c.g * (c.g + c.k)) = 1) :
    biquad.bilinear_real (section_real c) c.g =
      { b0 := (c.m_hp + c.m_bp * c.g + c.m_lp * c.g ^ 2) * c.d
        b1 := 2 * (c.m_lp * c.g ^ 2 - c.m_hp) * c.d
        b2 := (c.m_hp - c.m_bp * c.g + c.m_lp * c.g ^ 2) * c.d
        a1 := 2 * (c.g ^ 2 - 1) * c.d
        a2 := (1 - c.k * c.g + c.g ^ 2) * c.d } := by
  have h : c.d = 1 / (1 + c.g * (c.g + c.k)) := eq_one_div_of_mul_eq_one_left hd
  simp only [biquad.bilinear_real, section_real_a0]
  rw [h]
  simp only [section_real, one_mul, div_eq_mul_inv]

/-- The state of the biquad `bilinear_real (section_real c) g` that matches the SVF's state
`(s1, s2)`: its first value is what the SVF's state adds to the next output, and its second is
chosen so that the outputs after that agree too. -/
def toBiquadState (c : CoeffsReal) (s : ℝ × ℝ) : ℝ × ℝ :=
  (cs1 c * s.1 + cs2 c * s.2,
    (cs1 c * a11 c + cs2 c * a21 c + 2 * (c.g ^ 2 - 1) * c.d * cs1 c) * s.1 +
      (cs1 c * a12 c + cs2 c * a22 c + 2 * (c.g ^ 2 - 1) * c.d * cs2 c) * s.2)

/-- **The SVF and the biquad are the same filter.** When `d·(1 + g·(g + k)) = 1`, from any state
`s` and for every list of inputs, the outputs are those of the biquad
`bilinear_real (section_real c) g` from the state `toBiquadState c s`, and the final states match
in the same way. -/
theorem filt_real_eq_biquad (c : CoeffsReal) (hd : c.d * (1 + c.g * (c.g + c.k)) = 1)
    (s : ℝ × ℝ) (xs : List ℝ) :
    (filt_real c s xs).2 =
        (biquad.filt_real (biquad.bilinear_real (section_real c) c.g) (toBiquadState c s) xs).2 ∧
      toBiquadState c (filt_real c s xs).1 =
        (biquad.filt_real (biquad.bilinear_real (section_real c) c.g)
          (toBiquadState c s) xs).1 := by
  rw [bilinear_section_real c hd]
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨s1, s2⟩ := s
    obtain ⟨g, k, d, mh, mb, ml⟩ := c
    simp only at hd
    -- One step: equal outputs, and matching states again.
    have hy : (svfStep_real ⟨g, k, d, mh, mb, ml⟩ (s1, s2) x).1 =
        (mh + mb * g + ml * g ^ 2) * d * x + (toBiquadState ⟨g, k, d, mh, mb, ml⟩ (s1, s2)).1 := by
      simp only [svfStep_real, toBiquadState, cs1, cs2]; ring
    have hs : toBiquadState ⟨g, k, d, mh, mb, ml⟩
        (svfStep_real ⟨g, k, d, mh, mb, ml⟩ (s1, s2) x).2 =
        (2 * (ml * g ^ 2 - mh) * d * x -
            2 * (g ^ 2 - 1) * d * ((mh + mb * g + ml * g ^ 2) * d * x +
              (toBiquadState ⟨g, k, d, mh, mb, ml⟩ (s1, s2)).1) +
            (toBiquadState ⟨g, k, d, mh, mb, ml⟩ (s1, s2)).2,
          (mh - mb * g + ml * g ^ 2) * d * x -
            (1 - k * g + g ^ 2) * d * ((mh + mb * g + ml * g ^ 2) * d * x +
              (toBiquadState ⟨g, k, d, mh, mb, ml⟩ (s1, s2)).1)) := by
      simp only [svfStep_real, toBiquadState, cs1, cs2, a11, a12, a21, a22, Prod.mk.injEq]
      constructor
      · linear_combination (-2 * d * x * (g ^ 2 * ml + g * mb + mh)) * hd
      · linear_combination
          (-8 * d ^ 2 * g ^ 5 * ml * s1 - 12 * d ^ 2 * g ^ 4 * k * ml * s1 - 8 * d ^ 2 *
          g ^ 4 * mb * s1 - 8 * d ^ 2 * g ^ 4 * ml * s2 + 8 * d ^ 2 * g ^ 4 * ml * x - 4
          * d ^ 2 * g ^ 3 * k ^ 2 * ml * s1 - 12 * d ^ 2 * g ^ 3 * k * mb * s1 - 4 * d ^
          2 * g ^ 3 * k * ml * s2 + 4 * d ^ 2 * g ^ 3 * k * ml * x - 8 * d ^ 2 * g ^ 3 *
          mb * s2 + 8 * d ^ 2 * g ^ 3 * mb * x - 8 * d ^ 2 * g ^ 3 * mh * s1 - 4 * d ^ 2
          * g ^ 2 * k ^ 2 * mb * s1 - 4 * d ^ 2 * g ^ 2 * k * mb * s2 + 4 * d ^ 2 * g ^
          2 * k * mb * x - 12 * d ^ 2 * g ^ 2 * k * mh * s1 - 8 * d ^ 2 * g ^ 2 * mh *
          s2 + 8 * d ^ 2 * g ^ 2 * mh * x - 4 * d ^ 2 * g * k ^ 2 * mh * s1 - 4 * d ^ 2
          * g * k * mh * s2 + 4 * d ^ 2 * g * k * mh * x + 13 * d * g ^ 3 * ml * s1 + 9
          * d * g ^ 2 * k * ml * s1 + 9 * d * g ^ 2 * mb * s1 + 9 * d * g ^ 2 * ml * s2
          - 7 * d * g ^ 2 * ml * x + 5 * d * g * k * mb * s1 + 5 * d * g * mb * s2 - 3 *
          d * g * mb * x + 5 * d * g * mh * s1 + d * k * mh * s1 + d * mh * s2 + d * mh
          * x - 5 * g * ml * s1 - mb * s1 - ml * s2) * hd
    have := ih (svfStep_real ⟨g, k, d, mh, mb, ml⟩ (s1, s2) x).2
    simp only [filt_real, biquad.filt_real]
    rw [hs] at this
    exact ⟨by rw [hy, this.1], this.2⟩

/-- `filt_real_eq_biquad` from the zero state: the SVF and the biquad
`bilinear_real (section_real c) g`, both started from zero, give the same outputs for every list
of inputs, when `d·(1 + g·(g + k)) = 1`. -/
theorem filt_real_eq_biquad_zero (c : CoeffsReal) (hd : c.d * (1 + c.g * (c.g + c.k)) = 1)
    (xs : List ℝ) :
    (filt_real c (0, 0) xs).2 =
      (biquad.filt_real (biquad.bilinear_real (section_real c) c.g) (0, 0) xs).2 := by
  have h := (filt_real_eq_biquad c hd (0, 0) xs).1
  simpa only [toBiquadState, mul_zero, add_zero] using h

/-- **Scaling the frequency.** For `r ≠ 0`, the bilinear transform with `K/r` of the section
`(n2, n1, n0)/(d2, d1, d0)` is the one with `K` of `(n2·r², n1·r, n0)/(d2·r², d1·r, d0)`, the
section with `s` replaced by `r·s`. -/
theorem bilinear_real_scale (s : SectionReal) (K r : ℝ) (hr : r ≠ 0) :
    biquad.bilinear_real s (K / r) =
      biquad.bilinear_real ⟨s.n2 * r ^ 2, s.n1 * r, s.n0, s.d2 * r ^ 2, s.d1 * r, s.d0⟩ K := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero _ hr
  have key : ∀ x y : ℝ, x / y = x * r ^ 2 / (y * r ^ 2) := fun x y =>
    (mul_div_mul_right x y hr2).symm
  have h0 : biquad.bilinearA0_real s (K / r) * r ^ 2 = biquad.bilinearA0_real
      ⟨s.n2 * r ^ 2, s.n1 * r, s.n0, s.d2 * r ^ 2, s.d1 * r, s.d0⟩ K := by
    simp only [biquad.bilinearA0_real]; field_simp
  simp only [biquad.bilinear_real]
  rw [key (s.n2 + s.n1 * (K / r) + s.n0 * (K / r) ^ 2), key (2 * (s.n0 * (K / r) ^ 2 - s.n2)),
    key (s.n2 - s.n1 * (K / r) + s.n0 * (K / r) ^ 2), key (2 * (s.d0 * (K / r) ^ 2 - s.d2)),
    key (s.d2 - s.d1 * (K / r) + s.d0 * (K / r) ^ 2), h0]
  congr 2 <;> field_simp

/-! ## The eight designs -/

/-- Coefficients from `g`, `k` and the mix, with `d = 1/(1 + g·(g + k))`: `CoeffsF64::new` on
real numbers. -/
noncomputable def new_real (g k m_hp m_bp m_lp : ℝ) : CoeffsReal :=
  ⟨g, k, 1 / (1 + g * (g + k)), m_hp, m_bp, m_lp⟩

/-- The design functions of `src/svf.rs` as formulas on real numbers, with `K` for
`tan(π·cutoff/rate)` and `a` for `A`, which the first five shapes ignore. -/
noncomputable def design_real (shape : Shape) (K q a : ℝ) : CoeffsReal :=
  match shape with
  | .LowPass => new_real K (1 / q) 0 0 1
  | .HighPass => new_real K (1 / q) 1 0 0
  | .BandPass => new_real K (1 / q) 0 (1 / q) 0
  | .Notch => new_real K (1 / q) 1 0 1
  | .AllPass => new_real K (1 / q) 1 (-(1 / q)) 1
  | .Bell => new_real K (1 / (q * a)) 1 (1 / (q * a) * a * a) 1
  | .LowShelf => new_real (K / Real.sqrt a) (1 / q) 1 (1 / q * a) (a * a)
  | .HighShelf => new_real (K * Real.sqrt a) (1 / q) (a * a) (1 / q * a) 1

/-- The Audio EQ Cookbook's analog section of each shape (`Analog/CookbookExact.lean`); the
band-pass is the one with constant 0 dB peak gain. The first five shapes ignore `a`. -/
noncomputable def cookbook_real (shape : Shape) (q a : ℝ) : SectionReal :=
  match shape with
  | .LowPass => cookbook.lowPass_real q
  | .HighPass => cookbook.highPass_real q
  | .BandPass => cookbook.bandPassPeak_real q
  | .Notch => cookbook.notch_real q
  | .AllPass => cookbook.allPass_real q
  | .Bell => cookbook.peaking_real q a
  | .LowShelf => cookbook.lowShelf_real q a
  | .HighShelf => cookbook.highShelf_real q a

/-- `new_real` satisfies `d·(1 + g·(g + k)) = 1` for `g > 0` and `k > 0`. -/
theorem new_real_d (g k m_hp m_bp m_lp : ℝ) (hg : 0 < g) (hk : 0 < k) :
    (new_real g k m_hp m_bp m_lp).d *
      (1 + (new_real g k m_hp m_bp m_lp).g *
        ((new_real g k m_hp m_bp m_lp).g + (new_real g k m_hp m_bp m_lp).k)) = 1 := by
  have : 1 + g * (g + k) ≠ 0 := by positivity
  simp only [new_real]; field_simp

/-- Every design has `g > 0` and `k > 0`, for `K > 0`, `q > 0` and `a > 0`. -/
theorem design_real_pos (shape : Shape) (K q a : ℝ) (hK : 0 < K) (hq : 0 < q) (ha : 0 < a) :
    0 < (design_real shape K q a).g ∧ 0 < (design_real shape K q a).k := by
  cases shape <;> simp only [design_real, new_real] <;> constructor <;> positivity

/-- Every design satisfies `d·(1 + g·(g + k)) = 1`, for `K > 0`, `q > 0` and `a > 0`. -/
theorem design_real_d (shape : Shape) (K q a : ℝ) (hK : 0 < K) (hq : 0 < q) (ha : 0 < a) :
    (design_real shape K q a).d * (1 + (design_real shape K q a).g *
      ((design_real shape K q a).g + (design_real shape K q a).k)) = 1 := by
  obtain ⟨hg, hk⟩ := design_real_pos shape K q a hK hq ha
  cases shape <;> exact new_real_d _ _ _ _ _ hg hk

/-- **Every design is the bilinear transform of the Cookbook's section.** For `q > 0` and `a > 0`,
the biquad that `filt_real_eq_biquad` gives for the design is the bilinear transform with `K` of
the Audio EQ Cookbook's analog section of the same shape. -/
theorem design_real_bilinear (shape : Shape) (K q a : ℝ) (hq : 0 < q) (ha : 0 < a) :
    biquad.bilinear_real (section_real (design_real shape K q a)) (design_real shape K q a).g =
      biquad.bilinear_real (cookbook_real shape q a) K := by
  have hq' := hq.ne'
  have ha' := ha.ne'
  cases shape
  case LowPass | HighPass | BandPass | Notch | AllPass => rfl
  case Bell =>
    simp only [design_real, new_real, section_real, cookbook_real, cookbook.peaking_real]
    congr 2
    · field_simp
    · rw [mul_comm q a]
  case LowShelf =>
    obtain ⟨t, ht, rfl⟩ := cookbook.exists_sq_of_pos a ha
    have hs : Real.sqrt (t ^ 2) = t := Real.sqrt_sq ht.le
    simp only [design_real, new_real, section_real, cookbook_real, cookbook.lowShelf_real, hs]
    rw [bilinear_real_scale _ K t ht.ne']
    congr 2 <;> ring
  case HighShelf =>
    obtain ⟨t, ht, rfl⟩ := cookbook.exists_sq_of_pos a ha
    have hs : Real.sqrt (t ^ 2) = t := Real.sqrt_sq ht.le
    simp only [design_real, new_real, section_real, cookbook_real, cookbook.highShelf_real, hs]
    have e : K * t = K / t⁻¹ := by rw [div_inv_eq_mul]
    rw [e, bilinear_real_scale _ K t⁻¹ (inv_ne_zero ht.ne')]
    -- The two sections differ by the factor `t²` above and below.
    simp only [biquad.bilinear_real, biquad.bilinearA0_real, biquad.CoeffsReal.mk.injEq]
    have hf : ∀ n d n' d' : ℝ, n' = n * t ^ 2 → d' = d * t ^ 2 → n / d = n' / d' := by
      rintro n d _ _ rfl rfl
      exact (mul_div_mul_right n d (pow_ne_zero _ ht.ne')).symm
    refine ⟨hf _ _ _ _ ?_ ?_, hf _ _ _ _ ?_ ?_, hf _ _ _ _ ?_ ?_, hf _ _ _ _ ?_ ?_,
      hf _ _ _ _ ?_ ?_⟩ <;> field_simp

/-- `a0 > 0` for the Cookbook's sections, for `K > 0`, `q > 0` and `a > 0`. -/
theorem cookbook_real_a0_pos (shape : Shape) (K q a : ℝ) (hK : 0 < K) (hq : 0 < q)
    (ha : 0 < a) : 0 < biquad.bilinearA0_real (cookbook_real shape q a) K := by
  cases shape <;>
    simp only [cookbook_real, biquad.bilinearA0_real, cookbook.lowPass_real,
      cookbook.highPass_real, cookbook.bandPassPeak_real, cookbook.notch_real,
      cookbook.allPass_real, cookbook.peaking_real, cookbook.lowShelf_real,
      cookbook.highShelf_real] <;> positivity

/-- `0 < tan(w0/2)` for `0 < w0 < π`. -/
theorem tan_half_pos (w0 : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi) : 0 < Real.tan (w0 / 2) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)

/-- **From the design to the output, in exact arithmetic.** For a cutoff of `w0` radians per
sample, `0 < w0 < π`, `q > 0` and `a > 0`: the filter designed with `K = tan(w0/2)`, run from the
zero state, gives for every list of inputs exactly the outputs of the bilinear transform, with the
same `K`, of the Audio EQ Cookbook's analog section of that shape. -/
theorem design_real_filt (shape : Shape) (w0 q a : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi)
    (hq : 0 < q) (ha : 0 < a) (xs : List ℝ) :
    (filt_real (design_real shape (Real.tan (w0 / 2)) q a) (0, 0) xs).2 =
      (biquad.filt_real (biquad.bilinear_real (cookbook_real shape q a) (Real.tan (w0 / 2)))
        (0, 0) xs).2 := by
  rw [filt_real_eq_biquad_zero _
      (design_real_d shape _ q a (tan_half_pos w0 h0 hπ) hq ha) xs,
    design_real_bilinear shape _ q a hq ha]

/-- **The response everywhere.** For `K > 0`, `q > 0`, `a > 0` and every complex `z ≠ -1`, the
transfer function at `z` of the biquad in `design_real_filt` is that of the Cookbook's section at
`(1/K)·(1 - z⁻¹)/(1 + z⁻¹)`. -/
theorem design_real_transfer (shape : Shape) (K q a : ℝ) (hK : 0 < K) (hq : 0 < q)
    (ha : 0 < a) (z : ℂ) (hz : z ≠ -1) :
    biquad.zTransfer_real (biquad.bilinear_real (cookbook_real shape q a) K) z =
      transfer_real (cookbook_real shape q a) (1 / (K : ℂ) * ((1 - z⁻¹) / (1 + z⁻¹))) :=
  biquad.bilinear_real_transfer _ K hK.ne' (cookbook_real_a0_pos shape K q a hK hq ha).ne' z hz

/-- **The response at the cutoff.** For `0 < w0 < π`, `q > 0` and `a > 0`, the transfer function of
the biquad in `design_real_filt` at `z = e^{j·w0}` is that of the Cookbook's section at `j`. -/
theorem design_real_cutoff (shape : Shape) (w0 q a : ℝ) (h0 : 0 < w0) (hπ : w0 < Real.pi)
    (hq : 0 < q) (ha : 0 < a) :
    biquad.zTransfer_real (biquad.bilinear_real (cookbook_real shape q a) (Real.tan (w0 / 2)))
        (exp (w0 * I)) = transfer_real (cookbook_real shape q a) I :=
  biquad.bilinear_real_match _ w0 h0 hπ
    (cookbook_real_a0_pos shape _ q a (tan_half_pos w0 h0 hπ) hq ha).ne'

/-- **Stability.** For `K > 0`, `q > 0` and `a > 0`, the biquad in `design_real_filt` has
`|a2| < 1` and `|a1| < 1 + a2`. -/
theorem design_real_stable (shape : Shape) (K q a : ℝ) (hK : 0 < K) (hq : 0 < q) (ha : 0 < a) :
    |(biquad.bilinear_real (cookbook_real shape q a) K).a2| < 1 ∧
      |(biquad.bilinear_real (cookbook_real shape q a) K).a1| <
        1 + (biquad.bilinear_real (cookbook_real shape q a) K).a2 := by
  apply biquad.bilinear_real_stable _ K hK <;>
    cases shape <;>
    simp only [cookbook_real, cookbook.lowPass_real, cookbook.highPass_real,
      cookbook.bandPassPeak_real, cookbook.notch_real, cookbook.allPass_real,
      cookbook.peaking_real, cookbook.lowShelf_real, cookbook.highShelf_real] <;> positivity

end conjure_dsp_lib.svf

end
