module

public import ConjureDSPLib.Analog.Exact
public import ConjureDSPLib.Complex.RootsExact

/-!
# Frequency transformations in exact arithmetic

The sections `analog::lp_to_lp_*`, `lp_to_hp_*`, `lp_to_bp_*` and `sections_from_poles_*` write,
on real numbers with every operation exact, and their transfer functions (`transfer_real`, on
Mathlib's complex numbers). For a band-pass, `S = (s² + w2)/(b·s)`, with `w2 = w0·w0` and
`b = w0/q` in the code. This file proves:

1. `lpSection_real_transfer`: the low-pass section has `H_out(s) = H_in(s/w0)`, for `w0 ≠ 0`.
2. `hpSection_real_transfer`: the high-pass section has `H_out(s) = H_in(w0/s)`, for `w0 ≠ 0`
   and `s ≠ 0`, for a first-order section (`n2 = d2 = 0`) and any other.
3. `bpFirst_real_transfer`: the band-pass section of a first-order section has
   `H_out(s) = H_in((s² + w0·w0)/(b·s))`, for `b ≠ 0` and `s ≠ 0`.
4. `bpFactors_real_prod`, `bpSecond_real_transfer`: given exact roots (`BpRoots.IsExact`: `r1`,
   `r2` roots of `c2·x² + c1·x + c0`, and, when `r1` is not real, `ρ1`, `ρ2` roots of
   `x² - r1·b·x + w2`), `c2` times the two factors' quadratics is `(b·s)²·(c2·S² + c1·S + c0)`,
   for `c2 ≠ 0`, `b ≠ 0` and `s ≠ 0`; so the two band-pass sections of a second-order section
   with `d2 ≠ 0` have `H_X(s)·H_Y(s) = H_in(S)`.
5. `bpRoots_isExact_of_quad`: the exact quadratic formula's roots (`complex.quadX1_real`,
   `complex.quadX2_real`, with square roots `t`, `τ` of the two discriminants) are exact roots in
   that sense.
6. `bpSubst_axis`, `bpFirst_real_axis`, `bpSecond_real_axis`: at `s = jω`, with `w2 = w0·w0` and
   `b = w0/q`, `S = j·q·(ω/w0 - w0/ω)` for `ω`, `w0`, `q` nonzero; so the band-pass sections at
   `jω` give `H_in(j·q·(ω/w0 - w0/ω))`.
7. `poleSection_real_pair_den`, `poleSection_real_zero_num`, `poleSection_real_real_den`,
   `gainNum_real_transfer`: a pair's denominator is `(s - p)(s - conj p)`, a pair's numerator with
   a zero `z` is `(s - j·z)(s + j·z)`, the real pole's denominator is `s - Re p`, and the gain
   multiplies `H`, for every complex `s`.
8. On the way: `transfer_real_eq_of_mul` (sections whose numerator and denominator are `k` times
   another's at another point, `k ≠ 0`, have equal transfer functions), `mul_conj_sub` (the
   quadratic of `ρ` and `conj ρ`), `root_sum_of_factor` (`c2·(r1 + r2) = -c1` from the
   factorization) and `transfer_real_mul_eq_of_mul` (the same for the product of two sections).
-/

@[expose] public section

namespace conjure_dsp_lib.analog

open ComplexConjugate

/-! ## Low-pass and high-pass -/

/-- Sections whose numerator and denominator at `z` are `k` times those of `s` at `z'`, for
`k ≠ 0`, have the same transfer function there. -/
theorem transfer_real_eq_of_mul (s t : SectionReal) (z z' k : ℂ) (hk : k ≠ 0)
    (hn : (t.n2 : ℂ) * z ^ 2 + t.n1 * z + t.n0 = k * (s.n2 * z' ^ 2 + s.n1 * z' + s.n0))
    (hd : (t.d2 : ℂ) * z ^ 2 + t.d1 * z + t.d0 = k * (s.d2 * z' ^ 2 + s.d1 * z' + s.d0)) :
    transfer_real t z = transfer_real s z' := by
  unfold transfer_real
  rw [hn, hd, mul_div_mul_left _ _ hk]

/-- The low-pass section at `w0`: `(n2, n1·w0, n0·w0·w0) / (d2, d1·w0, d0·w0·w0)`. -/
def lpSection_real (s : SectionReal) (w0 : ℝ) : SectionReal :=
  ⟨s.n2, s.n1 * w0, s.n0 * w0 * w0, s.d2, s.d1 * w0, s.d0 * w0 * w0⟩

/-- **Low-pass**: `H_out(s) = H_in(s/w0)` for `w0 ≠ 0` and every complex `s`. -/
theorem lpSection_real_transfer (s : SectionReal) {w0 : ℝ} (hw0 : w0 ≠ 0) (z : ℂ) :
    transfer_real (lpSection_real s w0) z = transfer_real s (z / w0) := by
  have hw : (w0 : ℂ) ≠ 0 := by exact_mod_cast hw0
  apply transfer_real_eq_of_mul _ _ _ _ ((w0 : ℂ) ^ 2) (pow_ne_zero 2 hw)
  · simp only [lpSection_real]; push_cast; field_simp
  · simp only [lpSection_real]; push_cast; field_simp

/-- The high-pass section at `w0`: `(0, n0, n1·w0) / (0, d0, d1·w0)` when `n2 = d2 = 0`, else
`(n0, n1·w0, n2·w0·w0) / (d0, d1·w0, d2·w0·w0)`. -/
noncomputable def hpSection_real (s : SectionReal) (w0 : ℝ) : SectionReal :=
  if s.n2 = 0 ∧ s.d2 = 0 then ⟨0, s.n0, s.n1 * w0, 0, s.d0, s.d1 * w0⟩
  else ⟨s.n0, s.n1 * w0, s.n2 * w0 * w0, s.d0, s.d1 * w0, s.d2 * w0 * w0⟩

/-- **High-pass**: `H_out(s) = H_in(w0/s)` for `w0 ≠ 0` and `s ≠ 0`, first-order or not. -/
theorem hpSection_real_transfer (s : SectionReal) {w0 : ℝ} (hw0 : w0 ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    transfer_real (hpSection_real s w0) z = transfer_real s (w0 / z) := by
  have hw : (w0 : ℂ) ≠ 0 := by exact_mod_cast hw0
  unfold hpSection_real
  split_ifs with h
  · obtain ⟨hn, hd⟩ := h
    apply transfer_real_eq_of_mul _ _ _ _ z hz <;> simp only [hn, hd] <;> push_cast <;>
      field_simp <;> ring
  · apply transfer_real_eq_of_mul _ _ _ _ (z ^ 2) (pow_ne_zero 2 hz) <;> push_cast <;>
      field_simp <;> ring

/-! ## Band-pass -/

/-- The band-pass section of a first-order section:
`(n1, n0·b, n1·w0·w0) / (d1, d0·b, d1·w0·w0)`. -/
def bpFirst_real (s : SectionReal) (w0 b : ℝ) : SectionReal :=
  ⟨s.n1, s.n0 * b, s.n1 * w0 * w0, s.d1, s.d0 * b, s.d1 * w0 * w0⟩

/-- **Band-pass, first-order**: for `n2 = d2 = 0`, `b ≠ 0` and `s ≠ 0`,
`H_out(s) = H_in((s² + w0·w0)/(b·s))`. -/
theorem bpFirst_real_transfer (s : SectionReal) (h : s.n2 = 0 ∧ s.d2 = 0) (w0 : ℝ) {b : ℝ}
    (hb : b ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    transfer_real (bpFirst_real s w0 b) z =
      transfer_real s ((z ^ 2 + (w0 * w0 : ℝ)) / (b * z)) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  obtain ⟨hn, hd⟩ := h
  apply transfer_real_eq_of_mul _ _ _ _ (b * z) (mul_ne_zero hb' hz) <;>
    simp only [bpFirst_real, hn, hd] <;> push_cast <;> field_simp <;> ring

/-- The roots that split one quadratic of the prototype: `r1`, `r2`, its roots, and `ρ1`, `ρ2`,
the roots of `x² - r1·b·x + w2` (used when `r1` is not real). -/
structure BpRoots where
  /-- The first root of the prototype's quadratic. -/
  r1 : ℂ
  /-- The second root of the prototype's quadratic. -/
  r2 : ℂ
  /-- The first root of `x² - r1·b·x + w2`. -/
  ρ1 : ℂ
  /-- The second root of `x² - r1·b·x + w2`. -/
  ρ2 : ℂ

/-- The roots are exact: `c2·x² + c1·x + c0 = c2·(x - r1)(x - r2)` for every `x`, and, when `r1`
is not real, `x² - r1·b·x + w2 = (x - ρ1)(x - ρ2)` for every `x`. -/
def BpRoots.IsExact (R : BpRoots) (c2 c1 c0 b w2 : ℝ) : Prop :=
  (∀ x : ℂ, (c2 : ℂ) * x ^ 2 + c1 * x + c0 = c2 * ((x - R.r1) * (x - R.r2))) ∧
    (R.r1.im ≠ 0 → ∀ x : ℂ, x ^ 2 - R.r1 * b * x + w2 = (x - R.ρ1) * (x - R.ρ2))

/-- The two quadratics `s² + e1·s + e0` and `s² + f1·s + f0` of one split. -/
structure FactorsReal where
  /-- The first quadratic's coefficient of `s`. -/
  e1 : ℝ
  /-- The first quadratic's constant term. -/
  e0 : ℝ
  /-- The second quadratic's coefficient of `s`. -/
  f1 : ℝ
  /-- The second quadratic's constant term. -/
  f0 : ℝ

/-- The split, as the code computes it from the roots: when `r1` is real,
`e1 = -(Re r1·b)`, `e0 = w2`, `f1 = -(Re r2·b)`, `f0 = w2`; otherwise `e1 = -2·Re ρ1`,
`e0 = Re ρ1·Re ρ1 + Im ρ1·Im ρ1`, and the same for `f1`, `f0` from `ρ2`. -/
noncomputable def bpFactors_real (b w2 : ℝ) (R : BpRoots) : FactorsReal :=
  if R.r1.im = 0 then ⟨-(R.r1.re * b), w2, -(R.r2.re * b), w2⟩
  else ⟨-2 * R.ρ1.re, R.ρ1.re * R.ρ1.re + R.ρ1.im * R.ρ1.im, -2 * R.ρ2.re,
    R.ρ2.re * R.ρ2.re + R.ρ2.im * R.ρ2.im⟩

/-- `(s - ρ)(s - conj ρ) = s² - 2·Re ρ·s + (Re ρ·Re ρ + Im ρ·Im ρ)`. -/
theorem mul_conj_sub (ρ z : ℂ) :
    (z - ρ) * (z - conj ρ) =
      z ^ 2 + ((-2 * ρ.re : ℝ) : ℂ) * z + ((ρ.re * ρ.re + ρ.im * ρ.im : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring

/-- From the factorization, `c2·(r1 + r2) = -c1`. -/
theorem root_sum_of_factor {c2 c1 c0 : ℝ} {r1 r2 : ℂ}
    (h : ∀ x : ℂ, (c2 : ℂ) * x ^ 2 + c1 * x + c0 = c2 * ((x - r1) * (x - r2))) :
    (c2 : ℂ) * (r1 + r2) = -c1 := by
  have h0 := h 0
  have h1 := h 1
  linear_combination h1 - h0

/-- **The split of one quadratic.** For `c2 ≠ 0`, exact roots, `b ≠ 0` and `s ≠ 0`, with
`S = (s² + w2)/(b·s)`: `c2·(s² + e1·s + e0)·(s² + f1·s + f0) = (b·s)²·(c2·S² + c1·S + c0)`. -/
theorem bpFactors_real_prod {c2 c1 c0 b w2 : ℝ} {R : BpRoots} (hc2 : c2 ≠ 0)
    (hR : R.IsExact c2 c1 c0 b w2) (hb : b ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    (c2 : ℂ) * ((z ^ 2 + (bpFactors_real b w2 R).e1 * z + (bpFactors_real b w2 R).e0) *
      (z ^ 2 + (bpFactors_real b w2 R).f1 * z + (bpFactors_real b w2 R).f0)) =
      (b * z) ^ 2 * (c2 * ((z ^ 2 + w2) / (b * z)) ^ 2 + c1 * ((z ^ 2 + w2) / (b * z)) + c0) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hc' : (c2 : ℂ) ≠ 0 := by exact_mod_cast hc2
  obtain ⟨hf, hρ⟩ := hR
  have hsum := root_sum_of_factor hf
  -- The right side is `c2·(s² - r1·b·s + w2)(s² - r2·b·s + w2)`.
  have hrhs : (b * z) ^ 2 * (c2 * ((z ^ 2 + w2) / (b * z)) ^ 2 + c1 * ((z ^ 2 + w2) / (b * z)) + c0)
      = c2 * ((z ^ 2 - R.r1 * b * z + w2) * (z ^ 2 - R.r2 * b * z + w2)) := by
    rw [hf]
    field_simp
    ring
  rw [hrhs]
  unfold bpFactors_real
  split_ifs with him
  · -- `r1` real, so `r2` is real too.
    have him2 : R.r2.im = 0 := by
      have := congrArg Complex.im hsum
      simp [Complex.mul_im, him] at this
      rcases this with h | h
      · exact absurd h hc2
      · exact h
    have e1 : (R.r1.re : ℂ) = R.r1 := Complex.ext (by simp) (by simp [him])
    have e2 : (R.r2.re : ℂ) = R.r2 := Complex.ext (by simp) (by simp [him2])
    push_cast
    rw [e1, e2]
    ring
  · -- `r1` not real: `r2 = conj r1`, and the four roots `ρ1, ρ2, conj ρ1, conj ρ2`.
    have hconj : R.r2 = conj R.r1 := by
      have hr := hf (conj R.r1)
      have h0 : (c2 : ℂ) * (conj R.r1) ^ 2 + c1 * conj R.r1 + c0 = 0 := by
        have := congrArg conj (hf R.r1)
        simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, sub_self, zero_mul,
          mul_zero, map_zero] at this
        exact this
      rw [h0] at hr
      have hne : conj R.r1 - R.r1 ≠ 0 := by
        intro h
        apply him
        have := congrArg Complex.im h
        simp at this
        linarith
      have := (mul_eq_zero.mp hr.symm).resolve_left hc'
      have := (mul_eq_zero.mp this).resolve_left hne
      linear_combination -this
    have h1 := hρ him z
    have h2 : z ^ 2 - conj R.r1 * b * z + w2 = (z - conj R.ρ1) * (z - conj R.ρ2) := by
      have := congrArg conj (hρ him (conj z))
      simpa only [map_add, map_sub, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]
        using this
    rw [← mul_conj_sub, ← mul_conj_sub, hconj, h1, h2]
    ring

/-- The two band-pass sections `X`, `Y` of a second-order section, from the roots `den` of its
denominator's quadratic and `num` of its numerator's, with `F = bpFactors_real b w2 den`:
`X` has the denominator `(d2, d2·e1, d2·e0)` and `Y` `(1, f1, f0)`; the numerators are, when
`n2 ≠ 0`, with `G = bpFactors_real b w2 num`, `(n2, n2·G.e1, n2·G.e0)` and `(1, G.f1, G.f0)`;
when `n2 = 0` and `n1 ≠ 0`, `(n1, n0·b, n1·w2)` and `(0, b, 0)`; otherwise `(0, n0·b, 0)` and
`(0, b, 0)`. -/
noncomputable def bpSecond_real (s : SectionReal) (b w2 : ℝ) (den num : BpRoots) :
    SectionReal × SectionReal :=
  let F := bpFactors_real b w2 den
  let G := bpFactors_real b w2 num
  if s.n2 ≠ 0 then
    (⟨s.n2, s.n2 * G.e1, s.n2 * G.e0, s.d2, s.d2 * F.e1, s.d2 * F.e0⟩,
      ⟨1, G.f1, G.f0, 1, F.f1, F.f0⟩)
  else if s.n1 ≠ 0 then
    (⟨s.n1, s.n0 * b, s.n1 * w2, s.d2, s.d2 * F.e1, s.d2 * F.e0⟩, ⟨0, b, 0, 1, F.f1, F.f0⟩)
  else
    (⟨0, s.n0 * b, 0, s.d2, s.d2 * F.e1, s.d2 * F.e0⟩, ⟨0, b, 0, 1, F.f1, F.f0⟩)

/-- Two sections whose product's numerator and denominator at `z` are `k` times those of `s` at
`z'`, for `k ≠ 0`, have the product of their transfer functions equal to that of `s` there. -/
theorem transfer_real_mul_eq_of_mul (s X Y : SectionReal) (z z' k : ℂ) (hk : k ≠ 0)
    (hn : ((X.n2 : ℂ) * z ^ 2 + X.n1 * z + X.n0) * ((Y.n2 : ℂ) * z ^ 2 + Y.n1 * z + Y.n0) =
      k * (s.n2 * z' ^ 2 + s.n1 * z' + s.n0))
    (hd : ((X.d2 : ℂ) * z ^ 2 + X.d1 * z + X.d0) * ((Y.d2 : ℂ) * z ^ 2 + Y.d1 * z + Y.d0) =
      k * (s.d2 * z' ^ 2 + s.d1 * z' + s.d0)) :
    transfer_real X z * transfer_real Y z = transfer_real s z' := by
  unfold transfer_real
  rw [div_mul_div_comm, hn, hd, mul_div_mul_left _ _ hk]

/-- **Band-pass, second-order**: for `d2 ≠ 0`, `b ≠ 0`, `s ≠ 0`, exact roots of the
denominator's quadratic (and of the numerator's when `n2 ≠ 0`), with `S = (s² + w2)/(b·s)`:
`H_X(s)·H_Y(s) = H_in(S)`. -/
theorem bpSecond_real_transfer (s : SectionReal) (hd2 : s.d2 ≠ 0) {b w2 : ℝ} (hb : b ≠ 0)
    {den num : BpRoots} (hden : den.IsExact s.d2 s.d1 s.d0 b w2)
    (hnum : s.n2 ≠ 0 → num.IsExact s.n2 s.n1 s.n0 b w2) {z : ℂ} (hz : z ≠ 0) :
    transfer_real (bpSecond_real s b w2 den num).1 z *
        transfer_real (bpSecond_real s b w2 den num).2 z =
      transfer_real s ((z ^ 2 + w2) / (b * z)) := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hD := bpFactors_real_prod hd2 hden hb hz
  apply transfer_real_mul_eq_of_mul _ _ _ _ _ _ (pow_ne_zero 2 (mul_ne_zero hb' hz))
  · unfold bpSecond_real
    split_ifs with hn2 hn1
    · rw [← bpFactors_real_prod hn2 (hnum hn2) hb hz]
      push_cast
      ring
    · simp only [not_not.mp hn2]
      push_cast
      field_simp
      ring
    · simp only [not_not.mp hn2, not_not.mp hn1]
      push_cast
      field_simp
      ring
  · rw [← hD]
    unfold bpSecond_real
    split_ifs <;> push_cast <;> ring

/-- **The exact quadratic formula gives exact roots.** For `c2 ≠ 0` and `t² = c1² - 4·c2·c0`,
`r1 = quadX1_real c2 c1 t` and `r2 = quadX2_real c1 c0 t`; and for `τ² = (r1·b)² - 4·w2`,
`ρ1 = quadX1_real 1 (-(r1·b)) τ` and `ρ2 = quadX2_real (-(r1·b)) w2 τ`: these are exact roots in
the sense of `BpRoots.IsExact`. -/
theorem bpRoots_isExact_of_quad {c2 c1 c0 b w2 : ℝ} (hc2 : c2 ≠ 0) {t τ : ℂ}
    (ht : t ^ 2 = (c1 : ℂ) ^ 2 - 4 * c2 * c0)
    (hτ : τ ^ 2 = (-(complex.quadX1_real c2 c1 t * b)) ^ 2 - 4 * 1 * w2) :
    BpRoots.IsExact ⟨complex.quadX1_real c2 c1 t, complex.quadX2_real c1 c0 t,
      complex.quadX1_real 1 (-(complex.quadX1_real c2 c1 t * b)) τ,
      complex.quadX2_real (-(complex.quadX1_real c2 c1 t * b)) w2 τ⟩ c2 c1 c0 b w2 := by
  have hc' : (c2 : ℂ) ≠ 0 := by exact_mod_cast hc2
  refine ⟨fun x => ?_, fun _ x => ?_⟩
  · have hs := complex.quadRoots_real_sum _ _ _ _ hc' ht
    have hp := complex.quadRoots_real_prod _ _ _ _ hc' ht
    have e : (c1 : ℂ) = -c2 * (complex.quadX1_real c2 c1 t + complex.quadX2_real c1 c0 t) := by
      rw [hs]; field_simp
    have f : (c0 : ℂ) = c2 * (complex.quadX1_real c2 c1 t * complex.quadX2_real c1 c0 t) := by
      rw [hp]; field_simp
    linear_combination x * e + f
  · have hs := complex.quadRoots_real_sum _ _ _ _ one_ne_zero hτ
    have hp := complex.quadRoots_real_prod _ _ _ _ one_ne_zero hτ
    rw [div_one, neg_neg] at hs
    rw [div_one] at hp
    linear_combination x * hs - hp

/-! ## On the imaginary axis -/

/-- **The band-pass substitution at `s = jω`**: with `w2 = w0·w0` and `b = w0/q`, for nonzero
`ω`, `w0` and `q`, `S = ((jω)² + w2)/(b·jω) = j·q·(ω/w0 - w0/ω)`. -/
theorem bpSubst_axis {w w0 q : ℝ} (hw : w ≠ 0) (hw0 : w0 ≠ 0) (hq : q ≠ 0) :
    ((w * Complex.I) ^ 2 + ((w0 * w0 : ℝ) : ℂ)) / (((w0 / q : ℝ) : ℂ) * (w * Complex.I)) =
      ((q * (w / w0 - w0 / w) : ℝ) : ℂ) * Complex.I := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  have hw0' : (w0 : ℂ) ≠ 0 := by exact_mod_cast hw0
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  rw [div_eq_iff (mul_ne_zero (by push_cast; exact div_ne_zero hw0' hq')
    (mul_ne_zero hw' Complex.I_ne_zero))]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Band-pass of a first-order section on the axis**: for `n2 = d2 = 0` and nonzero `ω`, `w0`,
`q`, the section at `s = jω` equals `H_in(j·q·(ω/w0 - w0/ω))`. -/
theorem bpFirst_real_axis (s : SectionReal) (h : s.n2 = 0 ∧ s.d2 = 0) {w w0 q : ℝ} (hw : w ≠ 0)
    (hw0 : w0 ≠ 0) (hq : q ≠ 0) :
    transfer_real (bpFirst_real s w0 (w0 / q)) (w * Complex.I) =
      transfer_real s (((q * (w / w0 - w0 / w) : ℝ) : ℂ) * Complex.I) := by
  have hz : (w : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hw) Complex.I_ne_zero
  rw [bpFirst_real_transfer s h w0 (div_ne_zero hw0 hq) hz, bpSubst_axis hw hw0 hq]

/-- **Band-pass of a second-order section on the axis**: under the conditions of
`bpSecond_real_transfer` with `w2 = w0·w0` and `b = w0/q`, for nonzero `ω`, `w0`, `q`, the
product of the two sections at `s = jω` equals `H_in(j·q·(ω/w0 - w0/ω))`. -/
theorem bpSecond_real_axis (s : SectionReal) (hd2 : s.d2 ≠ 0) {w w0 q : ℝ} (hw : w ≠ 0)
    (hw0 : w0 ≠ 0) (hq : q ≠ 0) {den num : BpRoots}
    (hden : den.IsExact s.d2 s.d1 s.d0 (w0 / q) (w0 * w0))
    (hnum : s.n2 ≠ 0 → num.IsExact s.n2 s.n1 s.n0 (w0 / q) (w0 * w0)) :
    transfer_real (bpSecond_real s (w0 / q) (w0 * w0) den num).1 (w * Complex.I) *
        transfer_real (bpSecond_real s (w0 / q) (w0 * w0) den num).2 (w * Complex.I) =
      transfer_real s (((q * (w / w0 - w0 / w) : ℝ) : ℂ) * Complex.I) := by
  have hz : (w : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hw) Complex.I_ne_zero
  rw [bpSecond_real_transfer s hd2 (div_ne_zero hw0 hq) hden hnum hz, bpSubst_axis hw hw0 hq]

/-! ## From poles to sections -/

/-- The section of one pole `p`: for a pair (`isPair`), the numerator `(1, 0, z·z)` with a zero
`z`, or `(0, 0, 1)` without, over `(1, -2·Re p, Re p·Re p + Im p·Im p)`; for the real pole,
`(0, 0, 1) / (0, 1, -Re p)`. -/
noncomputable def poleSection_real (p : ℂ) (isPair : Bool) (z : Option ℝ) : SectionReal :=
  if isPair then
    match z with
    | some z => ⟨1, 0, z * z, 1, -2 * p.re, p.re * p.re + p.im * p.im⟩
    | none => ⟨0, 0, 1, 1, -2 * p.re, p.re * p.re + p.im * p.im⟩
  else ⟨0, 0, 1, 0, 1, -p.re⟩

/-- **A pair's denominator is `(s - p)(s - conj p)`**, for every complex `s`. -/
theorem poleSection_real_pair_den (p : ℂ) (z : Option ℝ) (x : ℂ) :
    let s := poleSection_real p true z
    (s.d2 : ℂ) * x ^ 2 + s.d1 * x + s.d0 = (x - p) * (x - conj p) := by
  rw [mul_conj_sub]
  cases z <;> simp [poleSection_real]

/-- **A pair's numerator with a zero `z` is `(s - j·z)(s + j·z)`**, for every complex `s`. -/
theorem poleSection_real_zero_num (p : ℂ) (z : ℝ) (x : ℂ) :
    let s := poleSection_real p true (some z)
    (s.n2 : ℂ) * x ^ 2 + s.n1 * x + s.n0 = (x - z * Complex.I) * (x + z * Complex.I) := by
  simp only [poleSection_real, ↓reduceIte]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The real pole's denominator is `s - Re p`**, for every complex `s`. -/
theorem poleSection_real_real_den (p : ℂ) (z : Option ℝ) (x : ℂ) :
    let s := poleSection_real p false z
    (s.d2 : ℂ) * x ^ 2 + s.d1 * x + s.d0 = x - p.re := by
  simp only [poleSection_real, Bool.false_eq_true, ↓reduceIte]
  push_cast
  ring

/-- The section with its numerator multiplied by `g`: `(n2·g, n1·g, n0·g)`. -/
def gainNum_real (s : SectionReal) (g : ℝ) : SectionReal :=
  ⟨s.n2 * g, s.n1 * g, s.n0 * g, s.d2, s.d1, s.d0⟩

/-- **The gain multiplies `H`**: `H` of the section with its numerator times `g` is `g·H`. -/
theorem gainNum_real_transfer (s : SectionReal) (g : ℝ) (x : ℂ) :
    transfer_real (gainNum_real s g) x = g * transfer_real s x := by
  unfold transfer_real gainNum_real
  push_cast
  ring

end conjure_dsp_lib.analog

end
