module

public import ConjureDSPLib.Halfband.Exact
public import ConjureDSPLib.Special.Agm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The half-band designer in exact arithmetic

The formulas of the design functions of `src/halfband.rs` on real numbers, with `M` the
arithmetic-geometric mean `special.agm_real`. This file proves:

1. The nome. `modulusLogNome_real_landen`: replacing a modulus `k` by `2·√k/(1 + k)` halves
   `-π·M(1, √(1 - k²))/M(1, k)`. `hiirModulus_real_eq`, `hiirModulus_real_mem_Ioo`,
   `sqrt_one_sub_hiirModulus_real_sq`: HIIR's modulus `k = tan²((1 - 2·tb)·π/4)` is
   `(1 - s)/(1 + s)` with `s = sin(π·tb)`, lies in `(0, 1)`, and has the complementary modulus
   `2·√s/(1 + s)`. `logNome_real_eq_hiir`: the code's logarithm of the nome is that of HIIR's
   modulus. `logNome_real_neg`: it is negative, so the nome is in `(0, 1)`.
2. The coefficients. `cot_real_eq_inv_tan`, `cot_real_eq_tan`: the two forms of the cotangent.
   `descend_real_landen`, `coeffOf_real_eq`: one step is the descending Landen transformation of
   `cn/sn`, and the last formula is `(1 - cn)/(1 + cn)`. `coeff_real_mem_Ioo`,
   `coeff_real_strictMonoOn`: every coefficient lies in `(0, 1)` and they increase, for any number
   of steps. `design_real_pole_norm_lt_one`: so the poles are inside the unit circle.
-/

@[expose] public section

open conjure_dsp_lib.special (agm_real agmSeq_real agm_real_pos agm_real_step agm_real_mul
  agmSeq_real_pos)

namespace conjure_dsp_lib.halfband

/-! ## The nome -/

/-- The logarithm of the nome of the modulus `k`: `-π·M(1, √(1 - k²))/M(1, k)`. -/
noncomputable def modulusLogNome_real (k : ℝ) : ℝ :=
  -Real.pi * agm_real 1 √(1 - k ^ 2) / agm_real 1 k

/-- The logarithm of the nome of a transition width, as the code computes it:
`-2π·M(1, sin(π·tb))/M(1, sin(π·(1/2 - tb)))`. -/
noncomputable def logNome_real (tb : ℝ) : ℝ :=
  -2 * Real.pi * agm_real 1 (Real.sin (Real.pi * tb)) /
    agm_real 1 (Real.sin (Real.pi * (1 / 2 - tb)))

/-- HIIR's modulus of a transition width, `tan²((1 - 2·tb)·π/4)`. -/
noncomputable def hiirModulus_real (tb : ℝ) : ℝ := Real.tan ((1 - 2 * tb) * Real.pi / 4) ^ 2

/-- **Undoing a doubling is exact**: for `0 < k < 1`, the logarithm of the nome of
`2·√k/(1 + k)` is half that of `k`. -/
theorem modulusLogNome_real_landen {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    modulusLogNome_real (2 * √k / (1 + k)) = modulusLogNome_real k / 2 := by
  have hp : 0 < 1 + k := by linarith
  have hs := Real.sq_sqrt h0.le
  have hk2 : 0 < 1 - k ^ 2 := by nlinarith
  have e1 : √(1 - (2 * √k / (1 + k)) ^ 2) = (1 + k)⁻¹ * (1 - k) := by
    rw [show 1 - (2 * √k / (1 + k)) ^ 2 = ((1 + k)⁻¹ * (1 - k)) ^ 2 by
      rw [div_pow, mul_pow, hs]; field_simp; ring]
    exact Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr hp.le) (by linarith))
  have e2 : agm_real 1 ((1 + k)⁻¹ * (1 - k)) = (1 + k)⁻¹ * agm_real 1 √(1 - k ^ 2) := by
    have h := agm_real_mul (inv_nonneg.mpr hp.le) (1 + k) (1 - k)
    rw [inv_mul_cancel₀ hp.ne'] at h
    rw [h, ← agm_real_step hp.le (show (0 : ℝ) ≤ 1 - k by linarith),
      show (1 + k + (1 - k)) / 2 = 1 by ring, show (1 + k) * (1 - k) = 1 - k ^ 2 by ring]
  have e3 : agm_real 1 (2 * √k / (1 + k)) = (1 + k)⁻¹ * (2 * agm_real 1 k) := by
    have h := agm_real_mul (inv_nonneg.mpr hp.le) (1 + k) (2 * √k)
    rw [inv_mul_cancel₀ hp.ne'] at h
    rw [show 2 * √k / (1 + k) = (1 + k)⁻¹ * (2 * √k) by ring, h]
    have h2 := agm_real_mul (show (0 : ℝ) ≤ 2 by norm_num) ((1 + k) / 2) √k
    rw [show 2 * ((1 + k) / 2) = 1 + k by ring] at h2
    rw [h2]
    have h3 := agm_real_step (show (0 : ℝ) ≤ 1 by norm_num) h0.le
    rw [one_mul] at h3
    rw [h3]
  have hM := agm_real_pos (show (0 : ℝ) < 1 by norm_num) h0
  unfold modulusLogNome_real
  rw [e1, e2, e3]
  generalize agm_real 1 √(1 - k ^ 2) = x
  generalize agm_real 1 k = y at *
  field_simp

/-- `sin(π·tb)` lies in `(0, 1)` for `0 < tb < 1/2`. -/
theorem sin_transition_mem_Ioo {tb : ℝ} (h0 : 0 < tb) (h1 : tb < 1 / 2) :
    Real.sin (Real.pi * tb) ∈ Set.Ioo 0 1 := by
  have hpi := Real.pi_pos
  refine ⟨Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith), ?_⟩
  rw [← Real.sin_pi_div_two]
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) le_rfl (by nlinarith)

theorem sin_half_sub_transition (tb : ℝ) :
    Real.sin (Real.pi * (1 / 2 - tb)) = Real.cos (Real.pi * tb) := by
  rw [show Real.pi * (1 / 2 - tb) = Real.pi / 2 - Real.pi * tb by ring, Real.sin_pi_div_two_sub]

theorem cos_transition_pos {tb : ℝ} (h0 : 0 < tb) (h1 : tb < 1 / 2) :
    0 < Real.cos (Real.pi * tb) := by
  have hpi := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩

/-- **HIIR's modulus** is `(1 - s)/(1 + s)` with `s = sin(π·tb)`. -/
theorem hiirModulus_real_eq {tb : ℝ} (h0 : 0 < tb) (h1 : tb < 1 / 2) :
    hiirModulus_real tb = (1 - Real.sin (Real.pi * tb)) / (1 + Real.sin (Real.pi * tb)) := by
  have hpi := Real.pi_pos
  have hs := sin_transition_mem_Ioo h0 h1
  have hc : 0 < Real.cos ((1 - 2 * tb) * Real.pi / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have h2 : Real.cos (2 * ((1 - 2 * tb) * Real.pi / 4)) = Real.sin (Real.pi * tb) := by
    rw [show 2 * ((1 - 2 * tb) * Real.pi / 4) = Real.pi / 2 - Real.pi * tb by ring,
      Real.cos_pi_div_two_sub]
  have h3 := Real.sin_sq_add_cos_sq ((1 - 2 * tb) * Real.pi / 4)
  rw [Real.cos_two_mul] at h2
  unfold hiirModulus_real
  rw [Real.tan_eq_sin_div_cos, div_pow, div_eq_div_iff (by positivity) (by linarith [hs.1]), ← h2]
  linear_combination (2 * Real.cos ((1 - 2 * tb) * Real.pi / 4) ^ 2) * h3

/-- HIIR's modulus lies in `(0, 1)` for `0 < tb < 1/2`. -/
theorem hiirModulus_real_mem_Ioo {tb : ℝ} (h0 : 0 < tb) (h1 : tb < 1 / 2) :
    hiirModulus_real tb ∈ Set.Ioo 0 1 := by
  have hs := sin_transition_mem_Ioo h0 h1
  rw [hiirModulus_real_eq h0 h1]
  exact ⟨div_pos (by linarith [hs.2]) (by linarith [hs.1]),
    (div_lt_one (by linarith [hs.1])).mpr (by linarith [hs.1])⟩

/-- Its complementary modulus `√(1 - k²)` is `2·√s/(1 + s)` with `s = sin(π·tb)`. -/
theorem sqrt_one_sub_hiirModulus_real_sq {tb : ℝ} (h0 : 0 < tb) (h1 : tb < 1 / 2) :
    √(1 - hiirModulus_real tb ^ 2) =
      2 * √(Real.sin (Real.pi * tb)) / (1 + Real.sin (Real.pi * tb)) := by
  have hs := (sin_transition_mem_Ioo h0 h1).1
  have hp : 0 < 1 + Real.sin (Real.pi * tb) := by linarith
  rw [hiirModulus_real_eq h0 h1,
    show 1 - ((1 - Real.sin (Real.pi * tb)) / (1 + Real.sin (Real.pi * tb))) ^ 2 =
      (2 * √(Real.sin (Real.pi * tb)) / (1 + Real.sin (Real.pi * tb))) ^ 2 by
        rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hs.le]; field_simp; ring]
  exact Real.sqrt_sq (by positivity)

/-- **The code's nome is the nome of HIIR's modulus**: for `0 < tb < 1/2`, `logNome_real tb` is
`-π·M(1, √(1 - k²))/M(1, k)` with `k = tan²((1 - 2·tb)·π/4)`. -/
theorem logNome_real_eq_hiir {tb : ℝ} (h0 : 0 < tb) (h1 : tb < 1 / 2) :
    logNome_real tb = modulusLogNome_real (hiirModulus_real tb) := by
  have hs := sin_transition_mem_Ioo h0 h1
  have hc := cos_transition_pos h0 h1
  have hk := hiirModulus_real_mem_Ioo h0 h1
  have hp : 0 < 1 + Real.sin (Real.pi * tb) := by linarith [hs.1]
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * tb)
  have hr : 2 * √(hiirModulus_real tb) / (1 + hiirModulus_real tb) = Real.cos (Real.pi * tb) := by
    have h : 1 + hiirModulus_real tb = 2 / (1 + Real.sin (Real.pi * tb)) := by
      rw [hiirModulus_real_eq h0 h1]; field_simp; ring
    have h' : √(hiirModulus_real tb) = Real.cos (Real.pi * tb) / (1 + Real.sin (Real.pi * tb)) := by
      rw [hiirModulus_real_eq h0 h1, show (1 - Real.sin (Real.pi * tb)) /
        (1 + Real.sin (Real.pi * tb)) = (Real.cos (Real.pi * tb) /
          (1 + Real.sin (Real.pi * tb))) ^ 2 by
            rw [div_pow, div_eq_div_iff hp.ne' (by positivity)]
            linear_combination (-(1 + Real.sin (Real.pi * tb))) * hsc]
      exact Real.sqrt_sq (by positivity)
    rw [h, h']; field_simp
  have h := modulusLogNome_real_landen hk.1 hk.2
  rw [hr] at h
  have hq : √(1 - Real.cos (Real.pi * tb) ^ 2) = Real.sin (Real.pi * tb) := by
    rw [show 1 - Real.cos (Real.pi * tb) ^ 2 = Real.sin (Real.pi * tb) ^ 2 by linarith]
    exact Real.sqrt_sq hs.1.le
  rw [show modulusLogNome_real (hiirModulus_real tb) =
    2 * modulusLogNome_real (Real.cos (Real.pi * tb)) by rw [h]; ring]
  unfold logNome_real modulusLogNome_real
  rw [hq, sin_half_sub_transition]
  ring

/-- **The logarithm of the nome is negative** for `0 < tb < 1/2`, so the nome is in `(0, 1)`. -/
theorem logNome_real_neg {tb : ℝ} (h0 : 0 < tb) (h1 : tb < 1 / 2) : logNome_real tb < 0 := by
  have hM := agm_real_pos one_pos (sin_transition_mem_Ioo h0 h1).1
  have hM' := agm_real_pos one_pos (cos_transition_pos h0 h1)
  have hpi := Real.pi_pos
  unfold logNome_real
  rw [sin_half_sub_transition]
  exact div_neg_of_neg_of_pos (by nlinarith [mul_pos hpi hM]) hM'

/-! ## The coefficients -/

/-- One step of the code's recursion: `t·√((t² + b²)/(t² + a²))`. -/
noncomputable def descendStep_real (a b t : ℝ) : ℝ := t * √((t ^ 2 + b ^ 2) / (t ^ 2 + a ^ 2))

/-- `t_0` from `t_N`, with `(a_j, b_j)` the arithmetic-geometric mean iteration from `(1, kp)`. -/
noncomputable def descend_real (kp : ℝ) : ℕ → ℝ → ℝ
  | 0, t => t
  | n + 1, t =>
    descend_real kp n (descendStep_real (agmSeq_real 1 kp (n + 1)).1 (agmSeq_real 1 kp (n + 1)).2 t)

/-- A coefficient from `t_0`: `1/(t + √(1 + t²))²`. -/
noncomputable def coeffOf_real (t : ℝ) : ℝ := 1 / (t + √(1 + t ^ 2)) ^ 2

/-- Coefficient `c` (from 1) of the filter of order `n` for the transition `tb`, with `N` steps of
the arithmetic-geometric mean. -/
noncomputable def coeff_real (tb : ℝ) (N n c : ℕ) : ℝ :=
  coeffOf_real (descend_real (Real.sin (Real.pi * tb)) N
    ((agmSeq_real 1 (Real.sin (Real.pi * tb)) N).1 * Real.cot (c * Real.pi / n)))

/-- The coefficients of a filter of `count` cells, with `N` steps. -/
noncomputable def design_real (tb : ℝ) (N count : ℕ) : List ℝ :=
  (List.range count).map fun i => coeff_real tb N (2 * count + 1) (i + 1)

/-- The code's first form of the cotangent. -/
theorem cot_real_eq_inv_tan (x : ℝ) : Real.cot x = 1 / Real.tan x := by
  rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, one_div_div]

/-- The code's second form: `tan((n - 2·c)·π/(2·n)) = cot(c·π/n)`. -/
theorem cot_real_eq_tan {n : ℝ} (hn : n ≠ 0) (c : ℝ) :
    Real.cot (c * Real.pi / n) = Real.tan ((n - 2 * c) * Real.pi / (2 * n)) := by
  rw [show (n - 2 * c) * Real.pi / (2 * n) = Real.pi / 2 - c * Real.pi / n by field_simp,
    Real.tan_pi_div_two_sub, cot_real_eq_inv_tan, one_div]

/-- **One step is the descending Landen transformation of `cn/sn`.** For `a, b > 0`, let
`a' = (a + b)/2`, `b' = √(a·b)` and `k₁ = (a - b)/(a + b)`, and let `s > 0`, `c` and `d ≥ 0` have
`s² + c² = 1` and `k₁²·s² + d² = 1`, as `sn`, `cn` and `dn` of modulus `k₁` do. With
`S = (1 + k₁)·s/(1 + k₁·s²)` and `C = c·d/(1 + k₁·s²)` (DLMF eqs. 22.7.2 and 22.7.3), the step takes
`a'·c/s` to `a·C/S`. -/
theorem descend_real_landen {a b s c d k₁ : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hd : 0 ≤ d) (hk : k₁ = (a - b) / (a + b)) (hsc : s ^ 2 + c ^ 2 = 1)
    (hsd : k₁ ^ 2 * s ^ 2 + d ^ 2 = 1) :
    descendStep_real ((a + b) / 2) √(a * b) ((a + b) / 2 * (c / s)) =
      a * (c * d / (1 + k₁ * s ^ 2) / ((1 + k₁) * s / (1 + k₁ * s ^ 2))) := by
  have hab : 0 < a + b := by linarith
  have hab2 := Real.sq_sqrt (mul_pos ha hb).le
  have hk1 : 1 + k₁ = 2 * a / (a + b) := by rw [hk]; field_simp; ring
  have hk2 : 0 < 1 + k₁ := by rw [hk1]; positivity
  have hs1 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  have hden : 0 < 1 + k₁ * s ^ 2 := by nlinarith [pow_pos hs 2]
  have hq : (((a + b) / 2 * (c / s)) ^ 2 + √(a * b) ^ 2) /
      (((a + b) / 2 * (c / s)) ^ 2 + ((a + b) / 2) ^ 2) = d ^ 2 := by
    have e1 : ((a + b) / 2 * (c / s)) ^ 2 + ((a + b) / 2) ^ 2 = ((a + b) / 2) ^ 2 / s ^ 2 := by
      field_simp
      linear_combination hsc
    have e2 : ((a + b) / 2 * (c / s)) ^ 2 + √(a * b) ^ 2 = ((a + b) / 2) ^ 2 / s ^ 2 * d ^ 2 := by
      have e3 : (a + b) ^ 2 * k₁ ^ 2 = (a - b) ^ 2 := by rw [hk]; field_simp
      rw [hab2]
      field_simp
      linear_combination (a + b) ^ 2 * hsc - (a + b) ^ 2 * hsd + s ^ 2 * e3
    rw [e1, e2]
    field_simp
  unfold descendStep_real
  rw [hq, Real.sqrt_sq hd, div_div_div_cancel_right₀ hden.ne', hk1]
  field_simp

/-- **The last formula is `(1 - cn)/(1 + cn)`**: for `s > 0`, `c ≥ 0` and `s² + c² = 1`,
`coeffOf_real (c/s) = (1 - c)/(1 + c)`. -/
theorem coeffOf_real_eq {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (h : s ^ 2 + c ^ 2 = 1) :
    coeffOf_real (c / s) = (1 - c) / (1 + c) := by
  have e : √(1 + (c / s) ^ 2) = 1 / s := by
    rw [show 1 + (c / s) ^ 2 = (1 / s) ^ 2 by field_simp; linarith]
    exact Real.sqrt_sq (by positivity)
  unfold coeffOf_real
  rw [e, div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  linear_combination (1 + c) * h

theorem descendStep_real_pos {a b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    0 < descendStep_real a b t :=
  mul_pos ht (Real.sqrt_pos.mpr (by positivity))

/-- A step keeps the order of positive numbers, for `0 < b ≤ a`. -/
theorem descendStep_real_lt {a b t t' : ℝ} (hb : 0 < b) (hab : b ≤ a) (ht : 0 < t) (h : t < t') :
    descendStep_real a b t < descendStep_real a b t' := by
  have ht' : 0 < t' := ht.trans h
  have hsq : t ^ 2 ≤ t' ^ 2 := by nlinarith
  have hba : b ^ 2 ≤ a ^ 2 := by nlinarith
  refine mul_lt_mul h (Real.sqrt_le_sqrt ?_) (Real.sqrt_pos.mpr (by positivity)) ht'.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hba)]

theorem descend_real_pos {kp : ℝ} (h0 : 0 < kp) (h1 : kp ≤ 1) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < descend_real kp N t := by
  induction N generalizing t with
  | zero => exact ht
  | succ n ih => exact ih (descendStep_real_pos (h0.trans_le (agmSeq_real_pos h0 h1 _).1) ht)

theorem descend_real_lt {kp : ℝ} (h0 : 0 < kp) (h1 : kp ≤ 1) (N : ℕ) {t t' : ℝ} (ht : 0 < t)
    (h : t < t') : descend_real kp N t < descend_real kp N t' := by
  induction N generalizing t t' with
  | zero => exact h
  | succ n ih =>
    obtain ⟨hb, hab, -⟩ := agmSeq_real_pos h0 h1 (n + 1)
    exact ih (descendStep_real_pos (h0.trans_le hb) ht)
      (descendStep_real_lt (h0.trans_le hb) hab ht h)

/-- For `t > 0`, `1/(t + √(1 + t²))²` lies in `(0, 1)`. -/
theorem coeffOf_real_mem_Ioo {t : ℝ} (ht : 0 < t) : coeffOf_real t ∈ Set.Ioo 0 1 := by
  have h : 1 ≤ √(1 + t ^ 2) := by rw [Real.one_le_sqrt]; nlinarith
  have h1 : 1 < (t + √(1 + t ^ 2)) ^ 2 := by nlinarith
  exact ⟨by unfold coeffOf_real; positivity, (div_lt_one (by linarith)).mpr h1⟩

/-- It decreases as `t > 0` grows. -/
theorem coeffOf_real_lt {t t' : ℝ} (ht : 0 < t) (h : t < t') :
    coeffOf_real t' < coeffOf_real t := by
  have hs : √(1 + t ^ 2) ≤ √(1 + t' ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have h0 := Real.sqrt_nonneg (1 + t ^ 2)
  exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

theorem cot_real_pos {n c : ℕ} (hc : 1 ≤ c) (hn : 2 * c < n) :
    0 < Real.cot (c * Real.pi / n) := by
  have hpi := Real.pi_pos
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hn' : 2 * (c : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : 0 < c * Real.pi / n := by positivity
  have h2 : c * Real.pi / n < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hn0 two_pos]; nlinarith
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)
    (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))

theorem cot_real_lt {n c c' : ℕ} (hc : 1 ≤ c) (h : c < c') (hn : 2 * c' < n) :
    Real.cot (c' * Real.pi / n) < Real.cot (c * Real.pi / n) := by
  have hpi := Real.pi_pos
  have hc0 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcc : (c : ℝ) < c' := by exact_mod_cast h
  have hn' : 2 * (c' : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : 0 < c * Real.pi / n := by positivity
  have h2 : c * Real.pi / n < c' * Real.pi / n := by gcongr
  have h3 : c' * Real.pi / n < Real.pi / 2 := by
    rw [div_lt_div_iff₀ hn0 two_pos]; nlinarith
  rw [cot_real_eq_inv_tan, cot_real_eq_inv_tan]
  exact one_div_lt_one_div_of_lt (Real.tan_pos_of_pos_of_lt_pi_div_two h1 (h2.trans h3))
    (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two h1.le h3 h2)

/-- **Every coefficient lies in `(0, 1)`** in exact arithmetic, for `0 < tb < 1/2`, any number `N` of
steps, any order `n` and `1 ≤ c < n/2`. -/
theorem coeff_real_mem_Ioo {tb : ℝ} (h0 : 0 < tb) (h1 : tb < 1 / 2) (N : ℕ) {n c : ℕ} (hc : 1 ≤ c)
    (hn : 2 * c < n) : coeff_real tb N n c ∈ Set.Ioo 0 1 := by
  obtain ⟨hs0, hs1⟩ := sin_transition_mem_Ioo h0 h1
  obtain ⟨hb, hab, -⟩ := agmSeq_real_pos hs0 hs1.le N
  exact coeffOf_real_mem_Ioo (descend_real_pos hs0 hs1.le N
    (mul_pos (hs0.trans_le (hb.trans hab)) (cot_real_pos hc hn)))

/-- **The coefficients increase** with their index, in exact arithmetic, for `0 < tb < 1/2` and any
number `N` of steps. -/
theorem coeff_real_strictMonoOn {tb : ℝ} (h0 : 0 < tb) (h1 : tb < 1 / 2) (N n : ℕ) :
    StrictMonoOn (coeff_real tb N n) {c | 1 ≤ c ∧ 2 * c < n} := by
  intro c hc c' hc' h
  obtain ⟨hs0, hs1⟩ := sin_transition_mem_Ioo h0 h1
  obtain ⟨hb, hab, -⟩ := agmSeq_real_pos hs0 hs1.le N
  have ha := hs0.trans_le (hb.trans hab)
  have ht := mul_pos ha (cot_real_pos hc'.1 hc'.2)
  exact coeffOf_real_lt (descend_real_pos hs0 hs1.le N ht)
    (descend_real_lt hs0 hs1.le N ht (mul_lt_mul_of_pos_left (cot_real_lt hc.1 h hc'.2) ha))

/-- **The designed filter is stable** in exact arithmetic: for `0 < tb < 1/2`, any number of steps
and any number of coefficients, every pole of every cell, `z` with `1 + a·z⁻² = 0`, is inside the
unit circle. -/
theorem design_real_pole_norm_lt_one {tb : ℝ} (h0 : 0 < tb) (h1 : tb < 1 / 2) (N count : ℕ) (a : ℝ)
    (ha : a ∈ design_real tb N count) (z : ℂ) (hz : 1 + (a : ℂ) * z⁻¹ ^ 2 = 0) : ‖z‖ < 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have hi' := List.mem_range.mp hi
  obtain ⟨h2, h3⟩ := coeff_real_mem_Ioo h0 h1 N (n := 2 * count + 1) (c := i + 1) (by omega)
    (by omega)
  exact pole_real_norm_lt_one _ (abs_lt.mpr ⟨by linarith, h3⟩) z hz

end conjure_dsp_lib.halfband

end
