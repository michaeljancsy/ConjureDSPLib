module

public import ConjureDSPLib.FloatFacts

/-!
# Analog sections: real-number rounding-error arguments shared by both precisions

With `V = W²` and one rounding modelled as `|x̂ - x| ≤ u·|x| + η`, this file proves:

1. `part_error`: `x0 - x2·v` computed as `fl(x0 - fl(x2·fl(W·W)))` is within
   `4u·(|x0| + |x2|·V) + (2|x2| + 3)·η` of `x0 - x2·V`.
2. `sq_error`: a square `fl(a·a)` of an `a` within `4u·M + β` of `R`, `|R| ≤ M`, is within
   `10u·M² + 3·M·β + 2·β² + η` of `R²`.
3. `sumSq_error`: `fl(fl(a·a) + fl(b·b))` is within
   `12u·(MA² + MB²) + 4·β·(MA + MB) + 5·β² + 4η` of `R² + I²`.
4. `magSq_error`: the two together, for `magSq_real x2 x1 x0 W = (x0 - x2·W²)² + (x1·W)²`,
   with the bound `magSqErr`.
5. `magSqSize_real_eq_of_no_cancel`: when `x0·x2 ≤ 0`, the size the bound is measured against,
   `magSqSize_real x2 x1 x0 W = (|x0| + |x2|·W²)² + (x1·W)²`, is `magSq_real x2 x1 x0 W` itself.
6. `power_quotient_error`: a quotient `fl(n/d)` of an `n` within `EN` of `N ≥ 0` and a `d` within
   `ED < D` of `D` is within `u·N/D + (1 + u)·(EN + (N/D)·ED)/(D - ED) + η` of `N/D`.

Items 1 to 6 for `0 ≤ u ≤ 1/32` and `η ≥ 0`, and:

7. `pos_of_rounded`: a rounding `y` of an `x ≥ 2η` (`|y - x| ≤ u·|x| + η`, `u ≤ 1/16`,
   `η > 0`) is positive.
-/

@[expose] public section

namespace conjure_dsp_lib.analog

/-- `|x2·(jW)² + x1·(jW) + x0|²` on real numbers: `(x0 - x2·W²)² + (x1·W)²`, the exact value of
the numerator (or denominator) of `power`. -/
def magSq_real (x2 x1 x0 W : ℝ) : ℝ :=
  (x0 - x2 * (W * W)) * (x0 - x2 * (W * W)) + (x1 * W) * (x1 * W)

/-- `magSq_real` is not negative. -/
theorem magSq_real_nonneg (x2 x1 x0 W : ℝ) : 0 ≤ magSq_real x2 x1 x0 W :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- The size the error of `magSq_real` is measured against: `(|x0| + |x2|·W²)² + (x1·W)²`. It
equals `magSq_real x2 x1 x0 W` when `x0·x2 ≤ 0` (`magSqSize_real_eq_of_no_cancel`). -/
def magSqSize_real (x2 x1 x0 W : ℝ) : ℝ :=
  (|x0| + |x2| * (W * W)) * (|x0| + |x2| * (W * W)) + (x1 * W) * (x1 * W)

/-- The underflow term of one computed part: `β = (2|x2| + 3)·η`. -/
def partUnderflow (η x2 : ℝ) : ℝ := (2 * |x2| + 3) * η

/-- The bound on the error of the computed `magSq`:
`12u·S + 4·β·(|x0| + |x2|·W² + |x1·W|) + 5·β² + 4η`, with `S = magSqSize_real x2 x1 x0 W` and
`β = partUnderflow η x2`. -/
def magSqErr (u η x2 x1 x0 W : ℝ) : ℝ :=
  12 * u * magSqSize_real x2 x1 x0 W +
    4 * partUnderflow η x2 * (|x0| + |x2| * (W * W) + |x1 * W|) +
    5 * partUnderflow η x2 ^ 2 + 4 * η

/-- **One part**, `x0 - x2·V` with `V = W²`: if `v` is `W·W` rounded once, `p` is `x2·v` rounded
once and `a` is `x0 - p` rounded once, then `a` is within `4u·(|x0| + |x2|·V) + (2|x2| + 3)·η`
of `x0 - x2·V`. -/
theorem part_error (u η W x2 x0 v p a : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 32) (hη : 0 ≤ η)
    (hv : |v - W * W| ≤ u * |W * W| + η) (hp : |p - x2 * v| ≤ u * |x2 * v| + η)
    (ha : |a - (x0 - p)| ≤ u * |x0 - p| + η) :
    |a - (x0 - x2 * (W * W))| ≤ 4 * u * (|x0| + |x2| * (W * W)) + (2 * |x2| + 3) * η := by
  set V := W * W with hV
  have hV0 : 0 ≤ V := mul_self_nonneg W
  set A := |x2| with hA
  have hA0 : 0 ≤ A := abs_nonneg x2
  rw [abs_of_nonneg hV0] at hv
  have h1 : |v| ≤ (1 + u) * V + η := by
    have := abs_sub_abs_le_abs_sub v V
    rw [abs_of_nonneg hV0] at this; linarith
  rw [abs_mul] at hp
  have h3 : |p - x2 * V| ≤ |p - x2 * v| + A * |v - V| := by
    have e : p - x2 * V = (p - x2 * v) + x2 * (v - V) := by ring
    rw [e, ← abs_mul]; exact abs_add_le _ _
  have h4 : A * |v - V| ≤ A * (u * V + η) := mul_le_mul_of_nonneg_left hv hA0
  have h5 : u * (A * |v|) ≤ u * (A * ((1 + u) * V + η)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hA0) hu
  set Ep := u * (A * ((1 + u) * V + η)) + η + A * (u * V + η) with hEp
  have hpE : |p - x2 * V| ≤ Ep := by linarith
  have hp' : |p| ≤ A * V + Ep := by
    have := abs_sub_abs_le_abs_sub p (x2 * V)
    rw [abs_mul, abs_of_nonneg hV0] at this; linarith
  have h6 : |x0 - p| ≤ |x0| + |p| := abs_sub _ _
  have h7 : |a - (x0 - x2 * V)| ≤ |a - (x0 - p)| + |p - x2 * V| := by
    have e : a - (x0 - x2 * V) = (a - (x0 - p)) - (p - x2 * V) := by ring
    rw [e]; exact abs_sub _ _
  have h8 : u * |x0 - p| ≤ u * (|x0| + A * V + Ep) :=
    mul_le_mul_of_nonneg_left (by linarith) hu
  have hq : 3 * u ^ 2 + u ^ 3 ≤ u := by nlinarith
  have hq2 : 2 * u + u ^ 2 ≤ 1 := by nlinarith
  have hAV : 0 ≤ A * V := mul_nonneg hA0 hV0
  have hAη : 0 ≤ A * η := mul_nonneg hA0 hη
  have hu1' : u ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hq hAV, mul_le_mul_of_nonneg_right hq2 hAη,
    mul_le_mul_of_nonneg_right hu1' hη, mul_nonneg hu (abs_nonneg x0)]

/-- **One square**: if `|R| ≤ M`, `a` is within `4u·M + β` of `R` and `pa` is `a·a` rounded once,
then `pa` is within `10u·M² + 3·M·β + 2·β² + η` of `R²`. -/
theorem sq_error (u η M β R a pa : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 32) (hβ : 0 ≤ β)
    (hR : |R| ≤ M) (ha : |a - R| ≤ 4 * u * M + β) (hpa : |pa - a * a| ≤ u * |a * a| + η) :
    |pa - R * R| ≤ 10 * u * (M * M) + 3 * M * β + 2 * β ^ 2 + η := by
  have hM : 0 ≤ M := (abs_nonneg R).trans hR
  set e := |a - R| with he
  have he0 : 0 ≤ e := abs_nonneg _
  have hA : |a| ≤ (1 + 4 * u) * M + β := by
    have := abs_sub_abs_le_abs_sub a R; linarith
  have hA0 : 0 ≤ |a| := abs_nonneg a
  have hdiff : |a * a - R * R| ≤ e * (|a| + M) := by
    have e1 : a * a - R * R = (a - R) * (a + R) := by ring
    rw [e1, abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le a R).trans (by linarith)) he0
  have hsq : |a * a| ≤ ((1 + 4 * u) * M + β) * ((1 + 4 * u) * M + β) := by
    rw [abs_mul]; exact mul_le_mul hA hA hA0 (by positivity)
  have hprod : e * (|a| + M) ≤ (4 * u * M + β) * ((2 + 4 * u) * M + β) :=
    mul_le_mul ha (by linarith) (by positivity) (by positivity)
  have htri : |pa - R * R| ≤ |pa - a * a| + |a * a - R * R| := by
    have e1 : pa - R * R = (pa - a * a) + (a * a - R * R) := by ring
    rw [e1]; exact abs_add_le _ _
  have hu' : u * |a * a| ≤ u * (((1 + 4 * u) * M + β) * ((1 + 4 * u) * M + β)) :=
    mul_le_mul_of_nonneg_left hsq hu
  have c1 : 24 * u ^ 2 + 16 * u ^ 3 ≤ u := by nlinarith
  have c2 : 10 * u + 8 * u ^ 2 ≤ 1 := by nlinarith
  have c3 : u ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right c1 (mul_self_nonneg M),
    mul_le_mul_of_nonneg_right c2 (mul_nonneg hM hβ),
    mul_le_mul_of_nonneg_right c3 (sq_nonneg β)]

/-- **A sum of two squares**: if `|R| ≤ MA`, `|I| ≤ MB`, `a` and `b` are within `4u·MA + β` and
`4u·MB + β` of `R` and `I`, `pa`, `pb` are `a·a`, `b·b` rounded once and `s` is `pa + pb` rounded
once, then `s` is within `12u·(MA² + MB²) + 4·β·(MA + MB) + 5·β² + 4η` of `R² + I²`. -/
theorem sumSq_error (u η MA MB β R I a b pa pb s : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 32)
    (hη : 0 ≤ η) (hβ : 0 ≤ β) (hR : |R| ≤ MA) (hI : |I| ≤ MB)
    (ha : |a - R| ≤ 4 * u * MA + β) (hb : |b - I| ≤ 4 * u * MB + β)
    (hpa : |pa - a * a| ≤ u * |a * a| + η) (hpb : |pb - b * b| ≤ u * |b * b| + η)
    (hs : |s - (pa + pb)| ≤ u * |pa + pb| + η) :
    |s - (R * R + I * I)| ≤
      12 * u * (MA * MA + MB * MB) + 4 * β * (MA + MB) + 5 * β ^ 2 + 4 * η := by
  have hA := sq_error u η MA β R a pa hu hu1 hβ hR ha hpa
  have hB := sq_error u η MB β I b pb hu hu1 hβ hI hb hpb
  have hMA : 0 ≤ MA := (abs_nonneg R).trans hR
  have hMB : 0 ≤ MB := (abs_nonneg I).trans hI
  have hRR : R * R ≤ MA * MA := by
    rw [← abs_mul_abs_self R]; exact mul_le_mul hR hR (abs_nonneg R) hMA
  have hII : I * I ≤ MB * MB := by
    rw [← abs_mul_abs_self I]; exact mul_le_mul hI hI (abs_nonneg I) hMB
  have hsum : |pa + pb| ≤ MA * MA + MB * MB +
      (10 * u * (MA * MA) + 3 * MA * β + 2 * β ^ 2 + η) +
      (10 * u * (MB * MB) + 3 * MB * β + 2 * β ^ 2 + η) := by
    have e1 : pa + pb = (R * R + I * I) + ((pa - R * R) + (pb - I * I)) := by ring
    rw [e1]
    have := abs_add_le (R * R + I * I) ((pa - R * R) + (pb - I * I))
    have := abs_add_le (pa - R * R) (pb - I * I)
    rw [abs_of_nonneg (add_nonneg (mul_self_nonneg R) (mul_self_nonneg I))] at *
    linarith
  have htri : |s - (R * R + I * I)| ≤ |s - (pa + pb)| + |pa - R * R| + |pb - I * I| := by
    have e1 : s - (R * R + I * I) = (s - (pa + pb)) + (pa - R * R) + (pb - I * I) := by ring
    rw [e1]
    have := abs_add_le (s - (pa + pb) + (pa - R * R)) (pb - I * I)
    have := abs_add_le (s - (pa + pb)) (pa - R * R)
    linarith
  have hu' := mul_le_mul_of_nonneg_left hsum hu
  have c1 : 10 * u ^ 2 ≤ u := by nlinarith
  have c3 : u ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right c1 (add_nonneg (mul_self_nonneg MA) (mul_self_nonneg MB)),
    mul_le_mul_of_nonneg_right c3 (mul_nonneg hβ (add_nonneg hMA hMB)),
    mul_le_mul_of_nonneg_right c3 (sq_nonneg β), mul_le_mul_of_nonneg_right c3 hη]

/-- **The computed `magSq`**: with `v`, `p`, `a` as in `part_error` (`a` approximating
`x0 - x2·W²`), `b` the product `x1·W` rounded once, `pa`, `pb` the squares rounded once and `s`
their sum rounded once, `s` is within `magSqErr u η x2 x1 x0 W` of `magSq_real x2 x1 x0 W`. -/
theorem magSq_error (u η W x2 x1 x0 v p a b pa pb s : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1 / 32)
    (hη : 0 ≤ η) (hv : |v - W * W| ≤ u * |W * W| + η) (hp : |p - x2 * v| ≤ u * |x2 * v| + η)
    (ha : |a - (x0 - p)| ≤ u * |x0 - p| + η) (hb : |b - x1 * W| ≤ u * |x1 * W| + η)
    (hpa : |pa - a * a| ≤ u * |a * a| + η) (hpb : |pb - b * b| ≤ u * |b * b| + η)
    (hs : |s - (pa + pb)| ≤ u * |pa + pb| + η) :
    |s - magSq_real x2 x1 x0 W| ≤ magSqErr u η x2 x1 x0 W := by
  have hβ : 0 ≤ partUnderflow η x2 := by unfold partUnderflow; positivity
  have hV0 : 0 ≤ W * W := mul_self_nonneg W
  have hRa := part_error u η W x2 x0 v p a hu hu1 hη hv hp ha
  have hR : |x0 - x2 * (W * W)| ≤ |x0| + |x2| * (W * W) := by
    have := abs_sub x0 (x2 * (W * W))
    rwa [abs_mul, abs_of_nonneg hV0] at this
  have hb' : |b - x1 * W| ≤ 4 * u * |x1 * W| + partUnderflow η x2 := by
    unfold partUnderflow
    nlinarith [abs_nonneg (x1 * W), abs_nonneg x2, mul_nonneg (abs_nonneg x2) hη]
  have h := sumSq_error u η (|x0| + |x2| * (W * W)) |x1 * W| (partUnderflow η x2)
    (x0 - x2 * (W * W)) (x1 * W) a b pa pb s hu hu1 hη hβ hR le_rfl hRa hb' hpa hpb hs
  unfold magSq_real magSqErr magSqSize_real
  rw [abs_mul_abs_self] at h
  linarith

/-- **No cancellation**: when `x0·x2 ≤ 0`, `x0 - x2·W²` does not cancel, and the size
`magSqSize_real` is `magSq_real` itself, so the bound `magSqErr` is relative. -/
theorem magSqSize_real_eq_of_no_cancel (x2 x1 x0 W : ℝ) (h : x0 * x2 ≤ 0) :
    magSqSize_real x2 x1 x0 W = magSq_real x2 x1 x0 W := by
  unfold magSqSize_real magSq_real
  have h1 : |x0| * |x2| = -(x0 * x2) := by rw [← abs_mul, abs_of_nonpos h]
  linear_combination (abs_mul_abs_self x0) + (2 * (W * W)) * h1 +
    ((W * W) * (W * W)) * (abs_mul_abs_self x2)

/-- **The quotient**: if `N ≥ 0`, `n` is within `EN` of `N`, `d` is within `ED` of `D` with
`ED < D`, and `x` is `n/d` rounded once, then `x` is within
`u·N/D + (1 + u)·(EN + (N/D)·ED)/(D - ED) + η` of `N/D`. -/
theorem power_quotient_error (u η N D n d x EN ED : ℝ) (hu : 0 ≤ u) (hN : 0 ≤ N)
    (hED : ED < D) (hn : |n - N| ≤ EN) (hd : |d - D| ≤ ED)
    (hx : |x - n / d| ≤ u * |n / d| + η) :
    |x - N / D| ≤ u * (N / D) + (1 + u) * ((EN + N / D * ED) / (D - ED)) + η := by
  have hED0 : 0 ≤ ED := (abs_nonneg _).trans hd
  have hEN0 : 0 ≤ EN := (abs_nonneg _).trans hn
  have hD : 0 < D := by linarith
  have hDE : 0 < D - ED := by linarith
  have hd0 : D - ED ≤ d := by linarith [(abs_le.mp hd).1]
  have hdpos : 0 < d := by linarith
  set T := (EN + N / D * ED) / (D - ED) with hT
  have key : |n / d - N / D| ≤ T := by
    rw [div_sub_div _ _ hdpos.ne' hD.ne', abs_div, abs_of_pos (mul_pos hdpos hD)]
    have h1 : |n * D - d * N| ≤ EN * D + N * ED := by
      have e : n * D - d * N = (n - N) * D - N * (d - D) := by ring
      rw [e]
      calc |(n - N) * D - N * (d - D)| ≤ |(n - N) * D| + |N * (d - D)| := abs_sub _ _
        _ = |n - N| * D + N * |d - D| := by
          rw [abs_mul, abs_mul, abs_of_pos hD, abs_of_nonneg hN]
        _ ≤ EN * D + N * ED :=
          add_le_add (mul_le_mul_of_nonneg_right hn hD.le) (mul_le_mul_of_nonneg_left hd hN)
    rw [hT, div_le_div_iff₀ (mul_pos hdpos hD) hDE]
    have e : (EN + N / D * ED) * (d * D) = (EN * D + N * ED) * d := by field_simp
    rw [e]
    calc |n * D - d * N| * (D - ED) ≤ (EN * D + N * ED) * (D - ED) :=
          mul_le_mul_of_nonneg_right h1 hDE.le
      _ ≤ (EN * D + N * ED) * d := mul_le_mul_of_nonneg_left hd0 (by positivity)
  have hnd : |n / d| ≤ N / D + T := by
    have := abs_sub_abs_le_abs_sub (n / d) (N / D)
    rw [abs_of_nonneg (div_nonneg hN hD.le)] at this; linarith
  have htri : |x - N / D| ≤ |x - n / d| + |n / d - N / D| := abs_sub_le x (n / d) (N / D)
  nlinarith [mul_le_mul_of_nonneg_left hnd hu]

/-- **A rounding of a value of at least `2η` is positive**: if `|y - x| ≤ u·|x| + η` with
`u ≤ 1/16`, `η > 0` and `x ≥ 2η`, then `y > 0`. -/
theorem pos_of_rounded (u η x y : ℝ) (hu : u ≤ 1 / 16) (hη : 0 < η) (hx : 2 * η ≤ x)
    (h : |y - x| ≤ u * |x| + η) : 0 < y := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_pos hx0] at h
  have := (abs_le.mp h).1
  nlinarith

end conjure_dsp_lib.analog

end
