module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The limiter: the no-clipping argument, on real numbers

The argument of P. Hämäläinen (DAFx-02, §3.2, eqs. 8–14), with room for a rounding error in every
operation. `Exact.lean` uses it with no error, `BoundF64.lean` and `BoundF32.lean` with the
errors of binary64 and binary32.

A sample of size `X` enters with the detector input `C`, and stays in the max filter for the next
`N + 1` updates of the level `e`. `guard a r h C e i` is a lower bound of what `e` can be after
`i` more of those updates, when each update may lose a factor `r ≤ 1` and an amount `h ≥ 0`.
This file proves:

1. `guard_step`: an update does not lower the guard, counted from the state after it.
2. `level_ge`: choosing a smaller coefficient while the level falls does not lower the new level.
3. `clip_control_ge`, `clip_control_rounded_ge`, `level_rounded_ge`: what the clipping control
   and an update of the level give at least, exactly and with rounding errors.
4. `guard_push`: the clipping control makes the guard at least the size of the sample, less the
   errors.
5. `out_bound`: a level at least as large as the sample gives an output of at most the
   threshold, plus the errors.
6. `beta_step`, `short_bound`: the rounding error of `(1 - a)^(N+1)`, one product at a time, and the
   short form of the bound.
-/

@[expose] public section

namespace conjure_dsp_lib.limiter

/-- A lower bound of the level after `i` more updates with a detector input of at least `C`, from
the level `e`, when each update may lose a factor `r` and an amount `h`. -/
noncomputable def guard (a r h C e : ℝ) (i : ℕ) : ℝ :=
  r ^ i * ((1 - (1 - a) ^ i) * C + (1 - a) ^ i * e) - i * h

/-- With no updates left, the guard is the level itself. -/
theorem guard_zero (a r h C e : ℝ) : guard a r h C e 0 = e := by simp [guard]

/-- **One update.** If the new level `e'` is at least `r·(a·C + (1 - a)·e) - h`, the guard with
one update fewer left, from `e'`, is at least the guard from `e`. -/
theorem guard_step {a r h C e e' : ℝ} (i : ℕ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hh : 0 ≤ h) (hC : 0 ≤ C)
    (he' : r * (a * C + (1 - a) * e) - h ≤ e') :
    guard a r h C e (i + 1) ≤ guard a r h C e' i := by
  unfold guard
  have hq0 : 0 ≤ 1 - a := by linarith
  have hq1 : 1 - a ≤ 1 := by linarith
  have hqi0 : 0 ≤ (1 - a) ^ i := pow_nonneg hq0 i
  have hqi1 : (1 - a) ^ i ≤ 1 := pow_le_one₀ hq0 hq1
  have hri0 : 0 ≤ r ^ i := pow_nonneg hr0 i
  have hri1 : r ^ i ≤ 1 := pow_le_one₀ hr0 hr1
  have h1 : r ^ i * (1 - a) ^ i * (r * (a * C + (1 - a) * e) - h) ≤
      r ^ i * (1 - a) ^ i * e' := mul_le_mul_of_nonneg_left he' (mul_nonneg hri0 hqi0)
  have h2 : r ^ i * (1 - a) ^ i * h ≤ h :=
    mul_le_of_le_one_left hh ((mul_le_of_le_one_left hqi0 hri1).trans hqi1)
  have h3 : 0 ≤ r ^ i * ((1 - (1 - a) ^ i) * C) * (1 - r) :=
    mul_nonneg (mul_nonneg hri0 (mul_nonneg (by linarith) hC)) (by linarith)
  rw [pow_succ, pow_succ]
  push_cast
  nlinarith [h1, h2, h3]

/-- **The release.** With `0 ≤ k ≤ a`, moving the level `e` toward a smaller input `m` with the
coefficient `k` leaves it at least as high as with `a`. -/
theorem level_ge {a k m e : ℝ} (hka : k ≤ a) (hm : m ≤ e) :
    a * m + (1 - a) * e ≤ k * m + (1 - k) * e := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hka) (sub_nonneg.mpr hm)]

/-- **The clipping control, exact.** With `β < 1`, a detector input `C` at least `X` and at least
`(X - β·e)/(1 - β)` satisfies `(1 - β)·C + β·e ≥ X`. -/
theorem clip_control_ge {X e β C : ℝ} (hβ1 : β < 1) (h2 : (X - β * e) / (1 - β) ≤ C) :
    X ≤ (1 - β) * C + β * e := by
  rw [div_le_iff₀ (by linarith)] at h2
  linarith

/-- **The clipping control, rounded.** `P`, `R`, `D` and `Q` are the computed `β·e`, `X - P`,
`1 - β` and `R/D`, each within a factor `1 ± u` and an amount `η` of the exact value (`D` within a
factor `1 + 2u` above). A detector input `C ≥ Q` then satisfies
`(1 - β)·C + β·e ≥ (1 - 4u)·X - 3η`. -/
theorem clip_control_rounded_ge {X e β C P R D Q u η : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (he : 0 ≤ e) (hX : 0 ≤ X) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 16) (hη : 0 ≤ η)
    (hP : P ≤ β * e * (1 + u) + η) (hR0 : 0 ≤ R) (hR : (X - P) * (1 - u) - η ≤ R) (hD0 : 0 < D)
    (hD : D ≤ (1 - β) * (1 + 2 * u)) (hQ : R / D * (1 - u) - η ≤ Q) (hC : Q ≤ C) :
    (1 - 4 * u) * X - 3 * η ≤ (1 - β) * C + β * e := by
  have h1 : 0 < 1 - β := by linarith
  have hbe : 0 ≤ β * e := mul_nonneg hβ0 he
  -- `(1 - β)·(R/D) ≥ R·(1 - 2u)`.
  have h2 : R * (1 - 2 * u) ≤ (1 - β) * (R / D) := by
    rw [mul_div_assoc', le_div_iff₀ hD0]
    have h3 : R * (1 - 2 * u) * D ≤ R * (1 - 2 * u) * ((1 - β) * (1 + 2 * u)) :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg hR0 (by linarith))
    nlinarith [mul_nonneg (mul_nonneg hR0 h1.le) (mul_nonneg hu0 hu0)]
  have h4 : (1 - β) * (R / D * (1 - u) - η) ≤ (1 - β) * C :=
    mul_le_mul_of_nonneg_left (hQ.trans hC) h1.le
  have h5 : R * (1 - 2 * u) * (1 - u) ≤ (1 - β) * (R / D) * (1 - u) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  have h6 : (1 - β) * η ≤ η := mul_le_of_le_one_left hη (by linarith)
  have h7 : R * (1 - 3 * u) ≤ R * (1 - 2 * u) * (1 - u) := by
    nlinarith [mul_nonneg hR0 (mul_nonneg hu0 hu0)]
  have h8 : ((X - P) * (1 - u) - η) * (1 - 3 * u) ≤ R * (1 - 3 * u) :=
    mul_le_mul_of_nonneg_right hR (by linarith)
  have h9 : (1 - u) * (1 - 3 * u) * P ≤ (1 - u) * (1 - 3 * u) * (β * e * (1 + u) + η) :=
    mul_le_mul_of_nonneg_left hP (mul_nonneg (by linarith) (by linarith))
  have h10 : (1 - u) * (1 - 3 * u) * (β * e * (1 + u)) ≤ β * e := by
    have : (1 - u) * (1 - 3 * u) * (1 + u) ≤ 1 := by
      nlinarith [mul_nonneg hu0 hu0, mul_nonneg hu0 (mul_nonneg hu0 hu0)]
    nlinarith [mul_le_mul_of_nonneg_left this hbe]
  have h11 : (1 - u) * (1 - 3 * u) * η ≤ η :=
    mul_le_of_le_one_left hη (by nlinarith [mul_nonneg hu0 hu0])
  have h12 : (1 - 4 * u) * X ≤ (1 - u) * (1 - 3 * u) * X :=
    mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hu0 hu0]) hX
  have h13 : (1 - 3 * u) * η ≤ η := mul_le_of_le_one_left hη (by linarith)
  nlinarith

/-- **The detector, rounded.** `K`, `J`, `G` and `S` are the computed `k·m`, `1 - k`, `J·e` and
`K + G`, each at least the exact value less a factor `u` (`2u` for `J`) and an amount `η`. Then
`S ≥ (1 - 4u)·(k·m + (1 - k)·e) - 3η`. -/
theorem level_rounded_ge {k m e K J G S u η : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hm : 0 ≤ m)
    (he : 0 ≤ e) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 16) (hη : 0 ≤ η) (hK : k * m * (1 - u) - η ≤ K)
    (hJ : (1 - k) * (1 - 2 * u) ≤ J) (hG : J * e * (1 - u) - η ≤ G)
    (hS : (K + G) * (1 - u) - η ≤ S) :
    (1 - 4 * u) * (k * m + (1 - k) * e) - 3 * η ≤ S := by
  have hkm : 0 ≤ k * m := mul_nonneg hk0 hm
  have hje : 0 ≤ (1 - k) * e := mul_nonneg (by linarith) he
  have h1 : (1 - k) * (1 - 2 * u) * e * (1 - u) ≤ J * e * (1 - u) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ he) (by linarith)
  have h2 : (k * m * (1 - u) + (1 - k) * (1 - 2 * u) * e * (1 - u) - 2 * η) * (1 - u) ≤
      (K + G) * (1 - u) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 : k * m * (1 - 4 * u) ≤ k * m * (1 - u) * (1 - u) := by
    nlinarith [mul_nonneg hkm hu0, mul_nonneg hkm (mul_nonneg hu0 hu0)]
  have h4 : (1 - k) * e * (1 - 4 * u) ≤ (1 - k) * (1 - 2 * u) * e * (1 - u) * (1 - u) := by
    have : 1 - 4 * u ≤ (1 - 2 * u) * (1 - u) * (1 - u) := by
      nlinarith [mul_nonneg hu0 hu0, mul_nonneg (mul_nonneg hu0 hu0) (by linarith : 0 ≤ 1 - u)]
    nlinarith [mul_le_mul_of_nonneg_left this hje]
  nlinarith [mul_nonneg hη hu0]

/-- **Using a slightly different `β`.** If `(1 - β)·C + β·e ≥ Z` for the `β` used, with
`0 ≤ e` and `e ≤ C`, and the exact power `B ≤ 1` is above `β` by at most `ρ·(1 - β)`, then
`(1 - B)·C + B·e ≥ (1 - ρ)·Z`. -/
theorem mix_ge {Z e C β B ρ : ℝ} (hβ0 : 0 ≤ β) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (he : 0 ≤ e)
    (heC : e ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hB : B - β ≤ ρ * (1 - β))
    (hZ : Z ≤ (1 - β) * C + β * e) : (1 - ρ) * Z ≤ (1 - B) * C + B * e := by
  have hC : 0 ≤ C := he.trans heC
  have hL : 0 ≤ (1 - B) * C + B * e :=
    add_nonneg (mul_nonneg (by linarith) hC) (mul_nonneg hB0 he)
  have hS : (1 - ρ) * Z ≤ (1 - ρ) * ((1 - β) * C + β * e) :=
    mul_le_mul_of_nonneg_left hZ (by linarith)
  refine hS.trans ?_
  rcases le_total B β with h | h
  · have h1 : 0 ≤ (β - B) * (C - e) := mul_nonneg (by linarith) (by linarith)
    have h2 : (1 - β) * C + β * e ≤ (1 - B) * C + B * e := by nlinarith
    rcases le_total 0 ((1 - β) * C + β * e) with h0 | h0
    · nlinarith
    · nlinarith
  · have h1 : (1 - ρ) * (1 - β) * C ≤ (1 - B) * C :=
      mul_le_mul_of_nonneg_right (by linarith) hC
    have h2 : (1 - ρ) * (β * e) ≤ B * e := by
      nlinarith [mul_nonneg hρ0 (mul_nonneg hβ0 he), mul_le_mul_of_nonneg_right h he]
    linarith

/-- **A sample enters.** If `(1 - B)·C + B·e ≥ (1 - ρ)·((1 - s)·X - t)` for `B = (1 - a)^n`, then
the guard with `n` updates left, each losing the factor `1 - v` and the amount `h`, is at least
`(1 - (n·v + s + ρ))·X - (t + n·h)`. -/
theorem guard_push {a v h C e X ρ s t : ℝ} (n : ℕ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hC : 0 ≤ C)
    (he : 0 ≤ e) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hX : 0 ≤ X) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t)
    (hZ : (1 - ρ) * ((1 - s) * X - t) ≤ (1 - (1 - a) ^ n) * C + (1 - a) ^ n * e) :
    (1 - (n * v + s + ρ)) * X - (t + n * h) ≤ guard a (1 - v) h C e n := by
  unfold guard
  have hq0 : 0 ≤ 1 - a := by linarith
  have hB0 : 0 ≤ (1 - a) ^ n := pow_nonneg hq0 n
  have hB1 : (1 - a) ^ n ≤ 1 := pow_le_one₀ hq0 (by linarith)
  set L := (1 - (1 - a) ^ n) * C + (1 - a) ^ n * e with hLdef
  have hL : 0 ≤ L := add_nonneg (mul_nonneg (by linarith) hC) (mul_nonneg hB0 he)
  have hbern : 1 - (n : ℝ) * v ≤ (1 - v) ^ n := by
    have := one_add_mul_le_pow (a := -v) (by linarith) n
    calc 1 - (n : ℝ) * v = 1 + n * (-v) := by ring
      _ ≤ (1 + -v) ^ n := this
      _ = (1 - v) ^ n := by ring
  have hnv : 0 ≤ (n : ℝ) * v := mul_nonneg (Nat.cast_nonneg n) hv0
  have hp0 : 0 ≤ (1 - v) ^ n := pow_nonneg (by linarith) n
  have hp1 : (1 - v) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  -- `(1 - ρ)·(1 - s)·X - t ≤ L`.
  have h1 : (1 - ρ) * (1 - s) * X - t ≤ L := by nlinarith [mul_nonneg hρ0 ht]
  have hW : 0 ≤ (1 - ρ) * (1 - s) * X :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hX
  have hW1 : (1 - ρ - s) * X ≤ (1 - ρ) * (1 - s) * X :=
    mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hρ0 hs0]) hX
  have hW2 : (1 - ρ) * (1 - s) * X ≤ X := by
    apply mul_le_of_le_one_left hX
    nlinarith
  have h2 : (1 - v) ^ n * ((1 - ρ) * (1 - s) * X) - t ≤ (1 - v) ^ n * L := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hp0]
  have h3 : (1 - (n : ℝ) * v) * ((1 - ρ) * (1 - s) * X) ≤
      (1 - v) ^ n * ((1 - ρ) * (1 - s) * X) := mul_le_mul_of_nonneg_right hbern hW
  have h4 : (n : ℝ) * v * ((1 - ρ) * (1 - s) * X) ≤ n * v * X :=
    mul_le_mul_of_nonneg_left hW2 hnv
  linarith

/-- **The output, exact.** A level `e ≥ X` and the gain `T/e` above the threshold `T`, 1
elsewhere, give an output of at most `T`. -/
theorem out_le {X e T : ℝ} (hT : 0 ≤ T) (hXe : X ≤ e) :
    X * (if T < e then T / e else 1) ≤ T := by
  split_ifs with h
  · have he : 0 < e := hT.trans_lt h
    rw [mul_div_assoc', div_le_iff₀ he]
    nlinarith
  · linarith

/-- **The output, rounded.** If the level is `e ≥ (1 - κ)·X - D`, the gain is `g ≤ 1`, with
`g ≤ (T/e)·(1 + u) + η` above the threshold, and the output `y` is at most `X` and at most
`X·g·(1 + u) + η`, then `(1 - (κ + 3u))·y ≤ T + D + (2X + 1)·η`. -/
theorem out_bound {X e T g y κ D u η : ℝ} (hT : 0 ≤ T) (hX : 0 ≤ X) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hD : 0 ≤ D) (hu : 0 ≤ u) (hu1 : u ≤ 1) (hη : 0 ≤ η) (hy0 : 0 ≤ y)
    (hXe : (1 - κ) * X - D ≤ e) (hyX : y ≤ X) (hy : y ≤ X * g * (1 + u) + η)
    (hg : T < e → g ≤ T / e * (1 + u) + η) :
    (1 - (κ + 3 * u)) * y ≤ T + D + (2 * X + 1) * η := by
  have hXη : 0 ≤ (2 * X + 1) * η := by positivity
  rcases le_or_gt e T with h | h
  · have h1 : (1 - κ) * y ≤ (1 - κ) * X := mul_le_mul_of_nonneg_left hyX (by linarith)
    nlinarith [mul_nonneg hu hy0]
  · have he : 0 < e := hT.trans_lt h
    have hte : 0 ≤ T / e := div_nonneg hT he.le
    have hte1 : T / e ≤ 1 := (div_le_one he).mpr h.le
    have h1 : y ≤ X * (T / e) * (1 + u) ^ 2 + (2 * X + 1) * η := by
      have h2 : X * g * (1 + u) ≤ X * (T / e * (1 + u) + η) * (1 + u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hg h) hX) (by linarith)
      have h3 : X * η * (1 + u) ≤ X * η * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hX hη)
      nlinarith
    -- `(1 - κ)·X·(T/e) ≤ T + D`.
    have h2 : (1 - κ) * (X * (T / e)) ≤ T + D := by
      have h3 : (1 - κ) * X * (T / e) ≤ (e + D) * (T / e) :=
        mul_le_mul_of_nonneg_right (by linarith) hte
      have h4 : e * (T / e) = T := by field_simp
      nlinarith [mul_le_of_le_one_right hD hte1]
    rcases le_or_gt (1 - (κ + 3 * u)) 0 with h0 | h0
    · nlinarith [mul_nonneg (neg_nonneg.mpr h0) hy0]
    · set P := X * (T / e) with hP
      have hP0 : 0 ≤ P := mul_nonneg hX hte
      have h5 : (1 - (κ + 3 * u)) * (1 + u) ^ 2 ≤ 1 - κ := by
        nlinarith [mul_nonneg hκ hu, mul_nonneg hu hu, mul_nonneg hκ (mul_nonneg hu hu),
          mul_nonneg hu (mul_nonneg hu hu), mul_nonneg hu (sub_nonneg.mpr hu1)]
      have h6 : (1 - (κ + 3 * u)) * y ≤
          (1 - (κ + 3 * u)) * (P * (1 + u) ^ 2 + (2 * X + 1) * η) :=
        mul_le_mul_of_nonneg_left h1 h0.le
      have h7 : (1 - (κ + 3 * u)) * ((2 * X + 1) * η) ≤ (2 * X + 1) * η :=
        mul_le_of_le_one_left hXη (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right h5 hP0]

/-- **One more factor in the computed `β`.** If `b` is at least `q^n` less `D`, the computed `1 - a`
is at least `q - 2u`, and the product is rounded, the new product is at least `q^(n+1)` less
`D + 3u + η`. -/
theorem beta_step {q b m c D u η : ℝ} (n : ℕ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hb1 : b ≤ 1)
    (hb0 : 0 ≤ b) (hm1 : m ≤ 1) (hu0 : 0 ≤ u) (hD : 0 ≤ D)
    (hb : q ^ n - D ≤ b) (hm : q - 2 * u ≤ m) (hc : b * m * (1 - u) - η ≤ c) :
    q ^ (n + 1) - (D + 3 * u + η) ≤ c := by
  have h1 : b * m ≤ 1 := (mul_le_of_le_one_right hb0 hm1).trans hb1
  have h2 : b * (q - 2 * u) ≤ b * m := mul_le_mul_of_nonneg_left hm hb0
  have h3 : (q ^ n - D) * q ≤ b * q := mul_le_mul_of_nonneg_right hb hq0
  have h4 : D * q ≤ D := mul_le_of_le_one_right hD hq1
  have h5 : b * (2 * u) ≤ 2 * u := mul_le_of_le_one_left (by linarith) hb1
  have h6 : b * m * u ≤ u := mul_le_of_le_one_left hu0 h1
  rw [pow_succ]
  nlinarith

/-- **The bound in its short form.** With `κ = (4L + 7)·u + 6L·u`, `L·u ≤ 1/256` and an amount
`t ≤ T·u`, `(1 - κ)·y ≤ T + t` gives `y ≤ T·(1 + 20·L·u)`. -/
theorem short_bound {T y L u t : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u) (hL : 1 ≤ L)
    (hLu : L * u ≤ 1 / 256) (ht : t ≤ T * u)
    (h : (1 - ((4 * L + 7) * u + 6 * L * u)) * y ≤ T + t) : y ≤ T * (1 + 20 * L * u) := by
  have hw : u ≤ L * u := le_mul_of_one_le_left hu hL
  set w := L * u with hwdef
  have hκ : (4 * L + 7) * u + 6 * L * u ≤ 17 * w := by nlinarith
  have hw0 : 0 ≤ w := hu.trans hw
  by_contra hy
  rw [not_le] at hy
  have h1 : 0 < y := lt_of_le_of_lt (mul_nonneg hT (by nlinarith)) hy
  have h2 : (1 - 17 * w) * y ≤ T * (1 + w) := by
    nlinarith [mul_le_mul_of_nonneg_right hκ h1.le, mul_le_mul_of_nonneg_left hw hT]
  have h3 : (1 - 17 * w) * (T * (1 + 20 * w)) < (1 - 17 * w) * y :=
    mul_lt_mul_of_pos_left (by rw [hwdef]; linarith [hy]) (by linarith)
  nlinarith [mul_nonneg hT (mul_nonneg hw0 (by linarith : 0 ≤ 2 - 340 * w))]

end conjure_dsp_lib.limiter

end
