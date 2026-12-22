module

public import ConjureDSPLib.Limiter.Basic

/-!
# The limiter in exact arithmetic

The limiter of P. Hämäläinen, "Smoothing of the Control Signal without Clipped Output in Digital
Peak Limiters" (DAFx-02), §3.2, on real numbers, with the release coefficient of
`src/limiter.rs`. With the input `x(0), x(1), …`, the look-ahead `N`, the coefficients `a` and
`aᵣ`, `β` and the threshold `T`:

* `level_real … n` is the detector's level after `n` samples: `e(n-1)`, with `level_real … 0 = 0`;
* `clip_real … n` is `c(n) = max(|x(n)|, (|x(n)| - β·e(n-1))/(1 - β))` (eq. 14);
* `window_real … n` is `xmax(n) = max[c(n-N), …, c(n)]`, with `c(m) = 0` for `m < 0`;
* `e(n) = k·xmax(n) + (1 - k)·e(n-1)` (eq. 7), with `k = aᵣ` if `xmax(n) < e(n-1)`, else `k = a`;
* `out_real … n` is `y(n) = x(n-N)·g(n)`, `g(n) = min(1, T/l(n))` (eq. 3), written `T/l(n)` for
  `l(n) > T` and 1 otherwise, with `x(m) = 0` for `m < 0` and `l(n) = max(e(n), |x(n-N)|)` where
  the paper has `e(n)`.

This file proves:

1. `out_real_abs_le`: **no output is above the threshold** in size, for every input, every `N`,
   `a`, `aᵣ` and `β`, and `T ≥ 0`. `abs_le_level_real` is the paper's `e(n+N) ≥ |x(n)|`
   (eqs. 8–12), for `0 < a ≤ 1`, `aᵣ ≤ a` and `β = (1 - a)^(N+1)`, and `out_real_eq_paper` says
   that `l(n)` is then `e(n)`: the outputs are the paper's.
2. `clip_real_le`, `level_real_le`: the overshoot (eq. 15): `c(n) ≤ |x(n)|/(1 - β)`, and the level
   is at most `M/(1 - β)` for inputs at most `M` in size. `clip_real_first`: it is reached at the
   first sample.
3. `coeff_real_overshoot`: the coefficient `a` of eq. 16, `1 - ((α - 1)/α)^(1/(N+1))`, has
   `0 < a < 1` and makes the largest overshoot `1/(1 - β)` equal to `α`, for `α > 1`.
4. `gain_real_eq_min`: the gain is `min(1, T/e)` for `e > 0`.
-/

@[expose] public section

namespace conjure_dsp_lib.limiter

/-- The clipping control (eq. 14): `max(X, (X - β·e)/(1 - β))` for a sample of size `X`. -/
noncomputable def clipControl_real (X e β : ℝ) : ℝ := max X ((X - β * e) / (1 - β))

/-- The detector (eq. 7), with the coefficient `ar` while the level falls and `a` otherwise. -/
noncomputable def levelStep_real (a ar xmax e : ℝ) : ℝ :=
  (if xmax < e then ar else a) * xmax + (1 - if xmax < e then ar else a) * e

/-- The gain: `T/e` for a level `e` above the threshold `T`, and 1 otherwise. -/
noncomputable def gain_real (T e : ℝ) : ℝ := if T < e then T / e else 1

/-- The level after `n` samples of `x`, starting from 0. -/
noncomputable def level_real (a ar β : ℝ) (N : ℕ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    levelStep_real a ar
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k =>
        if k ≤ n then clipControl_real |x (n - k)| (level_real a ar β N x (n - k)) β else 0)
      (level_real a ar β N x n)
termination_by n => n
decreasing_by all_goals omega

/-- `c(n)`: the detector input of sample `n`. -/
noncomputable def clip_real (a ar β : ℝ) (N : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  clipControl_real |x n| (level_real a ar β N x n) β

/-- `xmax(n)`: the largest of `c(n-N), …, c(n)`, with 0 for the samples before the start. -/
noncomputable def window_real (a ar β : ℝ) (N : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k =>
    if k ≤ n then clip_real a ar β N x (n - k) else 0

/-- `y(n)`: the input `N` samples earlier (0 before the start) times the gain for the larger of the
level and that input's size. -/
noncomputable def out_real (T a ar β : ℝ) (N : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if N ≤ n then x (n - N) else 0) *
    gain_real T (max (level_real a ar β N x (n + 1)) |if N ≤ n then x (n - N) else 0|)

variable {T a ar β : ℝ} {N : ℕ} {x : ℕ → ℝ}

/-- The detector starts at 0. -/
theorem level_real_zero : level_real a ar β N x 0 = 0 := by rw [level_real]

/-- `e(n) = k·xmax(n) + (1 - k)·e(n-1)` (eq. 7). -/
theorem level_real_succ (n : ℕ) :
    level_real a ar β N x (n + 1) =
      levelStep_real a ar (window_real a ar β N x n) (level_real a ar β N x n) := by
  rw [level_real]; rfl

/-- Every `c` of the last `N + 1` samples is at most `xmax`. -/
theorem clip_real_le_window (n k : ℕ) (hk : k ≤ N) :
    clip_real a ar β N x n ≤ window_real a ar β N x (n + k) := by
  have h := Finset.le_sup' (fun j => if j ≤ n + k then clip_real a ar β N x (n + k - j) else 0)
    (Finset.mem_range.mpr (by omega : k < N + 1))
  simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel] at h
  exact h

/-- `xmax` is at most `K` if every `c` is, and `0 ≤ K`. -/
theorem window_real_le {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (h : ∀ m ≤ n, clip_real a ar β N x m ≤ K) :
    window_real a ar β N x n ≤ K := by
  apply Finset.sup'_le
  intro k _
  split_ifs with hk
  · exact h _ (by omega)
  · exact hK

/-- `c(n) ≥ |x(n)|`. -/
theorem abs_le_clip_real (n : ℕ) : |x n| ≤ clip_real a ar β N x n := le_max_left _ _

/-- `xmax` is not negative. -/
theorem window_real_nonneg (n : ℕ) : 0 ≤ window_real a ar β N x n :=
  ((abs_nonneg _).trans (abs_le_clip_real n)).trans (clip_real_le_window n 0 (Nat.zero_le N))

/-- The coefficient in use is between 0 and `a`. -/
private theorem coeff_range (har0 : 0 ≤ ar) (har : ar ≤ a) (xmax e : ℝ) :
    0 ≤ (if xmax < e then ar else a) ∧ (if xmax < e then ar else a) ≤ a := by
  split_ifs
  · exact ⟨har0, har⟩
  · exact ⟨har0.trans har, le_rfl⟩

/-- The level is never negative. -/
theorem level_real_nonneg (ha1 : a ≤ 1) (har0 : 0 ≤ ar) (har : ar ≤ a) (n : ℕ) :
    0 ≤ level_real a ar β N x n := by
  induction n with
  | zero => rw [level_real_zero]
  | succ n ih =>
    rw [level_real_succ, levelStep_real]
    obtain ⟨h0, h1⟩ := coeff_range har0 har (window_real a ar β N x n) (level_real a ar β N x n)
    exact add_nonneg (mul_nonneg h0 (window_real_nonneg n)) (mul_nonneg (by linarith) ih)

/-- One update gives at least `a·C + (1 - a)·e` when `xmax ≥ C`. -/
theorem le_levelStep_real {C xmax e : ℝ} (ha0 : 0 ≤ a) (har : ar ≤ a) (hC : C ≤ xmax) :
    a * C + (1 - a) * e ≤ levelStep_real a ar xmax e := by
  have h1 : a * C ≤ a * xmax := mul_le_mul_of_nonneg_left hC ha0
  unfold levelStep_real
  split_ifs with h
  · linarith [level_ge har h.le]
  · linarith

/-- **The level reaches every sample in time** (the paper's eqs. 8–12): with
`β = (1 - a)^(N+1)`, the level after sample `n + N` is at least `|x(n)|`. -/
theorem abs_le_level_real (ha0 : 0 < a) (ha1 : a ≤ 1) (har : ar ≤ a)
    (hβ : β = (1 - a) ^ (N + 1)) (n : ℕ) : |x n| ≤ level_real a ar β N x (n + N + 1) := by
  have hβ1 : β < 1 := by
    rw [hβ]; exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
  have hC : 0 ≤ clip_real a ar β N x n := (abs_nonneg _).trans (abs_le_clip_real n)
  have key : ∀ j ≤ N + 1, |x n| ≤
      guard a 1 0 (clip_real a ar β N x n) (level_real a ar β N x (n + j)) (N + 1 - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h : |x n| ≤ (1 - β) * clip_real a ar β N x n + β * level_real a ar β N x n :=
        clip_control_ge hβ1 (le_max_right _ _)
      simp only [guard, one_pow, one_mul, mul_zero, sub_zero, ← hβ, Nat.add_zero, Nat.sub_zero]
      exact h
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      rw [show N + 1 - j = N + 1 - (j + 1) + 1 by omega]
      refine guard_step _ ha0.le ha1 zero_le_one le_rfl le_rfl hC ?_
      rw [one_mul, sub_zero, ← Nat.add_assoc, level_real_succ]
      exact le_levelStep_real ha0.le har (clip_real_le_window n j (by omega))
  have h := key (N + 1) le_rfl
  rwa [Nat.sub_self, guard_zero] at h

/-- **No clipping, in exact arithmetic.** For every input `x`, every look-ahead `N`, all
coefficients `a`, `aᵣ` and `β` and every threshold `T ≥ 0`, starting from the level 0 and silence,
every output is at most `T` in size. -/
theorem out_real_abs_le (hT : 0 ≤ T) (n : ℕ) : |out_real T a ar β N x n| ≤ T := by
  unfold out_real
  generalize (if N ≤ n then x (n - N) else 0) = z
  have hg : 0 ≤ gain_real T (max (level_real a ar β N x (n + 1)) |z|) := by
    unfold gain_real
    split_ifs with h
    · exact div_nonneg hT (hT.trans h.le)
    · exact zero_le_one
  rw [abs_mul, abs_of_nonneg hg]
  exact out_le hT (le_max_right _ _)

/-- **The outputs are the paper's.** For `0 < a ≤ 1`, `0 ≤ aᵣ ≤ a` and `β = (1 - a)^(N+1)`, the level
has reached every sample when it comes out, so the output is `x(n-N)·g(n)` with the gain for the
level `e(n)` alone. -/
theorem out_real_eq_paper (ha0 : 0 < a) (ha1 : a ≤ 1) (har0 : 0 ≤ ar) (har : ar ≤ a)
    (hβ : β = (1 - a) ^ (N + 1)) (n : ℕ) :
    out_real T a ar β N x n =
      (if N ≤ n then x (n - N) else 0) * gain_real T (level_real a ar β N x (n + 1)) := by
  unfold out_real
  rw [max_eq_left]
  split_ifs with hn
  · have he := abs_le_level_real (x := x) ha0 ha1 har hβ (n - N)
    rwa [Nat.sub_add_cancel hn] at he
  · rw [abs_zero]; exact level_real_nonneg ha1 har0 har _

/-- **The overshoot** (eq. 15): `c(n) ≤ |x(n)|/(1 - β)`, for `0 ≤ β < 1` and a level that is not
negative. -/
theorem clipControl_real_le {X e : ℝ} (hX : 0 ≤ X) (he : 0 ≤ e) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    clipControl_real X e β ≤ X / (1 - β) := by
  have h : 0 < 1 - β := by linarith
  refine max_le ?_ ?_
  · rw [le_div_iff₀ h]; nlinarith
  · have := mul_nonneg hβ0 he
    gcongr
    linarith

/-- **The overshoot** (eq. 15), for the limiter: `c(n) ≤ |x(n)|/(1 - β)`. -/
theorem clip_real_le (ha1 : a ≤ 1) (har0 : 0 ≤ ar) (har : ar ≤ a) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (n : ℕ) : clip_real a ar β N x n ≤ |x n| / (1 - β) :=
  clipControl_real_le (abs_nonneg _) (level_real_nonneg ha1 har0 har n) hβ0 hβ1

/-- **The overshoot is reached** at the first sample, where the level is 0:
`c(0) = |x(0)|/(1 - β)`. -/
theorem clip_real_first (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    clip_real a ar β N x 0 = |x 0| / (1 - β) := by
  have h : 0 < 1 - β := by linarith
  rw [clip_real, level_real_zero, clipControl_real, mul_zero, sub_zero, max_eq_right]
  rw [le_div_iff₀ h]
  nlinarith [abs_nonneg (x 0)]

/-- For inputs at most `M` in size, the level is at most `M/(1 - β)`. -/
theorem level_real_le {M : ℝ} (ha1 : a ≤ 1) (har0 : 0 ≤ ar) (har : ar ≤ a) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hM : ∀ n, |x n| ≤ M) (n : ℕ) : level_real a ar β N x n ≤ M / (1 - β) := by
  have h : 0 < 1 - β := by linarith
  have hM0 : 0 ≤ M / (1 - β) := div_nonneg ((abs_nonneg _).trans (hM 0)) h.le
  induction n with
  | zero => rwa [level_real_zero]
  | succ n ih =>
    have hw : window_real a ar β N x n ≤ M / (1 - β) :=
      window_real_le hM0 n fun m _ => (clip_real_le ha1 har0 har hβ0 hβ1 m).trans (by
        gcongr; exact hM m)
    rw [level_real_succ, levelStep_real]
    obtain ⟨h0, h1⟩ := coeff_range har0 har (window_real a ar β N x n) (level_real a ar β N x n)
    nlinarith [mul_le_mul_of_nonneg_left hw h0, mul_le_mul_of_nonneg_left ih (by linarith :
      0 ≤ 1 - if window_real a ar β N x n < level_real a ar β N x n then ar else a)]

/-- The coefficient of eq. 16 for a largest overshoot of `α`: `1 - ((α - 1)/α)^(1/(N+1))`. -/
noncomputable def coeff_real (N : ℕ) (α : ℝ) : ℝ := 1 - ((α - 1) / α) ^ (1 / ((N : ℝ) + 1))

/-- **Eq. 16 gives the overshoot asked for.** For `α > 1`, `a = coeff_real N α` has `0 < a < 1`,
and with `β = (1 - a)^(N+1)` the largest overshoot `1/(1 - β)` is `α`. -/
theorem coeff_real_overshoot (N : ℕ) {α : ℝ} (hα : 1 < α) :
    0 < coeff_real N α ∧ coeff_real N α < 1 ∧
      1 / (1 - (1 - coeff_real N α) ^ (N + 1)) = α := by
  have hα0 : 0 < α := by linarith
  have hq0 : 0 < (α - 1) / α := div_pos (by linarith) hα0
  have hq1 : (α - 1) / α < 1 := by rw [div_lt_one hα0]; linarith
  have hN : 0 < 1 / ((N : ℝ) + 1) := by positivity
  have hp0 : 0 < ((α - 1) / α) ^ (1 / ((N : ℝ) + 1)) := Real.rpow_pos_of_pos hq0 _
  have hp1 : ((α - 1) / α) ^ (1 / ((N : ℝ) + 1)) < 1 := Real.rpow_lt_one hq0.le hq1 hN
  refine ⟨by unfold coeff_real; linarith, by unfold coeff_real; linarith, ?_⟩
  have h : (1 - coeff_real N α) ^ (N + 1) = (α - 1) / α := by
    unfold coeff_real
    rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    push_cast
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  rw [h]
  field_simp
  ring

/-- For a level `e > 0`, the gain is `min(1, T/e)` (eq. 3). -/
theorem gain_real_eq_min (T : ℝ) {e : ℝ} (he : 0 < e) : gain_real T e = min 1 (T / e) := by
  unfold gain_real
  split_ifs with h
  · rw [min_eq_right ((div_le_one he).mpr h.le)]
  · rw [min_eq_left ((one_le_div he).mpr (not_lt.mp h))]

end conjure_dsp_lib.limiter

end
