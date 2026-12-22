module

public import ConjureDSPLib.Limiter.BoundF32
public import ConjureDSPLib.Limiter.SpecF32

/-!
# The limiter in f32: no clipping, up to rounding

Write `T` for the threshold, `N` for the look-ahead and `u = 2^-24`. This file proves:

1. `process_f32_no_clipping`: **every computed output is at most `T·(1 + 20·(N + 1)·u)` in size**,
   for `β` from `beta_f32`, under the ranges stated there. `process_f32_abs_le` is the bound for
   any `β` below 1 and inputs of any finite size, with every term written out. The computed output
   can be above `T` itself, by rounding; in exact arithmetic it cannot (`out_real_abs_le`,
   `Exact.lean`).
2. `betaPow_f32_ge`: the computed `β` is not below `(1 - a)^(N+1)` by more than
   `(3N + 2)·u + N·2^-150`.
3. `beta_f32_one`, `clipControl_f32_zero`: for `a = 1` the computed `β` is `+0`, and then the
   detector input is the size of the sample itself.
4. `levelStep_f32_nonneg`: the level stays at least 0 (or `+∞`).
5. `gainFor_f32_le_one`: the gain is between 0 and 1, so no output is larger than the sample it
   comes from.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.limiter

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open complex (one_f32 zero_f32 one_isFinite_f32 zero_isFinite_f32 real_f32_one real_f32_zero)

/-! ## The computed `β` -/

/-- **The computed `β`**, for a finite `a` with `0 ≤ a ≤ 1`: finite, between 0 and 1, and not below
`(1 - a)^(n+1)` by more than `(3n + 2)·u + n·η`. -/
theorem betaPow_f32_ge {a : Float32} (ha : a.isFinite = true) (ha0 : 0 ≤ real_f32 a)
    (ha1 : real_f32 a ≤ 1) (n : ℕ) :
    (betaPow_f32 a n).isFinite = true ∧ 0 ≤ real_f32 (betaPow_f32 a n) ∧
      real_f32 (betaPow_f32 a n) ≤ 1 ∧
      (1 - real_f32 a) ^ (n + 1) - ((3 * n + 2) * unitRoundoff_f32 + n * underflowErr_f32) ≤
        real_f32 (betaPow_f32 a n) := by
  have hu0 := unitRoundoff_f32_nonneg
  have hη := underflowErr_f32_nonneg
  obtain ⟨hmf, hm0, hm1, hm, -, -⟩ := one_sub_f32 ha ha0 ha1
  have hq0 : 0 ≤ 1 - real_f32 a := by linarith
  have hm' : 1 - real_f32 a - 2 * unitRoundoff_f32 ≤ real_f32 (one_f32 - a) := by nlinarith
  induction n with
  | zero =>
    refine ⟨hmf, hm0, hm1, ?_⟩
    simp only [betaPow_f32, pow_one, Nat.cast_zero, mul_zero, zero_mul, zero_add,
      add_zero]
    exact hm'
  | succ n ih =>
    obtain ⟨hf, h0, h1, hb⟩ := ih
    obtain ⟨hcf, hc0, hcx⟩ := mul_le_f32 hf h0 h1 hmf hm0
    refine ⟨hcf, hc0, hcx.trans hm1, ?_⟩
    have h := beta_step (n + 1) hq0 (by linarith) h1 h0 hm1 hu0 (by positivity) hb hm'
      (mul_ge_f32 hf hmf h0 hm0 hcf).1
    refine le_trans (le_of_eq ?_) h
    push_cast
    ring

/-- `1 - 1 = +0` and `+0 * +0 = +0` in binary32. -/
private theorem zero_consts_f32 : one_f32 - one_f32 = zero_f32 ∧
    zero_f32 * zero_f32 = zero_f32 := by
  decide

/-- **With `a = 1` the computed `β` is `+0`**, for every look-ahead. -/
theorem beta_f32_one (lookahead : Std.Usize) : beta_f32 one_f32 lookahead = ok zero_f32 := by
  rw [beta_f32_eq]
  have h : ∀ n, betaPow_f32 one_f32 n = zero_f32 := by
    intro n
    induction n with
    | zero => exact zero_consts_f32.1
    | succ n ih => rw [betaPow_f32, ih, zero_consts_f32.1, zero_consts_f32.2]
  rw [h]

/-- **With `β = +0` there is no clipping control**: for a finite size `ax ≥ 0` and a finite level
`e ≥ 0`, the detector input is `ax` itself. -/
theorem clipControl_f32_zero {ax e : Float32} (hax : ax.isFinite = true) (hax0 : 0 ≤ real_f32 ax)
    (he : e.isFinite = true) (he0 : 0 ≤ real_f32 e) : clipControl_f32 ax e zero_f32 = ax := by
  obtain ⟨hPf, hP0, -⟩ := mul_le_f32 zero_isFinite_f32 real_f32_zero.ge
    (by rw [real_f32_zero]; exact zero_le_one) he he0
  have hP : real_f32 (zero_f32 * e) = 0 := by
    rw [real_mul_f32 _ _ zero_isFinite_f32 he hPf, real_f32_zero, zero_mul, Model.roundAt_zero]
  obtain ⟨hRf, -, -⟩ := sub_ge_f32 hax hPf hP0 (by rw [hP]; exact hax0)
  have hR : real_f32 (ax - zero_f32 * e) = real_f32 ax := by
    rw [real_sub_f32 _ _ hax hPf hRf, hP, sub_zero, complex.roundAt_real_f32 ax hax]
  have hD : one_f32 - zero_f32 = one_f32 := by decide
  have hb : |real_f32 (ax - zero_f32 * e) / real_f32 one_f32| ≤ maxFinite_f32 := by
    rw [real_f32_one, div_one]; exact abs_real_le_maxFinite_f32 _ hRf
  have hQf : ((ax - zero_f32 * e) / one_f32).isFinite = true :=
    isFinite_div_f32 _ _ hRf one_isFinite_f32 (by rw [real_f32_one]; exact one_ne_zero) hb
  have hQ : real_f32 ((ax - zero_f32 * e) / one_f32) = real_f32 ax := by
    rw [real_div_f32 _ _ hRf one_isFinite_f32 hQf, hR, real_f32_one, div_one,
      complex.roundAt_real_f32 ax hax]
  unfold clipControl_f32
  rw [hD]
  apply ite_eq_right
  intro h
  have := (special.lt_iff_real_f32 _ _ hax hQf).mp h
  rw [hQ] at this
  exact lt_irrefl _ this

/-! ## The level and the gain -/

/-- **The level stays at least 0.** For finite coefficients between 0 and 1, a finite maximum
`xm ≥ 0` and a finite level `e ≥ 0`, the new level is `+∞` or finite with a value at least 0. -/
theorem levelStep_f32_nonneg {a ar xm e : Float32} (ha : a.isFinite = true) (ha0 : 0 ≤ real_f32 a)
    (ha1 : real_f32 a ≤ 1) (har : ar.isFinite = true) (har0 : 0 ≤ real_f32 ar)
    (har1 : real_f32 ar ≤ 1) (hxm : xm.isFinite = true) (hxm0 : 0 ≤ real_f32 xm)
    (he : e.isFinite = true) (he0 : 0 ≤ real_f32 e) : NonNeg_f32 (levelStep_f32 a ar xm e) := by
  have hk : (if xm < e then ar else a).isFinite = true ∧ 0 ≤ real_f32 (if xm < e then ar else a) ∧
      real_f32 (if xm < e then ar else a) ≤ 1 := by
    split_ifs
    · exact ⟨har, har0, har1⟩
    · exact ⟨ha, ha0, ha1⟩
  obtain ⟨hkf, hk0, hk1⟩ := hk
  obtain ⟨hKf, hK0, -⟩ := mul_le_f32 hkf hk0 hk1 hxm hxm0
  obtain ⟨hJf, hJ0, hJ1, -⟩ := one_sub_f32 hkf hk0 hk1
  obtain ⟨hGf, hG0, -⟩ := mul_le_f32 hJf hJ0 hJ1 he he0
  exact add_nonNeg_f32 (Or.inr ⟨hKf, hK0⟩) (Or.inr ⟨hGf, hG0⟩)

/-- **The gain is between 0 and 1** for a threshold that is `+∞` or at least 0 and a level that is
`+∞` or at least 0; and it never makes a finite sample larger. -/
theorem gainFor_f32_le_one {T e : Float32} (hT : NonNeg_f32 T) (he : NonNeg_f32 e) :
    (gainFor_f32 T e).isFinite = true ∧ 0 ≤ real_f32 (gainFor_f32 T e) ∧
      real_f32 (gainFor_f32 T e) ≤ 1 ∧
      ∀ x : Float32, x.isFinite = true → (x * gainFor_f32 T e).isFinite = true ∧
        |real_f32 (x * gainFor_f32 T e)| ≤ |real_f32 x| := by
  have h : (gainFor_f32 T e).isFinite = true ∧ 0 ≤ real_f32 (gainFor_f32 T e) ∧
      real_f32 (gainFor_f32 T e) ≤ 1 := by
    rcases hT with hT | ⟨hT, hT0⟩
    · rw [gainFor_f32_inf hT, real_f32_one]
      exact ⟨one_isFinite_f32, zero_le_one, le_rfl⟩
    · obtain ⟨h1, h2, h3, -⟩ := gainFor_f32_range hT hT0 he
      exact ⟨h1, h2, h3⟩
  exact ⟨h.1, h.2.1, h.2.2, fun x hx => abs_mul_le_f32 hx h.1 h.2.1 h.2.2⟩

/-! ## No clipping -/

/-- The first `L` elements of a list of zeros are zeros. -/
private theorem zeros_take_f32 {l : List Float32} (L : ℕ)
    (h : ∀ v ∈ l, v.isFinite = true ∧ real_f32 v = 0) :
    ∀ v ∈ l.take L, v.isFinite = true ∧ real_f32 v = 0 :=
  fun v hv => h v (List.mem_of_mem_take hv)

/-- **The bound for the computed outputs.** Let `L = max 1 (min audio_buf.length c_buf.length)`
(the look-ahead `N` plus 1), let the settings satisfy `SettingsF32` with some `ρ`, let the level be
finite and at least 0 and both buffers all zeros (either sign), and let every input sample be finite
and at most `M` in size. Then `process_f32` never fails, and every output `y` is finite with
`(1 - ((4L + 7)·u + ρ))·|y| ≤ T + (3L + 4 + 2M)·η`. Nothing is assumed about overflow. -/
theorem process_f32_abs_le (p : ParamsF32) (s : StateF32) (audio_buf c_buf audio : Slice Float32)
    {ρ M : ℝ} (hM : 0 ≤ M)
    (hs : SettingsF32 p.threshold p.a p.a_release p.beta
      (max 1 (min audio_buf.length c_buf.length)) ρ)
    (hef : s.e.isFinite = true) (he0 : 0 ≤ real_f32 s.e)
    (hA : ∀ v ∈ audio_buf.val, v.isFinite = true ∧ real_f32 v = 0)
    (hC : ∀ v ∈ c_buf.val, v.isFinite = true ∧ real_f32 v = 0)
    (hx : ∀ x ∈ audio.val, x.isFinite = true ∧ |real_f32 x| ≤ M) :
    process_f32 p s audio_buf c_buf audio ⦃ _ _ _ audio' =>
      ∀ y ∈ audio'.val, y.isFinite = true ∧
        (1 - ((4 * ((max 1 (min audio_buf.length c_buf.length) : ℕ) : ℝ) + 7) * unitRoundoff_f32 +
            ρ)) * |real_f32 y| ≤
          real_f32 p.threshold + (3 * ((max 1 (min audio_buf.length c_buf.length) : ℕ) : ℝ) + 4 +
            2 * M) * underflowErr_f32 ⦄ := by
  apply WP.spec_mono (process_f32_spec p s audio_buf c_buf audio)
  rintro ⟨s', A', C', a'⟩ ⟨h, -, -⟩
  simp only [WP.uncurry'_pair]
  rw [show a'.val = _ from congrArg Prod.fst h]
  rcases Nat.eq_zero_or_pos (min audio_buf.length c_buf.length) with h0 | h0
  · -- No storage: the same as one element of storage.
    rw [h0] at hs ⊢
    rw [runMem_f32_zero _ _ _ _ _ (mem_f32 s audio_buf c_buf)
      { e := s.e, position := 0, audio := [zero_f32], c := [zero_f32] } rfl rfl rfl]
    have hz : ∀ v ∈ [zero_f32].take 1, v.isFinite = true ∧ real_f32 v = 0 := by
      intro v hv
      rw [List.mem_singleton.mp hv]
      exact ⟨zero_isFinite_f32, real_f32_zero⟩
    exact runMem_f32_bound hs one_pos _ hx
      (InvF32.start hs one_pos hM hef he0 le_rfl le_rfl hz hz)
  · have hmax : max 1 (min audio_buf.length c_buf.length) = min audio_buf.length c_buf.length :=
      Nat.max_eq_right h0
    rw [hmax] at hs ⊢
    exact runMem_f32_bound hs h0 _ hx (InvF32.start hs h0 hM hef he0 (Nat.min_le_left _ _)
      (Nat.min_le_right _ _) (zeros_take_f32 _ hA) (zeros_take_f32 _ hC))

/-- **The settings of `beta_f32` satisfy the bound's conditions**, with `ρ = 6·(N + 1)·u`: for a
finite threshold at least 0, finite coefficients with `0 < a ≤ 1` and `0 ≤ aᵣ ≤ a`, `N + 1 ≤ 2^16`,
and a computed `β` of at most 1/2. -/
theorem settings_f32_of_beta {T a ar : Float32} {N : ℕ} (hT : T.isFinite = true)
    (hT0 : 0 ≤ real_f32 T) (ha : a.isFinite = true) (ha0 : 0 < real_f32 a) (ha1 : real_f32 a ≤ 1)
    (har : ar.isFinite = true) (har0 : 0 ≤ real_f32 ar) (hara : real_f32 ar ≤ real_f32 a)
    (hN : N + 1 ≤ 2 ^ 16) (hβ : real_f32 (betaPow_f32 a N) ≤ 1 / 2) :
    SettingsF32 T a ar (betaPow_f32 a N) (N + 1)
      (6 * ((N + 1 : ℕ) : ℝ) * unitRoundoff_f32) := by
  have hu0 := unitRoundoff_f32_nonneg
  obtain ⟨hf, h0, -, hge⟩ := betaPow_f32_ge ha ha0.le ha1 N
  have hN' : ((N + 1 : ℕ) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hN
  have hNη : (N : ℝ) * underflowErr_f32 ≤ unitRoundoff_f32 := by
    have h1 : (N : ℝ) ≤ 2 ^ (16 : ℤ) := by push_cast at hN'; norm_num at hN' ⊢; linarith
    calc (N : ℝ) * underflowErr_f32 ≤ 2 ^ (16 : ℤ) * underflowErr_f32 :=
          mul_le_mul_of_nonneg_right h1 underflowErr_f32_nonneg
      _ ≤ unitRoundoff_f32 := by
          rw [underflowErr_f32_eq, unitRoundoff_f32_eq, ← zpow_add₀ (by norm_num)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  refine ⟨hT, hT0, ha, ha0, ha1, har, har0, hara, hf, h0, by linarith, ?_, by positivity, ?_, ?_⟩
  · intro h1
    -- `a = 1`: every product has the factor `1 - a = 0`.
    obtain ⟨hmf, hm0, hm1, -, hm, -⟩ := one_sub_f32 ha ha0.le ha1
    rw [h1, sub_self, zero_mul] at hm
    cases N with
    | zero => exact le_antisymm hm hm0
    | succ n =>
      obtain ⟨hbf, hb0, hb1, -⟩ := betaPow_f32_ge ha ha0.le ha1 n
      exact le_antisymm ((mul_le_f32 hbf hb0 hb1 hmf hm0).2.2.trans hm) h0
  · have h1 : unitRoundoff_f32 ≤ 2 ^ (-24 : ℤ) := by
      exact unitRoundoff_f32_eq.trans_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    calc 6 * ((N + 1 : ℕ) : ℝ) * unitRoundoff_f32 ≤ 6 * 2 ^ 16 * 2 ^ (-24 : ℤ) := by gcongr
      _ ≤ 1 := by norm_num
  · push_cast at hge ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hu0]

/-- **No clipping, for the computed outputs.** Let `N` be the look-ahead, so that
`min audio_buf.length c_buf.length = N + 1`, and let `N + 1 ≤ 2^16`. Let the threshold `T` be finite
with `T ≥ 2^-60`; `0 < a ≤ 1`; `0 ≤ aᵣ ≤ a`; and `β` be what `beta_f32 a N` returns, with a value of
at most 1/2 (an overshoot of at most 2). Start from a finite level at least 0, any position and
buffers of zeros (either sign), and let every input sample be finite and at most `2^64` in size.
Then `process_f32` never fails, and every output sample is finite and at most
`T·(1 + 20·(N + 1)·u)` in size, `u = 2^-24`. -/
theorem process_f32_no_clipping (p : ParamsF32) (s : StateF32)
    (audio_buf c_buf audio : Slice Float32) (lookahead : Std.Usize)
    (hL : min audio_buf.length c_buf.length = lookahead.val + 1)
    (hN : lookahead.val + 1 ≤ 2 ^ 16)
    (hT : p.threshold.isFinite = true) (hT0 : 2 ^ (-60 : ℤ) ≤ real_f32 p.threshold)
    (ha : p.a.isFinite = true) (ha0 : 0 < real_f32 p.a) (ha1 : real_f32 p.a ≤ 1)
    (har : p.a_release.isFinite = true) (har0 : 0 ≤ real_f32 p.a_release)
    (hara : real_f32 p.a_release ≤ real_f32 p.a)
    (hβ : beta_f32 p.a lookahead = ok p.beta) (hβ1 : real_f32 p.beta ≤ 1 / 2)
    (hef : s.e.isFinite = true) (he0 : 0 ≤ real_f32 s.e)
    (hA : ∀ v ∈ audio_buf.val, v.isFinite = true ∧ real_f32 v = 0)
    (hC : ∀ v ∈ c_buf.val, v.isFinite = true ∧ real_f32 v = 0)
    (hx : ∀ x ∈ audio.val, x.isFinite = true ∧ |real_f32 x| ≤ 2 ^ (64 : ℤ)) :
    process_f32 p s audio_buf c_buf audio ⦃ _ _ _ audio' =>
      ∀ y ∈ audio'.val, y.isFinite = true ∧
        |real_f32 y| ≤ real_f32 p.threshold *
          (1 + 20 * ((lookahead.val + 1 : ℕ) : ℝ) * unitRoundoff_f32) ⦄ := by
  have hu0 := unitRoundoff_f32_nonneg
  have hη := underflowErr_f32_nonneg
  have hTn : 0 ≤ real_f32 p.threshold := le_trans (by positivity) hT0
  rw [beta_f32_eq] at hβ
  have hβ' : betaPow_f32 p.a lookahead.val = p.beta := by simpa using hβ
  have hs := settings_f32_of_beta hT hTn ha ha0 ha1 har har0 hara hN (by rw [hβ']; exact hβ1)
  rw [hβ'] at hs
  have hmax : max 1 (min audio_buf.length c_buf.length) = lookahead.val + 1 := by omega
  have h := process_f32_abs_le p s audio_buf c_buf audio (M := 2 ^ (64 : ℤ)) (by positivity)
    (by rw [hmax]; exact hs) hef he0 hA hC hx
  rw [hmax] at h
  apply WP.spec_mono h
  rintro ⟨s', A', C', a'⟩ h
  simp only [WP.uncurry'_pair] at h ⊢
  intro y hy
  obtain ⟨hyf, hyb⟩ := h y hy
  refine ⟨hyf, ?_⟩
  have hN' : ((lookahead.val + 1 : ℕ) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hN
  have hu1 : unitRoundoff_f32 ≤ 2 ^ (-24 : ℤ) := by
    exact unitRoundoff_f32_eq.trans_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  refine short_bound hTn hu0 (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)) ?_ ?_ hyb
  · calc ((lookahead.val + 1 : ℕ) : ℝ) * unitRoundoff_f32 ≤ 2 ^ 16 * 2 ^ (-24 : ℤ) := by gcongr
      _ = 1 / 256 := by norm_num
  · -- The underflow term is at most `T·u`.
    have h1 : 3 * ((lookahead.val + 1 : ℕ) : ℝ) + 4 + 2 * 2 ^ (64 : ℤ) ≤ 2 ^ (66 : ℤ) := by
      refine le_trans (by gcongr : _ ≤ 3 * (2 : ℝ) ^ 16 + 4 + 2 * 2 ^ (64 : ℤ)) ?_
      norm_num
    calc _ ≤ 2 ^ (66 : ℤ) * underflowErr_f32 := mul_le_mul_of_nonneg_right h1 hη
      _ ≤ 2 ^ (-60 : ℤ) * unitRoundoff_f32 := by
          rw [underflowErr_f32_eq, unitRoundoff_f32_eq, ← zpow_add₀ (by norm_num),
            ← zpow_add₀ (by norm_num)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hT0 hu0

end conjure_dsp_lib.limiter

end
