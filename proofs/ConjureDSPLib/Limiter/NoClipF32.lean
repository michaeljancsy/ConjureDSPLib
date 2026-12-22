module

public import ConjureDSPLib.Limiter.BoundF32
public import ConjureDSPLib.Limiter.SpecF32

/-!
# The limiter in f32: no clipping, and a state that stays finite

Write `T` for the threshold, `N` for the look-ahead and `u = 2^-24`. This file proves:

1. `process_f32_no_clipping`: **every computed output is at most `T` in size, exactly**, for
   samples that are not NaN, a finite `T ≥ 0`, and any other settings and any state.
   `process_f32_no_clipping_each` is the same for each output on its own: only the sample it comes
   from must not be NaN.
2. `process_f32_state_finite`: **the state stays finite**, for any settings and any samples,
   infinite ones and NaN included.
3. `process_f32_level_ge`: with `β` from `beta_f32` and the ranges stated there, the level has
   reached every sample when it comes out, up to the factor `1 + 20·(N + 1)·u` and an underflow
   term. So the smooth level sets the gain, not the sample's own size, but for rounding.
4. `betaPow_f32_ge`: the computed `β` is not below `(1 - a)^(N+1)` by more than
   `(3N + 2)·u + N·2^-150`.
5. `beta_f32_one`, `clipControl_f32_zero`: for `a = 1` the computed `β` is `+0`, and then the
   detector input is the size of the sample itself.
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
  rw [hD, compressor.finiteOr_f32_of_finite _ _ hQf]
  apply ite_eq_right
  intro h
  have := (special.lt_iff_real_f32 _ _ hax hQf).mp h
  rw [hQ] at this
  exact lt_irrefl _ this

/-! ## No clipping -/

/-- An output of `process_f32` is `limitOut_f32` of some level and a sample of the audio buffer or
the input, or of `+0`. -/
private theorem out_mem_f32 (T a ar β : Float32) (L : ℕ) (m : MemoryF32)
    (hl : L ≤ m.audio.length) (xs : List Float32) {y : Float32}
    (hy : y ∈ (runMem_f32 T a ar β L m xs).1) :
    ∃ e x, y = limitOut_f32 T e x ∧ (x = zero_f32 ∨ x ∈ m.audio ∨ x ∈ xs) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  have hj' : j < xs.length := by rwa [runMem_f32_length] at hj
  have getD : ∀ (l : List Float32) (i : ℕ),
      l.getD i zero_f32 = zero_f32 ∨ l.getD i zero_f32 ∈ l := by
    intro l i
    rcases Nat.lt_or_ge i l.length with h | h
    · rw [List.getD_eq_getElem _ _ h]; exact Or.inr (List.getElem_mem h)
    · exact Or.inl (List.getD_eq_default _ _ h)
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h := runMem_f32_getElem_zero T a ar β m xs j hj'
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at h
    exact ⟨_, _, h, (getD xs j).imp id Or.inr⟩
  · have h := runMem_f32_getElem T a ar β hL m hl xs j hj'
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at h
    refine ⟨_, _, h, (getD _ _).imp id fun h1 => ?_⟩
    rcases List.mem_append.mp h1 with h2 | h2
    · exact Or.inl (List.mem_of_mem_take (List.mem_rotate.mp h2))
    · exact Or.inr h2

/-- **No clipping: every computed output is at most the threshold in size, exactly.** For a finite
threshold `T ≥ 0`, any other settings, any level, any position, any buffer of detector inputs, any
buffer lengths, and an audio buffer and input without NaN, `process_f32` never fails, and every
output sample is finite and at most `T` in size. The samples may be infinite; the other settings,
the level and the detector inputs may be infinite or NaN. -/
theorem process_f32_no_clipping (p : ParamsF32) (s : StateF32)
    (audio_buf c_buf audio : Slice Float32) (hT : p.threshold.isFinite = true)
    (hT0 : 0 ≤ real_f32 p.threshold) (hA : ∀ v ∈ audio_buf.val, v.isNaN = false)
    (hx : ∀ x ∈ audio.val, x.isNaN = false) :
    process_f32 p s audio_buf c_buf audio ⦃ _ _ _ audio' =>
      ∀ y ∈ audio'.val, y.isFinite = true ∧ |real_f32 y| ≤ real_f32 p.threshold ⦄ := by
  apply WP.spec_mono (process_f32_spec p s audio_buf c_buf audio)
  rintro ⟨s', A', C', a'⟩ ⟨h, -, -⟩
  simp only [WP.uncurry'_pair]
  intro y hy
  rw [show a'.val = _ from congrArg Prod.fst h] at hy
  obtain ⟨e, x, rfl, h1⟩ := out_mem_f32 _ _ _ _ _
    (mem_f32 s audio_buf c_buf) (Nat.min_le_left _ _) _ hy
  have hxn : x.isNaN = false := by
    rcases h1 with rfl | h1 | h1
    · decide
    · exact hA x h1
    · exact hx x h1
  exact limitOut_f32_abs_le_of_not_nan e hT hT0 hxn

/-- **No clipping next to NaN.** Let
`L = min audio_buf.length c_buf.length ≥ 1` and `H = (audio_buf.take L).rotate position ++ audio`.
For a finite threshold `T ≥ 0`, any other settings and any memory and input: output sample `j` is
finite and at most `T` in size whenever `H[j + 1]`, the sample it comes from, is not NaN, and also
at most `|H[j + 1]|` in size when that is finite. -/
theorem process_f32_no_clipping_each (p : ParamsF32) (s : StateF32)
    (audio_buf c_buf audio : Slice Float32) (hL : 0 < min audio_buf.length c_buf.length)
    (hT : p.threshold.isFinite = true) (hT0 : 0 ≤ real_f32 p.threshold) :
    process_f32 p s audio_buf c_buf audio ⦃ _ _ _ audio' =>
      ∀ j < audio.length, ∀ x,
        x = ((audio_buf.val.take (min audio_buf.length c_buf.length)).rotate s.position.val ++
          audio.val).getD (j + 1) zero_f32 → x.isNaN = false →
        ∃ y, audio'.val[j]? = some y ∧ y.isFinite = true ∧
          |real_f32 y| ≤ real_f32 p.threshold ∧
          (x.isFinite = true → |real_f32 y| ≤ |real_f32 x|) ⦄ := by
  apply WP.spec_mono (process_f32_history p s audio_buf c_buf audio hL)
  rintro ⟨s', A', C', a'⟩ ⟨-, h, -, -⟩
  simp only [WP.uncurry'_pair]
  intro j hj x hxd hx
  have h1 := h j hj
  rw [← hxd] at h1
  obtain ⟨h2, h3⟩ := limitOut_f32_abs_le_of_not_nan _ hT hT0 hx
  exact ⟨_, h1, h2, h3, fun hf => (limitOut_f32_abs_le _ hT hT0 hf).2.2.1⟩

/-! ## The state stays finite -/

/-- **The state stays finite.** From a finite level and a buffer of finite detector inputs, a block
of any samples, infinite ones and NaN included, leaves a finite level and a buffer of finite
detector inputs, for any settings, any position and any audio buffer. -/
theorem process_f32_state_finite (p : ParamsF32) (s : StateF32)
    (audio_buf c_buf audio : Slice Float32) (he : s.e.isFinite = true)
    (hC : ∀ v ∈ c_buf.val, v.isFinite = true) :
    process_f32 p s audio_buf c_buf audio ⦃ s' _ c_buf' _ =>
      s'.e.isFinite = true ∧ ∀ v ∈ c_buf'.val, v.isFinite = true ⦄ := by
  apply WP.spec_mono (process_f32_spec p s audio_buf c_buf audio)
  rintro ⟨s', A', C', a'⟩ ⟨h, -, -⟩
  simp only [WP.uncurry'_pair]
  have h1 := runMem_f32_finite p.threshold p.a p.a_release p.beta
    (min audio_buf.length c_buf.length) audio.val (mem_f32 s audio_buf c_buf) he hC
  rw [← h] at h1
  exact h1

/-! ## The level reaches every sample in time -/

/-- **The settings of `beta_f32` satisfy the bound's conditions**, with `ρ = 6·(N + 1)·u`: for
finite coefficients with `0 < a ≤ 1` and `0 ≤ aᵣ ≤ a`, `N + 1 ≤ 2^16`,
and a computed `β` of at most 1/2. -/
theorem settings_f32_of_beta {a ar : Float32} {N : ℕ} (ha : a.isFinite = true)
    (ha0 : 0 < real_f32 a) (ha1 : real_f32 a ≤ 1) (har : ar.isFinite = true)
    (har0 : 0 ≤ real_f32 ar) (hara : real_f32 ar ≤ real_f32 a)
    (hN : N + 1 ≤ 2 ^ 16) (hβ : real_f32 (betaPow_f32 a N) ≤ 1 / 2) :
    SettingsF32 a ar (betaPow_f32 a N) (N + 1)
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
  refine ⟨ha, ha0, ha1, har, har0, hara, hf, h0, by linarith, by positivity, ?_, ?_⟩
  · have h1 : unitRoundoff_f32 ≤ 2 ^ (-24 : ℤ) := by
      exact unitRoundoff_f32_eq.trans_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    calc 6 * ((N + 1 : ℕ) : ℝ) * unitRoundoff_f32 ≤ 6 * 2 ^ 16 * 2 ^ (-24 : ℤ) := by gcongr
      _ ≤ 1 := by norm_num
  · push_cast at hge ⊢
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hu0]

/-- **The level reaches every sample in time.** Let `N` be the look-ahead, so that
`min audio_buf.length c_buf.length = N + 1`, and let `N + 1 ≤ 2^16`. Let `0 < a ≤ 1`, `0 ≤ aᵣ ≤ a`,
and `β` be what `beta_f32 a N` returns, with a value of at most 1/2 (an overshoot of at most 2).
Start from a finite level at least 0, any position and buffers of zeros (either sign), and let every
input sample be finite and at most a quarter of the largest finite value in size. After a block of
more than `N` samples, the last output comes from the input sample `x` that is `N` before the last
one, and the level `e` is finite with `|x| ≤ (e + 6·(N + 1)·2^-150)·(1 + 20·(N + 1)·u)`,
`u = 2^-24`. Every sample of a longer block ends such a block (`process_f32_append`). -/
theorem process_f32_level_ge (p : ParamsF32) (s : StateF32)
    (audio_buf c_buf audio : Slice Float32) (lookahead : Std.Usize)
    (hL : min audio_buf.length c_buf.length = lookahead.val + 1)
    (hN : lookahead.val + 1 ≤ 2 ^ 16)
    (ha : p.a.isFinite = true) (ha0 : 0 < real_f32 p.a) (ha1 : real_f32 p.a ≤ 1)
    (har : p.a_release.isFinite = true) (har0 : 0 ≤ real_f32 p.a_release)
    (hara : real_f32 p.a_release ≤ real_f32 p.a)
    (hβ : beta_f32 p.a lookahead = ok p.beta) (hβ1 : real_f32 p.beta ≤ 1 / 2)
    (hef : s.e.isFinite = true) (he0 : 0 ≤ real_f32 s.e)
    (hA : ∀ v ∈ audio_buf.val, v.isFinite = true ∧ real_f32 v = 0)
    (hC : ∀ v ∈ c_buf.val, v.isFinite = true ∧ real_f32 v = 0)
    (hx : ∀ x ∈ audio.val, x.isFinite = true ∧ |real_f32 x| ≤ maxFinite_f32 / 4)
    (hn : lookahead.val < audio.length) :
    process_f32 p s audio_buf c_buf audio ⦃ s' _ _ _ =>
      s'.e.isFinite = true ∧
        |real_f32 (audio.val.getD (audio.length - 1 - lookahead.val) zero_f32)| ≤
          (real_f32 s'.e + 6 * ((lookahead.val + 1 : ℕ) : ℝ) * underflowErr_f32) *
            (1 + 20 * ((lookahead.val + 1 : ℕ) : ℝ) * unitRoundoff_f32) ⦄ := by
  have hu0 := unitRoundoff_f32_nonneg
  have hη := underflowErr_f32_nonneg
  rw [beta_f32_eq] at hβ
  have hβ' : betaPow_f32 p.a lookahead.val = p.beta := by simpa using hβ
  have hs := settings_f32_of_beta ha ha0 ha1 har har0 hara hN (by rw [hβ']; exact hβ1)
  rw [hβ'] at hs
  apply WP.spec_mono (process_f32_spec p s audio_buf c_buf audio)
  rintro ⟨s', A', C', a'⟩ ⟨h, -, -⟩
  simp only [WP.uncurry'_pair]
  rw [hL] at h
  have hl1 : lookahead.val + 1 ≤ audio_buf.val.length := by
    have : lookahead.val + 1 ≤ audio_buf.length := hL ▸ Nat.min_le_left _ _
    exact this
  have hl2 : lookahead.val + 1 ≤ c_buf.val.length := by
    have : lookahead.val + 1 ≤ c_buf.length := hL ▸ Nat.min_le_right _ _
    exact this
  have hmax : 0 ≤ maxFinite_f32 := zero_le_one.trans one_le_maxFinite_f32
  have hinv := (InvF32.start (m := mem_f32 s audio_buf c_buf) hs (Nat.succ_pos _) hef he0 hl1 hl2
    (fun v hv => hA v (List.mem_of_mem_take hv))
    (fun v hv => hC v (List.mem_of_mem_take hv))).run (T := p.threshold) hs (Nat.succ_pos _)
    audio.val fun x hx1 => ⟨(hx x hx1).1, (hx x hx1).2.trans (by nlinarith)⟩
  -- The sample that comes out last.
  have hpos : 0 < lookahead.val + 1 := Nat.succ_pos _
  have h3 := runMem_f32_audio p.threshold p.a p.a_release p.beta hpos
    (mem_f32 s audio_buf c_buf) hl1 audio.val
  have hlen : (runMem_f32 p.threshold p.a p.a_release p.beta (lookahead.val + 1)
      (mem_f32 s audio_buf c_buf) audio.val).2.audio.length = audio_buf.val.length := by
    have : ∀ (xs : List Float32) (m : MemoryF32), (runMem_f32 p.threshold p.a p.a_release p.beta
        (lookahead.val + 1) m xs).2.audio.length = m.audio.length := by
      intro xs
      induction xs with
      | nil => intro m; rfl
      | cons x xs ih => intro m; simp only [runMem_f32]; rw [ih, (stepMem_f32_length ..).1]
    exact this _ _
  rw [← h] at hinv h3 hlen
  simp only [mem_f32] at hinv h3 hlen
  have hge := hinv.level_ge hpos
  have hx0 : A'.val.getD (s'.position.val % (lookahead.val + 1)) zero_f32 =
      audio.val.getD (audio.length - 1 - lookahead.val) zero_f32 := by
    have hq : s'.position.val % (lookahead.val + 1) < lookahead.val + 1 := Nat.mod_lt _ hpos
    have h4 := congrArg (fun l => l[0]?) h3
    simp only [List.getElem?_drop] at h4
    have hal : audio.val.length = audio.length := rfl
    rw [List.getElem?_rotate (by rw [List.length_take]; omega), List.length_take,
      Nat.min_eq_left (by omega), Nat.zero_add, List.getElem?_take_of_lt hq,
      List.getElem?_append_right (by
        rw [List.length_rotate, List.length_take]; omega)] at h4
    rw [List.length_rotate, List.length_take, Nat.min_eq_left hl1] at h4
    rw [List.getD_eq_getElem?_getD, h4, List.getD_eq_getElem?_getD]
    congr 2
    omega
  simp only at hge
  rw [hx0] at hge
  refine ⟨hinv.e_finite, ?_⟩
  have hN' : ((lookahead.val + 1 : ℕ) : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hN
  have h1N : (1 : ℝ) ≤ ((lookahead.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hu1 : unitRoundoff_f32 ≤ 2 ^ (-24 : ℤ) := by
    exact unitRoundoff_f32_eq.trans_le (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  refine short_bound hinv.e_nonneg (mul_nonneg (by positivity) hη) hu0 h1N ?_ ?_
  · calc ((lookahead.val + 1 : ℕ) : ℝ) * unitRoundoff_f32 ≤ 2 ^ 16 * 2 ^ (-24 : ℤ) := by gcongr
      _ = 1 / 256 := by norm_num
  · rw [loss_f32] at hge
    refine le_trans (sub_le_sub_left ?_ _) hge
    exact mul_le_mul_of_nonneg_right (by linarith) hη

end conjure_dsp_lib.limiter

end
