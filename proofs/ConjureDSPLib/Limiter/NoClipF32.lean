module

public import ConjureDSPLib.Limiter.BoundF32
public import ConjureDSPLib.Limiter.NoClipF64
public import ConjureDSPLib.Limiter.SpecF32

/-!
# The limiter on f32 audio: no clipping, and a state that stays finite

Write `T` for the threshold and `N` for the look-ahead. This file proves:

1. `process_f32_no_clipping`: **every computed output is at most `T` in size, exactly**, for
   samples that are not NaN, a finite `T ≥ 0`, and any other settings and any state.
   `process_f32_no_clipping_each` is the same for each output on its own: only the sample it comes
   from must not be NaN.
2. `process_f32_state_finite`: **the state stays finite**, for any settings and any samples,
   infinite ones and NaN included.
3. `process_f32_level_ge`: with `β` from `beta_f64` and the ranges stated there, the binary64 level
   has reached every sample when it comes out, up to the factor `1 + 20·(N + 1)·2^-53` and an
   underflow term. The gain is computed from that level rounded to binary32
   (`narrowLevel_f32_ge`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.limiter

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open complex (zero_f32 zero_f64)

/-! ## No clipping -/

/-- An output of `process_f32` is `limitOut_f32` of some level and a sample of the audio buffer or
the input, or of `+0`. -/
private theorem out_mem_f32 (T : Float32) (a ar β : Float) (L : ℕ) (m : MemoryF32)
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
theorem process_f32_no_clipping (p : ParamsF32) (s : StateF64)
    (audio_buf : Slice Float32) (c_buf : Slice Float)
    (audio : Slice Float32) (hT : p.threshold.isFinite = true)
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

/-- **No clipping next to NaN.** Let `L = min audio_buf.length c_buf.length ≥ 1` and
`H = (audio_buf.take L).rotate position ++ audio`. For a finite threshold `T ≥ 0`, any other
settings and any memory and input: output sample `j` is finite and at most `T` in size whenever
`H[j + 1]`, the sample it comes from, is not NaN, and also at most `|H[j + 1]|` in size when that is
finite. -/
theorem process_f32_no_clipping_each (p : ParamsF32) (s : StateF64)
    (audio_buf : Slice Float32) (c_buf : Slice Float)
    (audio : Slice Float32) (hL : 0 < min audio_buf.length c_buf.length)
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
theorem process_f32_state_finite (p : ParamsF32) (s : StateF64)
    (audio_buf : Slice Float32) (c_buf : Slice Float)
    (audio : Slice Float32) (he : s.e.isFinite = true)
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

set_option exponentiation.threshold 1000 in
/-- **The level reaches every sample in time.** Let `N` be the look-ahead, so that
`min audio_buf.length c_buf.length = N + 1`, and let `N + 1 ≤ 2^16`. Let `0 < a ≤ 1`, `0 ≤ aᵣ ≤ a`,
and `β` be what `beta_f64 a N` returns, with a value of at most 1/2 (an overshoot of at most 2).
Start from a finite level at least 0, any position and buffers of zeros (either sign), and let every
input sample be finite. After a block of more than `N` samples, the last output comes from the input
sample `x` that is `N` before the last one, and the level `e` is finite with
`|x| ≤ (e + 6·(N + 1)·2^-1075)·(1 + 20·(N + 1)·u)`, `u = 2^-53`. Every sample of a longer block ends
such a block (`process_f32_append`). -/
theorem process_f32_level_ge (p : ParamsF32) (s : StateF64)
    (audio_buf : Slice Float32) (c_buf : Slice Float) (audio : Slice Float32)
    (lookahead : Std.Usize)
    (hL : min audio_buf.length c_buf.length = lookahead.val + 1)
    (hN : lookahead.val + 1 ≤ 2 ^ 16)
    (ha : p.a.isFinite = true) (ha0 : 0 < real_f64 p.a) (ha1 : real_f64 p.a ≤ 1)
    (har : p.a_release.isFinite = true) (har0 : 0 ≤ real_f64 p.a_release)
    (hara : real_f64 p.a_release ≤ real_f64 p.a)
    (hβ : beta_f64 p.a lookahead = ok p.beta) (hβ1 : real_f64 p.beta ≤ 1 / 2)
    (hef : s.e.isFinite = true) (he0 : 0 ≤ real_f64 s.e)
    (hA : ∀ v ∈ audio_buf.val, v.isFinite = true ∧ real_f32 v = 0)
    (hC : ∀ v ∈ c_buf.val, v.isFinite = true ∧ real_f64 v = 0)
    (hx : ∀ x ∈ audio.val, x.isFinite = true) (hn : lookahead.val < audio.length) :
    process_f32 p s audio_buf c_buf audio ⦃ s' _ _ _ =>
      s'.e.isFinite = true ∧
        |real_f32 (audio.val.getD (audio.length - 1 - lookahead.val) zero_f32)| ≤
          (real_f64 s'.e + 6 * ((lookahead.val + 1 : ℕ) : ℝ) * underflowErr_f64) *
            (1 + 20 * ((lookahead.val + 1 : ℕ) : ℝ) * unitRoundoff_f64) ⦄ := by
  -- The binary64 limiter on the same buffers and samples, converted.
  have hl : ∀ l : Slice Float32, (l.val.map Float32.castToFloat).length ≤ Std.Usize.max := fun l =>
      by
    rw [List.length_map]; exact l.property
  let A : Slice Float := Slice.from _ (hl audio_buf)
  let X : Slice Float := Slice.from _ (hl audio)
  have hAv : A.val = audio_buf.val.map Float32.castToFloat := Slice.from_val _ _
  have hXv : X.val = audio.val.map Float32.castToFloat := Slice.from_val _ _
  have hAl : A.length = audio_buf.length := by simp only [Slice.length, hAv, List.length_map]
  have hXl : X.length = audio.length := by simp only [Slice.length, hXv, List.length_map]
  have hq : maxFinite_f32 ≤ maxFinite_f64 / 4 := by
    rw [maxFinite_f32_eq, maxFinite_f64_eq]
    calc ((2 : ℝ) ^ 24 - 1) * 2 ^ 104 ≤ (2 ^ 53 - 1) * 2 ^ 104 := by norm_num
      _ ≤ (2 ^ 53 - 1) * (2 ^ 971 / 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [le_div_iff₀ (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num) (by norm_num)
      _ = _ := by ring
  let p' : ParamsF64 :=
    { threshold := zero_f64, a := p.a, a_release := p.a_release, beta := p.beta }
  obtain ⟨⟨s₁, A₁, C₁, x₁⟩, h₁, hge⟩ := delay.exists_ok_of_spec
    (process_f64_level_ge p' s A c_buf X lookahead (by rw [hAl]; exact hL) hN ha ha0 ha1 har har0
      hara hβ hβ1 hef he0
      (by
        intro v hv
        rw [hAv] at hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        obtain ⟨hf, hr⟩ := castToFloat_real w (hA w hw).1
        exact ⟨hf, hr.trans (hA w hw).2⟩)
      hC
      (by
        intro v hv
        rw [hXv] at hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        obtain ⟨hf, hr⟩ := castToFloat_real w (hx w hw)
        exact ⟨hf, by rw [hr]; exact (abs_real_le_maxFinite_f32 w (hx w hw)).trans hq⟩)
      (by rw [hXl]; exact hn))
  obtain ⟨⟨s₂, A₂, C₂, x₂⟩, h₂, hrun, -, -⟩ :=
    delay.exists_ok_of_spec (process_f64_spec p' s A c_buf X)
  rw [h₁] at h₂
  simp only [ok.injEq, Prod.mk.injEq] at h₂
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h₂
  apply WP.spec_mono (process_f32_spec p s audio_buf c_buf audio)
  rintro ⟨s', A', C', a'⟩ ⟨h, -, -⟩
  simp only [WP.uncurry'_pair] at hge ⊢
  -- The two levels are the same.
  have hw := runMem_f32_widen p.threshold zero_f64 p.a p.a_release p.beta
    (min audio_buf.length c_buf.length) (mem_f32 s audio_buf c_buf) audio.val
  have hm : (mem_f32 s audio_buf c_buf).widen = mem_f64 s A c_buf := by
    simp only [MemoryF32.widen, mem_f32, mem_f64, hAv]
  rw [← h, hm, ← hXv, ← hAl, ← hrun] at hw
  have he : s'.e = s₁.e := congrArg MemoryF64.e hw
  -- The sample is the converted one.
  have hj : audio.length - 1 - lookahead.val < audio.val.length := by
    have : audio.val.length = audio.length := rfl
    omega
  have hs : X.val.getD (X.length - 1 - lookahead.val) zero_f64 =
      Float32.castToFloat (audio.val.getD (audio.length - 1 - lookahead.val) zero_f32) := by
    rw [hXl, hXv, ← castToFloat_zero, List.getD_map]
  rw [hs, (castToFloat_real _ (by
    rw [List.getD_eq_getElem _ _ hj]; exact hx _ (List.getElem_mem hj))).2, ← he] at hge
  exact hge

end conjure_dsp_lib.limiter

end
