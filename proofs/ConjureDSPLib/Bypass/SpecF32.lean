module

public import ConjureDSPLib.Crossfade.SpecF32
public import ConjureDSPLib.Delay.SpecF32
public import ConjureDSPLib.Bypass.Basic

/-!
# Bypass in f32: what the translated Rust does

About `set_bypassed_f32` and `process_f32` from `src/bypass.rs`, as Aeneas translated them. Write
`n = min dry.length wet.length` for the number of samples processed. This file proves:

1. `set_bypassed_f32_spec`, `set_bypassed_f32_headingTo`: `set_bypassed_f32` never fails, is
   `linear_smoother.set_target_f32` on the fade with the target 1 (bypassed) or 0 (processed),
   and leaves the fade heading for that target.
2. `process_f32_spec`: `process_f32` never fails and gives `ProcessedBlock_f32`:
   `delay.process_f32` on the first `n` samples of `dry`, then the crossfade of `state.curve` from
   `wet` to the delayed dry signal, written to `wet`. `process_f32_ok`: it never fails.
3. `process_f32_delay`: the first `n` samples of `dry` become `delayed`, the rest are unchanged,
   and the buffer has taken in those `n` samples.
4. `process_f32_ends`, `process_f32_at_rest`: where the fade position is exactly 1 the output is
   the delayed dry signal, whatever `wet` holds; where it is 0 or `-0` the output is `wet`.
5. `process_f32_lands`, `set_bypassed_process_f32_lands`: a toggle completes.
6. `process_f32_append`: two blocks one after the other are one block of both.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.linear_smoother (StateF32 valueAfter_f32 set_target_f32)
open conjure_dsp_lib.crossfade (linMix_f32 eqpMix_f32 MixedBlock_f32 HeadingTo_f32)

namespace conjure_dsp_lib.bypass

/-! ## Toggling -/

/-- The fade position `set_bypassed_f32` heads for: 1 when bypassed, 0 when processed. -/
def fadeTarget_f32 (bypassed : Bool) : Float32 := if bypassed then 1 else 0

/-- **Toggling** never fails: it is `linear_smoother.set_target_f32` on the fade, with the target
`fadeTarget_f32 bypassed`, and keeps the curve and the dry position. -/
theorem set_bypassed_f32_spec (state : BypassStateF32) (bypassed : Bool)
    (fade_samples : Std.Usize) :
    set_bypassed_f32 state bypassed fade_samples ⦃ s =>
      set_target_f32 state.fade (fadeTarget_f32 bypassed) fade_samples = ok s.fade ∧
      s.curve = state.curve ∧ s.dry_position = state.dry_position ⦄ := by
  obtain ⟨sf, hsf, -⟩ := delay.exists_ok_of_spec
    (crossfade.set_target_f32_headingTo state.fade (fadeTarget_f32 bypassed) fade_samples)
  unfold set_bypassed_f32
  rw [crossfade.ofBits_one_f32, crossfade.ofBits_zero_f32, delay.ite_ok]
  simp only [bind_ok]
  rw [show (if bypassed = true then (1 : Float32) else 0) = fadeTarget_f32 bypassed from rfl, hsf]
  simp

/-- After toggling, the fade is heading for its target, with `remaining = fade_samples`. -/
theorem set_bypassed_f32_headingTo (state : BypassStateF32) (bypassed : Bool)
    (fade_samples : Std.Usize) :
    set_bypassed_f32 state bypassed fade_samples ⦃ s =>
      HeadingTo_f32 s.fade (fadeTarget_f32 bypassed) ∧
      s.fade.remaining.val = fade_samples.val ∧
      s.curve = state.curve ∧ s.dry_position = state.dry_position ⦄ := by
  apply WP.spec_mono (set_bypassed_f32_spec state bypassed fade_samples)
  rintro s ⟨h, hc, hp⟩
  have := crossfade.set_target_f32_headingTo state.fade (fadeTarget_f32 bypassed) fade_samples
  rw [h] at this
  simp only [WP.spec_ok] at this
  exact ⟨this.1, this.2, hc, hp⟩

/-! ## The mix -/

/-- One sample of the mix from the processed sample `w` to the delayed dry sample `d` at the fade
position `f`: `crossfade.linMix_f32` or `crossfade.eqpMix_f32`. -/
def curveMix_f32 : Curve → Float32 → Float32 → Float32 → Float32
  | .Linear => linMix_f32
  | .EqualPower => eqpMix_f32

/-- At position 0 the mix is the processed sample. -/
theorem curveMix_f32_zero (c : Curve) (w d : Float32) : curveMix_f32 c 0 w d = w := by
  cases c
  · exact crossfade.linMix_f32_zero w d
  · exact crossfade.eqpMix_f32_zero w d

/-- At position `-0` the mix is the processed sample. -/
theorem curveMix_f32_negZero (c : Curve) (w d : Float32) : curveMix_f32 c (-0) w d = w := by
  cases c
  · exact crossfade.linMix_f32_negZero w d
  · exact crossfade.eqpMix_f32_negZero w d

/-- At position 1 the mix is the delayed dry sample. -/
theorem curveMix_f32_one (c : Curve) (w d : Float32) : curveMix_f32 c 1 w d = d := by
  cases c
  · exact crossfade.linMix_f32_one w d
  · exact crossfade.eqpMix_f32_one w d

/-- The linear mix of a block is `crossfade.block_f32`, whose second slice is the one written, with
the two samples in the other order. -/
theorem mix_linear_f32_eq_block : mix_linear_f32 =
    crossfade.block_f32 (fun f d w => crossfade.linear_step_f32 f w d) := rfl

/-- The equal-power mix of a block is `crossfade.block_f32`, in the same way. -/
theorem mix_equal_power_f32_eq_block : mix_equal_power_f32 =
    crossfade.block_f32 (fun f d w => crossfade.equal_power_step_f32 f w d) := rfl

/-- The linear mix of a block never fails and gives `crossfade.MixedBlock_f32`. -/
theorem mix_linear_f32_spec (fade : StateF32) (d w : Slice Float32) :
    mix_linear_f32 fade d w ⦃ fun r =>
      MixedBlock_f32 (fun f d w => curveMix_f32 .Linear f w d) fade d w r ⦄ :=
  crossfade.block_f32_spec _ _ (fun f d w => crossfade.linear_step_f32_eq f w d) fade d w

/-- The equal-power mix of a block never fails and gives `crossfade.MixedBlock_f32`. -/
theorem mix_equal_power_f32_spec (fade : StateF32) (d w : Slice Float32) :
    mix_equal_power_f32 fade d w ⦃ fun r =>
      MixedBlock_f32 (fun f d w => curveMix_f32 .EqualPower f w d) fade d w r ⦄ :=
  crossfade.block_f32_spec _ _ (fun f d w => crossfade.equal_power_step_f32_eq f w d) fade d w

/-! ## A block -/

/-- What `process_f32` gives, as `r = (state, buffer, dry, wet)`, with
`n = min dry.length wet.length`:
- `delay.process_f32`, run on the first `n` samples of `dry`, gives the new buffer, the new
  position and the first `n` samples of the new `dry`, whose other samples are unchanged;
- the new `wet` and the new fade are the crossfade of `state.curve` from `wet` to the new `dry`
  over `n` samples (`crossfade.MixedBlock_f32`: for `j < n`, output sample `j` is `curveMix_f32` of
  `wet[j]` and the new `dry[j]` at the position `valueAfter_f32 state.fade (j + 1)`, and the other
  samples of `wet` are unchanged);
- the curve is unchanged. -/
structure ProcessedBlock_f32 (state : BypassStateF32) (buffer : Slice Float32)
    (latency : Std.Usize) (dry wet : Slice Float32)
    (r : BypassStateF32 × Slice Float32 × Slice Float32 × Slice Float32) : Prop where
  delay_eq : ∃ x y : Slice Float32, x.val = dry.val.take (min dry.length wet.length) ∧
    delay.process_f32 buffer state.dry_position latency x = ok (r.2.1, r.1.dry_position, y) ∧
    r.2.2.1.val = y.val ++ dry.val.drop (min dry.length wet.length)
  mixed : MixedBlock_f32 (fun f d w => curveMix_f32 state.curve f w d) state.fade r.2.2.1 wet
    (r.1.fade, r.2.2.2)
  curve_eq : r.1.curve = state.curve

/-- The delay keeps the number of samples, for any buffer. -/
theorem delay_length_f32 {buffer buffer' x y : Slice Float32}
    {position latency position' : Std.Usize}
    (h : delay.process_f32 buffer position latency x = ok (buffer', position', y)) :
    y.val.length = x.val.length := by
  rcases Nat.eq_zero_or_pos buffer.length with hL | hL
  · rw [delay.process_f32_empty_buffer _ _ _ _ hL] at h
    simp only [ok.injEq, Prod.mk.injEq] at h
    rw [h.2.2]
  · have := delay.process_f32_spec buffer position latency x hL
    rw [h] at this
    simp only [WP.spec_ok, WP.uncurry'_pair] at this
    exact this.1

/-- **A block** never fails (given the model of libm), for any state, buffer, latency and slices,
and gives `ProcessedBlock_f32`. -/
theorem process_f32_spec (state : BypassStateF32) (buffer : Slice Float32) (latency : Std.Usize)
    (dry wet : Slice Float32) :
    process_f32 state buffer latency dry wet ⦃ fun r =>
      ProcessedBlock_f32 state buffer latency dry wet r ⦄ := by
  unfold process_f32
  simp only [delay.ite_ok, bind_ok]
  have hn : (if Slice.len dry < Slice.len wet then Slice.len dry else Slice.len wet).val =
      min dry.length wet.length := by
    split <;> scalar_tac
  generalize (if Slice.len dry < Slice.len wet then Slice.len dry else Slice.len wet) = n at hn
  rw [Slice.index_mut_SliceIndexRangeToUsizeSliceInst]
  apply WP.spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
    { «end» := n } dry (by scalar_tac))
  rintro ⟨x, back⟩ ⟨hx, hxl, hback⟩
  simp only [List.slice_zero_j] at hx
  obtain ⟨⟨b, p, y⟩, hd⟩ := delay.process_f32_ok buffer state.dry_position latency x
  have hy := delay_length_f32 hd
  have hyl : y.val.length = n.val := by rw [hy]; exact hxl
  have hdry : (back y).val = y.val ++ dry.val.drop n.val := by
    rw [hback, List.setSlice!]
    have : n.val ≤ dry.val.length := by
      have := min_le_left dry.length wet.length
      simp only [Slice.length] at *; omega
    simp only [List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add]
    rw [List.take_of_length_le (by omega), hyl, min_eq_left this]
  apply WP.spec_bind (Pₘ := fun q => q = (b, p, y)) (by rw [hd]; simp)
  rintro _ rfl
  split <;> rename_i hc
  · apply WP.spec_bind (mix_linear_f32_spec state.fade (back y) wet)
    rintro ⟨sf, w⟩ hm
    refine (WP.spec_ok _).mpr ?_
    exact ⟨⟨x, y, by rw [hx, hn], hd, by rw [hdry, hn]⟩, by rw [hc]; exact hm, hc.symm⟩
  · apply WP.spec_bind (mix_equal_power_f32_spec state.fade (back y) wet)
    rintro ⟨sf, w⟩ hm
    refine (WP.spec_ok _).mpr ?_
    exact ⟨⟨x, y, by rw [hx, hn], hd, by rw [hdry, hn]⟩, by rw [hc]; exact hm, hc.symm⟩

/-- `process_f32` never fails (given the model of libm), for every state, buffer, latency and
slices. -/
theorem process_f32_ok (state : BypassStateF32) (buffer : Slice Float32) (latency : Std.Usize)
    (dry wet : Slice Float32) : ∃ r, process_f32 state buffer latency dry wet = ok r := by
  obtain ⟨r, hr, -⟩ := delay.exists_ok_of_spec (process_f32_spec state buffer latency dry wet)
  exact ⟨r, hr⟩

/-! ## The delay -/

/-- What the block does to `dry` and the buffer, with `n = min dry.length wet.length` and `L` the
buffer's length: the first `n` samples of `dry` become `delayed` and the others are unchanged; the
buffer keeps its length, its position moves on by `n` mod `L` (not at all when `L = 0`), and read
oldest first it is the last `L` samples of the old buffer, read the same way, followed by the first
`n` samples of `dry`. -/
def DelaysDry_f32 (state : BypassStateF32) (buffer : Slice Float32) (latency : Std.Usize)
    (dry wet : Slice Float32) (r : BypassStateF32 × Slice Float32 × Slice Float32 × Slice Float32) :
    Prop :=
  r.2.2.1.length = dry.length ∧
  (∀ j < min dry.length wet.length, r.2.2.1.val[j]? =
    delayed buffer.val state.dry_position.val latency.val dry.val j) ∧
  (∀ j, min dry.length wet.length ≤ j → r.2.2.1.val[j]? = dry.val[j]?) ∧
  r.2.1.length = buffer.length ∧
  r.1.dry_position.val = (if buffer.length = 0 then state.dry_position.val
    else (state.dry_position.val + min dry.length wet.length) % buffer.length) ∧
  r.2.1.val.rotate r.1.dry_position.val =
    (buffer.val.rotate state.dry_position.val ++
      dry.val.take (min dry.length wet.length)).drop (min dry.length wet.length)

/-- A processed block delays `dry`. -/
theorem ProcessedBlock_f32.delays {state : BypassStateF32} {buffer : Slice Float32}
    {latency : Std.Usize} {dry wet : Slice Float32}
    {r : BypassStateF32 × Slice Float32 × Slice Float32 × Slice Float32}
    (h : ProcessedBlock_f32 state buffer latency dry wet r) :
    DelaysDry_f32 state buffer latency dry wet r := by
  obtain ⟨x, y, hx, hd, hdry⟩ := h.delay_eq
  unfold DelaysDry_f32
  have hn : min dry.length wet.length ≤ dry.val.length := min_le_left _ _
  generalize min dry.length wet.length = n at hx hdry hn ⊢
  have hxl : x.val.length = n := by rw [hx, List.length_take]; omega
  have hyl : y.val.length = n := (delay_length_f32 hd).trans hxl
  have hrest : ∀ j, n ≤ j → r.2.2.1.val[j]? = dry.val[j]? := by
    intro j hj
    rw [hdry, List.getElem?_append_right (by omega), List.getElem?_drop, hyl]
    congr 1; omega
  have hlen : r.2.2.1.length = dry.length := by
    simp only [Slice.length, hdry, List.length_append, List.length_drop, hyl]; omega
  have hfirst : ∀ j < n, r.2.2.1.val[j]? = y.val[j]? := fun j hj => by
    rw [hdry, List.getElem?_append_left (by omega)]
  rcases Nat.eq_zero_or_pos buffer.length with hL | hL
  · rw [delay.process_f32_empty_buffer _ _ _ _ hL] at hd
    simp only [ok.injEq, Prod.mk.injEq] at hd
    obtain ⟨hb, hp, hy⟩ := hd
    have hnil : buffer.val = [] := List.eq_nil_of_length_eq_zero hL
    refine ⟨hlen, fun j hj => ?_, hrest, by rw [← hb], by simp [hL, hp], ?_⟩
    · rw [hfirst j hj, ← hy, hnil, delayed_nil, hx, List.getElem?_take_of_lt hj]
    · rw [← hb, hnil]
      simp
  · have hs := delay.process_f32_spec buffer state.dry_position latency x hL
    rw [hd] at hs
    simp only [WP.spec_ok, WP.uncurry'_pair] at hs
    obtain ⟨-, hout, hbl, hpos, hrot⟩ := hs
    simp only [show x.length = n from hxl] at hout hpos hrot
    refine ⟨hlen, fun j hj => ?_, hrest, hbl, by rw [hpos, ite_eq_right (by omega)],
      by rw [hrot, hx]⟩
    rw [hfirst j hj, hout j hj, hx, ← delayed_take _ _ _ _ _ _ hj]
    rfl

/-- **The dry signal is delayed**, and the delay line keeps running whatever the fade: `process_f32`
never fails, and its result satisfies `DelaysDry_f32`. -/
theorem process_f32_delay (state : BypassStateF32) (buffer : Slice Float32) (latency : Std.Usize)
    (dry wet : Slice Float32) :
    process_f32 state buffer latency dry wet ⦃ fun r =>
      DelaysDry_f32 state buffer latency dry wet r ⦄ :=
  WP.spec_mono (process_f32_spec state buffer latency dry wet) fun _ h => h.delays

/-! ## Fully bypassed and fully processed -/

/-- Output sample `j` of a processed block. -/
theorem ProcessedBlock_f32.sample {state : BypassStateF32} {buffer : Slice Float32}
    {latency : Std.Usize} {dry wet : Slice Float32}
    {r : BypassStateF32 × Slice Float32 × Slice Float32 × Slice Float32}
    (h : ProcessedBlock_f32 state buffer latency dry wet r) (j : ℕ)
    (hj : j < min dry.length wet.length) :
    ∃ w d, wet.val[j]? = some w ∧
      delayed buffer.val state.dry_position.val latency.val dry.val j = some d ∧
      r.2.2.2.val[j]? =
        some (curveMix_f32 state.curve (valueAfter_f32 state.fade (j + 1)) w d) := by
  obtain ⟨hl, hd, -⟩ := h.delays
  have hw : j < wet.val.length := lt_of_lt_of_le hj (min_le_right _ _)
  have hx : j < r.2.2.1.val.length := by
    have : j < dry.length := lt_of_lt_of_le hj (min_le_left _ _)
    simp only [Slice.length] at hl this; omega
  exact ⟨wet.val[j], r.2.2.1.val[j], List.getElem?_eq_getElem hw,
    by rw [← hd j hj, List.getElem?_eq_getElem hx], h.mixed.mixed j hx hw⟩

/-- The samples of `wet` past the length processed are unchanged. -/
theorem ProcessedBlock_f32.rest {state : BypassStateF32} {buffer : Slice Float32}
    {latency : Std.Usize} {dry wet : Slice Float32}
    {r : BypassStateF32 × Slice Float32 × Slice Float32 × Slice Float32}
    (h : ProcessedBlock_f32 state buffer latency dry wet r) (j : ℕ)
    (hj : min dry.length wet.length ≤ j) : r.2.2.2.val[j]? = wet.val[j]? := by
  have hl : r.2.2.1.length = dry.length := h.delays.1
  have hw : r.2.2.2.val.length = wet.val.length := h.mixed.length_eq
  rcases min_le_iff.mp hj with hd | hd
  · exact h.mixed.rest j (hl.trans_le hd)
  · have : wet.val.length ≤ j := hd
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- **The ends are exact.** `process_f32` never fails, and for every sample `j` processed
(`j < min dry.length wet.length`), at the fade position `f = valueAfter_f32 state.fade (j + 1)`: if
`f` is 1, output sample `j` is the delayed dry sample, whatever `wet` holds; if `f` is 0 or `-0`, it
is `wet[j]`, whatever `dry` and the buffer hold. -/
theorem process_f32_ends (state : BypassStateF32) (buffer : Slice Float32) (latency : Std.Usize)
    (dry wet : Slice Float32) :
    process_f32 state buffer latency dry wet ⦃ fun r =>
      ∀ j < min dry.length wet.length,
        (valueAfter_f32 state.fade (j + 1) = 1 → r.2.2.2.val[j]? =
          delayed buffer.val state.dry_position.val latency.val dry.val j) ∧
        (valueAfter_f32 state.fade (j + 1) = 0 ∨ valueAfter_f32 state.fade (j + 1) = -0 →
          r.2.2.2.val[j]? = wet.val[j]?) ⦄ := by
  apply WP.spec_mono (process_f32_spec state buffer latency dry wet)
  intro r h j hj
  obtain ⟨w, d, hw, hd, hr⟩ := h.sample j hj
  refine ⟨fun h1 => by rw [hr, hd, h1, curveMix_f32_one], ?_⟩
  rintro (h0 | h0)
  · rw [hr, hw, h0, curveMix_f32_zero]
  · rw [hr, hw, h0, curveMix_f32_negZero]

/-- **At rest.** With no fade in progress (`remaining = 0`), `process_f32` never fails and leaves
the fade as it was. If the fade position is 1, every output sample processed is the delayed dry
sample, whatever `wet` holds; if it is 0 or `-0`, the output is `wet`, whatever `dry` and the buffer
hold. -/
theorem process_f32_at_rest (state : BypassStateF32) (buffer : Slice Float32) (latency : Std.Usize)
    (dry wet : Slice Float32) (h0 : state.fade.remaining.val = 0) :
    process_f32 state buffer latency dry wet ⦃ fun r =>
      r.1.fade = state.fade ∧
      (state.fade.value = 1 → ∀ j < min dry.length wet.length, r.2.2.2.val[j]? =
        delayed buffer.val state.dry_position.val latency.val dry.val j) ∧
      (state.fade.value = 0 ∨ state.fade.value = -0 → r.2.2.2 = wet) ⦄ := by
  have hva : ∀ k, valueAfter_f32 state.fade k = state.fade.value := fun k => by
    simp [valueAfter_f32, h0]
  obtain ⟨r, hr, h⟩ := delay.exists_ok_of_spec (process_f32_spec state buffer latency dry wet)
  have he := process_f32_ends state buffer latency dry wet
  rw [hr] at he ⊢
  simp only [WP.spec_ok, hva] at he ⊢
  refine ⟨?_, fun h1 j hj => (he j hj).1 h1, fun h2 => (Slice.eq_iff _ _).mpr ?_⟩
  · have hs := h.mixed.step_eq
    have ht := h.mixed.target_eq
    have hm := h.mixed.remaining_eq
    have hv := h.mixed.value_eq
    simp only [hva, ite_self, h0, Nat.zero_sub] at hs ht hm hv
    have hm' : r.1.fade.remaining = state.fade.remaining := UScalar.eq_of_val_eq (by rw [hm, h0])
    cases h3 : r.1.fade; cases h4 : state.fade
    rw [h3, h4] at hs ht hm' hv
    simp only at hs ht hm' hv
    rw [hs, ht, hm', hv]
  · apply List.ext_getElem?
    intro j
    rcases Nat.lt_or_ge j (min dry.length wet.length) with hj | hj
    · exact (he j hj).2 h2
    · exact h.rest j hj

/-! ## A toggle completes -/

/-- **Landing.** `process_f32` never fails. If the fade is heading for 1
(`crossfade.HeadingTo_f32`), every output sample `j` processed with `remaining ≤ j + 1` is the
delayed dry sample, whatever `wet` holds; if it is heading for 0, every such sample is `wet[j]`.
Either way the fade left is heading for the same value, with `remaining` reduced by the number of
samples processed, so the statement applies to the next block in turn. -/
theorem process_f32_lands (state : BypassStateF32) (buffer : Slice Float32) (latency : Std.Usize)
    (dry wet : Slice Float32) :
    process_f32 state buffer latency dry wet ⦃ fun r =>
      (∀ t, HeadingTo_f32 state.fade t → HeadingTo_f32 r.1.fade t ∧
        r.1.fade.remaining.val = state.fade.remaining.val - min dry.length wet.length) ∧
      (HeadingTo_f32 state.fade 1 → ∀ j < min dry.length wet.length,
        state.fade.remaining.val ≤ j + 1 → r.2.2.2.val[j]? =
          delayed buffer.val state.dry_position.val latency.val dry.val j) ∧
      (HeadingTo_f32 state.fade 0 → ∀ j < min dry.length wet.length,
        state.fade.remaining.val ≤ j + 1 → r.2.2.2.val[j]? = wet.val[j]?) ⦄ := by
  obtain ⟨r, hr, h⟩ := delay.exists_ok_of_spec (process_f32_spec state buffer latency dry wet)
  have he := process_f32_ends state buffer latency dry wet
  rw [hr] at he ⊢
  simp only [WP.spec_ok] at he ⊢
  have hm := h.mixed.remaining_eq
  have hv := h.mixed.value_eq
  rw [h.delays.1] at hm hv
  refine ⟨fun t ht => ⟨⟨h.mixed.target_eq.trans ht.1, fun h0 => ?_⟩, hm⟩,
    fun ht j hj hk => (he j hj).1 (ht.valueAfter _ hk),
    fun ht j hj hk => (he j hj).2 (Or.inl (ht.valueAfter _ hk))⟩
  simp only at hm hv
  rw [hm] at h0
  rw [hv]
  split_ifs with hn
  · exact ht.2 (by omega)
  · exact ht.valueAfter _ (by omega)

/-- **A toggle completes.** After `set_bypassed_f32 state bypassed fade_samples`, a block never
fails, and every output sample `j` processed with `fade_samples ≤ j + 1` is the delayed dry sample
when `bypassed` is true, whatever `wet` holds, and `wet[j]` when it is false. The fade left is
heading for the same target, with `remaining` reduced by the number of samples processed, so
`process_f32_lands` applies to the next block. -/
theorem set_bypassed_process_f32_lands (state : BypassStateF32) (bypassed : Bool)
    (fade_samples : Std.Usize) (buffer : Slice Float32) (latency : Std.Usize)
    (dry wet : Slice Float32) :
    (do let s ← set_bypassed_f32 state bypassed fade_samples
        process_f32 s buffer latency dry wet) ⦃ fun r =>
      (∀ j < min dry.length wet.length, fade_samples.val ≤ j + 1 → r.2.2.2.val[j]? =
        if bypassed then delayed buffer.val state.dry_position.val latency.val dry.val j
        else wet.val[j]?) ∧
      HeadingTo_f32 r.1.fade (fadeTarget_f32 bypassed) ∧
      r.1.fade.remaining.val = fade_samples.val - min dry.length wet.length ⦄ := by
  apply WP.spec_bind (set_bypassed_f32_headingTo state bypassed fade_samples)
  rintro s ⟨hs, hr, -, hp⟩
  apply WP.spec_mono (process_f32_lands s buffer latency dry wet)
  rintro r ⟨h, h1, h0⟩
  obtain ⟨ha, hb⟩ := h _ hs
  rw [hr] at hb h1 h0
  rw [hp] at h1
  refine ⟨?_, ha, hb⟩
  cases bypassed
  · exact h0 hs
  · exact h1 hs

/-! ## Blocks join -/

/-- **Two blocks join.** Let `dry` be `dry₁` followed by `dry₂` and `wet` be `wet₁` followed by
`wet₂`, with `dry₁` and `wet₁` of the same length. Running `process_f32` on `dry₁`, `wet₁`, then on
`dry₂`, `wet₂` with the state and buffer the first call left, never fails, nor does one call on
`dry`, `wet` (every call with the same `latency`); and the two calls end with the same state and
buffer as the one, and their `dry` and `wet` samples, joined, are its. -/
theorem process_f32_append (state : BypassStateF32) (buffer : Slice Float32) (latency : Std.Usize)
    (dry₁ dry₂ dry wet₁ wet₂ wet : Slice Float32) (hdry : dry.val = dry₁.val ++ dry₂.val)
    (hwet : wet.val = wet₁.val ++ wet₂.val) (hl : dry₁.length = wet₁.length) :
    process_f32 state buffer latency dry₁ wet₁ ⦃ fun r₁ =>
      process_f32 r₁.1 r₁.2.1 latency dry₂ wet₂ ⦃ fun r₂ =>
        process_f32 state buffer latency dry wet ⦃ fun r =>
          r₂.1 = r.1 ∧ r₂.2.1 = r.2.1 ∧ r₁.2.2.1.val ++ r₂.2.2.1.val = r.2.2.1.val ∧
            r₁.2.2.2.val ++ r₂.2.2.2.val = r.2.2.2.val ⦄ ⦄ ⦄ := by
  apply WP.spec_mono (process_f32_spec state buffer latency dry₁ wet₁)
  intro r₁ h₁
  apply WP.spec_mono (process_f32_spec r₁.1 r₁.2.1 latency dry₂ wet₂)
  intro r₂ h₂
  apply WP.spec_mono (process_f32_spec state buffer latency dry wet)
  intro r h
  obtain ⟨x₁, y₁, hx₁, hd₁, he₁⟩ := h₁.delay_eq
  obtain ⟨x₂, y₂, hx₂, hd₂, he₂⟩ := h₂.delay_eq
  obtain ⟨x, y, hx, hd, he⟩ := h.delay_eq
  have hld : dry.length = dry₁.length + dry₂.length := by
    simp only [Slice.length, hdry, List.length_append]
  have hlw : wet.length = wet₁.length + wet₂.length := by
    simp only [Slice.length, hwet, List.length_append]
  have hn₁ : min dry₁.length wet₁.length = dry₁.val.length := by rw [← hl, min_self]
  have hn : min dry.length wet.length = dry₁.val.length + min dry₂.length wet₂.length := by
    rw [hld, hlw, ← hl, Nat.add_min_add_left]
  rw [hn₁, List.take_length] at hx₁
  rw [hn₁, List.drop_length, List.append_nil] at he₁
  rw [hn, hdry, List.take_length_add_append] at hx
  rw [hn, hdry, List.drop_length_add_append] at he
  -- The delay line.
  have hj := delay.process_f32_append buffer state.dry_position latency x₁ x₂ x
    (by rw [hx, hx₁, hx₂])
  simp only [hd₁, hd₂, hd, WP.spec_ok, WP.uncurry'_pair] at hj
  obtain ⟨hb, hp, hy⟩ := hj
  have hjoin : r.2.2.1.val = r₁.2.2.1.val ++ r₂.2.2.1.val := by
    rw [he, he₁, he₂, ← hy, List.append_assoc]
  -- The crossfade.
  have hm₂ := h₂.mixed
  rw [h₁.curve_eq] at hm₂
  have hl₁ : r₁.2.2.1.length = wet₁.length := h₁.delays.1.trans hl
  obtain ⟨hf, hw⟩ := MixedBlock_f32.append (r₁ := (r₁.1.fade, r₁.2.2.2)) hjoin hwet hl₁
    h₁.mixed hm₂ h.mixed
  refine ⟨?_, hb, hjoin.symm, hw⟩
  have hc : r₂.1.curve = r.1.curve := by rw [h₂.curve_eq, h₁.curve_eq, h.curve_eq]
  simp only at hf
  cases h3 : r₂.1; cases h4 : r.1
  rw [h3, h4] at hf hc hp
  simp only at hf hc hp
  rw [hf, hc, hp]

end conjure_dsp_lib.bypass

end
