module

public import ConjureDSPLib.Bypass.SpecF64
public import ConjureDSPLib.Crossfade.BridgeF64
public import ConjureDSPLib.LinearSmoother.BridgeF64

/-!
# Bypass in f64: no time shift for a pure delay

With `u = 2^-53` and `η = 2^-1075`, this file proves:

1. `set_bypassed_f64_unitFade`, `process_f64_unitFade`: `set_bypassed_f64` (with at most `2^53`
   samples) and `process_f64` keep the fade between 0 and 1 (`linear_smoother.UnitFade_f64`).
2. `process_f64_no_shift`: when `wet` is the dry signal delayed by exactly `latency` samples and the
   buffer has room for that delay, every output on the linear curve is within `4u·|A| + 4η` of the
   delayed dry sample, of value `A`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.delay (delayed)
open conjure_dsp_lib.linear_smoother (StateF64 valueAfter_f64 InUnit_f64 rampValue_f64_unit
  UnitFade_f64 unitFade_f64_of_rest)

namespace conjure_dsp_lib.bypass

/-! ## The fade position stays between 0 and 1 -/

/-- The two fade targets, 0 and 1, are finite, with the values 0 and 1. -/
theorem fadeTarget_f64_facts (b : Bool) : (fadeTarget_f64 b).isFinite = true ∧
    (real_f64 (fadeTarget_f64 b) = 0 ∨ real_f64 (fadeTarget_f64 b) = 1) := by
  cases b
  · have h : (0 : Float).isFinite = true := by decide
    exact ⟨h, Or.inl (crossfade.real_f64_of_beq_zero 0 h (by decide))⟩
  · exact ⟨smoother.one_isFinite_f64, Or.inr smoother.real_f64_one⟩

/-- The two fade targets are between 0 and 1. -/
theorem fadeTarget_f64_unit (b : Bool) : InUnit_f64 (fadeTarget_f64 b) := by
  obtain ⟨h, h0 | h0⟩ := fadeTarget_f64_facts b <;> refine ⟨h, ?_, ?_⟩ <;> rw [h0] <;> norm_num

/-- **Toggling keeps the position between 0 and 1**: from a finite position of value 0 to 1,
`set_bypassed_f64` with `fade_samples ≤ 2^53` leaves a `UnitFade_f64`. -/
theorem set_bypassed_f64_unitFade (state : BypassStateF64) (bypassed : Bool)
    (fade_samples : Std.Usize) (hn : fade_samples.val ≤ 2 ^ 53)
    (h : InUnit_f64 state.fade.value) :
    set_bypassed_f64 state bypassed fade_samples ⦃ s => UnitFade_f64 s.fade ⦄ := by
  apply WP.spec_mono (set_bypassed_f64_spec state bypassed fade_samples)
  rintro s ⟨hs, -, -⟩
  have hT := fadeTarget_f64_unit bypassed
  have hspec := linear_smoother.set_target_f64_spec state.fade (fadeTarget_f64 bypassed)
    fade_samples
  rw [hs] at hspec
  simp only [WP.spec_ok] at hspec
  obtain ⟨ht, h0, h1⟩ := hspec
  by_cases hz : fade_samples.val = 0
  · obtain ⟨hv, -, hr⟩ := h0 hz
    exact unitFade_f64_of_rest _ hr (by rw [hv]; exact hT)
  · obtain ⟨hv, -, hr⟩ := h1 hz
    refine ⟨by rw [hv]; exact h, fun k hk1 => ?_⟩
    rcases Nat.lt_or_ge k fade_samples.val with hk | hk
    · have hva := linear_smoother.valueAfter_set_target_f64 state.fade (fadeTarget_f64 bypassed)
        fade_samples k hk
      rw [hs] at hva
      simp only [WP.spec_ok] at hva
      rw [hva]
      exact rampValue_f64_unit _ _ _ _ hn hk1 hk h (fadeTarget_f64_facts _).1
        (fadeTarget_f64_facts _).2
    · rw [linear_smoother.process_f64_lands _ k (by omega), ite_eq_right (by omega), ht]
      exact hT

/-- **Processing keeps the position between 0 and 1**: from a `UnitFade_f64`, `process_f64` leaves
one. -/
theorem process_f64_unitFade (state : BypassStateF64) (buffer : Slice Float)
    (latency : Std.Usize) (dry wet : Slice Float) (h : UnitFade_f64 state.fade) :
    process_f64 state buffer latency dry wet ⦃ fun r => UnitFade_f64 r.1.fade ⦄ := by
  apply WP.spec_mono (process_f64_spec state buffer latency dry wet)
  intro r hr
  have hv := hr.mixed.value_eq
  have hadd := fun k => linear_smoother.valueAfter_f64_add state.fade r.1.fade _ k hr.mixed.step_eq
    hr.mixed.target_eq hr.mixed.remaining_eq hv
  simp only at hv hadd
  refine ⟨?_, fun k hk => by rw [hadd]; exact h.2 _ (by omega)⟩
  rw [hv]
  split_ifs with h0
  · exact h.1
  · exact h.2 _ (by omega)

/-! ## No time shift -/

/-- **No time shift.** Suppose the buffer holds at least `latency + 1` samples, the curve is linear,
the fade is a `UnitFade_f64`, and the processing is a pure delay of `latency` samples: every sample
`wet[j]` processed is the dry sample `latency` samples earlier, element `L + j - latency` of
`buffer.rotate dry_position ++ dry`, where `L` is the buffer's length. Then `process_f64` never
fails, both signals crossfaded are that same delayed signal, and for each of its samples `a`
processed that is finite, with a value `A` of at most `2^1020` in size, the output is finite and
within `4u·|A| + 4η` of `A` (`u = 2^-53`, `η = 2^-1075`). (Where the position is exactly 0 or 1 the
output is `a` itself: `process_f64_ends`.) -/
theorem process_f64_no_shift (state : BypassStateF64) (buffer : Slice Float)
    (latency : Std.Usize) (dry wet : Slice Float) (hL : latency.val < buffer.length)
    (hc : state.curve = .Linear) (hf : UnitFade_f64 state.fade)
    (hwet : ∀ j < min dry.length wet.length, wet.val[j]? =
      (buffer.val.rotate state.dry_position.val ++ dry.val)[buffer.length + j - latency.val]?) :
    process_f64 state buffer latency dry wet ⦃ fun r =>
      ∀ j < min dry.length wet.length, r.2.2.1.val[j]? = wet.val[j]? ∧
        ∀ a, wet.val[j]? = some a → a.isFinite = true → |real_f64 a| ≤ 2 ^ 1020 →
          ∃ y, r.2.2.2.val[j]? = some y ∧ y.isFinite = true ∧
            |real_f64 y - real_f64 a| ≤
              4 * unitRoundoff_f64 * |real_f64 a| + 4 * underflowErr_f64 ⦄ := by
  apply WP.spec_mono (process_f64_spec state buffer latency dry wet)
  intro r h j hj
  have hdel : delayed buffer.val state.dry_position.val latency.val dry.val j = wet.val[j]? := by
    rw [hwet j hj]
    unfold delayed
    have : buffer.val.length = buffer.length := rfl
    rw [this, show min latency.val (buffer.length - 1) = latency.val by omega]
  refine ⟨by rw [h.delays.2.1 j hj, hdel], fun a ha haf hab => ?_⟩
  obtain ⟨w, d, hw, hd, hr⟩ := h.sample j hj
  rw [hdel, ha] at hd
  rw [ha] at hw
  cases hw; cases hd
  obtain ⟨hff, hf0, hf1⟩ := hf.2 (j + 1) (by omega)
  obtain ⟨hyf, he⟩ := crossfade.linMix_f64_error _ a a hff haf haf hf0 hf1 hab hab
  refine ⟨_, hr, ?_⟩
  rw [hc]
  refine ⟨hyf, ?_⟩
  have e1 : ∀ F A : ℝ, (1 - F) * A + F * A = A := fun F A => by ring
  rw [e1, e1] at he
  exact he

end conjure_dsp_lib.bypass

end
