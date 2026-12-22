module

public import ConjureDSPLib.LinearSmoother.SpecF32
public import ConjureDSPLib.Complex.BridgeF32
public import ConjureDSPLib.Crossfade.Basic

/-!
# Crossfade in f32: what the translated Rust does

About the `f32` functions of `src/crossfade.rs`, as Aeneas translated them. This file proves:

1. `linear_step_f32_eq`, `equal_power_step_f32_eq` and the fused `linear_step_fma_f32_eq`,
   `equal_power_step_fma_f32_eq`: one sample is exactly `linMix_f32`, `eqpMix_f32`,
   `linMixFma_f32` or `eqpMixFma_f32`, and never fails.
2. `linMix_f32_zero`, `linMix_f32_negZero`, `linMix_f32_one`, and the same for the other three: at
   position `0` or `-0` the mix is the first signal's sample and at `1` the second's, whatever the
   other is.
3. `linear_f32_spec`, `equal_power_f32_spec`, `linear_fma_f32_spec`, `equal_power_fma_f32_spec`:
   the block functions never fail and give `MixedBlock_f32`: over the shorter length, output
   sample `j` is the mix at the position after `j + 1` steps of the smoother; the rest of the
   second slice is unchanged; and the smoother has taken one step for each sample mixed.
4. `linear_f32_lands` and the same for the other three: with the smoother heading for 1 (or 0),
   every output sample from the step on which it lands is the second (or first) signal's, and the
   state left is heading for the same value, so the next block may follow.
   `set_target_linear_f32_lands` and the others: so after `set_target_f32` with `n` steps, this
   holds from sample `n - 1` on.
5. `linear_f32_append` and the same for the other three: two blocks one after the other give the
   outputs and final state of one block of both.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.linear_smoother (StateF32 step_f32 step_f32_spec nextValue_f32 valueAfter_f32
  nextValue_eq_valueAfter_f32 valueAfter_f32_add set_target_f32 set_target_f32_spec)

namespace conjure_dsp_lib.crossfade

/-! ## One sample -/

/-- Selecting the ends: `x` when `f == 0`, `y` when `f == 1` (IEEE comparisons, so `f = -0` gives
`x`), and `m` otherwise. -/
def selectEnds_f32 (f x y m : Float32) : Float32 :=
  if f == 0 then x else if f == 1 then y else m

/-- The linear crossfade in binary32: the ends selected, and otherwise `(1 - f) * x + f * y`. -/
def linMix_f32 (f x y : Float32) : Float32 := selectEnds_f32 f x y ((1 - f) * x + f * y)

/-- The fused linear crossfade: the ends selected, and otherwise `f.fma y ((1 - f) * x)`
(`f·y + (1 - f) * x`, the last sum and the product `f·y` rounded once). -/
def linMixFma_f32 (f x y : Float32) : Float32 := selectEnds_f32 f x y (f.fma y ((1 - f) * x))

/-- The equal-power weight of the first signal, `cos (f * FRAC_PI_2)` (libm's `cosf`). -/
def eqpFrom_f32 (f : Float32) : Float32 := libm.cosModel_f32 (f * core.f32.consts.FRAC_PI_2)

/-- The equal-power weight of the second signal, `sin (f * FRAC_PI_2)` (libm's `sinf`). -/
def eqpTo_f32 (f : Float32) : Float32 := libm.sinModel_f32 (f * core.f32.consts.FRAC_PI_2)

/-- The equal-power crossfade in binary32: the ends selected, and otherwise
`eqpFrom_f32 f * x + eqpTo_f32 f * y`. -/
def eqpMix_f32 (f x y : Float32) : Float32 :=
  selectEnds_f32 f x y (eqpFrom_f32 f * x + eqpTo_f32 f * y)

/-- The fused equal-power crossfade: the ends selected, and otherwise
`(eqpTo_f32 f).fma y (eqpFrom_f32 f * x)`. -/
def eqpMixFma_f32 (f x y : Float32) : Float32 :=
  selectEnds_f32 f x y ((eqpTo_f32 f).fma y (eqpFrom_f32 f * x))

/-- The constant 1 as the translated code writes it. -/
theorem ofBits_one_f32 : Float32.ofBits 1065353216 = 1 := by decide

/-- The constant 0 as the translated code writes it. -/
theorem ofBits_zero_f32 : Float32.ofBits 0 = 0 := by decide

/-- The Rust linear crossfade of one sample is exactly `linMix_f32`, and cannot fail. -/
theorem linear_step_f32_eq (f x y : Float32) : linear_step_f32 f x y = ok (linMix_f32 f x y) := by
  unfold linear_step_f32 linMix_f32 selectEnds_f32
  rw [ofBits_one_f32, ofBits_zero_f32]
  split
  · rfl
  · split <;> rfl

/-- The Rust equal-power crossfade of one sample is exactly `eqpMix_f32`, and cannot fail (given
the model of libm). -/
theorem equal_power_step_f32_eq (f x y : Float32) :
    equal_power_step_f32 f x y = ok (eqpMix_f32 f x y) := by
  unfold equal_power_step_f32 eqpMix_f32 selectEnds_f32
  rw [ofBits_one_f32, ofBits_zero_f32]
  split
  · rfl
  · split
    · rfl
    · simp only [libm.math.cosf.cosf, libm.math.sinf.sinf, bind_ok]
      rfl

/-- The fused Rust linear crossfade of one sample is exactly `linMixFma_f32`, and cannot fail. -/
theorem linear_step_fma_f32_eq (f x y : Float32) :
    linear_step_fma_f32 f x y = ok (linMixFma_f32 f x y) := by
  unfold linear_step_fma_f32 linMixFma_f32 selectEnds_f32
  rw [ofBits_one_f32, ofBits_zero_f32]
  split
  · rfl
  · split <;> rfl

/-- The fused Rust equal-power crossfade of one sample is exactly `eqpMixFma_f32`, and cannot fail
(given the model of libm). -/
theorem equal_power_step_fma_f32_eq (f x y : Float32) :
    equal_power_step_fma_f32 f x y = ok (eqpMixFma_f32 f x y) := by
  unfold equal_power_step_fma_f32 eqpMixFma_f32 selectEnds_f32
  rw [ofBits_one_f32, ofBits_zero_f32]
  split
  · rfl
  · split
    · rfl
    · simp only [libm.math.cosf.cosf, libm.math.sinf.sinf, bind_ok]
      rfl

/-! ## The ends -/

/-- At position 0 the first value is selected. -/
theorem selectEnds_f32_zero (x y m : Float32) : selectEnds_f32 0 x y m = x :=
  ite_eq_left (by decide)

/-- At position `-0` the first value is selected. -/
theorem selectEnds_f32_negZero (x y m : Float32) : selectEnds_f32 (-0) x y m = x :=
  ite_eq_left (by decide)

/-- At position 1 the second value is selected. -/
theorem selectEnds_f32_one (x y m : Float32) : selectEnds_f32 1 x y m = y := by
  unfold selectEnds_f32
  rw [ite_eq_right (by decide), ite_eq_left (by decide)]

/-- At position 0 the linear mix is `x`, whatever `y` is. -/
theorem linMix_f32_zero (x y : Float32) : linMix_f32 0 x y = x := selectEnds_f32_zero _ _ _
/-- At position `-0` the linear mix is `x`, whatever `y` is. -/
theorem linMix_f32_negZero (x y : Float32) : linMix_f32 (-0) x y = x := selectEnds_f32_negZero _ _ _
/-- At position 1 the linear mix is `y`, whatever `x` is. -/
theorem linMix_f32_one (x y : Float32) : linMix_f32 1 x y = y := selectEnds_f32_one _ _ _

/-- At position 0 the equal-power mix is `x`, whatever `y` is. -/
theorem eqpMix_f32_zero (x y : Float32) : eqpMix_f32 0 x y = x := selectEnds_f32_zero _ _ _
/-- At position `-0` the equal-power mix is `x`, whatever `y` is. -/
theorem eqpMix_f32_negZero (x y : Float32) : eqpMix_f32 (-0) x y = x := selectEnds_f32_negZero _ _ _
/-- At position 1 the equal-power mix is `y`, whatever `x` is. -/
theorem eqpMix_f32_one (x y : Float32) : eqpMix_f32 1 x y = y := selectEnds_f32_one _ _ _

/-- At position 0 the fused linear mix is `x`, whatever `y` is. -/
theorem linMixFma_f32_zero (x y : Float32) : linMixFma_f32 0 x y = x := selectEnds_f32_zero _ _ _
/-- At position `-0` the fused linear mix is `x`, whatever `y` is. -/
theorem linMixFma_f32_negZero (x y : Float32) : linMixFma_f32 (-0) x y = x :=
  selectEnds_f32_negZero _ _ _
/-- At position 1 the fused linear mix is `y`, whatever `x` is. -/
theorem linMixFma_f32_one (x y : Float32) : linMixFma_f32 1 x y = y := selectEnds_f32_one _ _ _

/-- At position 0 the fused equal-power mix is `x`, whatever `y` is. -/
theorem eqpMixFma_f32_zero (x y : Float32) : eqpMixFma_f32 0 x y = x := selectEnds_f32_zero _ _ _
/-- At position `-0` the fused equal-power mix is `x`, whatever `y` is. -/
theorem eqpMixFma_f32_negZero (x y : Float32) : eqpMixFma_f32 (-0) x y = x :=
  selectEnds_f32_negZero _ _ _
/-- At position 1 the fused equal-power mix is `y`, whatever `x` is. -/
theorem eqpMixFma_f32_one (x y : Float32) : eqpMixFma_f32 1 x y = y := selectEnds_f32_one _ _ _

/-! ## A block -/

/-- What a block crossfade with the per-sample function `mix` gives, from the smoother state
`fade` and the slices `x` (from) and `y` (to), as `r = (state, output)`. With
`n = min x.length y.length`: the output has `y`'s length; for `j < n`, output sample `j` is
`mix` of `x[j]` and `y[j]` at the position `valueAfter_f32 fade (j + 1)`, the value of the
smoother's step number `j + 1`; from `n` on it is `y`; and the state is the one after `n` steps
(the same step and target, `remaining` reduced by `n` to no less than 0, and the last position as
its value, or the value unchanged when `n = 0`). -/
structure MixedBlock_f32 (mix : Float32 → Float32 → Float32 → Float32) (fade : StateF32)
    (x y : Slice Float32) (r : StateF32 × Slice Float32) : Prop where
  length_eq : r.2.length = y.length
  mixed : ∀ (j : ℕ) (hx : j < x.val.length) (hy : j < y.val.length),
    r.2.val[j]? = some (mix (valueAfter_f32 fade (j + 1)) x.val[j] y.val[j])
  rest : ∀ j, x.length ≤ j → r.2.val[j]? = y.val[j]?
  step_eq : r.1.step = fade.step
  target_eq : r.1.target = fade.target
  remaining_eq : r.1.remaining.val = fade.remaining.val - min x.length y.length
  value_eq : r.1.value = if min x.length y.length = 0 then fade.value
    else valueAfter_f32 fade (min x.length y.length)

/-- One pass of the block loop, for any per-sample function `step`: the shape shared by the
translated loops. -/
def blockBody_f32 (step : Float32 → Float32 → Float32 → Result Float32) (x : Slice Float32)
    (n : Std.Usize) (fade : StateF32) (y : Slice Float32) (i : Std.Usize) :
    Result (ControlFlow (StateF32 × Slice Float32 × Std.Usize) (StateF32 × Slice Float32)) := do
  if i < n
  then
    let (f, fade1) ← step_f32 fade
    let a ← Slice.index_usize x i
    let b ← Slice.index_usize y i
    let c ← step f a b
    let s ← Slice.update y i c
    let i1 ← i + 1#usize
    ok (ControlFlow.cont (fade1, s, i1))
  else ok (ControlFlow.done (fade, y))

/-- A block crossfade for any per-sample function `step`: the shape shared by the translated block
functions. -/
def block_f32 (step : Float32 → Float32 → Float32 → Result Float32) (fade : StateF32)
    (x y : Slice Float32) : Result (StateF32 × Slice Float32) := do
  let i := Slice.len x
  let i1 := Slice.len y
  let n ← if i < i1 then ok (Slice.len x) else ok (Slice.len y)
  loop (fun (s, b, j) => blockBody_f32 step x n s b j) (fade, y, 0#usize)

/-- The Rust `linear_f32` is `block_f32` of its per-sample function. -/
theorem linear_f32_eq_block : linear_f32 = block_f32 linear_step_f32 := rfl
/-- The Rust `equal_power_f32` is `block_f32` of its per-sample function. -/
theorem equal_power_f32_eq_block : equal_power_f32 = block_f32 equal_power_step_f32 := rfl
/-- The Rust `linear_fma_f32` is `block_f32` of its per-sample function. -/
theorem linear_fma_f32_eq_block : linear_fma_f32 = block_f32 linear_step_fma_f32 := rfl
/-- The Rust `equal_power_fma_f32` is `block_f32` of its per-sample function. -/
theorem equal_power_fma_f32_eq_block :
    equal_power_fma_f32 = block_f32 equal_power_step_fma_f32 := rfl

/-- The loop never fails and gives `MixedBlock_f32`, for any per-sample function that always
returns.
`f ⦃ P ⦄` is Aeneas's notation for "running `f` never fails, and its result satisfies `P`". -/
theorem blockLoop_f32_spec (step : Float32 → Float32 → Float32 → Result Float32)
    (mix : Float32 → Float32 → Float32 → Float32) (hstep : ∀ f a b, step f a b = ok (mix f a b))
    (fade : StateF32) (x y : Slice Float32) (n : Std.Usize) (hn : n.val = min x.length y.length) :
    loop (fun (s, b, j) => blockBody_f32 step x n s b j) (fade, y, 0#usize)
      ⦃ fun r => MixedBlock_f32 mix fade x y r ⦄ := by
  -- Invariant on the loop state `(s, b, j)`: `s` is the smoother after `j` steps, the first `j`
  -- samples of `b` are mixed and the rest are `y`'s.
  apply loop.spec_decr_nat (fun st => n.val - st.2.2.val)
    (fun st => st.2.1.length = y.length ∧ st.2.2.val ≤ n.val ∧
      (∀ (k : ℕ) (hx : k < x.val.length) (hy : k < y.val.length), k < st.2.2.val →
        st.2.1.val[k]? = some (mix (valueAfter_f32 fade (k + 1)) x.val[k] y.val[k])) ∧
      (∀ k, st.2.2.val ≤ k → st.2.1.val[k]? = y.val[k]?) ∧
      st.1.step = fade.step ∧ st.1.target = fade.target ∧
      st.1.remaining.val = fade.remaining.val - st.2.2.val ∧
      st.1.value = if st.2.2.val = 0 then fade.value else valueAfter_f32 fade st.2.2.val)
  · rintro ⟨s, b, j⟩ ⟨hlen, hj, hmix, hrest, hs, ht, hr, hv⟩
    simp only at hlen hj hmix hrest hs ht hr hv
    simp only [blockBody_f32]
    split
    · rename_i hjn
      have hjn' : j.val < n.val := by scalar_tac
      have hjx : j.val < x.val.length := by
        have := min_le_left x.length y.length; scalar_tac
      have hjy : j.val < y.val.length := by
        have := min_le_right x.length y.length; scalar_tac
      have hjb : j.val < b.val.length := by
        have : b.val.length = y.val.length := hlen
        omega
      apply WP.spec_bind (step_f32_spec s)
      rintro ⟨f, s2⟩ ⟨hf, hv2, hs2, ht2, hr2⟩
      have hnext := nextValue_eq_valueAfter_f32 fade s j.val hs ht hr hv
      have hby : b.val[j.val] = y.val[j.val] := by
        have h := hrest j.val (le_refl _)
        rw [List.getElem?_eq_getElem hjb, List.getElem?_eq_getElem hjy] at h
        exact Option.some.inj h
      simp only [hstep]
      step*
      subst_vars
      refine ⟨by simp [hlen], by scalar_tac, ?_, ?_, hs2.trans hs, ht2.trans ht, ?_, ?_,
        by scalar_tac⟩
      · intro k hx hy hk
        simp only [Slice.set_val_eq]
        by_cases hkj : k = j.val
        · subst hkj
          rw [List.getElem?_set_self hjb]
          simp_all
        · rw [List.getElem?_set_ne (Ne.symm hkj)]
          exact hmix k hx hy (by scalar_tac)
      · intro k hk
        simp only [Slice.set_val_eq]
        rw [List.getElem?_set_ne (by scalar_tac)]
        exact hrest k (by scalar_tac)
      · rw [hr2, hr]; scalar_tac
      · simp_all
    · rename_i hjn
      have hjn' : j.val = min x.length y.length := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨hlen, fun k hx hy => hmix k hx hy ?_, fun k hk => hrest k ?_, hs, ht,
        by rw [hr, hjn'], by rw [hv, hjn']⟩
      · rw [hjn']; exact lt_min hx hy
      · rw [hjn']; exact (min_le_left _ _).trans hk
  · refine ⟨rfl, by simp, fun k _ _ hk => absurd hk (by simp), fun _ _ => rfl, rfl, rfl, by simp,
      by simp⟩

/-- A block crossfade never fails and gives `MixedBlock_f32`, for any per-sample function that
always returns, any state and any two slices. -/
theorem block_f32_spec (step : Float32 → Float32 → Float32 → Result Float32)
    (mix : Float32 → Float32 → Float32 → Float32) (hstep : ∀ f a b, step f a b = ok (mix f a b))
    (fade : StateF32) (x y : Slice Float32) :
    block_f32 step fade x y ⦃ fun r => MixedBlock_f32 mix fade x y r ⦄ := by
  unfold block_f32
  simp only []
  split <;> simp only [bind_ok] <;> apply blockLoop_f32_spec step mix hstep <;> scalar_tac

/-- **The linear crossfade of a block** never fails, for any state and any two slices, and gives
`MixedBlock_f32 linMix_f32`. -/
theorem linear_f32_spec (fade : StateF32) (x y : Slice Float32) :
    linear_f32 fade x y ⦃ fun r => MixedBlock_f32 linMix_f32 fade x y r ⦄ :=
  block_f32_spec _ _ linear_step_f32_eq fade x y

/-- **The equal-power crossfade of a block** never fails (given the model of libm), for any state
and any two slices, and gives `MixedBlock_f32 eqpMix_f32`. -/
theorem equal_power_f32_spec (fade : StateF32) (x y : Slice Float32) :
    equal_power_f32 fade x y ⦃ fun r => MixedBlock_f32 eqpMix_f32 fade x y r ⦄ :=
  block_f32_spec _ _ equal_power_step_f32_eq fade x y

/-- **The fused linear crossfade of a block**: the same, with `linMixFma_f32`. -/
theorem linear_fma_f32_spec (fade : StateF32) (x y : Slice Float32) :
    linear_fma_f32 fade x y ⦃ fun r => MixedBlock_f32 linMixFma_f32 fade x y r ⦄ :=
  block_f32_spec _ _ linear_step_fma_f32_eq fade x y

/-- **The fused equal-power crossfade of a block**: the same, with `eqpMixFma_f32`. -/
theorem equal_power_fma_f32_spec (fade : StateF32) (x y : Slice Float32) :
    equal_power_fma_f32 fade x y ⦃ fun r => MixedBlock_f32 eqpMixFma_f32 fade x y r ⦄ :=
  block_f32_spec _ _ equal_power_step_fma_f32_eq fade x y

/-! ## Landing -/

/-- The smoother `s` is heading for `t`, or rests on it: its target is `t`, and so is its value
when no ramp is in progress. `set_target_f32 s t steps` leaves such a state. -/
def HeadingTo_f32 (s : StateF32) (t : Float32) : Prop :=
  s.target = t ∧ (s.remaining.val = 0 → s.value = t)

/-- Once at least `remaining` steps have been taken, a smoother heading for `t` is on `t`. -/
theorem HeadingTo_f32.valueAfter {s : StateF32} {t : Float32} (h : HeadingTo_f32 s t) (k : ℕ)
    (hk : s.remaining.val ≤ k) : valueAfter_f32 s k = t := by
  rw [linear_smoother.process_f32_lands s k hk]
  split_ifs with h0
  · exact h.2 h0
  · exact h.1

/-- `set_target_f32` leaves a smoother heading for the target, with `remaining = steps`. -/
theorem set_target_f32_headingTo (s : StateF32) (t : Float32) (steps : Std.Usize) :
    set_target_f32 s t steps ⦃ s' => HeadingTo_f32 s' t ∧ s'.remaining.val = steps.val ⦄ := by
  apply WP.spec_mono (set_target_f32_spec s t steps)
  rintro s' ⟨ht, h0, hn⟩
  by_cases hs : steps.val = 0
  · obtain ⟨hv, -, hr⟩ := h0 hs
    exact ⟨⟨ht, fun _ => hv⟩, by rw [hr, hs]⟩
  · obtain ⟨-, -, hr⟩ := hn hs
    exact ⟨⟨ht, fun h => absurd (hr ▸ h) hs⟩, hr⟩

/-- What landing means for a block `r` crossfaded from state `fade` and slices `x`, `y`. If `fade`
is heading for `t`, so is the state left, with `remaining` reduced by the number of samples mixed
(so the statement applies to the next block in turn). If it is heading for 1, every output sample
`j` with `remaining ≤ j + 1` is `y`'s. If it is heading for 0, every one within `x`'s length is
`x`'s. -/
def Lands_f32 (fade : StateF32) (x y : Slice Float32) (r : StateF32 × Slice Float32) : Prop :=
  (∀ t, HeadingTo_f32 fade t → HeadingTo_f32 r.1 t ∧
    r.1.remaining.val = fade.remaining.val - min x.length y.length) ∧
  (HeadingTo_f32 fade 1 → ∀ j, fade.remaining.val ≤ j + 1 → r.2.val[j]? = y.val[j]?) ∧
  (HeadingTo_f32 fade 0 → ∀ j < min x.length y.length, fade.remaining.val ≤ j + 1 →
    r.2.val[j]? = x.val[j]?)

/-- A crossfaded block lands, for any per-sample function that selects the ends. -/
theorem MixedBlock_f32.lands {mix : Float32 → Float32 → Float32 → Float32} {fade : StateF32}
    {x y : Slice Float32} {r : StateF32 × Slice Float32} (h : MixedBlock_f32 mix fade x y r)
    (h0 : ∀ a b, mix 0 a b = a) (h1 : ∀ a b, mix 1 a b = b) : Lands_f32 fade x y r := by
  refine ⟨fun t ht => ⟨⟨h.target_eq.trans ht.1, fun hr => ?_⟩, h.remaining_eq⟩, ?_, ?_⟩
  · rw [h.remaining_eq] at hr
    rw [h.value_eq]
    split_ifs with hm
    · exact ht.2 (by omega)
    · exact ht.valueAfter _ (by omega)
  · intro ht j hj
    by_cases hx : j < x.val.length
    · by_cases hy : j < y.val.length
      · rw [h.mixed j hx hy, ht.valueAfter _ hj, h1, List.getElem?_eq_getElem hy]
      · have hl : r.2.val.length = y.val.length := h.length_eq
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · exact h.rest j (not_lt.mp hx)
  · intro ht j hjm hj
    have hx : j < x.val.length := lt_of_lt_of_le hjm (min_le_left _ _)
    have hy : j < y.val.length := lt_of_lt_of_le hjm (min_le_right _ _)
    rw [h.mixed j hx hy, ht.valueAfter _ hj, h0, List.getElem?_eq_getElem hx]

/-- **A linear fade completes**, across any number of blocks: `linear_f32` never fails, and its
result satisfies `Lands_f32`. -/
theorem linear_f32_lands (fade : StateF32) (x y : Slice Float32) :
    linear_f32 fade x y ⦃ fun r => Lands_f32 fade x y r ⦄ :=
  WP.spec_mono (linear_f32_spec fade x y) fun _ h => h.lands linMix_f32_zero linMix_f32_one

/-- **An equal-power fade completes**: the same for `equal_power_f32`. -/
theorem equal_power_f32_lands (fade : StateF32) (x y : Slice Float32) :
    equal_power_f32 fade x y ⦃ fun r => Lands_f32 fade x y r ⦄ :=
  WP.spec_mono (equal_power_f32_spec fade x y) fun _ h => h.lands eqpMix_f32_zero eqpMix_f32_one

/-- **A fused linear fade completes**: the same for `linear_fma_f32`. -/
theorem linear_fma_f32_lands (fade : StateF32) (x y : Slice Float32) :
    linear_fma_f32 fade x y ⦃ fun r => Lands_f32 fade x y r ⦄ :=
  WP.spec_mono (linear_fma_f32_spec fade x y) fun _ h =>
    h.lands linMixFma_f32_zero linMixFma_f32_one

/-- **A fused equal-power fade completes**: the same for `equal_power_fma_f32`. -/
theorem equal_power_fma_f32_lands (fade : StateF32) (x y : Slice Float32) :
    equal_power_fma_f32 fade x y ⦃ fun r => Lands_f32 fade x y r ⦄ :=
  WP.spec_mono (equal_power_fma_f32_spec fade x y) fun _ h =>
    h.lands eqpMixFma_f32_zero eqpMixFma_f32_one

/-- Setting the target to 1 (or 0) and running a block of a function that lands: from sample
`steps - 1` on, the output is `y` (or, within the length mixed, `x`), and the state left is heading
for the target with `remaining = steps - min x.length y.length`. -/
theorem set_target_lands_f32 (g : StateF32 → Slice Float32 → Slice Float32 →
      Result (StateF32 × Slice Float32))
    (hg : ∀ s x y, g s x y ⦃ fun r => Lands_f32 s x y r ⦄)
    (fade : StateF32) (steps : Std.Usize) (x y : Slice Float32) :
    (do let s ← set_target_f32 fade 1 steps; g s x y) ⦃ fun r =>
      (∀ j, steps.val ≤ j + 1 → r.2.val[j]? = y.val[j]?) ∧
      HeadingTo_f32 r.1 1 ∧ r.1.remaining.val = steps.val - min x.length y.length ⦄ ∧
    (do let s ← set_target_f32 fade 0 steps; g s x y) ⦃ fun r =>
      (∀ j < min x.length y.length, steps.val ≤ j + 1 → r.2.val[j]? = x.val[j]?) ∧
      HeadingTo_f32 r.1 0 ∧ r.1.remaining.val = steps.val - min x.length y.length ⦄ := by
  constructor
  · apply WP.spec_bind (set_target_f32_headingTo fade 1 steps)
    rintro s ⟨hs, hr⟩
    apply WP.spec_mono (hg s x y)
    rintro r ⟨h, h1, -⟩
    obtain ⟨ha, hb⟩ := h 1 hs
    rw [hr] at h1 hb
    exact ⟨h1 hs, ha, hb⟩
  · apply WP.spec_bind (set_target_f32_headingTo fade 0 steps)
    rintro s ⟨hs, hr⟩
    apply WP.spec_mono (hg s x y)
    rintro r ⟨h, -, h0⟩
    obtain ⟨ha, hb⟩ := h 0 hs
    rw [hr] at h0 hb
    exact ⟨h0 hs, ha, hb⟩

/-- **Starting a linear fade and running a block.** After `set_target_f32 fade 1 steps`, a block
never fails and every output sample `j` with `steps ≤ j + 1` is `y`'s, whatever `x` holds; after
`set_target_f32 fade 0 steps`, every one within the length mixed is `x`'s, whatever `y` holds.
Either way the state left is heading for the target, with `remaining` reduced by the length
mixed, so `linear_f32_lands` applies to the next block. -/
theorem set_target_linear_f32_lands (fade : StateF32) (steps : Std.Usize) (x y : Slice Float32) :
    (do let s ← set_target_f32 fade 1 steps; linear_f32 s x y) ⦃ fun r =>
      (∀ j, steps.val ≤ j + 1 → r.2.val[j]? = y.val[j]?) ∧
      HeadingTo_f32 r.1 1 ∧ r.1.remaining.val = steps.val - min x.length y.length ⦄ ∧
    (do let s ← set_target_f32 fade 0 steps; linear_f32 s x y) ⦃ fun r =>
      (∀ j < min x.length y.length, steps.val ≤ j + 1 → r.2.val[j]? = x.val[j]?) ∧
      HeadingTo_f32 r.1 0 ∧ r.1.remaining.val = steps.val - min x.length y.length ⦄ :=
  set_target_lands_f32 linear_f32 linear_f32_lands fade steps x y

/-- **Starting an equal-power fade and running a block**: the same for `equal_power_f32`. -/
theorem set_target_equal_power_f32_lands (fade : StateF32) (steps : Std.Usize)
    (x y : Slice Float32) :
    (do let s ← set_target_f32 fade 1 steps; equal_power_f32 s x y) ⦃ fun r =>
      (∀ j, steps.val ≤ j + 1 → r.2.val[j]? = y.val[j]?) ∧
      HeadingTo_f32 r.1 1 ∧ r.1.remaining.val = steps.val - min x.length y.length ⦄ ∧
    (do let s ← set_target_f32 fade 0 steps; equal_power_f32 s x y) ⦃ fun r =>
      (∀ j < min x.length y.length, steps.val ≤ j + 1 → r.2.val[j]? = x.val[j]?) ∧
      HeadingTo_f32 r.1 0 ∧ r.1.remaining.val = steps.val - min x.length y.length ⦄ :=
  set_target_lands_f32 equal_power_f32 equal_power_f32_lands fade steps x y

/-- **Starting a fused linear fade and running a block**: the same for `linear_fma_f32`. -/
theorem set_target_linear_fma_f32_lands (fade : StateF32) (steps : Std.Usize)
    (x y : Slice Float32) :
    (do let s ← set_target_f32 fade 1 steps; linear_fma_f32 s x y) ⦃ fun r =>
      (∀ j, steps.val ≤ j + 1 → r.2.val[j]? = y.val[j]?) ∧
      HeadingTo_f32 r.1 1 ∧ r.1.remaining.val = steps.val - min x.length y.length ⦄ ∧
    (do let s ← set_target_f32 fade 0 steps; linear_fma_f32 s x y) ⦃ fun r =>
      (∀ j < min x.length y.length, steps.val ≤ j + 1 → r.2.val[j]? = x.val[j]?) ∧
      HeadingTo_f32 r.1 0 ∧ r.1.remaining.val = steps.val - min x.length y.length ⦄ :=
  set_target_lands_f32 linear_fma_f32 linear_fma_f32_lands fade steps x y

/-- **Starting a fused equal-power fade and running a block**: the same for
`equal_power_fma_f32`. -/
theorem set_target_equal_power_fma_f32_lands (fade : StateF32) (steps : Std.Usize)
    (x y : Slice Float32) :
    (do let s ← set_target_f32 fade 1 steps; equal_power_fma_f32 s x y) ⦃ fun r =>
      (∀ j, steps.val ≤ j + 1 → r.2.val[j]? = y.val[j]?) ∧
      HeadingTo_f32 r.1 1 ∧ r.1.remaining.val = steps.val - min x.length y.length ⦄ ∧
    (do let s ← set_target_f32 fade 0 steps; equal_power_fma_f32 s x y) ⦃ fun r =>
      (∀ j < min x.length y.length, steps.val ≤ j + 1 → r.2.val[j]? = x.val[j]?) ∧
      HeadingTo_f32 r.1 0 ∧ r.1.remaining.val = steps.val - min x.length y.length ⦄ :=
  set_target_lands_f32 equal_power_fma_f32 equal_power_fma_f32_lands fade steps x y

/-! ## Blocks join -/

/-- Two crossfaded blocks one after the other, the second from the state the first left, are one
crossfaded block, when the first block's two slices have the same length. -/
theorem MixedBlock_f32.append {mix : Float32 → Float32 → Float32 → Float32} {fade : StateF32}
    {x₁ x₂ x y₁ y₂ y : Slice Float32} {r₁ r₂ r : StateF32 × Slice Float32}
    (hx : x.val = x₁.val ++ x₂.val) (hy : y.val = y₁.val ++ y₂.val)
    (hl : x₁.length = y₁.length) (h₁ : MixedBlock_f32 mix fade x₁ y₁ r₁)
    (h₂ : MixedBlock_f32 mix r₁.1 x₂ y₂ r₂) (h : MixedBlock_f32 mix fade x y r) :
    r₂.1 = r.1 ∧ r₁.2.val ++ r₂.2.val = r.2.val := by
  have hl' : x₁.val.length = y₁.val.length := hl
  have hlx : x.length = x₁.length + x₂.length := by
    change x.val.length = x₁.val.length + x₂.val.length
    rw [hx, List.length_append]
  have hly : y.length = y₁.length + y₂.length := by
    change y.val.length = y₁.val.length + y₂.val.length
    rw [hy, List.length_append]
  have hm₁ : min x₁.length y₁.length = x₁.length := by omega
  have hm : min x.length y.length = x₁.length + min x₂.length y₂.length := by omega
  have hr₁ := h₁.remaining_eq
  have hv₁ := h₁.value_eq
  rw [hm₁] at hr₁ hv₁
  -- Step `k` after the first block is step `x₁.length + k` from the start.
  have hadd : ∀ k, valueAfter_f32 r₁.1 k = valueAfter_f32 fade (x₁.length + k) :=
    fun k => valueAfter_f32_add fade r₁.1 x₁.length k h₁.step_eq h₁.target_eq hr₁ hv₁
  constructor
  · have hs : r₂.1.step = r.1.step := by rw [h₂.step_eq, h₁.step_eq, h.step_eq]
    have ht : r₂.1.target = r.1.target := by rw [h₂.target_eq, h₁.target_eq, h.target_eq]
    have hr : r₂.1.remaining = r.1.remaining := by
      apply UScalar.eq_of_val_eq
      rw [h₂.remaining_eq, h.remaining_eq, hr₁, hm]; omega
    have hv : r₂.1.value = r.1.value := by
      rw [h₂.value_eq, h.value_eq, hm]
      by_cases h0 : min x₂.length y₂.length = 0
      · rw [ite_eq_left h0, h0, Nat.add_zero, hv₁]
      · rw [ite_eq_right h0, ite_eq_right (by omega), hadd]
    cases h2 : r₂.1; cases h3 : r.1
    rw [h2, h3] at hs ht hr hv
    simp only at hs ht hr hv
    rw [hs, ht, hr, hv]
  · have hl₁ : r₁.2.val.length = y₁.val.length := h₁.length_eq
    apply List.ext_getElem?
    intro j
    by_cases hj : j < y₁.val.length
    · rw [List.getElem?_append_left (by omega), h₁.mixed j (by omega) hj,
        h.mixed j (by rw [hx, List.length_append]; omega) (by rw [hy, List.length_append]; omega)]
      simp only [hx, hy]
      rw [List.getElem_append_left (by omega), List.getElem_append_left hj]
    · obtain ⟨k, rfl⟩ : ∃ k, j = y₁.val.length + k := ⟨j - y₁.val.length, by omega⟩
      rw [List.getElem?_append_right (by omega), hl₁, Nat.add_sub_cancel_left]
      by_cases hkx : k < x₂.val.length
      · by_cases hky : k < y₂.val.length
        · rw [h₂.mixed k hkx hky,
            h.mixed _ (by rw [hx, List.length_append]; omega)
              (by rw [hy, List.length_append]; omega), hadd]
          have e1 : x.val[y₁.val.length + k]'(by rw [hx, List.length_append]; omega) =
              x₂.val[k] := by
            simp only [hx]
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          have e2 : y.val[y₁.val.length + k]'(by rw [hy, List.length_append]; omega) =
              y₂.val[k] := by
            simp only [hy]
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          rw [e1, e2, show x₁.length = y₁.val.length from hl, Nat.add_assoc]
        · have a1 : r₂.2.val.length = y₂.val.length := h₂.length_eq
          have a2 : r.2.val.length = y.val.length := h.length_eq
          rw [hy, List.length_append] at a2
          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      · rw [h₂.rest k (not_lt.mp hkx), h.rest _ (by
          have : x₂.length = x₂.val.length := rfl
          have : y₁.length = y₁.val.length := rfl
          omega), hy, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- **Two blocks join**, for any per-sample function that always returns. -/
theorem block_f32_append (step : Float32 → Float32 → Float32 → Result Float32)
    (mix : Float32 → Float32 → Float32 → Float32) (hstep : ∀ f a b, step f a b = ok (mix f a b))
    (fade : StateF32) (x₁ x₂ x y₁ y₂ y : Slice Float32) (hx : x.val = x₁.val ++ x₂.val)
    (hy : y.val = y₁.val ++ y₂.val) (hl : x₁.length = y₁.length) :
    block_f32 step fade x₁ y₁ ⦃ fun r₁ => block_f32 step r₁.1 x₂ y₂ ⦃ fun r₂ =>
      block_f32 step fade x y ⦃ fun r => r₂.1 = r.1 ∧ r₁.2.val ++ r₂.2.val = r.2.val ⦄ ⦄ ⦄ :=
  WP.spec_mono (block_f32_spec step mix hstep fade x₁ y₁) fun r₁ h₁ =>
    WP.spec_mono (block_f32_spec step mix hstep r₁.1 x₂ y₂) fun _ h₂ =>
      WP.spec_mono (block_f32_spec step mix hstep fade x y) fun _ h =>
        MixedBlock_f32.append hx hy hl h₁ h₂ h

/-- **Two linear blocks join.** Let `x` be `x₁` followed by `x₂` and `y` be `y₁` followed by `y₂`,
with `x₁` and `y₁` of the same length. Running `linear_f32` on `x₁`, `y₁`, then on `x₂`, `y₂` from
the state the first call left, never fails, nor does one call on `x`, `y`; and the two calls end
in the same state as the one, with their outputs, joined, equal to its output. -/
theorem linear_f32_append (fade : StateF32) (x₁ x₂ x y₁ y₂ y : Slice Float32)
    (hx : x.val = x₁.val ++ x₂.val) (hy : y.val = y₁.val ++ y₂.val)
    (hl : x₁.length = y₁.length) :
    linear_f32 fade x₁ y₁ ⦃ fun r₁ => linear_f32 r₁.1 x₂ y₂ ⦃ fun r₂ =>
      linear_f32 fade x y ⦃ fun r => r₂.1 = r.1 ∧ r₁.2.val ++ r₂.2.val = r.2.val ⦄ ⦄ ⦄ :=
  block_f32_append _ _ linear_step_f32_eq fade x₁ x₂ x y₁ y₂ y hx hy hl

/-- **Two equal-power blocks join**: the same for `equal_power_f32`. -/
theorem equal_power_f32_append (fade : StateF32) (x₁ x₂ x y₁ y₂ y : Slice Float32)
    (hx : x.val = x₁.val ++ x₂.val) (hy : y.val = y₁.val ++ y₂.val)
    (hl : x₁.length = y₁.length) :
    equal_power_f32 fade x₁ y₁ ⦃ fun r₁ => equal_power_f32 r₁.1 x₂ y₂ ⦃ fun r₂ =>
      equal_power_f32 fade x y ⦃ fun r =>
        r₂.1 = r.1 ∧ r₁.2.val ++ r₂.2.val = r.2.val ⦄ ⦄ ⦄ :=
  block_f32_append _ _ equal_power_step_f32_eq fade x₁ x₂ x y₁ y₂ y hx hy hl

/-- **Two fused linear blocks join**: the same for `linear_fma_f32`. -/
theorem linear_fma_f32_append (fade : StateF32) (x₁ x₂ x y₁ y₂ y : Slice Float32)
    (hx : x.val = x₁.val ++ x₂.val) (hy : y.val = y₁.val ++ y₂.val)
    (hl : x₁.length = y₁.length) :
    linear_fma_f32 fade x₁ y₁ ⦃ fun r₁ => linear_fma_f32 r₁.1 x₂ y₂ ⦃ fun r₂ =>
      linear_fma_f32 fade x y ⦃ fun r =>
        r₂.1 = r.1 ∧ r₁.2.val ++ r₂.2.val = r.2.val ⦄ ⦄ ⦄ :=
  block_f32_append _ _ linear_step_fma_f32_eq fade x₁ x₂ x y₁ y₂ y hx hy hl

/-- **Two fused equal-power blocks join**: the same for `equal_power_fma_f32`. -/
theorem equal_power_fma_f32_append (fade : StateF32) (x₁ x₂ x y₁ y₂ y : Slice Float32)
    (hx : x.val = x₁.val ++ x₂.val) (hy : y.val = y₁.val ++ y₂.val)
    (hl : x₁.length = y₁.length) :
    equal_power_fma_f32 fade x₁ y₁ ⦃ fun r₁ => equal_power_fma_f32 r₁.1 x₂ y₂ ⦃ fun r₂ =>
      equal_power_fma_f32 fade x y ⦃ fun r =>
        r₂.1 = r.1 ∧ r₁.2.val ++ r₂.2.val = r.2.val ⦄ ⦄ ⦄ :=
  block_f32_append _ _ equal_power_step_fma_f32_eq fade x₁ x₂ x y₁ y₂ y hx hy hl

end conjure_dsp_lib.crossfade

end
