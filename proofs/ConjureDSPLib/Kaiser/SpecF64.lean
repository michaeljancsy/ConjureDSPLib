module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Special.BesselF64
public import ConjureDSPLib.Complex.BridgeF64
public import ConjureDSPLib.MidSide.BridgeF64
public import ConjureDSPLib.Noise.Basic
public import ConjureDSPLib.Kaiser.Basic

/-!
# The Kaiser window design in f64: what the translated Rust does

About the `_f64` functions of `src/kaiser.rs`, as Aeneas translated them, each operation in Lean's
`Float` (IEEE binary64), with libm's `pow`, `sqrt` and `sin` modeled as unknown functions. This
file proves that each function never fails, for any arguments, and what it returns:

1. `beta_f64_eq`: `shape_f64 A`.
2. `order_f64_eq`: `roundUp_f64 q` with `q = orderArg_f64 A dw`.
3. `window_f64_eq`: entry `i` of the slice becomes `windowEntry_f64 m β i`, `m + 1` being the
   length.
4. `low_pass_f64_eq`: entry `i` becomes `tap_f64 m wc β i`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.gain (castNat_f64 usize_toFloat_eq_castNat_f64)
open conjure_dsp_lib.complex (zero_f64 one_f64)
open conjure_dsp_lib.mid_side (half_f64)

namespace conjure_dsp_lib.kaiser

/-! ## The shape parameter and the order -/

/-- `β` in binary64, for an attenuation `A`: `0.1102 * (A - 8.7)` if `A > 50.0`;
`0.5842 * pow(d, 0.4) + 0.07886 * d` with `d = A - 21.0` if `21.0 ≤ A ≤ 50.0`; else `0.0`. -/
def shape_f64 (A : Float) : Float :=
  if A > Float.ofBits 0x4049000000000000 then
    Float.ofBits 4592605167526144587 * (A - Float.ofBits 4621087282649523814)
  else if A ≥ Float.ofBits 0x4035000000000000 then
    let d := A - Float.ofBits 0x4035000000000000
    Float.ofBits 4603437225349896104 * libm.powModel_f64 d (Float.ofBits 4600877379321698714) +
      Float.ofBits 4590346882528995925 * d
  else zero_f64

/-- **`beta_f64` never fails and returns `shape_f64 A`.** -/
theorem beta_f64_eq (A : Float) : beta_f64 A = ok (shape_f64 A) := by
  unfold beta_f64 shape_f64
  split
  · rfl
  · split
    · simp only [libm.math.pow.pow, bind_ok]
      rfl
    · rfl

/-- The order before rounding up, in binary64: `(A - 8.0) / (2.285 * dw)`. -/
def orderArg_f64 (A dw : Float) : Float :=
  (A - Float.ofBits 0x4020000000000000) / (Float.ofBits 4612327781374288200 * dw)

/-- The rounding up as the code does it: with `m = q as usize`, `m + 1` if `m` is below the largest
`usize` and `(m as f64) < q`, else `m`. -/
def roundUp_f64 (q : Float) : ℕ :=
  let m := (Float.toUScalar .Usize q).val
  if m < USize.size - 1 ∧ castNat_f64 m < q then m + 1 else m

/-- **`order_f64` never fails and returns `roundUp_f64 (orderArg_f64 A dw)`.** -/
theorem order_f64_eq (A dw : Float) :
    order_f64 A dw ⦃ r => r.val = roundUp_f64 (orderArg_f64 A dw) ⦄ := by
  have hmax : (core.num.Usize.MAX).val = USize.size - 1 := usize_max_eq
  have key : ∀ q : Float, (if Float.toUScalar .Usize q < core.num.Usize.MAX then
      (if castNat_f64 (Float.toUScalar .Usize q).val < q then Float.toUScalar .Usize q + 1#usize
        else ok (Float.toUScalar .Usize q)) else ok (Float.toUScalar .Usize q))
      ⦃ r => r.val = roundUp_f64 q ⦄ := by
    intro q
    unfold roundUp_f64
    dsimp only
    generalize Float.toUScalar .Usize q = m
    split
    · rename_i h1
      have h1' : m.val < USize.size - 1 := by rw [← hmax]; exact h1
      split
      · rename_i h2
        rw [ite_eq_left ⟨h1', h2⟩]
        have hle : m.val + 1 ≤ Usize.max := by rw [usize_max_eq]; omega
        step as ⟨r, hr⟩
        exact hr
      · rename_i h2
        rw [WP.spec_ok, ite_eq_right (fun h => h2 h.2)]
    · rename_i h1
      have h1' : ¬ m.val < USize.size - 1 := by rw [← hmax]; exact h1
      rw [WP.spec_ok, ite_eq_right (fun h => h1' h.1)]
  unfold order_f64
  simp only [lift, bind_ok, usize_toFloat_eq_castNat_f64]
  exact key (orderArg_f64 A dw)

/-! ## The window and the filter -/

/-- The center `α = m / 2` of a window of order `m`, in binary64: `(m as f64) * 0.5`. -/
def center_f64 (m : ℕ) : Float := castNat_f64 m * half_f64

/-- How far entry `i` is from the center, in binary64: `(i as f64) - α`. -/
def offset_f64 (m i : ℕ) : Float := castNat_f64 i - center_f64 m

/-- The argument of the square root at entry `i`: `1.0 - r * r` with `r = (i - α) / α`. -/
def sqrtArg_f64 (m i : ℕ) : Float :=
  let r := offset_f64 m i / center_f64 m
  one_f64 - r * r

/-- **Entry `i` of the Kaiser window** of order `m` (length `m + 1`) and shape `β`, in binary64:
`I₀(β * sqrt(t)) / I₀(β)` with `t = sqrtArg_f64 m i`, `I₀` the crate's (`special.i0_f64`); for
`m = 0`, `1.0`. -/
def windowEntry_f64 (m : ℕ) (β : Float) (i : ℕ) : Float :=
  if m = 0 then one_f64
  else special.i0_f64 (β * libm.sqrtModel_f64 (sqrtArg_f64 m i)) / special.i0_f64 β

/-- Entry `i` of the ideal low-pass response, in binary64: with `d = |i - α|`, `wc / PI` if
`d == 0.0`, else `sin(wc * d) / (PI * d)`. -/
def idealEntry_f64 (m : ℕ) (wc : Float) (i : ℕ) : Float :=
  let d := core.f64.abs (offset_f64 m i)
  if d == zero_f64 then wc / core.f64.consts.PI
  else libm.sinModel_f64 (wc * d) / (core.f64.consts.PI * d)

/-- **Tap `i` of the filter** of order `m`, in binary64: the ideal response times the window. -/
def tap_f64 (m : ℕ) (wc β : Float) (i : ℕ) : Float :=
  idealEntry_f64 m wc i * windowEntry_f64 m β i

/-- The center is 0 only for order 0 (for every `m` a `usize` can hold). -/
theorem center_f64_beq_zero (m : ℕ) (hm : m ≤ 2 ^ 64) :
    (center_f64 m == zero_f64) = decide (m = 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · decide
  · have hc := gain.isFinite_castNat_f64 m hm
    have h1 := gain.one_le_real_castNat_f64 m h hm
    have hhalf : (1 / 2 : ℝ) ≤ real_f64 (castNat_f64 m) * real_f64 half_f64 := by
      rw [mid_side.real_f64_half]; linarith
    have hf : (center_f64 m).isFinite = true := by
      apply isFinite_mul_f64 _ _ hc mid_side.half_isFinite_f64
      have := abs_real_le_maxFinite_f64 _ hc
      rw [abs_of_pos (by linarith)] at this
      rw [abs_of_pos (by linarith), mid_side.real_f64_half]
      linarith
    have h2 : 0 < real_f64 (center_f64 m) := by
      have hg : FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt
          FloatLib.Floats.Formats.BinaryInterchange.FloatFormat.binary64 (1 / 2 : ℝ) = 1 / 2 := by
        rw [← mid_side.real_f64_half]
        exact complex.roundAt_real_f64 _ mid_side.half_isFinite_f64
      have := FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt_mono
        FloatLib.Floats.Formats.BinaryInterchange.FloatFormat.binary64 hhalf
      rw [hg] at this
      unfold center_f64
      rw [real_mul_f64 _ _ hc mid_side.half_isFinite_f64 hf]
      linarith
    have h3 := complex.bne_zero_f64 _ hf h2.ne'
    simpa [bne, show m ≠ 0 by omega] using h3

/-- `window_at_f64` at entry `i` of a window of order `m` returns `windowEntry_f64 m β i`. -/
theorem window_at_f64_eq (m i : ℕ) (hm : m ≤ 2 ^ 64) (β : Float) :
    window_at_f64 (offset_f64 m i) (center_f64 m) β (special.i0_f64 β) =
      ok (windowEntry_f64 m β i) := by
  unfold window_at_f64 windowEntry_f64
  change (if (center_f64 m == zero_f64) = true then _ else _) = _
  rw [center_f64_beq_zero m hm]
  by_cases h : m = 0
  · simp only [h, decide_true, ↓reduceIte]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, libm.math.sqrt.sqrt, bind_ok]
    rw [special.bessel_i0_f64_eq, bind_ok]
    rfl

/-- `ideal_at_f64` at entry `i` returns `idealEntry_f64 m wc i`. -/
theorem ideal_at_f64_eq (m i : ℕ) (wc : Float) :
    ideal_at_f64 (offset_f64 m i) wc = ok (idealEntry_f64 m wc i) := by
  unfold ideal_at_f64 idealEntry_f64
  simp only [lift, bind_ok, libm.math.sin.sin]
  change (if (core.f64.abs (offset_f64 m i) == zero_f64) = true then _ else _) = _
  split <;> rfl

/-- The window's loop, from 0: never fails and sets every entry. -/
theorem window_f64_loop_spec (β : Float) (window : Slice Float) (m : ℕ)
    (hm : window.length = m + 1) :
    window_f64_loop β window window.len (center_f64 m) (special.i0_f64 β) 0#usize ⦃ r =>
      r.val = (List.range (m + 1)).map (windowEntry_f64 m β) ⦄ := by
  have hU : window.length ≤ Usize.max := by scalar_tac
  have h64 : m ≤ 2 ^ 64 := by
    have := usize_max_lt
    omega
  unfold window_f64_loop
  apply loop.spec_decr_nat (fun x => m + 1 - x.2.val)
    (fun x => x.1.length = m + 1 ∧ x.2.val ≤ m + 1 ∧
      x.1.val = (List.range x.2.val).map (windowEntry_f64 m β) ++ window.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [window_f64_loop.body, lift, bind_ok, usize_toFloat_eq_castNat_f64]
    split
    · rename_i hlt
      have hjm : j.val < m + 1 := by scalar_tac
      have hat : window_at_f64 (Float.sub (castNat_f64 j.val) (center_f64 m)) (center_f64 m) β
          (special.i0_f64 β) = ok (windowEntry_f64 m β j.val) := window_at_f64_eq m j.val h64 β
      rw [hat, bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨k, hk⟩
      refine ⟨by simp [ho1, hl], by scalar_tac, ?_, by scalar_tac⟩
      rw [ho1, Slice.set_val_eq, ho, hk, noise.set_append_drop _ _ _ (by simp) (by scalar_tac),
        List.range_succ, List.map_append, List.append_assoc]
      rfl
    · rename_i hge
      have hjm : j.val = m + 1 := by scalar_tac
      rw [WP.spec_ok]
      dsimp only
      rw [ho, hjm, List.drop_eq_nil_of_le (by scalar_tac), List.append_nil]
  · exact ⟨hm, Nat.zero_le _, by simp⟩

/-- **`window_f64` never fails**, for any arguments, keeps the length `L` of the slice, and sets
entry `i` to `windowEntry_f64 (L - 1) β i`. (An empty slice stays empty.) -/
theorem window_f64_eq (β : Float) (window : Slice Float) :
    window_f64 β window ⦃ r =>
      r.val = (List.range window.length).map (windowEntry_f64 (window.length - 1) β) ⦄ := by
  unfold window_f64
  dsimp only
  split
  · rename_i h
    have h0 : window.length = 0 := by simpa using congrArg UScalar.val h
    rw [WP.spec_ok, h0]
    exact List.eq_nil_of_length_eq_zero h0
  · rename_i h
    have h0 : window.length ≠ 0 := fun h' => h (UScalar.eq_of_val_eq (by simpa using h'))
    step as ⟨i, hi⟩
    simp only [lift, bind_ok, usize_toFloat_eq_castNat_f64]
    rw [special.bessel_i0_f64_eq, bind_ok]
    have hiv : i.val = window.length - 1 := by scalar_tac
    have := window_f64_loop_spec β window i.val (by omega)
    rw [hiv, show window.length - 1 + 1 = window.length by omega] at this
    rw [hiv]
    exact this

/-- The filter's loop, from 0: never fails and sets every tap. -/
theorem low_pass_f64_loop_spec (wc β : Float) (kernel : Slice Float) (m : ℕ)
    (hm : kernel.length = m + 1) :
    low_pass_f64_loop wc β kernel kernel.len (center_f64 m) (special.i0_f64 β) 0#usize ⦃ r =>
      r.val = (List.range (m + 1)).map (tap_f64 m wc β) ⦄ := by
  have hU : kernel.length ≤ Usize.max := by scalar_tac
  have h64 : m ≤ 2 ^ 64 := by
    have := usize_max_lt
    omega
  unfold low_pass_f64_loop
  apply loop.spec_decr_nat (fun x => m + 1 - x.2.val)
    (fun x => x.1.length = m + 1 ∧ x.2.val ≤ m + 1 ∧
      x.1.val = (List.range x.2.val).map (tap_f64 m wc β) ++ kernel.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [low_pass_f64_loop.body, lift, bind_ok, usize_toFloat_eq_castNat_f64]
    split
    · rename_i hlt
      have hjm : j.val < m + 1 := by scalar_tac
      have hid : ideal_at_f64 (Float.sub (castNat_f64 j.val) (center_f64 m)) wc =
          ok (idealEntry_f64 m wc j.val) := ideal_at_f64_eq m j.val wc
      have hat : window_at_f64 (Float.sub (castNat_f64 j.val) (center_f64 m)) (center_f64 m) β
          (special.i0_f64 β) = ok (windowEntry_f64 m β j.val) := window_at_f64_eq m j.val h64 β
      rw [hid, bind_ok, hat, bind_ok]
      step as ⟨o1, ho1⟩
      step as ⟨k, hk⟩
      refine ⟨by simp [ho1, hl], by scalar_tac, ?_, by scalar_tac⟩
      rw [ho1, Slice.set_val_eq, ho, hk, noise.set_append_drop _ _ _ (by simp) (by scalar_tac),
        List.range_succ, List.map_append, List.append_assoc]
      rfl
    · rename_i hge
      have hjm : j.val = m + 1 := by scalar_tac
      rw [WP.spec_ok]
      dsimp only
      rw [ho, hjm, List.drop_eq_nil_of_le (by scalar_tac), List.append_nil]
  · exact ⟨hm, Nat.zero_le _, by simp⟩

/-- **`low_pass_f64` never fails**, for any arguments, keeps the length `L` of the slice, and sets
entry `i` to `tap_f64 (L - 1) wc β i`. (An empty slice stays empty.) -/
theorem low_pass_f64_eq (wc β : Float) (kernel : Slice Float) :
    low_pass_f64 wc β kernel ⦃ r =>
      r.val = (List.range kernel.length).map (tap_f64 (kernel.length - 1) wc β) ⦄ := by
  unfold low_pass_f64
  dsimp only
  split
  · rename_i h
    have h0 : kernel.length = 0 := by simpa using congrArg UScalar.val h
    rw [WP.spec_ok, h0]
    exact List.eq_nil_of_length_eq_zero h0
  · rename_i h
    have h0 : kernel.length ≠ 0 := fun h' => h (UScalar.eq_of_val_eq (by simpa using h'))
    step as ⟨i, hi⟩
    simp only [lift, bind_ok, usize_toFloat_eq_castNat_f64]
    rw [special.bessel_i0_f64_eq, bind_ok]
    have hiv : i.val = kernel.length - 1 := by scalar_tac
    have := low_pass_f64_loop_spec wc β kernel i.val (by omega)
    rw [hiv, show kernel.length - 1 + 1 = kernel.length by omega] at this
    rw [hiv]
    exact this

end conjure_dsp_lib.kaiser

end
