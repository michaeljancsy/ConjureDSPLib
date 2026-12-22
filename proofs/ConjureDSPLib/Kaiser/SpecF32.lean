module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Special.BesselF32
public import ConjureDSPLib.Complex.BridgeF32
public import ConjureDSPLib.MidSide.BridgeF32
public import ConjureDSPLib.Noise.Basic
public import ConjureDSPLib.Kaiser.Basic

/-!
# The Kaiser window design in f32: what the translated Rust does

About the `_f32` functions of `src/kaiser.rs`, as Aeneas translated them, each operation in Lean's
`Float32` (IEEE binary32), with libm's `powf`, `sqrtf` and `sinf` modeled as unknown functions. This
file proves that each function never fails, for any arguments, and what it returns:

1. `beta_f32_eq`: `shape_f32 A`.
2. `order_f32_eq`: `roundUp_f32 q` with `q = orderArg_f32 A dw`.
3. `window_f32_eq`: entry `i` of the slice becomes `windowEntry_f32 m β i`, `m + 1` being the
   length.
4. `low_pass_f32_eq`: entry `i` becomes `tap_f32 m wc β i`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.gain (castNat_f32 usize_toFloat32_eq_castNat_f32)
open conjure_dsp_lib.complex (zero_f32 one_f32)
open conjure_dsp_lib.mid_side (half_f32)

namespace conjure_dsp_lib.kaiser

/-! ## The shape parameter and the order -/

/-- `β` in binary32, for an attenuation `A`: `0.1102 * (A - 8.7)` if `A > 50.0`;
`0.5842 * pow(d, 0.4) + 0.07886 * d` with `d = A - 21.0` if `21.0 ≤ A ≤ 50.0`; else `0.0`. -/
def shape_f32 (A : Float32) : Float32 :=
  if A > Float32.ofBits 1112014848 then
    Float32.ofBits 1038200970 * (A - Float32.ofBits 1091253043)
  else if A ≥ Float32.ofBits 1101529088 then
    let d := A - Float32.ofBits 1101529088
    Float32.ofBits 1058377250 * libm.powModel_f32 d (Float32.ofBits 1053609165) +
      Float32.ofBits 1033994586 * d
  else zero_f32

/-- **`beta_f32` never fails and returns `shape_f32 A`.** -/
theorem beta_f32_eq (A : Float32) : beta_f32 A = ok (shape_f32 A) := by
  unfold beta_f32 shape_f32
  split
  · rfl
  · split
    · simp only [libm.math.powf.powf, bind_ok]
      rfl
    · rfl

/-- The order before rounding up, in binary32: `(A - 8.0) / (2.285 * dw)`. -/
def orderArg_f32 (A dw : Float32) : Float32 :=
  (A - Float32.ofBits 1090519040) / (Float32.ofBits 1074937201 * dw)

/-- The rounding up as the code does it: with `m = q as usize`, `m + 1` if `m` is below the largest
`usize` and `(m as f32) < q`, else `m`. -/
def roundUp_f32 (q : Float32) : ℕ :=
  let m := (Float32.toUScalar .Usize q).val
  if m < USize.size - 1 ∧ castNat_f32 m < q then m + 1 else m

/-- **`order_f32` never fails and returns `roundUp_f32 (orderArg_f32 A dw)`.** -/
theorem order_f32_eq (A dw : Float32) :
    order_f32 A dw ⦃ r => r.val = roundUp_f32 (orderArg_f32 A dw) ⦄ := by
  have hmax : (core.num.Usize.MAX).val = USize.size - 1 := usize_max_eq
  have key : ∀ q : Float32, (if Float32.toUScalar .Usize q < core.num.Usize.MAX then
      (if castNat_f32 (Float32.toUScalar .Usize q).val < q then Float32.toUScalar .Usize q + 1#usize
        else ok (Float32.toUScalar .Usize q)) else ok (Float32.toUScalar .Usize q))
      ⦃ r => r.val = roundUp_f32 q ⦄ := by
    intro q
    unfold roundUp_f32
    dsimp only
    generalize Float32.toUScalar .Usize q = m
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
  unfold order_f32
  simp only [lift, bind_ok, usize_toFloat32_eq_castNat_f32]
  exact key (orderArg_f32 A dw)

/-! ## The window and the filter -/

/-- The center `α = m / 2` of a window of order `m`, in binary32: `(m as f32) * 0.5`. -/
def center_f32 (m : ℕ) : Float32 := castNat_f32 m * half_f32

/-- How far entry `i` is from the center, in binary32: `(i as f32) - α`. -/
def offset_f32 (m i : ℕ) : Float32 := castNat_f32 i - center_f32 m

/-- The argument of the square root at entry `i`: `1.0 - r * r` with `r = (i - α) / α`. -/
def sqrtArg_f32 (m i : ℕ) : Float32 :=
  let r := offset_f32 m i / center_f32 m
  one_f32 - r * r

/-- **Entry `i` of the Kaiser window** of order `m` (length `m + 1`) and shape `β`, in binary32:
`I₀(β * sqrt(t)) / I₀(β)` with `t = sqrtArg_f32 m i`, `I₀` the crate's (`special.i0_f32`); for
`m = 0`, `1.0`. -/
def windowEntry_f32 (m : ℕ) (β : Float32) (i : ℕ) : Float32 :=
  if m = 0 then one_f32
  else special.i0_f32 (β * libm.sqrtModel_f32 (sqrtArg_f32 m i)) / special.i0_f32 β

/-- Entry `i` of the ideal low-pass response, in binary32: with `d = |i - α|`, `wc / PI` if
`d == 0.0`, else `sin(wc * d) / (PI * d)`. -/
def idealEntry_f32 (m : ℕ) (wc : Float32) (i : ℕ) : Float32 :=
  let d := core.f32.abs (offset_f32 m i)
  if d == zero_f32 then wc / core.f32.consts.PI
  else libm.sinModel_f32 (wc * d) / (core.f32.consts.PI * d)

/-- **Tap `i` of the filter** of order `m`, in binary32: the ideal response times the window. -/
def tap_f32 (m : ℕ) (wc β : Float32) (i : ℕ) : Float32 :=
  idealEntry_f32 m wc i * windowEntry_f32 m β i

/-- The center is 0 only for order 0 (for every `m` a `usize` can hold). -/
theorem center_f32_beq_zero (m : ℕ) (hm : m ≤ 2 ^ 64) :
    (center_f32 m == zero_f32) = decide (m = 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · decide
  · have hc := gain.isFinite_castNat_f32 m hm
    have h1 := gain.one_le_real_castNat_f32 m h hm
    have hhalf : (1 / 2 : ℝ) ≤ real_f32 (castNat_f32 m) * real_f32 half_f32 := by
      rw [mid_side.real_f32_half]; linarith
    have hf : (center_f32 m).isFinite = true := by
      apply isFinite_mul_f32 _ _ hc mid_side.half_isFinite_f32
      have := abs_real_le_maxFinite_f32 _ hc
      rw [abs_of_pos (by linarith)] at this
      rw [abs_of_pos (by linarith), mid_side.real_f32_half]
      linarith
    have h2 : 0 < real_f32 (center_f32 m) := by
      have hg : FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt
          FloatLib.Floats.Formats.BinaryInterchange.FloatFormat.binary32 (1 / 2 : ℝ) = 1 / 2 := by
        rw [← mid_side.real_f32_half]
        exact complex.roundAt_real_f32 _ mid_side.half_isFinite_f32
      have := FloatLib.Floats.Formats.BinaryInterchange.Model.roundAt_mono
        FloatLib.Floats.Formats.BinaryInterchange.FloatFormat.binary32 hhalf
      rw [hg] at this
      unfold center_f32
      rw [real_mul_f32 _ _ hc mid_side.half_isFinite_f32 hf]
      linarith
    have h3 := complex.bne_zero_f32 _ hf h2.ne'
    simpa [bne, show m ≠ 0 by omega] using h3

/-- `window_at_f32` at entry `i` of a window of order `m` returns `windowEntry_f32 m β i`. -/
theorem window_at_f32_eq (m i : ℕ) (hm : m ≤ 2 ^ 64) (β : Float32) :
    window_at_f32 (offset_f32 m i) (center_f32 m) β (special.i0_f32 β) =
      ok (windowEntry_f32 m β i) := by
  unfold window_at_f32 windowEntry_f32
  change (if (center_f32 m == zero_f32) = true then _ else _) = _
  rw [center_f32_beq_zero m hm]
  by_cases h : m = 0
  · simp only [h, decide_true, ↓reduceIte]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, libm.math.sqrt.sqrtf, bind_ok]
    rw [special.bessel_i0_f32_eq, bind_ok]
    rfl

/-- `ideal_at_f32` at entry `i` returns `idealEntry_f32 m wc i`. -/
theorem ideal_at_f32_eq (m i : ℕ) (wc : Float32) :
    ideal_at_f32 (offset_f32 m i) wc = ok (idealEntry_f32 m wc i) := by
  unfold ideal_at_f32 idealEntry_f32
  simp only [lift, bind_ok, libm.math.sinf.sinf]
  change (if (core.f32.abs (offset_f32 m i) == zero_f32) = true then _ else _) = _
  split <;> rfl

/-- The window's loop, from 0: never fails and sets every entry. -/
theorem window_f32_loop_spec (window : Slice Float32) (β : Float32) (m : ℕ)
    (hm : window.length = m + 1) :
    window_f32_loop window β window.len (center_f32 m) (special.i0_f32 β) 0#usize ⦃ r =>
      r.val = (List.range (m + 1)).map (windowEntry_f32 m β) ⦄ := by
  have hU : window.length ≤ Usize.max := by scalar_tac
  have h64 : m ≤ 2 ^ 64 := by
    have := usize_max_lt
    omega
  unfold window_f32_loop
  apply loop.spec_decr_nat (fun x => m + 1 - x.2.val)
    (fun x => x.1.length = m + 1 ∧ x.2.val ≤ m + 1 ∧
      x.1.val = (List.range x.2.val).map (windowEntry_f32 m β) ++ window.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [window_f32_loop.body, lift, bind_ok, usize_toFloat32_eq_castNat_f32]
    split
    · rename_i hlt
      have hjm : j.val < m + 1 := by scalar_tac
      have hat : window_at_f32 (Float32.sub (castNat_f32 j.val) (center_f32 m)) (center_f32 m) β
          (special.i0_f32 β) = ok (windowEntry_f32 m β j.val) := window_at_f32_eq m j.val h64 β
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

/-- **`window_f32` never fails**, for any arguments, keeps the length `L` of the slice, and sets
entry `i` to `windowEntry_f32 (L - 1) β i`. (An empty slice stays empty.) -/
theorem window_f32_eq (window : Slice Float32) (β : Float32) :
    window_f32 window β ⦃ r =>
      r.val = (List.range window.length).map (windowEntry_f32 (window.length - 1) β) ⦄ := by
  unfold window_f32
  dsimp only
  split
  · rename_i h
    have h0 : window.length = 0 := by simpa using congrArg UScalar.val h
    rw [WP.spec_ok, h0]
    exact List.eq_nil_of_length_eq_zero h0
  · rename_i h
    have h0 : window.length ≠ 0 := fun h' => h (UScalar.eq_of_val_eq (by simpa using h'))
    step as ⟨i, hi⟩
    simp only [lift, bind_ok, usize_toFloat32_eq_castNat_f32]
    rw [special.bessel_i0_f32_eq, bind_ok]
    have hiv : i.val = window.length - 1 := by scalar_tac
    have := window_f32_loop_spec window β i.val (by omega)
    rw [hiv, show window.length - 1 + 1 = window.length by omega] at this
    rw [hiv]
    exact this

/-- The filter's loop, from 0: never fails and sets every tap. -/
theorem low_pass_f32_loop_spec (kernel : Slice Float32) (wc β : Float32) (m : ℕ)
    (hm : kernel.length = m + 1) :
    low_pass_f32_loop kernel wc β kernel.len (center_f32 m) (special.i0_f32 β) 0#usize ⦃ r =>
      r.val = (List.range (m + 1)).map (tap_f32 m wc β) ⦄ := by
  have hU : kernel.length ≤ Usize.max := by scalar_tac
  have h64 : m ≤ 2 ^ 64 := by
    have := usize_max_lt
    omega
  unfold low_pass_f32_loop
  apply loop.spec_decr_nat (fun x => m + 1 - x.2.val)
    (fun x => x.1.length = m + 1 ∧ x.2.val ≤ m + 1 ∧
      x.1.val = (List.range x.2.val).map (tap_f32 m wc β) ++ kernel.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [low_pass_f32_loop.body, lift, bind_ok, usize_toFloat32_eq_castNat_f32]
    split
    · rename_i hlt
      have hjm : j.val < m + 1 := by scalar_tac
      have hid : ideal_at_f32 (Float32.sub (castNat_f32 j.val) (center_f32 m)) wc =
          ok (idealEntry_f32 m wc j.val) := ideal_at_f32_eq m j.val wc
      have hat : window_at_f32 (Float32.sub (castNat_f32 j.val) (center_f32 m)) (center_f32 m) β
          (special.i0_f32 β) = ok (windowEntry_f32 m β j.val) := window_at_f32_eq m j.val h64 β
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

/-- **`low_pass_f32` never fails**, for any arguments, keeps the length `L` of the slice, and sets
entry `i` to `tap_f32 (L - 1) wc β i`. (An empty slice stays empty.) -/
theorem low_pass_f32_eq (kernel : Slice Float32) (wc β : Float32) :
    low_pass_f32 kernel wc β ⦃ r =>
      r.val = (List.range kernel.length).map (tap_f32 (kernel.length - 1) wc β) ⦄ := by
  unfold low_pass_f32
  dsimp only
  split
  · rename_i h
    have h0 : kernel.length = 0 := by simpa using congrArg UScalar.val h
    rw [WP.spec_ok, h0]
    exact List.eq_nil_of_length_eq_zero h0
  · rename_i h
    have h0 : kernel.length ≠ 0 := fun h' => h (UScalar.eq_of_val_eq (by simpa using h'))
    step as ⟨i, hi⟩
    simp only [lift, bind_ok, usize_toFloat32_eq_castNat_f32]
    rw [special.bessel_i0_f32_eq, bind_ok]
    have hiv : i.val = kernel.length - 1 := by scalar_tac
    have := low_pass_f32_loop_spec kernel wc β i.val (by omega)
    rw [hiv, show kernel.length - 1 + 1 = kernel.length by omega] at this
    rw [hiv]
    exact this

end conjure_dsp_lib.kaiser

end
