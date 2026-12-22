module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Complex.BridgeF32
public import ConjureDSPLib.Kaiser.SpecF64

/-!
# The Kaiser window design in f32: what the translated Rust does

About the `_f32` functions of `src/kaiser.rs`, as Aeneas translated them. `beta_f32` and `order_f32`
compute in Lean's `Float32` (IEEE binary32), with libm's `powf` modeled as an unknown function;
`window_f32` and `low_pass_f32` compute in binary64 and round the finished values.
`Float32.castToFloat` and `Float.castToFloat32` are Aeneas's models of Rust's `as f64` and `as f32`.
This file proves that each function never fails, for any arguments, and what it returns:

1. `beta_f32_eq`: `shape_f32 A`.
2. `order_f32_eq`: `roundUp_f32 q` with `q = orderArg_f32 A dw`.
3. `window_f32_eq`: entry `i` of the slice becomes `windowEntry_f32 m β i`, `m + 1` being the
   length: the entry of `window_f64`, rounded.
4. `low_pass_f32_eq`: entry `i` becomes `tap_f32 m wc β i`: the tap of `low_pass_f64`, rounded.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.gain (castNat_f32 usize_toFloat32_eq_castNat_f32)
open conjure_dsp_lib.gain (usize_toFloat_eq_castNat_f64 castNat_f64)
open conjure_dsp_lib.complex (zero_f32)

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

/-- **Entry `i` of the Kaiser window** of order `m` (length `m + 1`) and shape `β`, in binary32:
`windowEntry_f64` for `β` converted to binary64, rounded to binary32. -/
def windowEntry_f32 (m : ℕ) (β : Float32) (i : ℕ) : Float32 :=
  Float.castToFloat32 (windowEntry_f64 m (Float32.castToFloat β) i)

/-- **Tap `i` of the filter** of order `m`, in binary32: `tap_f64` for `wc` and `β` converted to
binary64, rounded to binary32. -/
def tap_f32 (m : ℕ) (wc β : Float32) (i : ℕ) : Float32 :=
  Float.castToFloat32 (tap_f64 m (Float32.castToFloat wc) (Float32.castToFloat β) i)

/-- The window's loop, from 0: never fails and sets every entry. -/
theorem window_f32_loop_spec (β : Float) (window : Slice Float32) (m : ℕ)
    (hm : window.length = m + 1) :
    window_f32_loop window window.len β (center_f64 m) (special.i0_f64 β) 0#usize ⦃ r =>
      r.val = (List.range (m + 1)).map
        (fun i => Float.castToFloat32 (windowEntry_f64 m β i)) ⦄ := by
  have hU : window.length ≤ Usize.max := by scalar_tac
  have h64 : m ≤ 2 ^ 64 := by
    have := usize_max_lt
    omega
  unfold window_f32_loop
  apply loop.spec_decr_nat (fun x => m + 1 - x.2.val)
    (fun x => x.1.length = m + 1 ∧ x.2.val ≤ m + 1 ∧
      x.1.val = (List.range x.2.val).map
        (fun i => Float.castToFloat32 (windowEntry_f64 m β i)) ++ window.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [window_f32_loop.body, lift, bind_ok, usize_toFloat_eq_castNat_f64]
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

/-- **`window_f32` never fails**, for any arguments, keeps the length `L` of the slice, and sets
entry `i` to `windowEntry_f32 (L - 1) β i`: the entry `window_f64` gives for the same length and
`β` converted to binary64, rounded once. (An empty slice stays empty.) -/
theorem window_f32_eq (β : Float32) (window : Slice Float32) :
    window_f32 β window ⦃ r =>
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
    simp only [lift, bind_ok]
    step as ⟨i, hi⟩
    simp only [usize_toFloat_eq_castNat_f64]
    rw [special.bessel_i0_f64_eq, bind_ok]
    have hiv : i.val = window.length - 1 := by scalar_tac
    have := window_f32_loop_spec (Float32.castToFloat β) window i.val (by omega)
    rw [hiv, show window.length - 1 + 1 = window.length by omega] at this
    rw [hiv]
    exact this

/-- The filter's loop, from 0: never fails and sets every tap. -/
theorem low_pass_f32_loop_spec (wc β : Float) (kernel : Slice Float32) (m : ℕ)
    (hm : kernel.length = m + 1) :
    low_pass_f32_loop kernel kernel.len wc β (center_f64 m) (special.i0_f64 β) 0#usize ⦃ r =>
      r.val = (List.range (m + 1)).map
        (fun i => Float.castToFloat32 (tap_f64 m wc β i)) ⦄ := by
  have hU : kernel.length ≤ Usize.max := by scalar_tac
  have h64 : m ≤ 2 ^ 64 := by
    have := usize_max_lt
    omega
  unfold low_pass_f32_loop
  apply loop.spec_decr_nat (fun x => m + 1 - x.2.val)
    (fun x => x.1.length = m + 1 ∧ x.2.val ≤ m + 1 ∧
      x.1.val = (List.range x.2.val).map
        (fun i => Float.castToFloat32 (tap_f64 m wc β i)) ++ kernel.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [low_pass_f32_loop.body, lift, bind_ok, usize_toFloat_eq_castNat_f64]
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

/-- **`low_pass_f32` never fails**, for any arguments, keeps the length `L` of the slice, and sets
entry `i` to `tap_f32 (L - 1) wc β i`: the tap `low_pass_f64` gives for the same length and `wc`
and `β` converted to binary64, rounded once. (An empty slice stays empty.) -/
theorem low_pass_f32_eq (wc β : Float32) (kernel : Slice Float32) :
    low_pass_f32 wc β kernel ⦃ r =>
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
    simp only [lift, bind_ok]
    step as ⟨i, hi⟩
    simp only [usize_toFloat_eq_castNat_f64]
    rw [special.bessel_i0_f64_eq, bind_ok]
    have hiv : i.val = kernel.length - 1 := by scalar_tac
    have := low_pass_f32_loop_spec (Float32.castToFloat wc) (Float32.castToFloat β) kernel i.val
      (by omega)
    rw [hiv, show kernel.length - 1 + 1 = kernel.length by omega] at this
    rw [hiv]
    exact this

end conjure_dsp_lib.kaiser

end
