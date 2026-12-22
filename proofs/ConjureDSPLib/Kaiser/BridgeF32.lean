module

public import ConjureDSPLib.Kaiser.SpecF32
public import ConjureDSPLib.Kaiser.BridgeF64
public import ConjureDSPLib.Delay.InterpInputF32

/-!
# The Kaiser window design in f32: exact facts

About the values `SpecF32.lean` says the code computes:

1. **The order.** `order_f32_ceil`: for a finite `q = orderArg_f32 A dw` of value `Q`, the order is
   `⌈Q⌉₊` (0 for a negative `Q`), at most the largest `usize`. `order_f32_zero`: it is 0 whenever
   `0 < q` is false (a NaN included); `order_f32_inf`: for `q = +∞` it is the largest `usize`.
2. **Symmetry.** `window_f32_symm`, `low_pass_f32_symm`: up to length `2^53`, entries `i` and
   `L - 1 - i` are the same float, whatever libm's `sqrt` and `sin` return.
3. **The center and the ends.** `low_pass_f32_center`: the center tap of an odd length is
   `(wc / PI) * w` computed in binary64 and rounded, `w` the center of the binary64 window.
   `windowEntry_f32_center`, `windowEntry_f32_first`: if libm's `sqrt` gives 1 for 1 and 0 for 0,
   the window is exactly 1 at the center and `1 / I₀(β)`, computed in binary64 and rounded, at the
   ends.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.gain (castNat_f32)
open conjure_dsp_lib.complex (one_f32 zero_f64 one_f64)

namespace conjure_dsp_lib.kaiser

/-! ## The order -/

/-- A finite binary32 number of at least `2^24` is a whole number. -/
theorem exists_nat_of_large_f32 (q : Float32) (hq : q.isFinite = true)
    (h : (2 : ℝ) ^ 24 ≤ real_f32 q) : ∃ k : ℕ, real_f32 q = k := by
  have hc := special.unpack_canonical Float.Model.Format.binary32 q.toModel.toBits.toBitVec hq
  rw [real_f32_eq_unpack] at h ⊢
  exact exists_nat_of_large _ _ _ hc h

/-- For a finite `q` of value `Q` with `⌊Q⌋₊ ≤ 2^64`, the code's test `(m as f32) < q` with
`m = ⌊Q⌋₊` holds exactly when `m < Q`. -/
theorem castNat_floor_lt_iff_f32 (q : Float32) (hq : q.isFinite = true)
    (h64 : ⌊real_f32 q⌋₊ ≤ 2 ^ 64) :
    castNat_f32 ⌊real_f32 q⌋₊ < q ↔ ((⌊real_f32 q⌋₊ : ℕ) : ℝ) < real_f32 q := by
  rcases lt_or_ge (real_f32 q) 0 with hneg | h0
  · rw [Nat.floor_eq_zero.mpr (by linarith)]
    change (0 : Float32) < q ↔ _
    rw [delay.zero_lt_f32_iff_real q hq, Nat.cast_zero]
  · set m := ⌊real_f32 q⌋₊ with hm
    have hfl : (m : ℝ) ≤ real_f32 q := Nat.floor_le h0
    have hcf := gain.isFinite_castNat_f32 m h64
    rw [special.lt_iff_real_f32 _ _ hcf hq]
    rcases le_or_gt m (2 ^ 24) with h24 | h24
    · rw [gain.real_castNat_f32 m h24]
    · have hbig : (2 : ℝ) ^ 24 ≤ real_f32 q := by
        have : ((2 ^ 24 : ℕ) : ℝ) < m := by exact_mod_cast h24
        push_cast at this
        linarith
      obtain ⟨k, hk⟩ := exists_nat_of_large_f32 q hq hbig
      have hmk : m = k := by rw [hm, hk, Nat.floor_natCast]
      have hcq : real_f32 (castNat_f32 m) = real_f32 q := by
        rw [gain.real_castNat_f32_eq_roundAt m h64, hmk, ← hk]
        exact complex.roundAt_real_f32 q hq
      rw [hcq, hk, hmk]

/-- **The rounding up**: for a finite `q` of value `Q`, `roundUp_f32 q` is `⌈Q⌉₊`, `Q` rounded up
to a whole number and at least 0, or the largest `usize` if that is smaller. -/
theorem roundUp_f32_eq (q : Float32) (hq : q.isFinite = true) :
    roundUp_f32 q = min ⌈real_f32 q⌉₊ (USize.size - 1) := by
  rw [← ceil_of_floor]
  unfold roundUp_f32
  dsimp only
  rw [toUScalar_usize_val_f32 q hq]
  by_cases h : ⌊real_f32 q⌋₊ < USize.size - 1
  · have h64 : ⌊real_f32 q⌋₊ ≤ 2 ^ 64 := by
      have : USize.size ≤ 2 ^ 64 := by rcases USize.size_eq with h | h <;> rw [h] <;> norm_num
      omega
    rw [min_eq_left h.le]
    simp only [castNat_floor_lt_iff_f32 q hq h64]
  · rw [min_eq_right (not_lt.mp h)]
    simp

/-- `roundUp_f32 q` is 0 whenever the IEEE comparison `0 < q` is false. -/
theorem roundUp_f32_zero (q : Float32) (h : ¬ (0 : Float32) < q) : roundUp_f32 q = 0 := by
  have h0 : (Float32.toUScalar .Usize q).val = 0 := by
    by_contra hne
    exact h (delay.zero_lt_of_toUScalar_f32 q (by omega))
  unfold roundUp_f32
  dsimp only
  rw [h0]
  exact ite_eq_right fun hc => h hc.2

/-- **The order is the formula rounded up.** For every `A` and `dw` for which
`q = orderArg_f32 A dw`, that is `(A - 8.0) / (2.285 * dw)` in binary32, is finite, of value `Q`:
`order_f32 A dw` is `⌈Q⌉₊` (0 when `Q < 0`), or the largest `usize` if that is smaller. -/
theorem order_f32_ceil (A dw : Float32) (hq : (orderArg_f32 A dw).isFinite = true) :
    order_f32 A dw ⦃ r =>
      r.val = min ⌈real_f32 (orderArg_f32 A dw)⌉₊ (USize.size - 1) ⦄ := by
  rw [← roundUp_f32_eq _ hq]
  exact order_f32_eq A dw

/-- **The order is 0 when `q` is NaN or not above 0**: whenever the IEEE comparison `0 < q` is
false, `q = orderArg_f32 A dw`. -/
theorem order_f32_zero (A dw : Float32) (h : ¬ (0 : Float32) < orderArg_f32 A dw) :
    order_f32 A dw ⦃ r => r.val = 0 ⦄ := by
  rw [← roundUp_f32_zero _ h]
  exact order_f32_eq A dw

/-- When `q = orderArg_f32 A dw` is `+∞`, the order is the largest `usize`. -/
theorem order_f32_inf (A dw : Float32)
    (h : (orderArg_f32 A dw).toModel.unpack = .infinity .positive) :
    order_f32 A dw ⦃ r => r.val = USize.size - 1 ⦄ := by
  have : roundUp_f32 (orderArg_f32 A dw) = USize.size - 1 := by
    unfold roundUp_f32
    dsimp only
    rw [toUScalar_usize_val_inf_f32 _ h]
    simp
  rw [← this]
  exact order_f32_eq A dw

/-! ## Symmetry -/

/-- **The window is exactly symmetric.** For a slice of length `L ≤ 2^53` and any `β`, the result
of `window_f32` is its own reverse: entries `i` and `L - 1 - i` are the same float. -/
theorem window_f32_symm (β : Float32) (window : Slice Float32) (hL : window.length ≤ 2 ^ 53) :
    window_f32 β window ⦃ r => r.val.reverse = r.val ⦄ := by
  apply WP.spec_mono (window_f32_eq β window)
  intro r hr
  rw [hr]
  exact reverse_map_range _ _ fun i hi =>
    congrArg Float.castToFloat32 (windowEntry_f64_reflect _ i _ (by omega) (by omega))

/-- **The filter is exactly symmetric.** For a slice of length `L ≤ 2^53` and any `wc` and `β`,
the result of `low_pass_f32` is its own reverse: taps `i` and `L - 1 - i` are the same float. -/
theorem low_pass_f32_symm (wc β : Float32) (kernel : Slice Float32)
    (hL : kernel.length ≤ 2 ^ 53) :
    low_pass_f32 wc β kernel ⦃ r => r.val.reverse = r.val ⦄ := by
  apply WP.spec_mono (low_pass_f32_eq wc β kernel)
  intro r hr
  rw [hr]
  exact reverse_map_range _ _ fun i hi =>
    congrArg Float.castToFloat32 (tap_f64_reflect _ i _ _ (by omega) (by omega))

/-! ## The center and the ends -/

/-- **The center tap.** For a slice of odd length `2c + 1 ≤ 2^53`, tap `c` of the result of
`low_pass_f32` is `(wc / PI) * w`, computed in binary64 and rounded to binary32, with `wc` converted
to binary64 and `w` entry `c` of the binary64 window. -/
theorem low_pass_f32_center (wc β : Float32) (kernel : Slice Float32) (c : ℕ)
    (hL : kernel.length = 2 * c + 1) (hc : 2 * c + 1 ≤ 2 ^ 53) :
    low_pass_f32 wc β kernel ⦃ r =>
      r.val[c]? = some (Float.castToFloat32 (Float32.castToFloat wc / core.f64.consts.PI *
        windowEntry_f64 (2 * c) (Float32.castToFloat β) c)) ⦄ := by
  apply WP.spec_mono (low_pass_f32_eq wc β kernel)
  intro r hr
  rw [hr, hL, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_range (by omega),
    Option.map_some, tap_f32, tap_f64, idealEntry_f64_center c _ (by omega)]

/-- **The window is exactly 1 at the center** of an odd length `2c + 1 ≤ 2^53`, when libm's `sqrt`
gives 1 for 1 and `I₀(β)` as computed (in binary64) is finite. -/
theorem windowEntry_f32_center (c : ℕ) (β : Float32) (hc : 2 * c + 1 ≤ 2 ^ 53)
    (hsqrt : libm.sqrtModel_f64 one_f64 = one_f64)
    (hβ : (special.i0_f64 (Float32.castToFloat β)).isFinite = true) :
    windowEntry_f32 (2 * c) β c = one_f32 := by
  rw [windowEntry_f32, windowEntry_f64_center c _ hc hsqrt hβ]
  decide

/-- **The window is `1 / I₀(β)` at its first entry**, one binary64 division of the computed
`I₀(β)`, rounded to binary32, for order `1 ≤ m ≤ 2^53`, when libm's `sqrt` gives `+0` for `+0` and
`β`, converted to binary64, is finite. (By `window_f32_symm` the last entry is the same.) -/
theorem windowEntry_f32_first (m : ℕ) (β : Float32) (h1 : 1 ≤ m) (hm : m ≤ 2 ^ 53)
    (hsqrt : libm.sqrtModel_f64 zero_f64 = zero_f64)
    (hβ : (Float32.castToFloat β).isFinite = true) :
    windowEntry_f32 m β 0 =
      Float.castToFloat32 (one_f64 / special.i0_f64 (Float32.castToFloat β)) := by
  rw [windowEntry_f32, windowEntry_f64_first m _ h1 hm hsqrt hβ]

end conjure_dsp_lib.kaiser

end
