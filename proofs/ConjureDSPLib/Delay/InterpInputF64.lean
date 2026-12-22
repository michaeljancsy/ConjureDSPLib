module

public import ConjureDSPLib.Delay.InterpF64

/-!
# The interpolated delay read from delay 0 in f64

About `read_interp_with_input_f64` from `src/delay.rs`, as Aeneas translated it: the read of
`read_interp_f64` extended down to delay 0, where the sample is the input `x`. Write `L` for the
buffer's length and `p` for the position. This file proves:

1. `zero_lt_f64_iff`, `zero_lt_f64_iff_real`: which floats `d` pass the code's test `d > 0.0`
   (a positive finite one or `+∞`; for a finite `d`, exactly those of value above 0);
   `zero_lt_of_toUScalar_f64`: `d as usize ≥ 1` implies `0 < d`.
2. `read_interp_with_input_f64_short_buffer`, `read_interp_with_input_f64_nonpos`,
   `read_interp_with_input_f64_zero`, `read_interp_with_input_f64_ok`: with `L < 5` it returns
   `0`; with `L ≥ 5` and `delay > 0.0` false it returns `x`; it never fails.
3. `read_interp_with_input_f64_spec`: for `L ≥ 5` and `delay > 0.0`, with
   `(n, t) = interpPointIn_f64 L delay`, the result is exactly `lagrange4_f64 t xm1 x0 x1 x2`, where
   `xm1`, `x0`, `x1`, `x2` are the samples at delays `n - 1`, `n`, `n + 1`, `n + 2` (`tapIn`: `x` at
   delay 0; `1 ≤ n ≤ L - 3` by `interpPointIn_f64_fst_mem`).
4. `read_interp_with_input_f64_frac`: for a finite `delay` of value `D ≥ 0` and `5 ≤ L ≤ 2^53`,
   `t` is finite with value between -1 and 1; `n = 1` and `t` is `D - 1`, rounded, when `D < 1`;
   `n = ⌊D⌋` and `t = D - n` exactly when `1 ≤ D < L - 2`; and `n = L - 3`, `t = 1` when
   `D ≥ L - 2`; `interpPointIn_f64_inf`: the same `n` and `t` for `+∞`.
5. `read_interp_with_input_f64_eq_read_interp`, `read_interp_with_input_f64_eq_read_interp_of`:
   when `delay as usize` is at least 2 (a finite delay of value at least 2, or `+∞`), it returns
   exactly what `read_interp_f64` returns, whatever `x` is.
6. `read_interp_with_input_f64_whole`, `read_interp_with_input_f64_whole_eq_read`: at a
   whole-number delay `1 ≤ D ≤ L - 2`, with `L ≤ 2^53`, every sample in the buffer finite and, for
   `D = 1`, `x` finite, the result has the same value as the sample at delay `D`, the one
   `read_f64` returns.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib.Floats FloatLib.Floats.ExecFloat.Binary FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.gain (castNat_f64 usize_toFloat_eq_castNat_f64)

namespace conjure_dsp_lib.delay

/-! ### The test `delay > 0.0` -/

/-- **Which floats are above zero.** `0 < d` (IEEE comparison, the code's `d > 0.0`) holds exactly
when `d` is a positive finite number or `+∞`: it is false for a NaN, for both zeros, for a negative
number and for `-∞`. -/
theorem zero_lt_f64_iff (d : Float) :
    (0 : Float) < d ↔ (∃ m e h, d.toModel.unpack = .finite .positive m e h) ∨
      d.toModel.unpack = .infinity .positive := by
  show (Float.lt 0 d = true) ↔ _
  unfold Float.lt
  show decide ((0 : Float).toModel.unpack.lt d.toModel.unpack = true) = true ↔ _
  rw [show (0 : Float).toModel.unpack = .zero .positive from rfl, decide_eq_true_iff]
  cases d.toModel.unpack with
  | notANumber => simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare]
  | infinity s =>
    cases s <;> simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare]
  | zero s => cases s <;> simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare]
  | finite s m e hm =>
    cases s <;> simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare, hm]

/-- For a finite `d`, `0 < d` (IEEE comparison) holds exactly when the value of `d` is above 0. -/
theorem zero_lt_f64_iff_real (d : Float) (hd : d.isFinite = true) :
    (0 : Float) < d ↔ 0 < real_f64 d := by
  rw [zero_lt_f64_iff, real_f64_eq_unpack]
  have hfm : d.toModel.unpack.isFinite = true := by
    simpa only [Float.isFinite, Float.Model.isFinite] using hd
  cases hu : d.toModel.unpack with
  | notANumber => simp [hu, Float.Model.UnpackedFloat.isFinite] at hfm
  | infinity s => simp [hu, Float.Model.UnpackedFloat.isFinite] at hfm
  | zero s => simp [Model.unpackedToReal_zero]
  | finite s m e hm =>
    rw [Model.unpackedToReal_finite, Formats.Flocq.bpow_binaryRadix]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hpos : (0 : ℝ) < m * 2 ^ e := mul_pos hm0 (zpow_pos (by norm_num) e)
    cases s <;> simp only [Model.modelSignBit, ite_true, ite_false, Bool.false_eq_true, one_mul,
      neg_mul]
    · constructor
      · rintro (⟨_, _, _, h⟩ | h) <;> cases h
      · intro h; linarith
    · exact ⟨fun _ => hpos, fun _ => Or.inl ⟨m, e, hm, rfl⟩⟩

/-- `d as usize` is 0 unless `d` is a positive finite number or `+∞`; so when it is at least 1,
`0 < d`. -/
theorem zero_lt_of_toUScalar_f64 (d : Float) (h : 1 ≤ (Float.toUScalar .Usize d).val) :
    (0 : Float) < d := by
  rw [zero_lt_f64_iff]
  have hv : (Float.toUScalar .Usize d).val = d.toModel.unpack.toUSize.toNat := rfl
  rw [hv] at h
  rw [toUSize_toNat_eq] at h
  cases hu : d.toModel.unpack with
  | notANumber => rw [hu] at h; change 1 ≤ min ((0 : ℤ).toNat) _ at h; simp at h
  | infinity s =>
    cases s
    · rw [hu] at h; change 1 ≤ min ((0 : ℤ).toNat) _ at h; simp at h
    · exact Or.inr rfl
  | zero s => rw [hu] at h; change 1 ≤ min ((0 : ℤ).toNat) _ at h; simp at h
  | finite s m e hm =>
    cases s
    · exfalso
      rw [hu] at h
      change 1 ≤ min (Float.Model.UnpackedFloat.roundToInt .negative m e).toNat _ at h
      rw [roundToInt_negative_toNat] at h
      simp at h
    · exact Or.inl ⟨m, e, hm, rfl⟩

/-! ### What it computes -/

/-- The sample index `n` and the offset `t` that `read_interp_with_input_f64` uses when
`delay > 0.0`, for a buffer of length `L`: with `whole` the translated `delay as usize`,
`(L - 3, 1)` if `whole > L - 3`, and otherwise `n` is the larger of `whole` and 1 and `t` is
`delay - castNat_f64 n`. -/
def interpPointIn_f64 (L : ℕ) (delay : Float) : ℕ × Float :=
  let whole := (Float.toUScalar .Usize delay).val
  if L - 3 < whole then (L - 3, 1) else (max whole 1, delay - castNat_f64 (max whole 1))

/-- `1 ≤ n ≤ L - 3`. -/
theorem interpPointIn_f64_fst_mem (L : ℕ) (delay : Float) (hL : 5 ≤ L) :
    1 ≤ (interpPointIn_f64 L delay).1 ∧ (interpPointIn_f64 L delay).1 ≤ L - 3 := by
  unfold interpPointIn_f64
  dsimp only
  split_ifs with h
  · simp only; omega
  · simp only; omega

/-- When `delay as usize` is at least 2, `interpPointIn_f64` is `interpPoint_f64`. -/
theorem interpPointIn_f64_eq (L : ℕ) (delay : Float) (h2 : 2 ≤ (Float.toUScalar .Usize delay).val) :
    interpPointIn_f64 L delay = interpPoint_f64 L delay := by
  unfold interpPointIn_f64 interpPoint_f64
  simp only [show ¬ (Float.toUScalar .Usize delay).val < 2 by omega, ite_false,
    show max (Float.toUScalar .Usize delay).val 1 = (Float.toUScalar .Usize delay).val by omega]

/-- The branch of `read_interp_with_input_f64` that computes `(n, t)`, after `i = L - 3`, never
fails and gives `interpPointIn_f64`. -/
theorem interpPointIn_f64_spec (buffer : Slice Float) (delay : Float) (i : Std.Usize)
    (hi : i.val = buffer.length - 3) :
    (if Float.toUScalar .Usize delay > i then ok (i, (Float.ofBits 4607182418800017408))
      else do
        let n ← if Float.toUScalar .Usize delay = 0#usize then ok 1#usize
          else ok (Float.toUScalar .Usize delay)
        ok (n, Float.sub delay (UScalar.toFloat n))) ⦃ nt =>
      nt.1.val = (interpPointIn_f64 buffer.length delay).1 ∧
        nt.2 = (interpPointIn_f64 buffer.length delay).2 ⦄ := by
  unfold interpPointIn_f64
  split
  · have h3 : buffer.length - 3 < (Float.toUScalar .Usize delay).val := by scalar_tac
    simp only [h3, ite_true, WP.spec_ok]
    exact ⟨hi, rfl⟩
  · have h3 : ¬ buffer.length - 3 < (Float.toUScalar .Usize delay).val := by scalar_tac
    simp only [h3, ite_false]
    split
    · have h0 : (Float.toUScalar .Usize delay).val = 0 := by scalar_tac
      simp only [bind_ok, WP.spec_ok, usize_toFloat_eq_castNat_f64, h0]
      exact ⟨rfl, rfl⟩
    · have h0 : max (Float.toUScalar .Usize delay).val 1 = (Float.toUScalar .Usize delay).val := by
        scalar_tac
      simp only [bind_ok, WP.spec_ok, usize_toFloat_eq_castNat_f64, h0]
      exact ⟨trivial, rfl⟩

/-- With fewer than 5 samples in the buffer, `read_interp_with_input_f64` never fails and returns
`0`. -/
theorem read_interp_with_input_f64_short_buffer (buffer : Slice Float) (position : Std.Usize)
    (delay x : Float) (hL : buffer.length < 5) :
    read_interp_with_input_f64 buffer position delay x = ok 0 := by
  have h : Slice.len buffer < 5#usize := by scalar_tac
  simp only [read_interp_with_input_f64, h, ite_true]
  rfl

/-- **A NaN, zero or negative delay.** For `L ≥ 5`, when `0 < delay` is false (IEEE comparison:
see `zero_lt_f64_iff`), `read_interp_with_input_f64` never fails and returns `x`. -/
theorem read_interp_with_input_f64_nonpos (buffer : Slice Float) (position : Std.Usize)
    (delay x : Float) (hL : 5 ≤ buffer.length) (h : ¬ (0 : Float) < delay) :
    read_interp_with_input_f64 buffer position delay x = ok x := by
  have hne : ¬ (Slice.len buffer < 5#usize) := by scalar_tac
  have h' : ¬ delay > Float.ofBits 0 := h
  simp only [read_interp_with_input_f64, hne, h', ite_false]

/-- **At delay 0.** For `L ≥ 5` and a finite `delay` of value at most 0 (so at the delay 0, of
either sign), `read_interp_with_input_f64` never fails and returns `x`, whatever `x` and the
buffer hold. -/
theorem read_interp_with_input_f64_zero (buffer : Slice Float) (position : Std.Usize)
    (delay x : Float) (hL : 5 ≤ buffer.length) (hfin : delay.isFinite = true)
    (h : real_f64 delay ≤ 0) :
    read_interp_with_input_f64 buffer position delay x = ok x :=
  read_interp_with_input_f64_nonpos buffer position delay x hL
    (by rw [zero_lt_f64_iff_real delay hfin]; exact not_lt.mpr h)

/-- **What it reads and computes.** For `L = buffer.length ≥ 5` and `0 < delay` (IEEE comparison),
with `(n, t) = interpPointIn_f64 L delay`: `read_interp_with_input_f64` never fails, and returns
exactly `lagrange4_f64 t xm1 x0 x1 x2`, where `xm1`, `x0`, `x1` and `x2` are the samples at delays
`n - 1`, `n`, `n + 1` and `n + 2` (`tapIn`: `x` at delay 0, and otherwise the buffer's element at
`(position + L - k) mod L`, the sample `read_f64` returns at delay `k`, `read_f64_spec`). `n` is
at least 1 (`interpPointIn_f64_fst_mem`). -/
theorem read_interp_with_input_f64_spec (buffer : Slice Float) (position : Std.Usize)
    (delay x : Float) (hL : 5 ≤ buffer.length) (hpos : (0 : Float) < delay) :
    read_interp_with_input_f64 buffer position delay x ⦃ y =>
      ∃ xm1 x0 x1 x2,
        tapIn buffer position x ((interpPointIn_f64 buffer.length delay).1 - 1) = some xm1 ∧
        tapIn buffer position x (interpPointIn_f64 buffer.length delay).1 = some x0 ∧
        tapIn buffer position x ((interpPointIn_f64 buffer.length delay).1 + 1) = some x1 ∧
        tapIn buffer position x ((interpPointIn_f64 buffer.length delay).1 + 2) = some x2 ∧
        y = lagrange4_f64 (interpPointIn_f64 buffer.length delay).2 xm1 x0 x1 x2 ⦄ := by
  have hlv : (Slice.len buffer).val = buffer.length := Slice.len_val buffer
  obtain ⟨hn1, hnL⟩ := interpPointIn_f64_fst_mem buffer.length delay hL
  unfold read_interp_with_input_f64
  have hne : ¬ (Slice.len buffer < 5#usize) := by scalar_tac
  have hpos' : delay > Float.ofBits 0 := hpos
  simp only [hne, hpos', ite_false, ite_true, lift, bind_ok]
  step as ⟨i, hi⟩
  apply WP.spec_bind (interpPointIn_f64_spec buffer delay i (by omega))
  rintro ⟨n, t⟩ ⟨hn, ht⟩
  simp only at hn ht
  set N := (interpPointIn_f64 buffer.length delay).1 with hN
  have hL0 : 0 < buffer.length := by omega
  step*
  apply WP.spec_bind (tap_index_spec buffer.len w k buffer.length position.val hlv hL0 w_post
    (by omega))
  rintro r ⟨hr, hrL⟩
  step*
  apply WP.spec_bind (wrap_index_spec buffer.len i1 buffer.length
    (position.val + buffer.length - k.val) hlv hL0 (by omega))
  rintro r1 ⟨hr1, hr1L⟩
  step*
  apply WP.spec_bind (wrap_index_spec buffer.len i2 buffer.length
    (position.val + buffer.length - k.val + 1) hlv hL0 (by omega))
  rintro r2 ⟨hr2, hr2L⟩
  step*
  have hk : k.val = N + 2 := by omega
  have getv : ∀ (j : ℕ) (hj : j < buffer.length), buffer.val[j]? = some buffer.val[j] :=
    fun j hj => List.getElem?_eq_getElem hj
  have tap0 := tapIn_zero buffer position x
  have tapk := tapIn_of_ne_zero buffer position x
  have e1 : tapIn buffer position x (N + 1) = some x1 := by
    rw [tapk _ (by omega), show position.val + buffer.length - (N + 1) =
      position.val + buffer.length - k.val + 1 by omega, ← hr1, x1_post]
    exact getv _ hr1L
  have e2 : tapIn buffer position x (N + 2) = some x2 := by
    rw [tapk _ (by omega), show position.val + buffer.length - (N + 2) =
      position.val + buffer.length - k.val by omega, ← hr, x2_post]
    exact getv _ hrL
  have h1 : (n = 1#usize) = (N = 1) := propext ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩
  simp only [h1]
  have e0 : tapIn buffer position x N = some x0 := by
    rw [tapk _ (by omega), show position.val + buffer.length - N =
      position.val + buffer.length - k.val + 1 + 1 by omega, ← hr2, x0_post]
    exact getv _ hr2L
  by_cases hN1 : N = 1
  · -- `n = 1`: the samples `x`, and those at delays 1, 2 and 3.
    simp only [eq_true hN1, ite_true, bind_ok]
    apply WP.spec_bind (wrap_index_spec buffer.len i3 buffer.length
      (position.val + buffer.length - k.val + 1 + 1) hlv hL0 (by omega))
    rintro r3 -
    simp only [WP.spec_ok]
    refine ⟨x, x0, x1, x2, ?_, e0, e1, e2, ?_⟩
    · rw [hN1]; exact tap0
    · rw [← ht]; rfl
  · -- `n ≥ 2`: four samples from the buffer, as in `read_interp_f64`.
    simp only [hN1, ite_false]
    apply WP.spec_bind (wrap_index_spec buffer.len i3 buffer.length
      (position.val + buffer.length - k.val + 1 + 1) hlv hL0 (by omega))
    rintro r3 ⟨hr3, hr3L⟩
    step*
    refine ⟨xm1, x0, x1, x2, ?_, e0, e1, e2, ?_⟩
    · rw [tapk _ (by omega), show position.val + buffer.length - (N - 1) =
        position.val + buffer.length - k.val + 1 + 1 + 1 by omega, ← hr3, xm1_post]
      exact getv _ hr3L
    · rw [← ht]; rfl

/-- `read_interp_with_input_f64` never fails, for every buffer, position, delay and input. -/
theorem read_interp_with_input_f64_ok (buffer : Slice Float) (position : Std.Usize)
    (delay x : Float) : ∃ y, read_interp_with_input_f64 buffer position delay x = ok y := by
  rcases Nat.lt_or_ge buffer.length 5 with h | h
  · exact ⟨_, read_interp_with_input_f64_short_buffer buffer position delay x h⟩
  · by_cases hp : (0 : Float) < delay
    · obtain ⟨y, hy, -⟩ :=
        exists_ok_of_spec (read_interp_with_input_f64_spec buffer position delay x h hp)
      exact ⟨y, hy⟩
    · exact ⟨x, read_interp_with_input_f64_nonpos buffer position delay x h hp⟩

/-- **The fraction.** For a finite `delay` of value `D ≥ 0` and `5 ≤ L ≤ 2^53` (and `L` at most
the number of `usize` values, as every buffer length is), with
`(n, t) = interpPointIn_f64 L delay`: `t` is finite and its value is between -1 and 1. When
`D < 1`, `n = 1` and the value of `t` is `D - 1`, rounded, at most 0; when `1 ≤ D < L - 2`,
`n = ⌊D⌋` and `t` has value exactly `D - n`, the fractional part of `D`; when `D ≥ L - 2`,
`n = L - 3` and `t` has value 1. -/
theorem read_interp_with_input_f64_frac (L : ℕ) (delay : Float) (hL : 5 ≤ L) (hL53 : L ≤ 2 ^ 53)
    (hLs : L ≤ USize.size) (hfin : delay.isFinite = true) (h0 : 0 ≤ real_f64 delay) :
    (interpPointIn_f64 L delay).2.isFinite = true ∧
      -1 ≤ real_f64 (interpPointIn_f64 L delay).2 ∧ real_f64 (interpPointIn_f64 L delay).2 ≤ 1 ∧
      (real_f64 delay < 1 → (interpPointIn_f64 L delay).1 = 1 ∧
        real_f64 (interpPointIn_f64 L delay).2 =
          Model.roundAt FloatFormat.binary64 (real_f64 delay - 1) ∧
        real_f64 (interpPointIn_f64 L delay).2 ≤ 0) ∧
      (1 ≤ real_f64 delay → real_f64 delay < (L : ℝ) - 2 →
        (interpPointIn_f64 L delay).1 = ⌊real_f64 delay⌋₊ ∧
          real_f64 (interpPointIn_f64 L delay).2 = real_f64 delay - ⌊real_f64 delay⌋₊) ∧
      ((L : ℝ) - 2 ≤ real_f64 delay →
        (interpPointIn_f64 L delay).1 = L - 3 ∧ real_f64 (interpPointIn_f64 L delay).2 = 1) := by
  have hw := toUScalar_usize_val_f64 delay hfin
  set D := real_f64 delay with hD
  set W := ⌊D⌋₊ with hW
  have hone : (1 : Float).isFinite = true := by decide
  have hL2 : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have high : (L : ℝ) - 2 ≤ D → interpPointIn_f64 L delay = (L - 3, 1) := by
    intro h
    have : L - 2 ≤ W := Nat.le_floor (by rw [hL2]; exact h)
    unfold interpPointIn_f64
    simp only [hw, show L - 3 < min W (USize.size - 1) by omega, ite_true]
  have hL5 : (3 : ℝ) ≤ (L : ℝ) - 2 := by
    have : (5 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have low : D < 1 → interpPointIn_f64 L delay = (1, delay - castNat_f64 1) := by
    intro h1
    have hW0' : W = 0 := Nat.floor_eq_zero.mpr h1
    unfold interpPointIn_f64
    simp only [hw, hW0', Nat.zero_min, show ¬ L - 3 < 0 by omega, ite_false]
    rfl
  -- Below 1, `t` is `D - 1` with one rounding, between -1 and 0.
  have lowval : D < 1 → (delay - castNat_f64 1).isFinite = true ∧
      real_f64 (delay - castNat_f64 1) = Model.roundAt FloatFormat.binary64 (D - 1) ∧
      -1 ≤ real_f64 (delay - castNat_f64 1) ∧ real_f64 (delay - castNat_f64 1) ≤ 0 := by
    intro h1
    have hcf := gain.isFinite_castNat_f64 1 (by norm_num)
    have hcr := gain.real_castNat_f64 1 (by norm_num)
    rw [Nat.cast_one] at hcr
    have hsf : (delay - castNat_f64 1).isFinite = true := by
      apply isFinite_sub_f64 _ _ hfin hcf
      rw [hcr, ← hD, abs_le]
      have hm := maxFinite_f64_ge
      have h1020 : (1 : ℝ) ≤ 2 ^ 1020 := one_le_pow₀ (by norm_num)
      generalize (2 : ℝ) ^ 1020 = B at hm h1020
      constructor <;> linarith
    have e : real_f64 (delay - castNat_f64 1) =
        Model.roundAt FloatFormat.binary64 (D - 1) := by
      rw [real_sub_f64 _ _ hfin hcf hsf, hcr]
    refine ⟨hsf, e, ?_, ?_⟩ <;> rw [e]
    · have := Model.roundAt_mono FloatFormat.binary64 (show (-1 : ℝ) ≤ D - 1 by linarith)
      rwa [show Model.roundAt FloatFormat.binary64 (-1) = -Model.roundAt FloatFormat.binary64 1 from
        Model.roundAt_neg _ _, Model.roundAt_one] at this
    · have := Model.roundAt_mono FloatFormat.binary64 (show D - 1 ≤ 0 by linarith)
      rwa [Model.roundAt_zero] at this
  have mid : 1 ≤ D → D < (L : ℝ) - 2 →
      interpPointIn_f64 L delay = (W, delay - castNat_f64 W) ∧ W ≤ L - 3 := by
    intro h1 h2
    have hW1 : 1 ≤ W := Nat.le_floor (by exact_mod_cast h1)
    have hWL : W < L - 2 := (Nat.floor_lt h0).mpr (by rw [hL2]; exact h2)
    refine ⟨?_, by omega⟩
    unfold interpPointIn_f64
    simp only [hw, show min W (USize.size - 1) = W by omega, show ¬ L - 3 < W by omega,
      ite_false, max_eq_left hW1]
  -- In the middle case the subtraction is exact, by Sterbenz's lemma.
  have midval : 1 ≤ D → D < (L : ℝ) - 2 →
      (delay - castNat_f64 W).isFinite = true ∧ real_f64 (delay - castNat_f64 W) = D - W := by
    intro h1 h2
    obtain ⟨-, hWL⟩ := mid h1 h2
    have hW0 : 1 ≤ W := Nat.le_floor (by exact_mod_cast h1)
    have hWle : W ≤ 2 ^ 53 := by omega
    have hcf := gain.isFinite_castNat_f64 W (hWle.trans (by norm_num))
    have hcr := gain.real_castNat_f64 W hWle
    have hfl : (W : ℝ) ≤ D := Nat.floor_le h0
    have hlt : D < W + 1 := Nat.lt_floor_add_one D
    have hsf : (delay - castNat_f64 W).isFinite = true := by
      apply isFinite_sub_f64 _ _ hfin hcf
      rw [hcr, ← hD, abs_of_nonneg (by linarith)]
      have hm := maxFinite_f64_ge
      have h1020 : (1 : ℝ) ≤ 2 ^ 1020 := one_le_pow₀ (by norm_num)
      have hlt1 : D - W ≤ 1 := by linarith
      generalize (2 : ℝ) ^ 1020 = B at hm h1020
      linarith
    refine ⟨hsf, ?_⟩
    have e : real_f64 (delay - castNat_f64 W) =
        Model.roundAt FloatFormat.binary64 (real_f64 delay - real_f64 (castNat_f64 W)) :=
      real_sub_f64 _ _ hfin hcf hsf
    have hgen : ∀ v : Float, v.isFinite = true →
        Formats.Flocq.genericFormat FloatLib.Numerics.binaryRadix
          (Model.fexpOf FloatFormat.binary64) (real_f64 v) :=
      fun v hv => Model.toReal_genericFormat_of_isFinite _ (isFinite_ofFloat v hv)
    have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW0
    rw [e, Model.roundAt_sub_eq_of_sterbenz FloatFormat.binary64 (hgen delay hfin) (hgen _ hcf)
      (by rw [hcr]; linarith) (by rw [hcr]; linarith), hcr]
  refine ⟨?_, ?_, ?_,
    fun h => by rw [low h]; exact ⟨rfl, (lowval h).2.1, (lowval h).2.2.2⟩,
    fun h1 h => by rw [(mid h1 h).1]; exact ⟨rfl, (midval h1 h).2⟩,
    fun h => by rw [high h]; exact ⟨rfl, real_f64_one'⟩⟩
  · rcases lt_or_ge D 1 with h1 | h1
    · rw [low h1]; exact (lowval h1).1
    rcases lt_or_ge D ((L : ℝ) - 2) with h2 | h2
    · rw [(mid h1 h2).1]; exact (midval h1 h2).1
    · rw [high h2]; exact hone
  · rcases lt_or_ge D 1 with h1 | h1
    · rw [low h1]; exact (lowval h1).2.2.1
    rcases lt_or_ge D ((L : ℝ) - 2) with h2 | h2
    · rw [(mid h1 h2).1, (midval h1 h2).2]
      have := Nat.floor_le h0
      linarith
    · rw [high h2, real_f64_one']; norm_num
  · rcases lt_or_ge D 1 with h1 | h1
    · rw [low h1]; exact (lowval h1).2.2.2.trans (by norm_num)
    rcases lt_or_ge D ((L : ℝ) - 2) with h2 | h2
    · rw [(mid h1 h2).1, (midval h1 h2).2]
      have := Nat.lt_floor_add_one D
      linarith
    · rw [high h2, real_f64_one']

/-- **At `+∞`.** For `5 ≤ L` (and `L` at most the number of `usize` values), a `delay` of `+∞`
gives `n = L - 3` and `t = 1`: the read at `L - 2`. -/
theorem interpPointIn_f64_inf (L : ℕ) (delay : Float) (hL : 5 ≤ L) (hLs : L ≤ USize.size)
    (h : delay.toModel.unpack = .infinity .positive) : interpPointIn_f64 L delay = (L - 3, 1) := by
  unfold interpPointIn_f64
  simp only [toUScalar_usize_val_inf_f64 delay h, show L - 3 < USize.size - 1 by omega, ite_true]

/-! ### From delay 2 up: the same as `read_interp_f64` -/

/-- **The same as `read_interp_f64` from delay 2 up.** When the translated `delay as usize` is at
least 2, `read_interp_with_input_f64` returns exactly what `read_interp_f64` returns (both never
fail, and the results are equal as Lean floats), for every buffer, position and input `x`. -/
theorem read_interp_with_input_f64_eq_read_interp (buffer : Slice Float) (position : Std.Usize)
    (delay x : Float) (h2 : 2 ≤ (Float.toUScalar .Usize delay).val) :
    read_interp_with_input_f64 buffer position delay x = read_interp_f64 buffer position delay := by
  rcases Nat.lt_or_ge buffer.length 5 with hL | hL
  · rw [read_interp_with_input_f64_short_buffer _ _ _ _ hL, read_interp_f64_short_buffer _ _ _ hL]
  have hpos := zero_lt_of_toUScalar_f64 delay (by omega)
  obtain ⟨y, hy, xm1, x0, x1, x2, em1, e0, e1, e2, hy'⟩ :=
    exists_ok_of_spec (read_interp_with_input_f64_spec buffer position delay x hL hpos)
  obtain ⟨z, hz, zm1, z0, z1, z2, fm1, f0, f1, f2, hz'⟩ :=
    exists_ok_of_spec (read_interp_f64_spec buffer position delay hL)
  rw [hy, hz, hy', hz']
  rw [interpPointIn_f64_eq _ _ h2] at em1 e0 e1 e2 ⊢
  have hn2 := (interpPoint_f64_fst_le buffer.length delay hL).1
  rw [tapIn_of_ne_zero _ _ _ _ (by omega)] at em1 e0 e1 e2
  have q1 := em1.symm.trans fm1
  have q2 := e0.symm.trans f0
  have q3 := e1.symm.trans f1
  have q4 := e2.symm.trans f2
  simp only [Option.some.injEq] at q1 q2 q3 q4
  rw [q1, q2, q3, q4]

/-- The same, for a finite `delay` of value at least 2, or `+∞`. -/
theorem read_interp_with_input_f64_eq_read_interp_of (buffer : Slice Float) (position : Std.Usize)
    (delay x : Float)
    (h : (delay.isFinite = true ∧ 2 ≤ real_f64 delay) ∨ delay.toModel.unpack = .infinity .positive) :
    read_interp_with_input_f64 buffer position delay x = read_interp_f64 buffer position delay := by
  apply read_interp_with_input_f64_eq_read_interp
  have hs := USize.le_size
  rcases h with ⟨hfin, h2⟩ | hinf
  · rw [toUScalar_usize_val_f64 delay hfin]
    have : 2 ≤ ⌊real_f64 delay⌋₊ := Nat.le_floor (by exact_mod_cast h2)
    omega
  · rw [toUScalar_usize_val_inf_f64 delay hinf]
    omega

/-! ### At a whole-number delay -/

/-- A finite binary64 number of value 0 is a zero, of one sign or the other. -/
theorem unpack_zero_of_real_eq_zero_f64 (t : Float) (htf : t.isFinite = true)
    (ht : real_f64 t = 0) : ∃ s, t.toModel.unpack = .zero s := by
  have hfm : t.toModel.unpack.isFinite = true := by
    simpa only [Float.isFinite, Float.Model.isFinite] using htf
  rw [real_f64_eq_unpack] at ht
  cases hu : t.toModel.unpack with
  | zero s => exact ⟨s, rfl⟩
  | notANumber => simp [hu, Float.Model.UnpackedFloat.isFinite] at hfm
  | infinity s => simp [hu, Float.Model.UnpackedFloat.isFinite] at hfm
  | finite s m e hm =>
    exfalso
    rw [hu, Model.unpackedToReal_finite, Formats.Flocq.bpow_binaryRadix] at ht
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hpos : (0 : ℝ) < m * 2 ^ e := mul_pos hm0 (zpow_pos (by norm_num) e)
    cases s <;> simp only [Model.modelSignBit, ite_true, ite_false, Bool.false_eq_true,
      one_mul, neg_mul] at ht <;> linarith

/-- **At a whole-number delay from 1 up.** For `5 ≤ L ≤ 2^53`, a finite `delay` whose value is a
whole number `D` with `1 ≤ D ≤ L - 2`, every sample in the buffer finite and, when `D = 1`, `x`
finite: `read_interp_with_input_f64` never fails, and returns a finite value equal to the value of
the buffer's element at `(position + L - D) mod L`, the sample at delay `D`. (At `D = 0`, see
`read_interp_with_input_f64_zero`: it returns `x` itself.) -/
theorem read_interp_with_input_f64_whole (buffer : Slice Float) (position : Std.Usize)
    (delay x : Float) (D : ℕ) (hL : 5 ≤ buffer.length) (hL53 : buffer.length ≤ 2 ^ 53)
    (hfin : delay.isFinite = true) (hD : real_f64 delay = D) (hD1 : 1 ≤ D)
    (hDL : D ≤ buffer.length - 2) (hbuf : ∀ x ∈ buffer.val, x.isFinite = true)
    (hx : D = 1 → x.isFinite = true) :
    read_interp_with_input_f64 buffer position delay x ⦃ y => y.isFinite = true ∧
      ∃ s, buffer.val[(position.val + buffer.length - D) % buffer.length]? = some s ∧
        real_f64 y = real_f64 s ⦄ := by
  rcases Nat.lt_or_ge D 2 with hD2 | hD2
  · -- `D = 1`: `n = 1`, `t` a zero, and the samples `x` and those at delays 1, 2 and 3.
    have hD1' : D = 1 := by omega
    have hLs : buffer.length ≤ USize.size := by
      have := buffer.property
      have h2 : Std.Usize.max < USize.size := by
        rw [Std.Usize.max, USize.size_eq_two_pow]; scalar_tac
      simp only [Slice.length]; omega
    have hDr : (0 : ℝ) < real_f64 delay := by rw [hD, hD1']; norm_num
    have hpos : (0 : Float) < delay := (zero_lt_f64_iff_real delay hfin).mpr hDr
    obtain ⟨htf, -, -, -, hmid, -⟩ :=
      read_interp_with_input_f64_frac buffer.length delay hL hL53 hLs hfin hDr.le
    have hlt : real_f64 delay < (buffer.length : ℝ) - 2 := by
      have : (5 : ℝ) ≤ buffer.length := by exact_mod_cast hL
      rw [hD, hD1']; push_cast; linarith
    obtain ⟨hn, ht⟩ := hmid (by rw [hD, hD1']; norm_num) hlt
    rw [hD, Nat.floor_natCast] at hn ht
    rw [sub_self] at ht
    obtain ⟨s, hs⟩ := unpack_zero_of_real_eq_zero_f64 _ htf ht
    apply WP.spec_mono (read_interp_with_input_f64_spec buffer position delay x hL hpos)
    rintro y ⟨xm1, x0, x1, x2, em1, e0, e1, e2, hy⟩
    have fin : ∀ {j : ℕ} {v : Float}, buffer.val[j]? = some v → v.isFinite = true :=
      fun hj => hbuf _ (List.mem_of_getElem? hj)
    rw [hn, hD1'] at em1 e0 e1 e2
    rw [show 1 - 1 = 0 from rfl, tapIn_zero] at em1
    rw [tapIn_of_ne_zero _ _ _ _ (by omega)] at e0 e1 e2
    simp only [Option.some.injEq] at em1
    obtain ⟨hf, hv⟩ := lagrange4_f64_zero _ xm1 x0 x1 x2 s hs (em1 ▸ hx hD1') (fin e0) (fin e1)
      (fin e2)
    rw [hy]
    exact ⟨hf, x0, by rw [hD1']; exact e0, hv⟩
  · -- `D ≥ 2`: the same as `read_interp_f64`.
    have h2 : 2 ≤ (Float.toUScalar .Usize delay).val := by
      have hs := USize.le_size
      rw [toUScalar_usize_val_f64 delay hfin, hD, Nat.floor_natCast]
      omega
    rw [read_interp_with_input_f64_eq_read_interp buffer position delay x h2]
    exact read_interp_f64_whole buffer position delay D hL hL53 hfin hD hD2 hDL hbuf

/-- **The same as `read_f64`.** Under the conditions of `read_interp_with_input_f64_whole`, for
any `usize` delay `d` with value `D`: `read_interp_with_input_f64` at `delay` and `read_f64` at
`d` both never fail, and return values that are equal as real numbers. -/
theorem read_interp_with_input_f64_whole_eq_read (buffer : Slice Float) (position : Std.Usize)
    (delay x : Float) (d : Std.Usize) (hL : 5 ≤ buffer.length) (hL53 : buffer.length ≤ 2 ^ 53)
    (hfin : delay.isFinite = true) (hD : real_f64 delay = d.val) (hD1 : 1 ≤ d.val)
    (hDL : d.val ≤ buffer.length - 2) (hbuf : ∀ x ∈ buffer.val, x.isFinite = true)
    (hx : d.val = 1 → x.isFinite = true) :
    ∃ y s, read_interp_with_input_f64 buffer position delay x = ok y ∧
      read_f64 buffer position d = ok s ∧ real_f64 y = real_f64 s := by
  obtain ⟨y, hy, -, s, hs, hys⟩ := exists_ok_of_spec
    (read_interp_with_input_f64_whole buffer position delay x d.val hL hL53 hfin hD hD1 hDL hbuf hx)
  obtain ⟨s', hs', hss⟩ := exists_ok_of_spec (read_f64_spec buffer position d (by omega))
  have hmin : min d.val (buffer.length - 1) = d.val := by omega
  rw [hmin, hs] at hss
  cases hss
  exact ⟨y, _, hy, hs', hys⟩

end conjure_dsp_lib.delay

end
