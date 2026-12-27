module

public import ConjureDSPLib.Delay.InterpF32
public import ConjureDSPLib.Delay.InterpInputF64

/-!
# The interpolated delay read from delay 0 for f32 samples

About `read_interp_with_input_f32` from `src/delay.rs`, as Aeneas translated it: the read of
`read_interp_f32` extended down to delay 0, where the sample is the input `x`. Its delay is an
`f64`. Write `L` for the buffer's length and `p` for the position. This file proves:

1. `zero_lt_f32_iff`, `zero_lt_f32_iff_real`: for which binary32 `d` the test `d > 0.0` is true
   (a positive finite one or `+∞`; for a finite `d`, exactly those of value above 0);
   `zero_lt_of_toUScalar_f32`: `d as usize ≥ 1` implies `0 < d`.
2. `read_interp_with_input_f32_short_buffer`, `read_interp_with_input_f32_nonpos`,
   `read_interp_with_input_f32_zero`, `read_interp_with_input_f32_ok`: with `L < 5` it returns
   `0`; with `L ≥ 5` and `delay > 0.0` false it returns `x`; it never fails.
3. `read_interp_with_input_f32_spec`: for `L ≥ 5` and `delay > 0.0`, with
   `(n, t) = interpPointIn_f32 L delay`, the result is exactly `lagrange4_f32 t xm1 x0 x1 x2`, where
   `xm1`, `x0`, `x1`, `x2` are the samples at delays `n - 1`, `n`, `n + 1`, `n + 2` (`tapIn`: `x` at
   delay 0; `1 ≤ n ≤ L - 3` by `interpPointIn_f32_fst_mem`).
4. `read_interp_with_input_f32_frac`: for a finite `delay` of value `D ≥ 0` and `5 ≤ L ≤ 2^53`,
   `t` is finite with value between -1 and 1; `n = 1` and `t` is `D - 1`, rounded, when `D < 1`;
   `n = ⌊D⌋` and `t` is `D - n` rounded to binary32 when `1 ≤ D < L - 2`; and `n = L - 3`,
   `t = 1` when `D ≥ L - 2`; `interpPointIn_f32_inf`: the same `n` and `t` for `+∞`.
5. `read_interp_with_input_f32_eq_read_interp`, `read_interp_with_input_f32_eq_read_interp_of`:
   when `delay as usize` is at least 2 (a finite delay of value at least 2, or `+∞`), it returns
   exactly what `read_interp_f32` returns, whatever `x` is.
6. `read_interp_with_input_f32_whole`, `read_interp_with_input_f32_whole_eq_read`: at a
   whole-number delay `1 ≤ D ≤ L - 2`, with `L ≤ 2^53`, every sample in the buffer finite and, for
   `D = 1`, `x` finite, the result has the same value as the sample at delay `D`, the one
   `read_f32` returns.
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
theorem zero_lt_f32_iff (d : Float32) :
    (0 : Float32) < d ↔ (∃ m e h, d.toModel.unpack = .finite .positive m e h) ∨
      d.toModel.unpack = .infinity .positive := by
  show (Float32.lt 0 d = true) ↔ _
  unfold Float32.lt
  show decide ((0 : Float32).toModel.unpack.lt d.toModel.unpack = true) = true ↔ _
  rw [show (0 : Float32).toModel.unpack = .zero .positive from rfl, decide_eq_true_iff]
  cases d.toModel.unpack with
  | notANumber => simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare]
  | infinity s =>
    cases s <;> simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare]
  | zero s => cases s <;> simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare]
  | finite s m e hm =>
    cases s <;> simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare, hm]

/-- For a finite `d`, `0 < d` (IEEE comparison) holds exactly when the value of `d` is above 0. -/
theorem zero_lt_f32_iff_real (d : Float32) (hd : d.isFinite = true) :
    (0 : Float32) < d ↔ 0 < real_f32 d := by
  rw [zero_lt_f32_iff, real_f32_eq_unpack]
  have hfm : d.toModel.unpack.isFinite = true := by
    simpa only [Float32.isFinite, Float32.Model.isFinite] using hd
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
theorem zero_lt_of_toUScalar_f32 (d : Float32) (h : 1 ≤ (Float32.toUScalar .Usize d).val) :
    (0 : Float32) < d := by
  rw [zero_lt_f32_iff]
  have hv : (Float32.toUScalar .Usize d).val = d.toModel.unpack.toUSize.toNat := rfl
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

/-- The sample index `n` and the offset `t` that `read_interp_with_input_f32` uses when
`delay > 0.0`, for a buffer of length `L`: those of `read_interp_with_input_f64`
(`interpPointIn_f64`), with `t` converted to `f32`. -/
def interpPointIn_f32 (L : ℕ) (delay : Float) : ℕ × Float32 :=
  ((interpPointIn_f64 L delay).1, Float.castToFloat32 (interpPointIn_f64 L delay).2)

/-- `1 ≤ n ≤ L - 3`. -/
theorem interpPointIn_f32_fst_mem (L : ℕ) (delay : Float) (hL : 5 ≤ L) :
    1 ≤ (interpPointIn_f32 L delay).1 ∧ (interpPointIn_f32 L delay).1 ≤ L - 3 :=
  interpPointIn_f64_fst_mem L delay hL

/-- When `delay as usize` is at least 2, `interpPointIn_f32` is `interpPoint_f32`. -/
theorem interpPointIn_f32_eq (L : ℕ) (delay : Float)
    (h2 : 2 ≤ (Float.toUScalar .Usize delay).val) :
    interpPointIn_f32 L delay = interpPoint_f32 L delay := by
  rw [interpPointIn_f32, interpPoint_f32, interpPointIn_f64_eq L delay h2]

/-- The branch of `read_interp_with_input_f32` that computes `(n, t)`, after `i = L - 3`, never
fails and gives `interpPointIn_f32`. -/
theorem interpPointIn_f32_spec (buffer : Slice Float32) (delay : Float) (i : Std.Usize)
    (hi : i.val = buffer.length - 3) :
    (if Float.toUScalar .Usize delay > i then ok (i, (Float32.ofBits 1065353216))
      else do
        let n ← if Float.toUScalar .Usize delay = 0#usize then ok 1#usize
          else ok (Float.toUScalar .Usize delay)
        ok (n, Float.castToFloat32 (Float.sub delay (UScalar.toFloat n)))) ⦃ nt =>
      nt.1.val = (interpPointIn_f32 buffer.length delay).1 ∧
        nt.2 = (interpPointIn_f32 buffer.length delay).2 ⦄ := by
  unfold interpPointIn_f32 interpPointIn_f64
  split
  · have h3 : buffer.length - 3 < (Float.toUScalar .Usize delay).val := by scalar_tac
    simp only [h3, ite_true, WP.spec_ok]
    exact ⟨hi, castToFloat32_one.symm⟩
  · have h3 : ¬ buffer.length - 3 < (Float.toUScalar .Usize delay).val := by scalar_tac
    simp only [h3, ite_false]
    split
    · have h0 : (Float.toUScalar .Usize delay).val = 0 := by scalar_tac
      simp only [bind_ok, WP.spec_ok, usize_toFloat_eq_castNat_f64, h0]
      exact ⟨rfl, rfl⟩
    · have h0 : max (Float.toUScalar .Usize delay).val 1 =
          (Float.toUScalar .Usize delay).val := by scalar_tac
      simp only [bind_ok, WP.spec_ok, usize_toFloat_eq_castNat_f64, h0]
      exact ⟨trivial, rfl⟩

/-- With fewer than 5 samples in the buffer, `read_interp_with_input_f32` never fails and returns
`0`. -/
theorem read_interp_with_input_f32_short_buffer (buffer : Slice Float32) (position : Std.Usize)
    (delay : Float) (x : Float32) (hL : buffer.length < 5) :
    read_interp_with_input_f32 buffer position delay x = ok 0 := by
  have h : Slice.len buffer < 5#usize := by scalar_tac
  simp only [read_interp_with_input_f32, h, ite_true]
  rfl

/-- **A NaN, zero or negative delay.** For `L ≥ 5`, when `0 < delay` is false (IEEE comparison:
see `zero_lt_f64_iff`), `read_interp_with_input_f32` never fails and returns `x`. -/
theorem read_interp_with_input_f32_nonpos (buffer : Slice Float32) (position : Std.Usize)
    (delay : Float) (x : Float32) (hL : 5 ≤ buffer.length) (h : ¬ (0 : Float) < delay) :
    read_interp_with_input_f32 buffer position delay x = ok x := by
  have hne : ¬ (Slice.len buffer < 5#usize) := by scalar_tac
  have h' : ¬ delay > Float.ofBits 0 := h
  simp only [read_interp_with_input_f32, hne, h', ite_false]

/-- **At delay 0.** For `L ≥ 5` and a finite `delay` of value at most 0 (so at the delay 0, of
either sign), `read_interp_with_input_f32` never fails and returns `x`, whatever `x` and the
buffer hold. -/
theorem read_interp_with_input_f32_zero (buffer : Slice Float32) (position : Std.Usize)
    (delay : Float) (x : Float32) (hL : 5 ≤ buffer.length) (hfin : delay.isFinite = true)
    (h : real_f64 delay ≤ 0) :
    read_interp_with_input_f32 buffer position delay x = ok x :=
  read_interp_with_input_f32_nonpos buffer position delay x hL
    (by rw [zero_lt_f64_iff_real delay hfin]; exact not_lt.mpr h)

/-- **What it reads and computes.** For `L = buffer.length ≥ 5` and `0 < delay` (IEEE comparison),
with `(n, t) = interpPointIn_f32 L delay`: `read_interp_with_input_f32` never fails, and returns
exactly `lagrange4_f32 t xm1 x0 x1 x2`, where `xm1`, `x0`, `x1` and `x2` are the samples at delays
`n - 1`, `n`, `n + 1` and `n + 2` (`tapIn`: `x` at delay 0, and otherwise the buffer's element at
`(position + L - k) mod L`, the sample `read_f32` returns at delay `k`, `read_f32_spec`). `n` is
at least 1 (`interpPointIn_f32_fst_mem`). -/
theorem read_interp_with_input_f32_spec (buffer : Slice Float32) (position : Std.Usize)
    (delay : Float) (x : Float32) (hL : 5 ≤ buffer.length) (hpos : (0 : Float) < delay) :
    read_interp_with_input_f32 buffer position delay x ⦃ y =>
      ∃ xm1 x0 x1 x2,
        tapIn buffer position x ((interpPointIn_f32 buffer.length delay).1 - 1) = some xm1 ∧
        tapIn buffer position x (interpPointIn_f32 buffer.length delay).1 = some x0 ∧
        tapIn buffer position x ((interpPointIn_f32 buffer.length delay).1 + 1) = some x1 ∧
        tapIn buffer position x ((interpPointIn_f32 buffer.length delay).1 + 2) = some x2 ∧
        y = lagrange4_f32 (interpPointIn_f32 buffer.length delay).2 xm1 x0 x1 x2 ⦄ := by
  have hlv : (Slice.len buffer).val = buffer.length := Slice.len_val buffer
  obtain ⟨hn1, hnL⟩ := interpPointIn_f32_fst_mem buffer.length delay hL
  unfold read_interp_with_input_f32
  have hne : ¬ (Slice.len buffer < 5#usize) := by scalar_tac
  have hpos' : delay > Float.ofBits 0 := hpos
  simp only [hne, hpos', ite_false, ite_true, lift, bind_ok]
  step as ⟨i, hi⟩
  apply WP.spec_bind (interpPointIn_f32_spec buffer delay i (by omega))
  rintro ⟨n, t⟩ ⟨hn, ht⟩
  simp only at hn ht
  set N := (interpPointIn_f32 buffer.length delay).1 with hN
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
  · -- `n ≥ 2`: four samples from the buffer, as in `read_interp_f32`.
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

/-- `read_interp_with_input_f32` never fails, for every buffer, position, delay and input. -/
theorem read_interp_with_input_f32_ok (buffer : Slice Float32) (position : Std.Usize)
    (delay : Float) (x : Float32) :
    ∃ y, read_interp_with_input_f32 buffer position delay x = ok y := by
  rcases Nat.lt_or_ge buffer.length 5 with h | h
  · exact ⟨_, read_interp_with_input_f32_short_buffer buffer position delay x h⟩
  · by_cases hp : (0 : Float) < delay
    · obtain ⟨y, hy, -⟩ :=
        exists_ok_of_spec (read_interp_with_input_f32_spec buffer position delay x h hp)
      exact ⟨y, hy⟩
    · exact ⟨x, read_interp_with_input_f32_nonpos buffer position delay x h hp⟩

/-- **The fraction.** For a finite `delay` of value `D ≥ 0` and `5 ≤ L ≤ 2^53` (and `L` at most
the number of `usize` values, as every buffer length is), with
`(n, t) = interpPointIn_f32 L delay`: `t` is finite and its value is between -1 and 1. When
`D < 1`, `n = 1` and the value of `t` is `D - 1`, rounded to binary64 and then to binary32, at
most 0; when `1 ≤ D < L - 2`, `n = ⌊D⌋` and `t` has the value of `D - n`, the fractional part of
`D`, rounded once, to binary32; when `D ≥ L - 2`, `n = L - 3` and `t` has value 1. -/
theorem read_interp_with_input_f32_frac (L : ℕ) (delay : Float) (hL : 5 ≤ L) (hL53 : L ≤ 2 ^ 53)
    (hLs : L ≤ USize.size) (hfin : delay.isFinite = true) (h0 : 0 ≤ real_f64 delay) :
    (interpPointIn_f32 L delay).2.isFinite = true ∧
      -1 ≤ real_f32 (interpPointIn_f32 L delay).2 ∧ real_f32 (interpPointIn_f32 L delay).2 ≤ 1 ∧
      (real_f64 delay < 1 → (interpPointIn_f32 L delay).1 = 1 ∧
        real_f32 (interpPointIn_f32 L delay).2 = Model.roundAt FloatFormat.binary32
          (Model.roundAt FloatFormat.binary64 (real_f64 delay - 1)) ∧
        real_f32 (interpPointIn_f32 L delay).2 ≤ 0) ∧
      (1 ≤ real_f64 delay → real_f64 delay < (L : ℝ) - 2 →
        (interpPointIn_f32 L delay).1 = ⌊real_f64 delay⌋₊ ∧
          real_f32 (interpPointIn_f32 L delay).2 =
            Model.roundAt FloatFormat.binary32 (real_f64 delay - ⌊real_f64 delay⌋₊)) ∧
      ((L : ℝ) - 2 ≤ real_f64 delay →
        (interpPointIn_f32 L delay).1 = L - 3 ∧ real_f32 (interpPointIn_f32 L delay).2 = 1) := by
  obtain ⟨f, hm1, h1, hlow, hmid, hhigh⟩ :=
    read_interp_with_input_f64_frac L delay hL hL53 hLs hfin h0
  obtain ⟨f', v, hm1', h1', -, hn'⟩ := castToFloat32_unit _ f hm1 h1
  refine ⟨f', hm1', h1', fun h => ⟨(hlow h).1, ?_, hn' (hlow h).2.2⟩,
    fun h h' => ⟨(hmid h h').1, ?_⟩, fun h => ⟨(hhigh h).1, ?_⟩⟩
  · exact v.trans (by rw [(hlow h).2.1])
  · exact v.trans (by rw [(hmid h h').2])
  · exact v.trans (by rw [(hhigh h).2, Model.roundAt_one])

/-- **At `+∞`.** For `5 ≤ L` (and `L` at most the number of `usize` values), a `delay` of `+∞`
gives `n = L - 3` and `t = 1`: the read at `L - 2`. -/
theorem interpPointIn_f32_inf (L : ℕ) (delay : Float) (hL : 5 ≤ L) (hLs : L ≤ USize.size)
    (h : delay.toModel.unpack = .infinity .positive) : interpPointIn_f32 L delay = (L - 3, 1) := by
  rw [interpPointIn_f32, interpPointIn_f64_inf L delay hL hLs h, castToFloat32_one]

/-! ### From delay 2 up: the same as `read_interp_f32` -/

/-- **The same as `read_interp_f32` from delay 2 up.** When the translated `delay as usize` is at
least 2, `read_interp_with_input_f32` returns exactly what `read_interp_f32` returns (both never
fail, and the results are equal as Lean floats), for every buffer, position and input `x`. -/
theorem read_interp_with_input_f32_eq_read_interp (buffer : Slice Float32) (position : Std.Usize)
    (delay : Float) (x : Float32) (h2 : 2 ≤ (Float.toUScalar .Usize delay).val) :
    read_interp_with_input_f32 buffer position delay x = read_interp_f32 buffer position delay := by
  rcases Nat.lt_or_ge buffer.length 5 with hL | hL
  · rw [read_interp_with_input_f32_short_buffer _ _ _ _ hL, read_interp_f32_short_buffer _ _ _ hL]
  have hpos := zero_lt_of_toUScalar_f64 delay (by omega)
  obtain ⟨y, hy, xm1, x0, x1, x2, em1, e0, e1, e2, hy'⟩ :=
    exists_ok_of_spec (read_interp_with_input_f32_spec buffer position delay x hL hpos)
  obtain ⟨z, hz, zm1, z0, z1, z2, fm1, f0, f1, f2, hz'⟩ :=
    exists_ok_of_spec (read_interp_f32_spec buffer position delay hL)
  rw [hy, hz, hy', hz']
  rw [interpPointIn_f32_eq _ _ h2] at em1 e0 e1 e2 ⊢
  have hn2 := (interpPoint_f32_fst_le buffer.length delay hL).1
  rw [tapIn_of_ne_zero _ _ _ _ (by omega)] at em1 e0 e1 e2
  have q1 := em1.symm.trans fm1
  have q2 := e0.symm.trans f0
  have q3 := e1.symm.trans f1
  have q4 := e2.symm.trans f2
  simp only [Option.some.injEq] at q1 q2 q3 q4
  rw [q1, q2, q3, q4]

/-- The same, for a finite `delay` of value at least 2, or `+∞`. -/
theorem read_interp_with_input_f32_eq_read_interp_of (buffer : Slice Float32) (position : Std.Usize)
    (delay : Float) (x : Float32)
    (h : (delay.isFinite = true ∧ 2 ≤ real_f64 delay) ∨ delay.toModel.unpack = .infinity .positive) :
    read_interp_with_input_f32 buffer position delay x = read_interp_f32 buffer position delay := by
  apply read_interp_with_input_f32_eq_read_interp
  have hs := USize.le_size
  rcases h with ⟨hfin, h2⟩ | hinf
  · rw [toUScalar_usize_val_f64 delay hfin]
    have : 2 ≤ ⌊real_f64 delay⌋₊ := Nat.le_floor (by exact_mod_cast h2)
    omega
  · rw [toUScalar_usize_val_inf_f64 delay hinf]
    omega

/-! ### At a whole-number delay -/

/-- **At a whole-number delay from 1 up.** For `5 ≤ L ≤ 2^53`, a finite `delay` whose value is a
whole number `D` with `1 ≤ D ≤ L - 2`, every sample in the buffer finite and, when `D = 1`, `x`
finite: `read_interp_with_input_f32` never fails, and returns a finite value equal to the value of
the buffer's element at `(position + L - D) mod L`, the sample at delay `D`. (At `D = 0`, see
`read_interp_with_input_f32_zero`: it returns `x` itself.) -/
theorem read_interp_with_input_f32_whole (buffer : Slice Float32) (position : Std.Usize)
    (delay : Float) (x : Float32) (D : ℕ) (hL : 5 ≤ buffer.length) (hL53 : buffer.length ≤ 2 ^ 53)
    (hfin : delay.isFinite = true) (hD : real_f64 delay = D) (hD1 : 1 ≤ D)
    (hDL : D ≤ buffer.length - 2) (hbuf : ∀ x ∈ buffer.val, x.isFinite = true)
    (hx : D = 1 → x.isFinite = true) :
    read_interp_with_input_f32 buffer position delay x ⦃ y => y.isFinite = true ∧
      ∃ s, buffer.val[(position.val + buffer.length - D) % buffer.length]? = some s ∧
        real_f32 y = real_f32 s ⦄ := by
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
      read_interp_with_input_f32_frac buffer.length delay hL hL53 hLs hfin hDr.le
    have hlt : real_f64 delay < (buffer.length : ℝ) - 2 := by
      have : (5 : ℝ) ≤ buffer.length := by exact_mod_cast hL
      rw [hD, hD1']; push_cast; linarith
    obtain ⟨hn, ht⟩ := hmid (by rw [hD, hD1']; norm_num) hlt
    rw [hD, Nat.floor_natCast] at hn ht
    rw [sub_self, Model.roundAt_zero] at ht
    obtain ⟨s, hs⟩ := unpack_zero_of_real_eq_zero_f32 _ htf ht
    apply WP.spec_mono (read_interp_with_input_f32_spec buffer position delay x hL hpos)
    rintro y ⟨xm1, x0, x1, x2, em1, e0, e1, e2, hy⟩
    have fin : ∀ {j : ℕ} {v : Float32}, buffer.val[j]? = some v → v.isFinite = true :=
      fun hj => hbuf _ (List.mem_of_getElem? hj)
    rw [hn, hD1'] at em1 e0 e1 e2
    rw [show 1 - 1 = 0 from rfl, tapIn_zero] at em1
    rw [tapIn_of_ne_zero _ _ _ _ (by omega)] at e0 e1 e2
    simp only [Option.some.injEq] at em1
    obtain ⟨hf, hv⟩ := lagrange4_f32_zero _ xm1 x0 x1 x2 s hs (em1 ▸ hx hD1') (fin e0) (fin e1)
      (fin e2)
    rw [hy]
    exact ⟨hf, x0, by rw [hD1']; exact e0, hv⟩
  · -- `D ≥ 2`: the same as `read_interp_f32`.
    have h2 : 2 ≤ (Float.toUScalar .Usize delay).val := by
      have hs := USize.le_size
      rw [toUScalar_usize_val_f64 delay hfin, hD, Nat.floor_natCast]
      omega
    rw [read_interp_with_input_f32_eq_read_interp buffer position delay x h2]
    exact read_interp_f32_whole buffer position delay D hL hL53 hfin hD hD2 hDL hbuf

/-- **The same as `read_f32`.** Under the conditions of `read_interp_with_input_f32_whole`, for
any `usize` delay `d` with value `D`: `read_interp_with_input_f32` at `delay` and `read_f32` at
`d` both never fail, and return values that are equal as real numbers. -/
theorem read_interp_with_input_f32_whole_eq_read (buffer : Slice Float32) (position : Std.Usize)
    (delay : Float) (x : Float32) (d : Std.Usize) (hL : 5 ≤ buffer.length)
    (hL53 : buffer.length ≤ 2 ^ 53)
    (hfin : delay.isFinite = true) (hD : real_f64 delay = d.val) (hD1 : 1 ≤ d.val)
    (hDL : d.val ≤ buffer.length - 2) (hbuf : ∀ x ∈ buffer.val, x.isFinite = true)
    (hx : d.val = 1 → x.isFinite = true) :
    ∃ y s, read_interp_with_input_f32 buffer position delay x = ok y ∧
      read_f32 buffer position d = ok s ∧ real_f32 y = real_f32 s := by
  obtain ⟨y, hy, -, s, hs, hys⟩ := exists_ok_of_spec
    (read_interp_with_input_f32_whole buffer position delay x d.val hL hL53 hfin hD hD1 hDL hbuf hx)
  obtain ⟨s', hs', hss⟩ := exists_ok_of_spec (read_f32_spec buffer position d (by omega))
  have hmin : min d.val (buffer.length - 1) = d.val := by omega
  rw [hmin, hs] at hss
  cases hss
  exact ⟨y, _, hy, hs', hys⟩

end conjure_dsp_lib.delay

end
