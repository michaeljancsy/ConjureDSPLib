module

public import ConjureDSPLib.Halfband.Spec
public import ConjureDSPLib.MidSide.SpecF64
public import ConjureDSPLib.Noise.Basic
public import ConjureDSPLib.Delay.Basic
public import ConjureDSPLib.Gain.SpecF64
public import ConjureDSPLib.Special.Basic

/-!
# The half-band designer: what the translated Rust does

About the design functions of `src/halfband.rs`, which are `f64` only, as Aeneas translated them,
each operation in Lean's `Float` (IEEE binary64), with libm's `tan`, `pow`, `sin`, `cos`, `sqrt`,
`log`, `exp`, `log10` and `ceil` modeled as unknown functions. This file proves that each never
fails and returns exactly the operations written here:

1. `transition_params_f64_eq`: the modulus and the nome, `nomeParams_f64`.
2. `coeff_count_f64_eq`, `attenuation_f64_eq`, `cell_group_delay_f64_eq`.
3. `series_num_f64_eq`, `series_den_f64_eq`, `coeff_f64_eq`: one coefficient, `coeffOut_f64`, from
   the two series, each stopped as the code stops it.
4. `design_f64_spec`, `design_for_count_f64_spec`: the coefficients written, and the rest of the
   slice unchanged.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.gain (castNat_f64 usize_toFloat_eq_castNat_f64)
open conjure_dsp_lib.mid_side (half_f64)
open core.f64.consts (PI)

namespace conjure_dsp_lib.halfband

/-- The binary64 number 0.25. -/
def quarter_f64 : Float := Float.ofBits 4598175219545276416

/-- The binary64 number nearest `10⁻¹⁰⁰`, the size at which the series stop. -/
def seriesTol_f64 : Float := Float.ofBits 3110860544497550640

/-! ## The modulus and the nome -/

/-- The modulus and the nome `(k, q)` of a transition width `tb`, in binary64: with
`t = tan((1 - tb * 2) * PI / 4)`, `k = t * t`, `s = pow(1 - k * k, 0.25)`,
`e = 0.5 * (1 - s) / (1 + s)`, `e2 = e * e` and `e4 = e2 * e2`,
`q = e * (1 + e4 * (2 + e4 * (15 + 150 * e4)))`. -/
def nomeParams_f64 (tb : Float) : Float × Float :=
  let t := libm.tanModel_f64 ((1 - tb * 2) * PI / 4)
  let k := t * t
  let s := libm.powModel_f64 (1 - k * k) quarter_f64
  let e := half_f64 * (1 - s) / (1 + s)
  let e2 := e * e
  let e4 := e2 * e2
  (k, e * (1 + e4 * (2 + e4 * (15 + 150 * e4))))

/-- The Rust `transition_params_f64` never fails and returns exactly `nomeParams_f64`. -/
theorem transition_params_f64_eq (tb : Float) :
    transition_params_f64 tb = ok (nomeParams_f64 tb) := by
  simp only [transition_params_f64, libm.math.tan.tan, libm.math.pow.pow, bind_ok]
  rfl

/-! ## The count and the attenuation -/

/-- The order asked for, in binary64, before it is converted to an integer: with
`p = pow(10, -attenuation_db / 10)` and `r = p / (1 - p)`, `ceil(log(r * r / 16) / log(q))`. -/
def orderOf_f64 (attenuation_db q : Float) : Float :=
  let p := libm.powModel_f64 10 (-attenuation_db / 10)
  let r := p / (1 - p)
  libm.ceilModel_f64 (libm.logModel_f64 (r * r / 16) / libm.logModel_f64 q)

/-- The coefficient count: the order as Rust's `as usize` converts it, divided by 2, or 1 if that
is 0. -/
def countOf_f64 (attenuation_db q : Float) : ℕ :=
  max 1 ((Float.toUScalar .Usize (orderOf_f64 attenuation_db q)).val / 2)

theorem count_from_nome_f64_spec (attenuation_db q : Float) :
    count_from_nome_f64 attenuation_db q ⦃ fun r => r.val = countOf_f64 attenuation_db q ⦄ := by
  unfold count_from_nome_f64
  simp only [libm.math.pow.pow, libm.math.log.log, libm.math.ceil.ceil, lift, bind_ok]
  step as ⟨count, hcount⟩
  have hc : count.val = (Float.toUScalar .Usize (orderOf_f64 attenuation_db q)).val / 2 := hcount
  unfold countOf_f64
  rw [← hc]
  split <;> simp only [WP.spec_ok] <;> scalar_tac

/-- **`coeff_count_f64` never fails** and returns `countOf_f64` of the attenuation and the nome. -/
theorem coeff_count_f64_eq (attenuation_db tb : Float) :
    coeff_count_f64 attenuation_db tb ⦃ fun r =>
      r.val = countOf_f64 attenuation_db (nomeParams_f64 tb).2 ⦄ := by
  unfold coeff_count_f64
  rw [transition_params_f64_eq, bind_ok]
  exact count_from_nome_f64_spec _ _

/-- The attenuation in dB of `count` coefficients, in binary64: with `n = 2 * count + 1` and
`r = 4 * exp(n * 0.5 * log(q))`, `-10 * log10(r / (1 + r))`. -/
def attenuationOf_f64 (count : ℕ) (q : Float) : Float :=
  let n := 2 * castNat_f64 count + 1
  let r := 4 * libm.expModel_f64 (n * half_f64 * libm.logModel_f64 q)
  Float.neg 10 * libm.log10Model_f64 (r / (1 + r))

/-- **`attenuation_f64` never fails** and returns `attenuationOf_f64` of the count and the nome. -/
theorem attenuation_f64_eq (count : Std.Usize) (tb : Float) :
    attenuation_f64 count tb = ok (attenuationOf_f64 count.val (nomeParams_f64 tb).2) := by
  unfold attenuation_f64
  rw [transition_params_f64_eq, bind_ok]
  simp only [libm.math.log.log, libm.math.exp.exp, libm.math.log10.log10, lift, bind_ok,
    usize_toFloat_eq_castNat_f64]
  rfl

/-- The group delay formula of one cell, in binary64:
`2 * (1 - a * a) / (a * a + 2 * a * cos(2 * (2 * PI * f_fs)) + 1)`. -/
def groupDelayOf_f64 (a f_fs : Float) : Float :=
  2 * (1 - a * a) / (a * a + 2 * a * libm.cosModel_f64 (2 * (2 * PI * f_fs)) + 1)

/-- **`cell_group_delay_f64` never fails** and returns `groupDelayOf_f64`. -/
theorem cell_group_delay_f64_eq (a f_fs : Float) :
    cell_group_delay_f64 a f_fs = ok (groupDelayOf_f64 a f_fs) := by
  simp only [cell_group_delay_f64, libm.math.cos.cos, bind_ok]
  rfl

/-! ## The powers and the series -/

/-- `x` to the power `n` by repeated squaring, started from `z`: while `n > 0`, `z ← z * x` if `n`
is odd, then `x ← x * x` and `n ← n / 2`. -/
def powLoop_f64 (x : Float) (n : ℕ) (z : Float) : Float :=
  if _h : n = 0 then z else powLoop_f64 (x * x) (n / 2) (if n % 2 = 1 then z * x else z)
termination_by n
decreasing_by omega

/-- `x` to the power `n` by repeated squaring, from 1. -/
def powOf_f64 (x : Float) (n : ℕ) : Float := powLoop_f64 x n 1

/-- The Rust `powi_f64` never fails and returns exactly `powOf_f64`. -/
theorem powi_f64_eq (x : Float) (n : Std.Usize) : powi_f64 x n = ok (powOf_f64 x n.val) := by
  have h : powi_f64 x n ⦃ fun r => r = powOf_f64 x n.val ⦄ := by
    unfold powi_f64 powi_f64_loop
    apply loop.spec_decr_nat (fun s => s.2.1.val)
      (fun s => powLoop_f64 s.1 s.2.1.val s.2.2 = powOf_f64 x n.val)
    · rintro ⟨x1, n1, z1⟩ hinv
      simp only at hinv
      simp only [powi_f64_loop.body]
      split
      · rename_i hpos
        have hpos' : 0 < n1.val := by scalar_tac
        step as ⟨m, hm⟩
        rw [powLoop_f64, dite_eq_right (by omega)] at hinv
        split
        · rename_i h1
          have h1' : n1.val % 2 = 1 := by rw [← hm, h1]; rfl
          simp only [bind_ok]
          step as ⟨n2, hn2⟩
          rw [ite_eq_left h1'] at hinv
          exact ⟨by rw [hn2]; exact hinv, by omega⟩
        · rename_i h1
          have h1' : n1.val % 2 ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq (by rw [hm, h]; rfl))
          simp only [bind_ok]
          step as ⟨n2, hn2⟩
          rw [ite_eq_right h1'] at hinv
          exact ⟨by rw [hn2]; exact hinv, by omega⟩
      · rename_i hpos
        have h0 : n1.val = 0 := by scalar_tac
        simp only [WP.spec_ok]
        rw [powLoop_f64, dite_eq_left h0] at hinv
        exact hinv
    · rfl
  exact special.eq_ok_of_spec h

/-- Term `j` of the numerator's series, with its sign:
`q^(j·(j+1)) * (sin((2·j + 1) * c * PI / n) * sign)`. -/
def numTerm_f64 (q n c sign : Float) (j : ℕ) : Float :=
  powOf_f64 q (j * (j + 1)) * (libm.sinModel_f64 (castNat_f64 (2 * j + 1) * c * PI / n) * sign)

/-- Term `j` of the denominator's series, with its sign:
`q^(j·j) * (cos((2·j) * c * PI / n) * sign)`. -/
def denTerm_f64 (q n c sign : Float) (j : ℕ) : Float :=
  powOf_f64 q (j * j) * (libm.cosModel_f64 (castNat_f64 (2 * j) * c * PI / n) * sign)

/-- A series as the code sums it, from term `j` and sum `sum`: for `j` below `stop`, add term `j`
with its sign, and go on to `j + 1` with the other sign when the term is above `seriesTol_f64` in
size. -/
def seriesLoop_f64 (term : Float → ℕ → Float) (stop : ℕ) (sum sign : Float) (j : ℕ) : Float :=
  if j < stop then
    if seriesTol_f64 < (term sign j).abs then
      seriesLoop_f64 term stop (sum + term sign j) (-sign) (j + 1)
    else sum + term sign j
  else sum
termination_by stop - j

/-- The numerator's sum in binary64: `numTerm_f64` from term 0, with sign `+` first, at most 64
terms. -/
def seriesNum_f64 (q n c : Float) : Float :=
  seriesLoop_f64 (numTerm_f64 q n c) 64 (Float.ofBits 0) 1 0

/-- The denominator's sum in binary64: `denTerm_f64` from term 1, with sign `-` first, at most 64
terms. -/
def seriesDen_f64 (q n c : Float) : Float :=
  seriesLoop_f64 (denTerm_f64 q n c) 65 (Float.ofBits 0) (Float.ofBits 13830554455654793216) 1

/-- One step of a series, for a term to add and a rest given as the code's flag `more`. -/
theorem seriesLoop_f64_step (term : Float → ℕ → Float) {stop j : ℕ} (sum sign : Float)
    (hj : j < stop) :
    (if decide (seriesTol_f64 < (term sign j).abs) = true then
      seriesLoop_f64 term stop (sum + term sign j) (-sign) (j + 1) else sum + term sign j) =
      seriesLoop_f64 term stop sum sign j := by
  conv_rhs => rw [seriesLoop_f64]
  simp only [hj, ↓reduceIte, decide_eq_true_eq]

/-- The Rust `series_num_f64` never fails and returns exactly `seriesNum_f64`. -/
theorem series_num_f64_eq (q n c : Float) :
    series_num_f64 q n c = ok (seriesNum_f64 q n c) := by
  have h : series_num_f64 q n c ⦃ fun r => r = seriesNum_f64 q n c ⦄ := by
    unfold series_num_f64 series_num_f64_loop
    apply loop.spec_decr_nat (fun s => 64 - s.2.2.1.val)
      (fun s => (if s.2.2.2 = true then
        seriesLoop_f64 (numTerm_f64 q n c) 64 s.1 s.2.1 s.2.2.1.val else s.1) =
          seriesNum_f64 q n c)
    · rintro ⟨sum, sign, j, more⟩ hinv
      simp only at hinv
      simp only [series_num_f64_loop.body, MAX_TERMS]
      split
      · rename_i hm
        rw [ite_eq_left hm] at hinv
        split
        · rename_i hlt
          have hlt' : j.val < 64 := by scalar_tac
          step as ⟨i, hi⟩
          step as ⟨i1, hi1⟩
          simp only [lift, bind_ok, usize_toFloat_eq_castNat_f64]
          step as ⟨i2, hi2⟩
          step as ⟨i3, hi3⟩
          · rw [hi2]
            have : j.val * (j.val + 1) ≤ 63 * 64 := Nat.mul_le_mul (by omega) (by omega)
            scalar_tac
          rw [powi_f64_eq, bind_ok]
          simp only [libm.math.sin.sin, bind_ok, WP.spec_ok]
          refine ⟨?_, by omega⟩
          rw [← hinv, ← seriesLoop_f64_step _ sum sign hlt', hi2]
          have e1 : i1.val = 2 * j.val + 1 := by omega
          have e3 : i3.val = j.val * (j.val + 1) := by rw [hi3, hi2]
          rw [e1, e3]
          rfl
        · rename_i hlt
          have hlt' : ¬ j.val < 64 := by scalar_tac
          simp only [WP.spec_ok]
          rw [seriesLoop_f64, ite_eq_right hlt'] at hinv
          exact hinv
      · rename_i hm
        rw [ite_eq_right hm] at hinv
        simp only [WP.spec_ok]
        exact hinv
    · rfl
  exact special.eq_ok_of_spec h

/-- The Rust `series_den_f64` never fails and returns exactly `seriesDen_f64`. -/
theorem series_den_f64_eq (q n c : Float) :
    series_den_f64 q n c = ok (seriesDen_f64 q n c) := by
  have h : series_den_f64 q n c ⦃ fun r => r = seriesDen_f64 q n c ⦄ := by
    unfold series_den_f64 series_den_f64_loop
    apply loop.spec_decr_nat (fun s => 65 - s.2.2.1.val)
      (fun s => (if s.2.2.2 = true then
        seriesLoop_f64 (denTerm_f64 q n c) 65 s.1 s.2.1 s.2.2.1.val else s.1) =
          seriesDen_f64 q n c)
    · rintro ⟨sum, sign, j, more⟩ hinv
      simp only at hinv
      simp only [series_den_f64_loop.body, MAX_TERMS]
      split
      · rename_i hm
        rw [ite_eq_left hm] at hinv
        split
        · rename_i hlt
          have hlt' : j.val < 65 := by scalar_tac
          step as ⟨i, hi⟩
          simp only [lift, bind_ok, usize_toFloat_eq_castNat_f64]
          have hjj : j.val * j.val ≤ 64 * 64 := Nat.mul_le_mul (by omega) (by omega)
          step as ⟨i1, hi1⟩
          rw [powi_f64_eq, bind_ok]
          simp only [libm.math.cos.cos, bind_ok]
          step as ⟨i2, hi2⟩
          refine ⟨?_, by omega⟩
          rw [← hinv, ← seriesLoop_f64_step _ sum sign hlt', hi2, hi, hi1]
          rfl
        · rename_i hlt
          have hlt' : ¬ j.val < 65 := by scalar_tac
          simp only [WP.spec_ok]
          rw [seriesLoop_f64, ite_eq_right hlt'] at hinv
          exact hinv
      · rename_i hm
        rw [ite_eq_right hm] at hinv
        simp only [WP.spec_ok]
        exact hinv
    · rfl
  exact special.eq_ok_of_spec h

/-! ## The coefficients -/

/-- Coefficient `i` from the modulus `k`, the nome `q` and the order `n`, in binary64: with
`c = i + 1`, `w = seriesNum * pow(q, 0.25) / (seriesDen + 0.5)`, `ww = w * w` and
`x = sqrt((1 - ww * k) * (1 - ww / k)) / (1 + ww)`, the coefficient `(1 - x) / (1 + x)`. -/
def coeffOut_f64 (k q n : Float) (i : ℕ) : Float :=
  let c := castNat_f64 (i + 1)
  let w := seriesNum_f64 q n c * libm.powModel_f64 q quarter_f64 / (seriesDen_f64 q n c + half_f64)
  let ww := w * w
  let x := libm.sqrtModel_f64 ((1 - ww * k) * (1 - ww / k)) / (1 + ww)
  (1 - x) / (1 + x)

/-- The Rust `coeff_f64` never fails, for an index below the largest `usize`, and returns exactly
`coeffOut_f64`. -/
theorem coeff_f64_eq (i : Std.Usize) (k q n : Float) (hi : i.val + 1 ≤ Std.Usize.max) :
    coeff_f64 i k q n = ok (coeffOut_f64 k q n i.val) := by
  have h : coeff_f64 i k q n ⦃ fun r => r = coeffOut_f64 k q n i.val ⦄ := by
    unfold coeff_f64
    step as ⟨i1, hi1⟩
    simp only [lift, bind_ok, usize_toFloat_eq_castNat_f64, series_num_f64_eq, series_den_f64_eq,
      libm.math.pow.pow, libm.math.sqrt.sqrt, WP.spec_ok, hi1]
    rfl
  exact special.eq_ok_of_spec h

/-- The filling loop writes `coeffOut_f64` at each index below `filled`, and leaves the rest. -/
theorem fill_f64_loop_spec (coeffs : Slice Float) (filled : Std.Usize) (k q n : Float)
    (hf : filled.val ≤ coeffs.val.length) :
    fill_f64_loop coeffs filled k q n 0#usize ⦃ fun r =>
      r.val = (List.range filled.val).map (coeffOut_f64 k q n) ++
        coeffs.val.drop filled.val ⦄ := by
  unfold fill_f64_loop
  apply loop.spec_decr_nat (fun s => filled.val - s.2.val)
    (fun s => s.2.val ≤ filled.val ∧
      s.1.val = (List.range s.2.val).map (coeffOut_f64 k q n) ++ coeffs.val.drop s.2.val)
  · rintro ⟨cs, j⟩ ⟨hj, hcs⟩
    simp only at hj hcs
    simp only [fill_f64_loop.body]
    split
    · rename_i hlt
      have hlt' : j.val < filled.val := by scalar_tac
      have hlen : cs.val.length = coeffs.val.length := by
        rw [hcs]; simp; omega
      rw [coeff_f64_eq j k q n (by scalar_tac), bind_ok]
      step as ⟨cs', hcs'⟩
      step as ⟨j', hj'⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hcs', Slice.set_val_eq, hcs, hj',
        noise.set_append_drop _ _ _ (by simp) (by omega), List.range_succ]
      simp
    · simp only [WP.spec_ok]
      have hjn : j.val = filled.val := by scalar_tac
      rw [hcs, hjn]
  · exact ⟨by simp, by simp⟩

/-- The order of a filter of `count` coefficients, as computed in binary64: `2 * count + 1`. -/
def orderOfCount_f64 (count : ℕ) : Float := 2 * castNat_f64 count + 1

theorem fill_f64_spec (coeffs : Slice Float) (filled count : Std.Usize) (k q : Float)
    (hf : filled.val ≤ coeffs.val.length) :
    fill_f64 coeffs filled count k q ⦃ fun r =>
      r.val = (List.range filled.val).map (coeffOut_f64 k q (orderOfCount_f64 count.val)) ++
        coeffs.val.drop filled.val ⦄ := by
  unfold fill_f64
  simp only [lift, bind_ok, usize_toFloat_eq_castNat_f64]
  exact fill_f64_loop_spec coeffs filled k q _ hf

/-- **`design_f64` never fails**, for any arguments. It returns the count of `coeff_count_f64`; the
first `min(count, coeffs.len())` entries of `coeffs` become `coeffOut_f64` with the order
`2 * count + 1`, and the rest are unchanged. -/
theorem design_f64_spec (coeffs : Slice Float) (attenuation_db tb : Float) :
    design_f64 coeffs attenuation_db tb ⦃ fun r =>
      let p := nomeParams_f64 tb
      let count := countOf_f64 attenuation_db p.2
      let m := min count coeffs.val.length
      r.1.val = count ∧
        r.2.val = (List.range m).map (coeffOut_f64 p.1 p.2 (orderOfCount_f64 count)) ++
          coeffs.val.drop m ⦄ := by
  unfold design_f64
  rw [transition_params_f64_eq, bind_ok]
  obtain ⟨count, hc, hcv⟩ := delay.exists_ok_of_spec
    (count_from_nome_f64_spec attenuation_db (nomeParams_f64 tb).2)
  change (do
    let count ← count_from_nome_f64 attenuation_db (nomeParams_f64 tb).2
    let filled ← if count < Slice.len coeffs then ok count else ok (Slice.len coeffs)
    let coeffs1 ← fill_f64 coeffs filled count (nomeParams_f64 tb).1 (nomeParams_f64 tb).2
    ok (count, coeffs1)) ⦃ _ ⦄
  rw [hc, bind_ok]
  have key : ∀ filled : Std.Usize, filled.val = min count.val coeffs.val.length →
      (do
        let coeffs1 ← fill_f64 coeffs filled count (nomeParams_f64 tb).1 (nomeParams_f64 tb).2
        ok (count, coeffs1)) ⦃ fun r =>
      let p := nomeParams_f64 tb
      let count := countOf_f64 attenuation_db p.2
      let m := min count coeffs.val.length
      r.1.val = count ∧
        r.2.val = (List.range m).map (coeffOut_f64 p.1 p.2 (orderOfCount_f64 count)) ++
          coeffs.val.drop m ⦄ := by
    intro filled hf
    obtain ⟨cs, h, hr⟩ := delay.exists_ok_of_spec
      (fill_f64_spec coeffs filled count (nomeParams_f64 tb).1 (nomeParams_f64 tb).2 (by omega))
    rw [h, bind_ok]
    simp only [WP.spec_ok, ← hcv, ← hf]
    exact ⟨trivial, hr⟩
  split <;> simp only [bind_ok] <;> apply key <;> scalar_tac

/-- **`design_for_count_f64` never fails**, for any arguments: every entry of `coeffs` becomes
`coeffOut_f64` with the order `2 * coeffs.len() + 1`. -/
theorem design_for_count_f64_spec (coeffs : Slice Float) (tb : Float) :
    design_for_count_f64 coeffs tb ⦃ fun r =>
      let p := nomeParams_f64 tb
      r.val = (List.range coeffs.val.length).map
        (coeffOut_f64 p.1 p.2 (orderOfCount_f64 coeffs.val.length)) ⦄ := by
  unfold design_for_count_f64
  rw [transition_params_f64_eq, bind_ok]
  obtain ⟨cs, h, hr⟩ := delay.exists_ok_of_spec
    (fill_f64_spec coeffs (Slice.len coeffs) (Slice.len coeffs) (nomeParams_f64 tb).1
      (nomeParams_f64 tb).2 (by simp))
  change fill_f64 coeffs (Slice.len coeffs) (Slice.len coeffs) (nomeParams_f64 tb).1
    (nomeParams_f64 tb).2 ⦃ _ ⦄
  rw [h]
  simp only [WP.spec_ok]
  simpa using hr

end conjure_dsp_lib.halfband

end
