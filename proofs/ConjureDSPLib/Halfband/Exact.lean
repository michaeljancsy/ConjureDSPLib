module

public import ConjureDSPLib.Halfband.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Half-band filters in exact arithmetic

The filters of `src/halfband.rs` with every operation done on real numbers. Signals are formal
power series: `∑ s[n]·Xⁿ`, with `X` in the place of `z⁻¹`, so that a product is a convolution. This
file proves:

1. `cell_real_transfer`, `mk_cellSeq_real`: a cell is the first-order all-pass recurrence, with
   transfer function `(a + z⁻¹)/(1 + a·z⁻¹)` at the lower rate; `norm_allpass_real`: its magnitude
   is 1 on the unit circle; `pole_real_norm_lt_one`: for `|a| < 1` its poles are inside.
2. The polyphase identities, from a zero state: `upsample_real_polyphase` (the upsampler is `2·H` on
   the input with a zero after each sample), `downsample_real_polyphase` and
   `downsample_split_real_polyphase` (the downsampler is `H`, and the high band `½·(A0 - A1)`, on
   the input, keeping the samples of odd index), and `round_trip_real` (up then down is the product
   of all the cells at the lower rate, with a zero high band).
3. The response of `H = ½·(A0 + A1)` on the unit circle: `power_complementary_real`,
   `transfer_real_dc`, `transfer_real_nyquist` and `normSq_transfer_real_quarter`.
-/

@[expose] public section

open PowerSeries

namespace conjure_dsp_lib.halfband

/-! ## The filters on real numbers -/

/-- One cell in exact arithmetic: `(s - y1)·a + x1`. -/
def cell_real {R : Type} [Ring R] (a x1 y1 s : R) : R := (s - y1) * a + x1

/-- The upsampler in exact arithmetic, from a zero state, on a list of samples. -/
noncomputable def upsample_real (as us : List ℝ) : List ℝ :=
  interleave (runBlock cell_real as (as.map fun _ => 0) (as.map fun _ => 0)
    (us.map fun u => (u, u))).1

/-- The splitting downsampler in exact arithmetic, from a zero state, on a list of samples: the
pairs `(low, high)`, with the first path started from the second sample of each pair. -/
noncomputable def downsample_split_real (as us : List ℝ) : List (ℝ × ℝ) :=
  (runBlock cell_real as (as.map fun _ => 0) (as.map fun _ => 0)
    ((pairs us).map fun u => (u.2, u.1))).1.map
      fun p => ((p.1 + p.2) * (1 / 2), p.1 - (p.1 + p.2) * (1 / 2))

/-- The downsampler in exact arithmetic, from a zero state. -/
noncomputable def downsample_real (as us : List ℝ) : List ℝ :=
  (downsample_split_real as us).map Prod.fst

/-! ## One cell -/

/-- **A cell is the first-order all-pass recurrence**: with `s n` its inputs, output `n + 1` is
`a·s[n+1] + s[n] - a·y[n]`. -/
theorem cellSeq_real_succ (a x y : ℝ) (s : ℕ → ℝ) (n : ℕ) :
    cellSeq cell_real a x y s (n + 1) = a * s (n + 1) + s n - a * cellSeq cell_real a x y s n := by
  rw [cellSeq, cell_real]; ring

/-- The transfer function of a cell, as a function of the delay `v` (`z⁻¹` at the lower rate, `z⁻²`
at the higher): `(a + v)/(1 + a·v)`. -/
noncomputable def allpass_real (a : ℝ) (v : ℂ) : ℂ := (a + v) / (1 + a * v)

/-- **Transfer function**: with input `s·v⁻ⁿ` at every past time `n`, that is, previous input `v·s`,
and previous output `v·T·s`, the cell's output is `T·s`, for `T = (a + v)/(1 + a·v)`. -/
theorem cell_real_transfer (a : ℝ) (v s : ℂ) (h : 1 + a * v ≠ 0) :
    cell_real (a : ℂ) (v * s) (v * (allpass_real a v * s)) s = allpass_real a v * s := by
  have hT : allpass_real a v * (1 + a * v) = a + v := div_mul_cancel₀ _ h
  unfold cell_real
  linear_combination (-s) * hT

/-- **The magnitude is 1 on the unit circle.** -/
theorem norm_allpass_real (a : ℝ) (v : ℂ) (hv : ‖v‖ = 1) (h : 1 + a * v ≠ 0) :
    ‖allpass_real a v‖ = 1 := by
  have h2 : Complex.normSq (a + v) = Complex.normSq (1 + a * v) := by
    have hv2 : v.re * v.re + v.im * v.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv, one_pow]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    linear_combination (1 - a ^ 2) * hv2
  have h3 : ‖(a : ℂ) + v‖ = ‖1 + a * v‖ := by
    rw [Complex.norm_def, Complex.norm_def, h2]
  rw [allpass_real, norm_div, h3, div_self (norm_ne_zero_iff.mpr h)]

/-- **Poles inside the unit circle**: for `|a| < 1`, a zero `z` of a cell's denominator
`1 + a·z⁻²` has `|z| < 1`. -/
theorem pole_real_norm_lt_one (a : ℝ) (ha : |a| < 1) (z : ℂ) (h : 1 + a * z⁻¹ ^ 2 = 0) :
    ‖z‖ < 1 := by
  have h1 : (a : ℂ) * z⁻¹ ^ 2 = -1 := by linear_combination h
  have h2 : |a| * ‖z‖⁻¹ ^ 2 = 1 := by
    have := congrArg norm h1
    simpa [norm_mul, norm_pow, norm_inv] using this
  by_contra hz
  have h3 : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (not_lt.mp hz)
  have h4 : ‖z‖⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h3
  nlinarith [abs_nonneg a, sq_nonneg ‖z‖⁻¹]

/-! ## Signals as power series -/

/-- The all-pass `(a + X)/(1 + a·X)` as a power series. -/
noncomputable def allpassSeries (a : ℝ) : ℝ⟦X⟧ := (C a + X) * (1 + C a * X)⁻¹

/-- **A cell from a zero state multiplies its input by `(a + X)/(1 + a·X)`.** -/
theorem mk_cellSeq_real (a : ℝ) (s : ℕ → ℝ) :
    mk (cellSeq cell_real a 0 0 s) = allpassSeries a * mk s := by
  have hc : constantCoeff (1 + C a * X : ℝ⟦X⟧) ≠ 0 := by simp
  have h : (1 + C a * X) * mk (cellSeq cell_real a 0 0 s) = (C a + X) * mk s := by
    ext n
    rcases n with _ | n
    · simp [cellSeq, cell_real, mul_comm]
    · simp only [add_mul, one_mul, mul_assoc, map_add, coeff_mk, coeff_C_mul, coeff_succ_X_mul,
        cellSeq_real_succ]
      ring
  calc mk (cellSeq cell_real a 0 0 s)
      = ((1 + C a * X) * (1 + C a * X)⁻¹) * mk (cellSeq cell_real a 0 0 s) := by
        rw [PowerSeries.mul_inv_cancel _ hc, one_mul]
    _ = (1 + C a * X)⁻¹ * ((1 + C a * X) * mk (cellSeq cell_real a 0 0 s)) := by ring
    _ = allpassSeries a * mk s := by rw [h, allpassSeries]; ring

/-- The two paths at the lower rate, as power series: the products of `allpassSeries` over the
coefficients of even index, and over those of odd index. -/
noncomputable def pathSeries (as : List ℝ) : ℝ⟦X⟧ × ℝ⟦X⟧ :=
  (((pathCoeffs as).1.map allpassSeries).prod, ((pathCoeffs as).2.map allpassSeries).prod)

/-- From a zero state, the chain of cells multiplies the first path's signal by the product of the
even cells, and the second's by the product of the odd ones. -/
theorem mk_chainSeq_real : ∀ (as : List ℝ) (P Q : ℕ → ℝ),
    let c := chainSeq cell_real as (as.map fun _ => 0) (as.map fun _ => 0) P Q
    mk c.1 = (pathSeries as).1 * mk P ∧ mk c.2 = (pathSeries as).2 * mk Q
  | [], P, Q => by simp [chainSeq, pathSeries, pathCoeffs]
  | a :: as, P, Q => by
    have h := mk_chainSeq_real as Q (cellSeq cell_real a 0 0 P)
    simp only [chainSeq, List.map_cons]
    refine ⟨?_, ?_⟩
    · rw [h.2, mk_cellSeq_real]
      simp only [pathSeries, pathCoeffs, List.map_cons, List.prod_cons]
      ring
    · rw [h.1]; simp only [pathSeries, pathCoeffs]

/-- The low-pass `H = ½·(A0 + A1)` at the higher rate, as a power series: `A0(X)` is the first
path at `X²`, and `A1(X)` is `X` times the second path at `X²`. -/
noncomputable def lowSeries (as : List ℝ) : ℝ⟦X⟧ :=
  C (1 / 2) * (expand 2 two_ne_zero (pathSeries as).1 + X * expand 2 two_ne_zero (pathSeries as).2)

/-- The high-pass `½·(A0 - A1)` at the higher rate, as a power series. -/
noncomputable def highSeries (as : List ℝ) : ℝ⟦X⟧ :=
  C (1 / 2) * (expand 2 two_ne_zero (pathSeries as).1 - X * expand 2 two_ne_zero (pathSeries as).2)

/-- A list as a signal: its entries, then zeros. -/
def signal (l : List ℝ) (n : ℕ) : ℝ := l.getD n 0

/-- A signal with a zero put after each sample. -/
def zeroStuff (s : ℕ → ℝ) (n : ℕ) : ℝ := if n % 2 = 0 then s (n / 2) else 0

theorem mk_zeroStuff (s : ℕ → ℝ) : mk (zeroStuff s) = expand 2 two_ne_zero (mk s) := by
  ext n
  rw [coeff_mk, zeroStuff, coeff_expand]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [h, Nat.dvd_of_mod_eq_zero h]
  · have : ¬ 2 ∣ n := by omega
    simp [h, this]

theorem coeff_expand_even (f : ℝ⟦X⟧) (m : ℕ) : coeff (2 * m) (expand 2 two_ne_zero f) = coeff m f :=
  coeff_expand_mul 2 two_ne_zero f m

theorem coeff_expand_odd (f : ℝ⟦X⟧) (m : ℕ) : coeff (2 * m + 1) (expand 2 two_ne_zero f) = 0 :=
  coeff_expand_of_not_dvd 2 two_ne_zero f (by omega)

theorem coeff_X_expand_even (f : ℝ⟦X⟧) (m : ℕ) :
    coeff (2 * m) (X * expand 2 two_ne_zero f) = 0 := by
  rcases m with _ | m
  · simp
  · rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, coeff_succ_X_mul, coeff_expand_odd]

theorem coeff_X_expand_odd (f : ℝ⟦X⟧) (m : ℕ) :
    coeff (2 * m + 1) (X * expand 2 two_ne_zero f) = coeff m f := by
  rw [coeff_succ_X_mul, coeff_expand_even]

/-- Entry `n` of a block's output from a zero state, as coefficients of the two paths' products. -/
theorem runBlock_real_getElem? (as : List ℝ) (us : List (ℝ × ℝ)) (n : ℕ) (hn : n < us.length) :
    (runBlock cell_real as (as.map fun _ => 0) (as.map fun _ => 0) us).1[n]? =
      some (coeff n ((pathSeries as).1 * mk (signal (us.map Prod.fst))),
        coeff n ((pathSeries as).2 * mk (signal (us.map Prod.snd)))) := by
  rw [runBlock_getElem? cell_real as us _ _ (signal (us.map Prod.fst)) (signal (us.map Prod.snd))
    (fun m hm => by simp [signal, hm]) n hn]
  obtain ⟨h1, h2⟩ := mk_chainSeq_real as (signal (us.map Prod.fst)) (signal (us.map Prod.snd))
  rw [← h1, ← h2, coeff_mk, coeff_mk]

/-- **Polyphase identity, up.** In exact arithmetic, from a zero state, output `n` of the upsampler
is sample `n` of `2·H` applied to the input with a zero put after each sample. -/
theorem upsample_real_polyphase (as us : List ℝ) (n : ℕ) (hn : n < 2 * us.length) :
    (upsample_real as us)[n]? =
      some (coeff n (C 2 * lowSeries as * mk (zeroStuff (signal us)))) := by
  have hf : (us.map fun u => (u, u)).map Prod.fst = us := by simp [Function.comp_def]
  have hs : (us.map fun u => (u, u)).map Prod.snd = us := by simp [Function.comp_def]
  rw [upsample_real, interleave_getElem?,
    runBlock_real_getElem? as _ (n / 2) (by simp; omega), hf, hs, mk_zeroStuff]
  have e : C 2 * lowSeries as * expand 2 two_ne_zero (mk (signal us)) =
      expand 2 two_ne_zero ((pathSeries as).1 * mk (signal us)) +
        X * expand 2 two_ne_zero ((pathSeries as).2 * mk (signal us)) := by
    have h2 : (C 2 : ℝ⟦X⟧) * C (1 / 2) = 1 := by rw [← map_mul]; norm_num
    rw [lowSeries, map_mul, map_mul]
    linear_combination (expand 2 two_ne_zero (pathSeries as).1 +
      X * expand 2 two_ne_zero (pathSeries as).2) * expand 2 two_ne_zero (mk (signal us)) * h2
  rw [e, map_add]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [coeff_expand_even, coeff_X_expand_even]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    rw [coeff_expand_odd, coeff_X_expand_odd]
    simp [show (2 * m + 1) / 2 = m by omega]

/-- A signal is its samples of even index and its samples of odd index, laid out in turn. -/
theorem mk_signal_split (us : List ℝ) :
    mk (signal us) = expand 2 two_ne_zero (mk fun m => signal us (2 * m)) +
      X * expand 2 two_ne_zero (mk fun m => signal us (2 * m + 1)) := by
  ext n
  rw [map_add]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    simp [coeff_X_expand_even]
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    simp [coeff_expand_odd]

/-- The pairs' first entries are the samples of even index, up to the last whole pair, and the
second ones those of odd index. -/
theorem signal_pairs (us : List ℝ) (m : ℕ) (hm : m < us.length / 2) :
    signal ((pairs us).map Prod.fst) m = signal us (2 * m) ∧
      signal ((pairs us).map Prod.snd) m = signal us (2 * m + 1) := by
  have h : m < (pairs us).length := by rwa [length_pairs]
  have h0 : 2 * m < us.length := by omega
  have h1 : 2 * m + 1 < us.length := by omega
  simp [signal, h, h0, h1, pairs_getElem us m h]

/-- A product's coefficient `n` depends on the factors' coefficients up to `n` only. -/
theorem coeff_mul_congr (f : ℝ⟦X⟧) (s t : ℕ → ℝ) (n : ℕ) (h : ∀ m ≤ n, s m = t m) :
    coeff n (f * mk s) = coeff n (f * mk t) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [coeff_mk, coeff_mk, h p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)]

/-- **Polyphase identity, down, both bands.** In exact arithmetic, from a zero state, output `m` of
the splitting downsampler is sample `2·m + 1` of `H`, and of the high-pass `½·(A0 - A1)`, applied
to the input. -/
theorem downsample_split_real_polyphase (as us : List ℝ) (m : ℕ) (hm : m < us.length / 2) :
    (downsample_split_real as us)[m]? =
      some (coeff (2 * m + 1) (lowSeries as * mk (signal us)),
        coeff (2 * m + 1) (highSeries as * mk (signal us))) := by
  have hf : ((pairs us).map fun u => (u.2, u.1)).map Prod.fst = (pairs us).map Prod.snd := by simp
  have hs : ((pairs us).map fun u => (u.2, u.1)).map Prod.snd = (pairs us).map Prod.fst := by simp
  rw [downsample_split_real, List.getElem?_map,
    runBlock_real_getElem? as _ m (by simp [length_pairs, hm]), hf, hs,
    coeff_mul_congr _ _ (fun k => signal us (2 * k + 1)) m
      (fun k hk => (signal_pairs us k (by omega)).2),
    coeff_mul_congr _ _ (fun k => signal us (2 * k)) m
      (fun k hk => (signal_pairs us k (by omega)).1), mk_signal_split]
  set E := mk fun k => signal us (2 * k)
  set O := mk fun k => signal us (2 * k + 1)
  set A := (pathSeries as).1 with hA
  set B := (pathSeries as).2 with hB
  -- The samples of odd index of `A(X²)·(E(X²) + X·O(X²))` and of `X·B(X²)·(E(X²) + X·O(X²))`.
  have hfirst : coeff (2 * m + 1) (expand 2 two_ne_zero A *
      (expand 2 two_ne_zero E + X * expand 2 two_ne_zero O)) = coeff m (A * O) := by
    rw [show expand 2 two_ne_zero A * (expand 2 two_ne_zero E + X * expand 2 two_ne_zero O) =
      expand 2 two_ne_zero (A * E) + X * expand 2 two_ne_zero (A * O) by
        rw [map_mul, map_mul]; ring, map_add, coeff_expand_odd, coeff_X_expand_odd, zero_add]
  have hsecond : coeff (2 * m + 1) (X * expand 2 two_ne_zero B *
      (expand 2 two_ne_zero E + X * expand 2 two_ne_zero O)) = coeff m (B * E) := by
    rw [show X * expand 2 two_ne_zero B * (expand 2 two_ne_zero E + X * expand 2 two_ne_zero O) =
      X * expand 2 two_ne_zero (B * E) + X * (X * expand 2 two_ne_zero (B * O)) by
        rw [map_mul, map_mul]; ring, map_add, coeff_X_expand_odd, coeff_succ_X_mul,
        coeff_X_expand_even, add_zero]
  rw [lowSeries, highSeries, ← hA, ← hB, mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, add_mul,
    sub_mul, map_add, map_sub, hfirst, hsecond]
  simp only [Option.map_some]
  congr 2 <;> ring

/-- **Polyphase identity, down.** In exact arithmetic, from a zero state, output `m` of the
downsampler is sample `2·m + 1` of `H` applied to the input. -/
theorem downsample_real_polyphase (as us : List ℝ) (m : ℕ) (hm : m < us.length / 2) :
    (downsample_real as us)[m]? = some (coeff (2 * m + 1) (lowSeries as * mk (signal us))) := by
  rw [downsample_real, List.getElem?_map, downsample_split_real_polyphase as us m hm]
  rfl

/-- The product of the two paths is the product over every cell. -/
theorem pathSeries_mul : ∀ as : List ℝ,
    (pathSeries as).1 * (pathSeries as).2 = (as.map allpassSeries).prod
  | [] => by simp [pathSeries, pathCoeffs]
  | a :: as => by
    have h := pathSeries_mul as
    simp only [pathSeries, pathCoeffs, List.map_cons, List.prod_cons] at h ⊢
    rw [← h]; ring

/-- **Up, then down.** In exact arithmetic, from zero states and with the same coefficients,
splitting the upsampler's output gives a low band that is the input filtered by every cell in turn,
at the lower rate, and a high band of zeros. -/
theorem round_trip_real (as us : List ℝ) (n : ℕ) (hn : n < us.length) :
    (downsample_split_real as (upsample_real as us))[n]? =
      some (coeff n ((as.map allpassSeries).prod * mk (signal us)), 0) := by
  set b := (runBlock cell_real as (as.map fun _ => 0) (as.map fun _ => 0)
    (us.map fun u => (u, u))).1 with hb
  have hbl : b.length = us.length := by rw [hb, length_runBlock, List.length_map]
  have hbn : ∀ k < us.length, b[k]? = some (coeff k ((pathSeries as).1 * mk (signal us)),
      coeff k ((pathSeries as).2 * mk (signal us))) := by
    intro k hk
    have := runBlock_real_getElem? as (us.map fun u => (u, u)) k (by simpa using hk)
    simpa [hb, Function.comp_def] using this
  rw [downsample_split_real, upsample_real, ← hb, pairs_interleave, List.getElem?_map,
    runBlock_real_getElem? as _ n (by simp [hbl, hn])]
  have h1 : coeff n ((pathSeries as).1 * mk (signal ((b.map fun u => (u.2, u.1)).map Prod.fst))) =
      coeff n ((as.map allpassSeries).prod * mk (signal us)) := by
    rw [coeff_mul_congr _ _ (fun k => coeff k ((pathSeries as).2 * mk (signal us))) n
      (fun k hk => by
        have := hbn k (by omega)
        simp [signal, this]),
      show (mk fun k => coeff k ((pathSeries as).2 * mk (signal us))) =
        (pathSeries as).2 * mk (signal us) by ext; simp, ← mul_assoc, pathSeries_mul]
  have h2 : coeff n ((pathSeries as).2 * mk (signal ((b.map fun u => (u.2, u.1)).map Prod.snd))) =
      coeff n ((as.map allpassSeries).prod * mk (signal us)) := by
    rw [coeff_mul_congr _ _ (fun k => coeff k ((pathSeries as).1 * mk (signal us))) n
      (fun k hk => by
        have := hbn k (by omega)
        simp [signal, this]),
      show (mk fun k => coeff k ((pathSeries as).1 * mk (signal us))) =
        (pathSeries as).1 * mk (signal us) by ext; simp, ← mul_assoc,
      mul_comm (pathSeries as).2, pathSeries_mul]
  rw [h1, h2]
  simp only [Option.map_some]
  congr 2 <;> ring

/-! ## The response of the whole filter -/

/-- The two paths' transfer functions at the higher rate: `A0(z)`, the product of
`(a + z⁻²)/(1 + a·z⁻²)` over the coefficients of even index, and `A1(z)`, `z⁻¹` times the product
over those of odd index. -/
noncomputable def pathTransfer_real (as : List ℝ) (z : ℂ) : ℂ × ℂ :=
  (((pathCoeffs as).1.map fun a => allpass_real a (z⁻¹ ^ 2)).prod,
    z⁻¹ * ((pathCoeffs as).2.map fun a => allpass_real a (z⁻¹ ^ 2)).prod)

/-- The low-pass transfer function `H(z) = ½·(A0(z) + A1(z))`. -/
noncomputable def transfer_real (as : List ℝ) (z : ℂ) : ℂ :=
  ((pathTransfer_real as z).1 + (pathTransfer_real as z).2) / 2

/-- The high-pass transfer function `½·(A0(z) - A1(z))`. -/
noncomputable def highTransfer_real (as : List ℝ) (z : ℂ) : ℂ :=
  ((pathTransfer_real as z).1 - (pathTransfer_real as z).2) / 2

theorem mem_pathCoeffs : ∀ (as : List ℝ) (a : ℝ),
    a ∈ (pathCoeffs as).1 ∨ a ∈ (pathCoeffs as).2 → a ∈ as
  | [], a, h => by simp [pathCoeffs] at h
  | b :: as, a, h => by
    have ih := mem_pathCoeffs as a
    simp only [pathCoeffs, List.mem_cons] at h ⊢
    tauto

theorem norm_prod_eq_one (l : List ℂ) (h : ∀ x ∈ l, ‖x‖ = 1) : ‖l.prod‖ = 1 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [h x (by simp), ih fun y hy => h y (by simp [hy])]

/-- On the unit circle, where no cell's denominator is zero, `|A0(z)| = |A1(z)| = 1`. -/
theorem norm_pathTransfer_real (as : List ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (h : ∀ a ∈ as, 1 + (a : ℂ) * z⁻¹ ^ 2 ≠ 0) :
    ‖(pathTransfer_real as z).1‖ = 1 ∧ ‖(pathTransfer_real as z).2‖ = 1 := by
  have hv : ‖z⁻¹ ^ 2‖ = 1 := by rw [norm_pow, norm_inv, hz, inv_one, one_pow]
  have hp : ∀ l : List ℝ, (∀ a ∈ l, a ∈ as) →
      ‖(l.map fun a => allpass_real a (z⁻¹ ^ 2)).prod‖ = 1 := fun l hl =>
    norm_prod_eq_one _ (by
      simp only [List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      exact norm_allpass_real a _ hv (h a (hl a ha)))
  refine ⟨hp _ fun a ha => mem_pathCoeffs as a (.inl ha), ?_⟩
  rw [pathTransfer_real, norm_mul, norm_inv, hz, inv_one, one_mul]
  exact hp _ fun a ha => mem_pathCoeffs as a (.inr ha)

/-- **The two bands are power complementary**: on the unit circle, where no cell's denominator is
zero, `|H(z)|² + |½·(A0(z) - A1(z))|² = 1`. -/
theorem power_complementary_real (as : List ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (h : ∀ a ∈ as, 1 + (a : ℂ) * z⁻¹ ^ 2 ≠ 0) :
    ‖transfer_real as z‖ ^ 2 + ‖highTransfer_real as z‖ ^ 2 = 1 := by
  obtain ⟨h0, h1⟩ := norm_pathTransfer_real as z hz h
  have hp := parallelogram_law_with_norm ℝ (pathTransfer_real as z).1 (pathTransfer_real as z).2
  rw [transfer_real, highTransfer_real, norm_div, norm_div]
  rw [h0, h1] at hp
  simp only [Complex.norm_ofNat]
  linarith

theorem prod_map_eq_one {l : List ℝ} {f : ℝ → ℂ} (h : ∀ a ∈ l, f a = 1) : (l.map f).prod = 1 := by
  induction l with
  | nil => simp
  | cons x l ih => simp [h x (by simp), ih fun y hy => h y (by simp [hy])]

theorem allpass_real_one (a : ℝ) (ha : a ≠ -1) : allpass_real a 1 = 1 := by
  have h : (a : ℂ) + 1 ≠ 0 := by
    exact_mod_cast fun h => ha (by linarith)
  rw [allpass_real, mul_one, add_comm 1, div_self h]

/-- **Gain 1 at DC**, when no coefficient is `-1`: `H(1) = 1`. -/
theorem transfer_real_dc (as : List ℝ) (h : ∀ a ∈ as, a ≠ -1) : transfer_real as 1 = 1 := by
  rw [transfer_real, pathTransfer_real]
  simp only [inv_one, one_pow, one_mul]
  rw [prod_map_eq_one fun a ha => allpass_real_one a (h a (mem_pathCoeffs as a (.inl ha))),
    prod_map_eq_one fun a ha => allpass_real_one a (h a (mem_pathCoeffs as a (.inr ha)))]
  norm_num

/-- **Zero at half the higher sample rate**, when no coefficient is `-1`: `H(-1) = 0`. -/
theorem transfer_real_nyquist (as : List ℝ) (h : ∀ a ∈ as, a ≠ -1) :
    transfer_real as (-1) = 0 := by
  rw [transfer_real, pathTransfer_real]
  have e : ((-1 : ℂ)⁻¹) ^ 2 = 1 := by norm_num
  simp only [e]
  rw [prod_map_eq_one fun a ha => allpass_real_one a (h a (mem_pathCoeffs as a (.inl ha))),
    prod_map_eq_one fun a ha => allpass_real_one a (h a (mem_pathCoeffs as a (.inr ha)))]
  norm_num

/-- **Half the power at a quarter of the higher sample rate**, when no coefficient is `1`:
`|H(j)|² = ½`. -/
theorem normSq_transfer_real_quarter (as : List ℝ) (h : ∀ a ∈ as, a ≠ 1) :
    ‖transfer_real as Complex.I‖ ^ 2 = 1 / 2 := by
  have e : (Complex.I⁻¹) ^ 2 = -1 := by simp
  have hc : ∀ a ∈ as, allpass_real a (-1) = -1 := by
    intro a ha
    have h1 : (1 : ℂ) - a ≠ 0 := by
      exact_mod_cast fun h' => h a ha (by linarith)
    rw [allpass_real, show (1 : ℂ) + a * -1 = 1 - a by ring, div_eq_iff h1]; ring
  -- Each path's product is a real number of square 1.
  have hp : ∀ l : List ℝ, (∀ a ∈ l, a ∈ as) → ∃ r : ℝ, r ^ 2 = 1 ∧
      (l.map fun a => allpass_real a (-1)).prod = r := by
    intro l
    induction l with
    | nil => intro _; exact ⟨1, by norm_num, by simp⟩
    | cons x l ih =>
      intro hl
      obtain ⟨r, hr, hr'⟩ := ih fun a ha => hl a (by simp [ha])
      exact ⟨-r, by rw [neg_sq, hr], by
        rw [List.map_cons, List.prod_cons, hr', hc x (hl x (by simp))]; push_cast; ring⟩
  obtain ⟨r, hr, hr'⟩ := hp _ fun a ha => mem_pathCoeffs as a (.inl ha)
  obtain ⟨t, ht, ht'⟩ := hp _ fun a ha => mem_pathCoeffs as a (.inr ha)
  rw [transfer_real, pathTransfer_real]
  simp only [e]
  rw [hr', ht', Complex.inv_I]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_div, Complex.normSq_apply]
  simp
  nlinarith

end conjure_dsp_lib.halfband

end
