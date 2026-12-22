module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Analog.SpecF64
public import ConjureDSPLib.Complex.RootsF64

/-!
# Peaks and dips of an analog section in f64: what the translated Rust does

About `extrema_f64` from `src/analog/extrema.rs`, as Aeneas translated it, each operation in
Lean's `Float` (IEEE binary64), with libm's `sqrt`, `ilogb` and `scalbn` the unknown functions
`libm.sqrtModel_f64`, `libm.ilogbModel_f64` and `libm.scalbnModel_f64`. This file proves:

1. `extrema_f64_spec`: `extrema_f64` never fails, for any section, and returns exactly
   `extremaOf_f64`: `extremaScaled_f64` of the scaled section when all six coefficients are finite,
   and no extremum otherwise.
2. The steps, each never failing: `normalize_f64_eq` (the scaling, `normal_f64`),
   `stationary_f64_eq` (the coefficients of `P`, `statCoefs_f64`), `roots_f64_eq` (the candidate
   roots, `statRoots_f64`), `keep_f64_eq` (the test that keeps a root, `keepRoot_f64`) and
   `extremum_f64_eq` (an extremum back at the section's frequency and gain, `extremumAt_f64`); and
   the helpers `exponent_eq`, `larger_eq`, `balance_eq` and `is_finite3_eq`.
3. `extrema_f64_of_not_finite`: with a NaN or infinite coefficient, `count = 0`.

`ExtremaExact.lean` has what the scaling does to exact values, and `ExtremaRangeF64.lean` that
nothing overflows on the way to the roots.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex (zero_f64 halve_i32 shift_one_eq)

namespace conjure_dsp_lib.analog

/-- `2.0` in binary64. -/
def two_f64 : Float := Float.ofBits 0x4000000000000000

/-- `4.0` in binary64. -/
def four_f64 : Float := Float.ofBits 0x4010000000000000

/-- `-0.5` in binary64. -/
def negHalf_f64 : Float := Float.ofBits 0xBFE0000000000000

/-- `-2.0` in binary64. -/
def negTwo_f64 : Float := Float.ofBits 0xC000000000000000

/-! ## The scaling -/

/-- The exponent of a coefficient: libm's `ilogb`, or `-100000`, standing for a zero. -/
def coefExp_f64 (x : Float) : Std.I32 :=
  if x == zero_f64 then (-100000)#i32 else libm.ilogbModel_f64 x

/-- The larger of two exponents. -/
def larger_i32 (m n : Std.I32) : Std.I32 := if m >= n then m else n

/-- The exponent of a frequency at which two terms of a quadratic, of coefficients of exponents
`e2`, `e1` and `e0`, have about the same size: `(e0 - e2) / 2` rounded down when both are of
nonzero coefficients; else `e1 - e2` when both are; else `e0 - e1` when both are; else `other`. By
wrapping `i32` arithmetic. -/
def balance_i32 (e2 e1 e0 other : Std.I32) : Std.I32 :=
  if e2 ≠ (-100000)#i32 ∧ e0 ≠ (-100000)#i32 then
    halve_i32 (core.num.I32.wrapping_sub e0 e2)
  else if e2 ≠ (-100000)#i32 ∧ e1 ≠ (-100000)#i32 then core.num.I32.wrapping_sub e1 e2
  else if e1 ≠ (-100000)#i32 ∧ e0 ≠ (-100000)#i32 then core.num.I32.wrapping_sub e0 e1
  else other

/-- The exponent `k` of the frequency: from the denominator, from the numerator when fewer than two
of the denominator's coefficients are nonzero, and `0` when that holds for both. -/
def freqExp_f64 (s : SectionF64) : Std.I32 :=
  balance_i32 (coefExp_f64 s.d2) (coefExp_f64 s.d1) (coefExp_f64 s.d0)
    (balance_i32 (coefExp_f64 s.n2) (coefExp_f64 s.n1) (coefExp_f64 s.n0) 0#i32)

/-- The largest exponent of `x2·2^(2k)`, `x1·2^k` and `x0`. -/
def sizeExp_f64 (k : Std.I32) (x2 x1 x0 : Float) : Std.I32 :=
  larger_i32
    (larger_i32 (core.num.I32.wrapping_add (coefExp_f64 x2) (core.num.I32.wrapping_add k k))
      (core.num.I32.wrapping_add (coefExp_f64 x1) k))
    (coefExp_f64 x0)

/-- The exponent `m` taken out of the numerator. -/
def numExp_f64 (s : SectionF64) : Std.I32 := sizeExp_f64 (freqExp_f64 s) s.n2 s.n1 s.n0

/-- The exponent `n` taken out of the denominator. -/
def denExp_f64 (s : SectionF64) : Std.I32 := sizeExp_f64 (freqExp_f64 s) s.d2 s.d1 s.d0

/-- The scaled section: with `k = freqExp_f64 s`, `m = numExp_f64 s` and `n = denExp_f64 s`, the
coefficients through libm's `scalbn`: `n2` and `d2` by `2^(2k - m)` and `2^(2k - n)`, `n1` and `d1`
by `2^(k - m)` and `2^(k - n)`, `n0` and `d0` by `2^-m` and `2^-n`. -/
def scaledSection_f64 (s : SectionF64) : SectionF64 :=
  let k := freqExp_f64 s
  let k2 := core.num.I32.wrapping_add k k
  let m := numExp_f64 s
  let n := denExp_f64 s
  { n2 := libm.scalbnModel_f64 s.n2 (core.num.I32.wrapping_sub k2 m),
    n1 := libm.scalbnModel_f64 s.n1 (core.num.I32.wrapping_sub k m),
    n0 := libm.scalbnModel_f64 s.n0 (core.num.I32.wrapping_sub 0#i32 m),
    d2 := libm.scalbnModel_f64 s.d2 (core.num.I32.wrapping_sub k2 n),
    d1 := libm.scalbnModel_f64 s.d1 (core.num.I32.wrapping_sub k n),
    d0 := libm.scalbnModel_f64 s.d0 (core.num.I32.wrapping_sub 0#i32 n) }

/-- The scaled section with the exponents `k` of the frequency and `m - n` of the gain. -/
def normal_f64 (s : SectionF64) : extrema.NormalizedF64 :=
  { s := scaledSection_f64 s, k := freqExp_f64 s,
    g := core.num.I32.wrapping_sub (numExp_f64 s) (denExp_f64 s) }

/-! ## The stationary points -/

/-- `n0·d2 - n2·d0` in binary64. -/
def statC_f64 (s : SectionF64) : Float := s.n0 * s.d2 - s.n2 * s.d0

/-- The coefficients of `P` in binary64, with `c = n0 * d2 - n2 * d0`:
`p2 = (n2 * d1 - n1 * d2) * (n2 * d1 + n1 * d2) + 2.0 * ((n2 * d2) * c)`,
`p1 = -2.0 * (c * (n2 * d0 + n0 * d2))` and
`p0 = (n1 * d0 - n0 * d1) * (n1 * d0 + n0 * d1) + 2.0 * ((n0 * d0) * c)`. -/
def statCoefs_f64 (s : SectionF64) : extrema.StationaryF64 :=
  { p2 := (s.n2 * s.d1 - s.n1 * s.d2) * (s.n2 * s.d1 + s.n1 * s.d2) +
      two_f64 * ((s.n2 * s.d2) * statC_f64 s),
    p1 := negTwo_f64 * (statC_f64 s * (s.n2 * s.d0 + s.n0 * s.d2)),
    p0 := (s.n1 * s.d0 - s.n0 * s.d1) * (s.n1 * s.d0 + s.n0 * s.d1) +
      two_f64 * ((s.n0 * s.d0) * statC_f64 s) }

/-- No candidate root: `ua = ub = 0`, `pa = pb = false`. -/
def noRoots_f64 : extrema.RootsF64 := { ua := zero_f64, pa := false, ub := zero_f64, pb := false }

/-- The candidate roots `ua`, `ub` of `p2·u² + p1·u + p0` in binary64, and whether each is a
peak (`pa`, `pb`); `0` for a missing root: when `p2 == 0`, `ua = -p0 / p1` with `pa = p1 < 0` if
`p1 != 0`; otherwise, with `disc = p1 * p1 - 4.0 * (p2 * p0)`, when `disc > 0`,
`r = sqrt(disc)` and `q = -0.5 * (p1 + r)` if `p1 ≥ 0`, `-0.5 * (p1 - r)` if not:
`ua = q / p2` with `pa = p1 ≥ 0`, and `ub = p0 / q` with `pb = ¬ p1 ≥ 0`. -/
def statRoots_f64 (p2 p1 p0 : Float) : extrema.RootsF64 :=
  if p2 == zero_f64 then
    if p1 != zero_f64 then { ua := -p0 / p1, pa := p1 < zero_f64, ub := zero_f64, pb := false }
    else noRoots_f64
  else if p1 * p1 - four_f64 * (p2 * p0) > zero_f64 then
    let r := libm.sqrtModel_f64 (p1 * p1 - four_f64 * (p2 * p0))
    let q := if p1 >= zero_f64 then negHalf_f64 * (p1 + r) else negHalf_f64 * (p1 - r)
    { ua := q / p2, pa := p1 >= zero_f64, ub := p0 / q, pb := ¬ (p1 >= zero_f64) }
  else noRoots_f64

/-- A candidate root is kept when `u > 0` and `u` is finite. -/
def keepRoot_f64 (u : Float) : Bool := if u > zero_f64 then u.isFinite else false

/-- The extremum at the root `u` of the scaled section `z.s`, back at the section's own frequency
and gain: with `v = sqrt(u)`, `w = scalbn(v, k)` and
`power = scalbn(sectionPower_f64 z.s v, 2g)`. -/
def extremumAt_f64 (z : extrema.NormalizedF64) (u : Float) (is_peak : Bool) : extrema.ExtremumF64 :=
  { w := libm.scalbnModel_f64 (libm.sqrtModel_f64 u) z.k,
    power := libm.scalbnModel_f64 (sectionPower_f64 z.s (libm.sqrtModel_f64 u))
      (core.num.I32.wrapping_add z.g z.g),
    is_peak }

/-- An unused entry: `w = 0`, `power = 0`, `is_peak = false`. -/
def noExtremum_f64 : extrema.ExtremumF64 := { w := zero_f64, power := zero_f64, is_peak := false }

/-- No extremum: `count = 0` and two unused entries. -/
def noExtrema_f64 : extrema.ExtremaF64 :=
  { count := 0#usize, e := Array.make 2#usize [noExtremum_f64, noExtremum_f64] }

/-- The extrema from the scaled section `z`: the kept candidate roots of `statRoots_f64` of
`statCoefs_f64 z.s`, in increasing order (`ub` first only when both are kept and `ub < ua`), each
as `extremumAt_f64`, then `noExtremum_f64`. -/
def extremaScaled_f64 (z : extrema.NormalizedF64) : extrema.ExtremaF64 :=
  let c := statCoefs_f64 z.s
  let r := statRoots_f64 c.p2 c.p1 c.p0
  if keepRoot_f64 r.ua then
    if keepRoot_f64 r.ub then
      if r.ub < r.ua then
        { count := 2#usize,
          e := Array.make 2#usize [extremumAt_f64 z r.ub r.pb, extremumAt_f64 z r.ua r.pa] }
      else
        { count := 2#usize,
          e := Array.make 2#usize [extremumAt_f64 z r.ua r.pa, extremumAt_f64 z r.ub r.pb] }
    else
      { count := 1#usize, e := Array.make 2#usize [extremumAt_f64 z r.ua r.pa, noExtremum_f64] }
  else if keepRoot_f64 r.ub then
    { count := 1#usize, e := Array.make 2#usize [extremumAt_f64 z r.ub r.pb, noExtremum_f64] }
  else noExtrema_f64

/-- Whether all six coefficients are finite. -/
def allFinite_f64 (s : SectionF64) : Bool :=
  s.n2.isFinite && s.n1.isFinite && s.n0.isFinite && s.d2.isFinite && s.d1.isFinite &&
    s.d0.isFinite

/-- What `extrema_f64` returns: the extrema from the scaled section when all six coefficients are
finite, and none otherwise. -/
def extremaOf_f64 (s : SectionF64) : extrema.ExtremaF64 :=
  if allFinite_f64 s then extremaScaled_f64 (normal_f64 s) else noExtrema_f64

/-! ## What the translated code computes -/

/-- The test of three numbers never fails and is that all are finite. -/
theorem is_finite3_eq (x y z : Float) :
    extrema.is_finite3 x y z = ok (x.isFinite && y.isFinite && z.isFinite) := by
  unfold extrema.is_finite3
  cases h1 : x.isFinite <;> cases h2 : y.isFinite <;>
    simp_all [lift, core.f64.is_finite]

/-- The exponent of a coefficient never fails and is `coefExp_f64`. -/
theorem exponent_eq (x : Float) : extrema.exponent x = ok (coefExp_f64 x) := by
  unfold extrema.exponent coefExp_f64 zero_f64
  split_ifs <;> simp [libm.math.ilogb.ilogb, global_simps]

/-- The larger of two exponents never fails and is `larger_i32`. -/
theorem larger_eq (m n : Std.I32) : extrema.larger m n = ok (larger_i32 m n) := by
  unfold extrema.larger larger_i32
  split_ifs <;> rfl

/-- The balancing exponent never fails and is `balance_i32`. -/
theorem balance_eq (e2 e1 e0 other : Std.I32) :
    extrema.balance e2 e1 e0 other = ok (balance_i32 e2 e1 e0 other) := by
  have hz : complex.ZERO_EXPONENT = (-100000)#i32 := by simp [global_simps]
  unfold extrema.balance balance_i32
  by_cases h2 : e2 = (-100000)#i32 <;> by_cases h1 : e1 = (-100000)#i32 <;>
    by_cases h0 : e0 = (-100000)#i32 <;>
    simp [hz, h2, h1, h0, lift, shift_one_eq]

/-- **The scaling** never fails and is `normal_f64`. -/
theorem normalize_f64_eq (s : SectionF64) : extrema.normalize_f64 s = ok (normal_f64 s) := by
  unfold extrema.normalize_f64
  simp only [exponent_eq, balance_eq, larger_eq, lift, libm.math.scalbn.scalbn, bind_ok]
  rfl

/-- **The coefficients of `P`** never fail and are `statCoefs_f64`. -/
theorem stationary_f64_eq (s : SectionF64) :
    extrema.stationary_f64 s = ok (statCoefs_f64 s) := rfl

/-- An extremum never fails and is `extremumAt_f64`. -/
theorem extremum_f64_eq (z : extrema.NormalizedF64) (u : Float) (is_peak : Bool) :
    extrema.extremum_f64 z u is_peak = ok (extremumAt_f64 z u is_peak) := by
  simp only [extrema.extremum_f64, libm.math.sqrt.sqrt, libm.math.scalbn.scalbn, power_f64_eq, lift,
    bind_ok]
  rfl

/-- The candidate roots: `roots_f64` never fails and returns `statRoots_f64`. -/
theorem roots_f64_eq (p2 p1 p0 : Float) :
    extrema.roots_f64 p2 p1 p0 = ok (statRoots_f64 p2 p1 p0) := by
  have hm : ∀ a b : Float, Float.mul a b = a * b := fun _ _ => rfl
  have hs : ∀ a b : Float, Float.sub a b = a - b := fun _ _ => rfl
  have ha : ∀ a b : Float, Float.add a b = a + b := fun _ _ => rfl
  have hd : ∀ a b : Float, Float.div a b = a / b := fun _ _ => rfl
  have hn : ∀ a : Float, Float.neg a = -a := fun _ => rfl
  unfold extrema.roots_f64 statRoots_f64 noRoots_f64 zero_f64 four_f64 negHalf_f64
  simp only [hm, hs, ha, hd, hn, libm.math.sqrt.sqrt, bind_ok]
  split_ifs <;> simp only [bind_ok]

/-- The test that keeps a root: `keep_f64` never fails and returns `keepRoot_f64`. -/
theorem keep_f64_eq (u : Float) : extrema.keep_f64 u = ok (keepRoot_f64 u) := by
  unfold extrema.keep_f64 keepRoot_f64 zero_f64
  split_ifs <;> rfl

/-- **`extrema_f64` never fails**, for any section, and returns exactly `extremaOf_f64`. -/
theorem extrema_f64_spec (s : SectionF64) : extrema.extrema_f64 s = ok (extremaOf_f64 s) := by
  unfold extrema.extrema_f64 extremaOf_f64 allFinite_f64
  simp only [is_finite3_eq, normalize_f64_eq, stationary_f64_eq, roots_f64_eq, keep_f64_eq,
    extremum_f64_eq, bind_ok]
  rcases h1 : (s.n2.isFinite && s.n1.isFinite && s.n0.isFinite) with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]; rfl
  · have ha : (true && s.d2.isFinite && s.d1.isFinite && s.d0.isFinite) =
        (s.d2.isFinite && s.d1.isFinite && s.d0.isFinite) := by rw [Bool.true_and]
    rw [ha]
    rcases h2 : (s.d2.isFinite && s.d1.isFinite && s.d0.isFinite) with _ | _
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]
      simp only [extremaScaled_f64]
      split_ifs <;> rfl

/-- **No extremum from a NaN or an infinity**: when a coefficient is not finite, `count = 0`. -/
theorem extrema_f64_of_not_finite (s : SectionF64) (h : allFinite_f64 s = false) :
    ∃ r, extrema.extrema_f64 s = ok r ∧ r.count = 0#usize := by
  refine ⟨_, extrema_f64_spec s, ?_⟩
  rw [extremaOf_f64, h]; rfl

end conjure_dsp_lib.analog

end
