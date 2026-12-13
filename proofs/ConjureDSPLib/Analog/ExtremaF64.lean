module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Analog.SpecF64

/-!
# Peaks and dips of an analog section in f64: what the translated Rust does

About `extrema_f64` from `src/analog/extrema.rs`, as Aeneas translated it, each operation in
Lean's `Float` (IEEE binary64), with libm's `sqrt` the unknown function `libm.sqrtModel_f64`. This
file proves:

1. `extrema_f64_spec`: `extrema_f64` never fails, for any section, and returns exactly
   `extremaOf_f64`: the coefficients `p2`, `p1`, `p0` of `P` (`statP2_f64`, `statP1_f64`,
   `statP0_f64`, from `N2`, `N1`, `N0`, `D2`, `D1`, `D0`: `sqCoef2_f64`, `sqCoef1_f64`,
   `sqCoef0_f64`), its candidate roots and their classification (`statRoots_f64`), the test that
   keeps a root (`keepRoot_f64`), the order, and each kept root's `w = sqrt(u)` and
   `power_f64(s, w)` (`extremumAt_f64`).
2. `roots_f64_eq`, `keep_f64_eq`: the private helpers `roots_f64` and `keep_f64` never fail
   and return `statRoots_f64` and `keepRoot_f64`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex

namespace conjure_dsp_lib.analog

/-- `2.0` in binary64. -/
def two_f64 : Float := Float.ofBits 0x4000000000000000

/-- `4.0` in binary64. -/
def four_f64 : Float := Float.ofBits 0x4010000000000000

/-- `-0.5` in binary64. -/
def negHalf_f64 : Float := Float.ofBits 0xBFE0000000000000

/-- `N2` (or `D2`) in binary64: `x2 * x2`. -/
def sqCoef2_f64 (x2 : Float) : Float := x2 * x2

/-- `N1` (or `D1`) in binary64: `x1 * x1 - 2.0 * (x2 * x0)`. -/
def sqCoef1_f64 (x2 x1 x0 : Float) : Float := x1 * x1 - two_f64 * (x2 * x0)

/-- `N0` (or `D0`) in binary64: `x0 * x0`. -/
def sqCoef0_f64 (x0 : Float) : Float := x0 * x0

/-- `p2 = N2 * D1 - N1 * D2` in binary64. -/
def statP2_f64 (s : SectionF64) : Float :=
  sqCoef2_f64 s.n2 * sqCoef1_f64 s.d2 s.d1 s.d0 - sqCoef1_f64 s.n2 s.n1 s.n0 * sqCoef2_f64 s.d2

/-- `p1 = 2.0 * (N2 * D0 - N0 * D2)` in binary64. -/
def statP1_f64 (s : SectionF64) : Float :=
  two_f64 * (sqCoef2_f64 s.n2 * sqCoef0_f64 s.d0 - sqCoef0_f64 s.n0 * sqCoef2_f64 s.d2)

/-- `p0 = N1 * D0 - N0 * D1` in binary64. -/
def statP0_f64 (s : SectionF64) : Float :=
  sqCoef1_f64 s.n2 s.n1 s.n0 * sqCoef0_f64 s.d0 - sqCoef0_f64 s.n0 * sqCoef1_f64 s.d2 s.d1 s.d0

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

/-- The extremum at `u`: `w = sqrt(u)`, `power = sectionPower_f64 s w`. -/
def extremumAt_f64 (s : SectionF64) (u : Float) (is_peak : Bool) : extrema.ExtremumF64 :=
  { w := libm.sqrtModel_f64 u, power := sectionPower_f64 s (libm.sqrtModel_f64 u), is_peak }

/-- An unused entry: `w = 0`, `power = 0`, `is_peak = false`. -/
def noExtremum_f64 : extrema.ExtremumF64 := { w := zero_f64, power := zero_f64, is_peak := false }

/-- What `extrema_f64` returns: the kept candidate roots of `statRoots_f64` of `p2`, `p1`, `p0`,
in increasing order (`ub` first only when both are kept and `ub < ua`), each as
`extremumAt_f64`, then `noExtremum_f64`. -/
def extremaOf_f64 (s : SectionF64) : extrema.ExtremaF64 :=
  let r := statRoots_f64 (statP2_f64 s) (statP1_f64 s) (statP0_f64 s)
  let ua := r.ua
  let pa := r.pa
  let ub := r.ub
  let pb := r.pb
  if keepRoot_f64 ua then
    if keepRoot_f64 ub then
      if ub < ua then
        { count := 2#usize,
          e := Array.make 2#usize [extremumAt_f64 s ub pb, extremumAt_f64 s ua pa] }
      else
        { count := 2#usize,
          e := Array.make 2#usize [extremumAt_f64 s ua pa, extremumAt_f64 s ub pb] }
    else { count := 1#usize, e := Array.make 2#usize [extremumAt_f64 s ua pa, noExtremum_f64] }
  else if keepRoot_f64 ub then
    { count := 1#usize, e := Array.make 2#usize [extremumAt_f64 s ub pb, noExtremum_f64] }
  else { count := 0#usize, e := Array.make 2#usize [noExtremum_f64, noExtremum_f64] }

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
  have hm : ∀ a b : Float, Float.mul a b = a * b := fun _ _ => rfl
  have hs : ∀ a b : Float, Float.sub a b = a - b := fun _ _ => rfl
  unfold extrema.extrema_f64 extremaOf_f64 statP2_f64 statP1_f64 statP0_f64 sqCoef2_f64
    sqCoef1_f64 sqCoef0_f64 two_f64
  simp only [hm, hs, roots_f64_eq, keep_f64_eq, bind_ok, extrema.extremum_f64,
    libm.math.sqrt.sqrt, power_f64_eq]
  split_ifs <;> rfl

end conjure_dsp_lib.analog

end
