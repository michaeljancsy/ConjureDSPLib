module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Analog.SpecF32

/-!
# Peaks and dips of an analog section in f32: what the translated Rust does

About `extrema_f32` from `src/analog/extrema.rs`, as Aeneas translated it, each operation in
Lean's `Float32` (IEEE binary32), with libm's `sqrtf` the unknown function `libm.sqrtModel_f32`.
This file proves:

1. `extrema_f32_spec`: `extrema_f32` never fails, for any section, and returns exactly
   `extremaOf_f32`: the coefficients `p2`, `p1`, `p0` of `P` (`statP2_f32`, `statP1_f32`,
   `statP0_f32`, from `N2`, `N1`, `N0`, `D2`, `D1`, `D0`: `sqCoef2_f32`, `sqCoef1_f32`,
   `sqCoef0_f32`), its candidate roots and their classification (`statRoots_f32`), the test that
   keeps a root (`keepRoot_f32`), the order, and each kept root's `w = sqrt(u)` and
   `power_f32(s, w)` (`extremumAt_f32`).
2. `roots_f32_eq`, `keep_f32_eq`: the private helpers `roots_f32` and `keep_f32` never fail
   and return `statRoots_f32` and `keepRoot_f32`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex

namespace conjure_dsp_lib.analog

/-- `2.0` in binary32. -/
def two_f32 : Float32 := Float32.ofBits 0x40000000

/-- `4.0` in binary32. -/
def four_f32 : Float32 := Float32.ofBits 0x40800000

/-- `-0.5` in binary32. -/
def negHalf_f32 : Float32 := Float32.ofBits 0xBF000000

/-- `N2` (or `D2`) in binary32: `x2 * x2`. -/
def sqCoef2_f32 (x2 : Float32) : Float32 := x2 * x2

/-- `N1` (or `D1`) in binary32: `x1 * x1 - 2.0 * (x2 * x0)`. -/
def sqCoef1_f32 (x2 x1 x0 : Float32) : Float32 := x1 * x1 - two_f32 * (x2 * x0)

/-- `N0` (or `D0`) in binary32: `x0 * x0`. -/
def sqCoef0_f32 (x0 : Float32) : Float32 := x0 * x0

/-- `p2 = N2 * D1 - N1 * D2` in binary32. -/
def statP2_f32 (s : SectionF32) : Float32 :=
  sqCoef2_f32 s.n2 * sqCoef1_f32 s.d2 s.d1 s.d0 - sqCoef1_f32 s.n2 s.n1 s.n0 * sqCoef2_f32 s.d2

/-- `p1 = 2.0 * (N2 * D0 - N0 * D2)` in binary32. -/
def statP1_f32 (s : SectionF32) : Float32 :=
  two_f32 * (sqCoef2_f32 s.n2 * sqCoef0_f32 s.d0 - sqCoef0_f32 s.n0 * sqCoef2_f32 s.d2)

/-- `p0 = N1 * D0 - N0 * D1` in binary32. -/
def statP0_f32 (s : SectionF32) : Float32 :=
  sqCoef1_f32 s.n2 s.n1 s.n0 * sqCoef0_f32 s.d0 - sqCoef0_f32 s.n0 * sqCoef1_f32 s.d2 s.d1 s.d0

/-- No candidate root: `ua = ub = 0`, `pa = pb = false`. -/
def noRoots_f32 : extrema.RootsF32 := { ua := zero_f32, pa := false, ub := zero_f32, pb := false }

/-- The candidate roots `ua`, `ub` of `p2·u² + p1·u + p0` in binary32, and whether each is a
peak (`pa`, `pb`); `0` for a missing root: when `p2 == 0`, `ua = -p0 / p1` with `pa = p1 < 0` if
`p1 != 0`; otherwise, with `disc = p1 * p1 - 4.0 * (p2 * p0)`, when `disc > 0`,
`r = sqrt(disc)` and `q = -0.5 * (p1 + r)` if `p1 ≥ 0`, `-0.5 * (p1 - r)` if not:
`ua = q / p2` with `pa = p1 ≥ 0`, and `ub = p0 / q` with `pb = ¬ p1 ≥ 0`. -/
def statRoots_f32 (p2 p1 p0 : Float32) : extrema.RootsF32 :=
  if p2 == zero_f32 then
    if p1 != zero_f32 then { ua := -p0 / p1, pa := p1 < zero_f32, ub := zero_f32, pb := false }
    else noRoots_f32
  else if p1 * p1 - four_f32 * (p2 * p0) > zero_f32 then
    let r := libm.sqrtModel_f32 (p1 * p1 - four_f32 * (p2 * p0))
    let q := if p1 >= zero_f32 then negHalf_f32 * (p1 + r) else negHalf_f32 * (p1 - r)
    { ua := q / p2, pa := p1 >= zero_f32, ub := p0 / q, pb := ¬ (p1 >= zero_f32) }
  else noRoots_f32

/-- A candidate root is kept when `u > 0` and `u` is finite. -/
def keepRoot_f32 (u : Float32) : Bool := if u > zero_f32 then u.isFinite else false

/-- The extremum at `u`: `w = sqrt(u)`, `power = sectionPower_f32 s w`. -/
def extremumAt_f32 (s : SectionF32) (u : Float32) (is_peak : Bool) : extrema.ExtremumF32 :=
  { w := libm.sqrtModel_f32 u, power := sectionPower_f32 s (libm.sqrtModel_f32 u), is_peak }

/-- An unused entry: `w = 0`, `power = 0`, `is_peak = false`. -/
def noExtremum_f32 : extrema.ExtremumF32 := { w := zero_f32, power := zero_f32, is_peak := false }

/-- What `extrema_f32` returns: the kept candidate roots of `statRoots_f32` of `p2`, `p1`, `p0`,
in increasing order (`ub` first only when both are kept and `ub < ua`), each as
`extremumAt_f32`, then `noExtremum_f32`. -/
def extremaOf_f32 (s : SectionF32) : extrema.ExtremaF32 :=
  let r := statRoots_f32 (statP2_f32 s) (statP1_f32 s) (statP0_f32 s)
  let ua := r.ua
  let pa := r.pa
  let ub := r.ub
  let pb := r.pb
  if keepRoot_f32 ua then
    if keepRoot_f32 ub then
      if ub < ua then
        { count := 2#usize,
          e := Array.make 2#usize [extremumAt_f32 s ub pb, extremumAt_f32 s ua pa] }
      else
        { count := 2#usize,
          e := Array.make 2#usize [extremumAt_f32 s ua pa, extremumAt_f32 s ub pb] }
    else { count := 1#usize, e := Array.make 2#usize [extremumAt_f32 s ua pa, noExtremum_f32] }
  else if keepRoot_f32 ub then
    { count := 1#usize, e := Array.make 2#usize [extremumAt_f32 s ub pb, noExtremum_f32] }
  else { count := 0#usize, e := Array.make 2#usize [noExtremum_f32, noExtremum_f32] }

/-- The candidate roots: `roots_f32` never fails and returns `statRoots_f32`. -/
theorem roots_f32_eq (p2 p1 p0 : Float32) :
    extrema.roots_f32 p2 p1 p0 = ok (statRoots_f32 p2 p1 p0) := by
  have hm : ∀ a b : Float32, Float32.mul a b = a * b := fun _ _ => rfl
  have hs : ∀ a b : Float32, Float32.sub a b = a - b := fun _ _ => rfl
  have ha : ∀ a b : Float32, Float32.add a b = a + b := fun _ _ => rfl
  have hd : ∀ a b : Float32, Float32.div a b = a / b := fun _ _ => rfl
  have hn : ∀ a : Float32, Float32.neg a = -a := fun _ => rfl
  unfold extrema.roots_f32 statRoots_f32 noRoots_f32 zero_f32 four_f32 negHalf_f32
  simp only [hm, hs, ha, hd, hn, libm.math.sqrt.sqrtf, bind_ok]
  split_ifs <;> simp only [bind_ok]

/-- The test that keeps a root: `keep_f32` never fails and returns `keepRoot_f32`. -/
theorem keep_f32_eq (u : Float32) : extrema.keep_f32 u = ok (keepRoot_f32 u) := by
  unfold extrema.keep_f32 keepRoot_f32 zero_f32
  split_ifs <;> rfl

/-- **`extrema_f32` never fails**, for any section, and returns exactly `extremaOf_f32`. -/
theorem extrema_f32_spec (s : SectionF32) : extrema.extrema_f32 s = ok (extremaOf_f32 s) := by
  have hm : ∀ a b : Float32, Float32.mul a b = a * b := fun _ _ => rfl
  have hs : ∀ a b : Float32, Float32.sub a b = a - b := fun _ _ => rfl
  unfold extrema.extrema_f32 extremaOf_f32 statP2_f32 statP1_f32 statP0_f32 sqCoef2_f32
    sqCoef1_f32 sqCoef0_f32 two_f32
  simp only [hm, hs, roots_f32_eq, keep_f32_eq, bind_ok, extrema.extremum_f32,
    libm.math.sqrt.sqrtf, power_f32_eq]
  split_ifs <;> rfl

end conjure_dsp_lib.analog

end
