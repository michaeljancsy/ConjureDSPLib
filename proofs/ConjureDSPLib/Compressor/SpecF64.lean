module

public import ConjureDSPLib.Code.Funs

/-!
# The compressor in f64: what the translated Rust does

About the `f64` functions of `src/compressor.rs`, as Aeneas translated them. libm's `exp`, `log10`
and `exp10` are the unknown functions `libm.expModel_f64`, `libm.log10Model_f64` and
`libm.exp10Model_f64`. This file proves:

1. `coeff_f64_eq`, `level_db_f64_eq`, `gain_computer_f64_eq`, `gain_reduction_f64_eq`,
   `detector_step_f64_eq`, `detector_branching_step_f64_eq`, `step_f64_eq` and
   `ParamsF64.new_eq`: each function is exactly the formula stated here (`coeffOut_f64`,
   `levelDb_f64`, `gainComputer_f64`, `gainReduction_f64`, `detectorStep_f64`,
   `branchingStep_f64`, `gainStep_f64`) in Lean's `Float` (IEEE binary64), and never fails.
2. `process_f64_spec`, `process_sidechain_f64_spec`: the block functions never fail, and produce
   exactly the outputs and final state of `filt_f64`, which applies `gainStep_f64` to each
   side-chain sample in turn and multiplies the audio sample by the gain.
3. `filt_f64_eq_detectorRun`: that is the detector `detectorRun_f64` run over the gain reductions
   of the side chain, each audio sample multiplied by `gain_f64` of the smoothed gain reduction.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.compressor

--STUB
structure StateF64 where
  y1 : Float
  y_l : Float
structure ParamsF64 where
  threshold_db : Float
  ratio : Float
  knee_db : Float
  makeup_db : Float
  alpha_a : Float
  alpha_r : Float
end conjure_dsp_lib.compressor
namespace libm
opaque expModel_f64 : Float → Float
opaque log10Model_f64 : Float → Float
opaque exp10Model_f64 : Float → Float
end libm
namespace conjure_dsp_lib.compressor
--ENDSTUB
/-! ## The formulas in binary64 -/

/-- The coefficient of a time constant: `exp (-1 / (time_s * sample_rate_hz))`. -/
def coeffOut_f64 (time_s sample_rate_hz : Float) : Float :=
  libm.expModel_f64 (-1 / (time_s * sample_rate_hz))

/-- The level in decibels: `20 * log10 a`, with `a` the size of `x`. -/
def levelDb_f64 (x : Float) : Float := 20 * libm.log10Model_f64 (if x < 0 then -x else x)

/-- The static curve (eq. 4), with the tests in the code's order. -/
def gainComputer_f64 (x_g T R W : Float) : Float :=
  if 2 * (x_g - T) < -W then x_g
  else if W < 2 * (x_g - T) then T + (x_g - T) / R
  else if 0 < W then
    x_g + ((1 / R - 1) * ((x_g - T + W / 2) * (x_g - T + W / 2))) / (2 * W)
  else x_g

/-- The gain reduction `x_g - y_g` (eq. 23), exactly 0 below the knee. -/
def gainReduction_f64 (x_g T R W : Float) : Float :=
  if 2 * (x_g - T) < -W then 0 else x_g - gainComputer_f64 x_g T R W

/-- One step of the one-pole smoother (eq. 5): `α * y + (1 - α) * x`. -/
def onePole_f64 (α y x : Float) : Float := α * y + (1 - α) * x

/-- The peak stage of the decoupled detector: the larger of the input `x` and the released value
`t = onePole_f64 αR y1 x`, chosen by the test `t < x`. -/
def peak_f64 (αR y1 x : Float) : Float :=
  if onePole_f64 αR y1 x < x then x else onePole_f64 αR y1 x

/-- One step of the smooth decoupled detector (eq. 17): the new state. -/
def detectorStep_f64 (αA αR : Float) (s : StateF64) (x : Float) : StateF64 :=
  { y1 := peak_f64 αR s.y1 x, y_l := onePole_f64 αA s.y_l (peak_f64 αR s.y1 x) }

/-- One step of the smooth branching detector (eq. 16): the new state. -/
def branchingStep_f64 (αA αR : Float) (s : StateF64) (x : Float) : StateF64 :=
  { y1 := s.y1, y_l := if s.y_l < x then onePole_f64 αA s.y_l x else onePole_f64 αR s.y_l x }

/-- The linear gain for a smoothed gain reduction `y_l` and a make-up gain `M`, both in decibels:
`exp10 ((-y_l + M) / 20)`. -/
def gain_f64 (M y_l : Float) : Float := libm.exp10Model_f64 ((-y_l + M) / 20)

/-- The gain reduction the curve asks for, for the side-chain sample `side`. -/
def reduction_f64 (p : ParamsF64) (side : Float) : Float :=
  gainReduction_f64 (levelDb_f64 side) p.threshold_db p.ratio p.knee_db

/-- One sample of the side chain: the gain, and the new state. -/
def gainStep_f64 (p : ParamsF64) (s : StateF64) (side : Float) : Float × StateF64 :=
  let s' := detectorStep_f64 p.alpha_a p.alpha_r s (reduction_f64 p side)
  (gain_f64 p.makeup_db s'.y_l, s')

/-- The compressor on lists: for each side-chain sample in turn, one `gainStep_f64`, and the audio
sample at the same position times the gain. When the side chain ends, the rest of the audio is
unchanged; when the audio ends, the rest of the side chain is not used. Returns the final state
and the outputs. -/
def filt_f64 (p : ParamsF64) : StateF64 → List Float → List Float → StateF64 × List Float
  | s, side :: sides, x :: xs =>
    let r := gainStep_f64 p s side
    let t := filt_f64 p r.2 sides xs
    (t.1, x * r.1 :: t.2)
  | s, _, xs => (s, xs)

/-- The decoupled detector run over a list of gain reductions: the final state, and the list of
the smoothed values `y_l`. -/
def detectorRun_f64 (αA αR : Float) : StateF64 → List Float → StateF64 × List Float
  | s, [] => (s, [])
  | s, x :: xs =>
    let s' := detectorStep_f64 αA αR s x
    let t := detectorRun_f64 αA αR s' xs
    (t.1, s'.y_l :: t.2)

/-- **The compressor is the detector run over the gain reductions.** With `n` the shorter of the
two lengths, `filt_f64` leaves the state that `detectorRun_f64` leaves after the gain reductions of
the first `n` side-chain samples, and output sample `i < n` is audio sample `i` times `gain_f64` of
the detector's output `i`; the rest of the audio is unchanged. -/
theorem filt_f64_eq_detectorRun (p : ParamsF64) (s : StateF64) (side audio : List Float) :
    filt_f64 p s side audio =
      ((detectorRun_f64 p.alpha_a p.alpha_r s
          ((side.take audio.length).map (reduction_f64 p))).1,
        List.zipWith (fun x y_l => x * gain_f64 p.makeup_db y_l) audio
          (detectorRun_f64 p.alpha_a p.alpha_r s
            ((side.take audio.length).map (reduction_f64 p))).2 ++ audio.drop side.length) := by
  induction side generalizing s audio with
  | nil => cases audio <;> simp [filt_f64, detectorRun_f64]
  | cons x side ih =>
    cases audio with
    | nil => simp [filt_f64, detectorRun_f64]
    | cons a audio => simp [filt_f64, detectorRun_f64, ih, gainStep_f64]

--GENERATED--

end conjure_dsp_lib.compressor

end
