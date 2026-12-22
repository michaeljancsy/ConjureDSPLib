//! A feed-forward dynamic range compressor: it turns down the part of a signal above a threshold,
//! by a ratio, with a soft knee, attack and release times and make-up gain.
//!
//! **Source.** D. Giannoulis, M. Massberg and J. D. Reiss, "Digital Dynamic Range Compressor
//! Design — A Tutorial and Analysis", *Journal of the Audio Engineering Society*, vol. 60, no. 6,
//! pp. 399–408, June 2012, <https://aes2.org/publications/elibrary-page/?id=16354>; the authors'
//! copy is archived at
//! <http://web.archive.org/web/20251203183410/https://www.eecs.qmul.ac.uk/~josh/documents/2012/GiannoulisMassbergReiss-dynamicrangecompression-JAES2012.pdf>.
//! The equation numbers below are the paper's. This is the design its §5 recommends: the level in
//! decibels, then the static curve, then a smooth decoupled peak detector on the gain reduction.
//!
//! **The equations.** With `T` = `threshold_db`, `R` = `ratio`, `W` = `knee_db` and `M` =
//! `makeup_db`, for each sample `x` of the side chain (the audio itself, or a separate signal):
//!
//! ```text
//! x_g = 20·log10|x|                                               (eq. 23)
//! y_g = x_g                                    if 2(x_g - T) < -W
//!       x_g + (1/R - 1)(x_g - T + W/2)²/(2W)   if 2|x_g - T| <= W  (eq. 4)
//!       T + (x_g - T)/R                        if 2(x_g - T) > W
//! x_l = x_g - y_g                              the gain reduction  (eq. 23)
//! y1  = max(x_l, alpha_r·y1 + (1 - alpha_r)·x_l)                  (eq. 17)
//! y_l = alpha_a·y_l + (1 - alpha_a)·y1                            (eq. 17)
//! gain = 10^((-y_l + M)/20)                                       (eqs. 1 and 23)
//! ```
//!
//! [`step_f64`] returns `gain`; [`process_f64`] and [`process_sidechain_f64`] multiply the audio by
//! it. [`detector_branching_step_f64`] is the paper's alternative detector (eq. 16). The `f32`
//! functions are the same in `f32` (the `_f32` theorems).
//!
//! **Attack and release.** `alpha = e^(-1/(τ·fs))` (eq. 7), with `fs` the sample rate. `τ` is the
//! paper's time constant: the time in which eq. (5), `y = alpha·y + (1 - alpha)·x`, covers
//! `1 - 1/e` (about 63 %) of a step. It is not the time from 10 % to 90 %, which is `τ·ln 9`
//! (eq. 8; `compressor.riseTime_real`), nor the time to come within 1 dB. That is for eq. (5)
//! alone; what the two times mean for the whole compressor is not proved.
//!
//! **Intended arguments:** `R >= 1`, `W >= 0`, finite `T` and `M`, times at least 0, a sample rate
//! above 0, and finite samples. Outside these ranges results may be infinite or NaN; nothing is
//! checked at run time (a property of the code, not proved).
//!
//! - **`W = 0`** is the hard knee (eq. 3): the knee's formula, which would divide by 0, is not
//!   used.
//! - **Silence** gives `x_g = -∞` (checked by the tests, not proved: it is libm's `log10(0)`),
//!   which is below the knee, so `x_l` is 0.
//! - **A NaN or infinite side-chain sample** gives a NaN gain and leaves NaN in the state, so every
//!   later gain is NaN until the state is reset (follows from IEEE 754 rounding, not proved;
//!   checked by the tests).
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Compressor/`), under the assumptions in
//! `proofs/README.md`, in which libm's functions are unknown:
//!
//! - **Never panics**, for any arguments; each function computes exactly the operations its own
//!   documentation gives (the theorems named there).
//! - **Below the knee.** Whenever the code's test `2.0 * (x_g - T) < -W` holds,
//!   [`gain_computer_f64`] returns `x_g` and [`gain_reduction_f64`] returns 0
//!   (`compressor.gainComputer_f64_below`, `compressor.gainReduction_f64_below`). It holds for
//!   `x_g = -∞` with `T` and `W` finite (`compressor.below_of_negInf_f64`), so silence is not
//!   reduced if libm's `log10` returns `-∞` for it (`compressor.gainReduction_f64_silence`).
//! - **Infinite ratio.** With `R = +∞`, above the knee as computed (the first test fails and
//!   `2.0 * (x_g - T) > W` holds) and with `x_g - T` finite as computed, [`gain_computer_f64`]
//!   returns exactly `T`, for `T` other than `-0.0` (`compressor.gainComputer_f64_limiter`); for
//!   `-0.0` it returns `+0.0` (follows from IEEE 754 rounding, not proved; checked by the tests).
//! - **The state stays at least 0.** For finite coefficients in `[0, 1]`, and a finite state and
//!   `x_l` in `[0, 2^1019]` (`2^123` in `f32`), one step of [`detector_step_f64`] gives a finite
//!   state with both parts at least 0, and `y1 >= x_l` (`compressor.detectorStep_f64_nonneg`).
//!   One step of [`detector_branching_step_f64`] gives a finite `y_l >= 0`, for `y_l` and `x_l` up
//!   to `2^1020` (`2^124`) (`compressor.branchingStep_f64_nonneg`). For a ratio close to 1,
//!   rounding can make the `x_l` that [`gain_reduction_f64`] returns slightly negative
//!   (checked by a test at ratio 1).
//! - **Accuracy of the detector.** Let both coefficients be in `[0, 1)`, and the starting state and
//!   every `x_l` at most `X` in size, all finite. If `X + E <= B` for some `0 <= B <= 2^1020`
//!   (`2^124`), with `E = 4·(u·B + η)·(1/(1 - alpha_a) + 1/(1 - alpha_r))`, `u = 2^-53` and
//!   `η = 2^-1075` (`2^-24` and `2^-150`), then over a run of any length every `y_l` is finite and
//!   within `E` of the detector run in exact arithmetic on the same stored coefficients, state and
//!   inputs (`compressor.detectorRun_f64_error`). For example, for coefficients up to 0.9999 and
//!   sizes up to 100 dB, `E` with `B = 101` is at most `1e-9` dB (`0.5` dB in `f32`)
//!   (`compressor.detectorRun_f64_error_example`).
//! - **The curve in exact arithmetic**, for `R >= 1` or `R = +∞` (`1/R` taken as 0): it never
//!   decreases, for `W >= 0` (`compressor.gainComputer_real_mono`), and `y_g <= x_g`, so `x_l >= 0`
//!   (`compressor.gainComputer_real_le`). For `W > 0` it is continuous and has a continuous slope,
//!   1 up to the knee and `1/R` from its end (`compressor.gainComputer_real_continuous`,
//!   `compressor.gainComputer_real_hasDerivAt`, `compressor.curveSlope_real_continuous`,
//!   `compressor.curveSlope_real_below`, `compressor.curveSlope_real_above`). For `W = 0` it is
//!   eq. (3) (`compressor.gainComputer_real_hard`).
//! - **The detectors in exact arithmetic.** Eq. (5) from 0 with a constant input 1 gives
//!   `1 - alpha^n` after `n` steps (`compressor.stepResponse_real`), which is `1 - 1/e` when
//!   `n = τ·fs >= 1` (`compressor.stepResponse_real_time_constant`). For coefficients in `[0, 1]`
//!   both detectors stay in any interval that holds their state and inputs
//!   (`compressor.detectorStep_real_mem`, `compressor.branchingStep_real_mem`). For coefficients in
//!   `[0, 1)` and a constant input, both tend to that input from any state
//!   (`compressor.detectorStep_real_tendsto`, `compressor.branchingStep_real_tendsto`).
//!
//! Not proved: anything that depends on the accuracy of libm's `exp`, `log10` and `exp10` (the
//! coefficients, the decibel conversions and the gain); the accuracy of the static curve in
//! floating point. The paper's comparisons of designs (its §4) are its own measurements.
//!
//! Call these through the module, as `compressor::process_f64`.

/// The settings of the compressor, in `f64`: the static curve in decibels, and the detector's two
/// coefficients. The fields can be set directly, or by [`ParamsF64::new`] from times in seconds.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ParamsF64 {
    /// Threshold `T`, in decibels.
    pub threshold_db: f64,
    /// Ratio `R`: at least 1, or `+∞` for a limiter.
    pub ratio: f64,
    /// Knee width `W`, in decibels: at least 0; 0 is a hard knee.
    pub knee_db: f64,
    /// Make-up gain `M`, in decibels.
    pub makeup_db: f64,
    /// Attack coefficient, in `[0, 1)`; 0 is instant (see [`coeff_f64`]).
    pub alpha_a: f64,
    /// Release coefficient, in `[0, 1)`; 0 is instant (see [`coeff_f64`]).
    pub alpha_r: f64,
}

impl ParamsF64 {
    /// Settings with the attack and release given as times in seconds:
    /// `alpha_a = coeff_f64(attack_s, sample_rate_hz)`,
    /// `alpha_r = coeff_f64(release_s, sample_rate_hz)`, and the other fields as given
    /// (`compressor.ParamsF64.new_eq`).
    pub fn new(
        threshold_db: f64,
        ratio: f64,
        knee_db: f64,
        makeup_db: f64,
        attack_s: f64,
        release_s: f64,
        sample_rate_hz: f64,
    ) -> Self {
        Self {
            threshold_db,
            ratio,
            knee_db,
            makeup_db,
            alpha_a: coeff_f64(attack_s, sample_rate_hz),
            alpha_r: coeff_f64(release_s, sample_rate_hz),
        }
    }
}

/// The detector's state for one channel, in `f64`, in decibels of gain reduction.
/// `StateF64::default()` is no gain reduction.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct StateF64 {
    /// The output of the peak stage (instant attack, smooth release). Used by [`detector_step_f64`]
    /// only.
    pub y1: f64,
    /// The smoothed gain reduction.
    pub y_l: f64,
}

/// The coefficient `e^(-1/(τ·fs))` for a time constant `τ = time_s` at the sample rate
/// `fs = sample_rate_hz` (eq. 7), in `f64`.
///
/// Computed as `libm::exp(-1.0 / (time_s * sample_rate_hz))`: the product, the division, then
/// `exp` (`compressor.coeff_f64_eq`). See the module documentation for what `τ` means. Meant for
/// `time_s >= 0` and `sample_rate_hz > 0`; `time_s = 0` is meant to give 0, an instant response
/// (checked by the tests, not proved: it is libm's `exp(-∞)`). It never panics, assuming libm's
/// `exp` never panics.
pub fn coeff_f64(time_s: f64, sample_rate_hz: f64) -> f64 {
    libm::exp(-1.0 / (time_s * sample_rate_hz))
}

/// The level of a sample in decibels, `20·log10|x|`, in `f64`.
///
/// Computed as `20.0 * libm::log10(a)` with `a = if x < 0.0 { -x } else { x }`
/// (`compressor.level_db_f64_eq`). `x = 0` gives `-∞` (checked by the tests, not proved: it is
/// libm's `log10(0)`).
#[inline]
pub fn level_db_f64(x: f64) -> f64 {
    let a = if x < 0.0 { -x } else { x };
    20.0 * libm::log10(a)
}

/// The static curve (eq. 4; eq. 3 when `knee_db` is 0): the output level `y_g` in decibels for the
/// input level `x_g`, in `f64`.
///
/// With `d = x_g - threshold_db`, returns, in this order of tests
/// (`compressor.gain_computer_f64_eq`):
///
/// - `x_g` if `2.0 * d < -knee_db`;
/// - `threshold_db + d / ratio` if `2.0 * d > knee_db`;
/// - `x_g + ((1.0 / ratio - 1.0) * (s * s)) / (2.0 * knee_db)`, with `s = d + knee_db / 2.0`, if
///   `knee_db > 0.0`;
/// - `x_g` otherwise.
///
/// Meant for `ratio >= 1` (`+∞` included), `knee_db >= 0` and a finite `threshold_db`.
#[inline]
pub fn gain_computer_f64(x_g: f64, threshold_db: f64, ratio: f64, knee_db: f64) -> f64 {
    let d = x_g - threshold_db;
    if 2.0 * d < -knee_db {
        x_g
    } else if 2.0 * d > knee_db {
        threshold_db + d / ratio
    } else if knee_db > 0.0 {
        let s = d + knee_db / 2.0;
        x_g + ((1.0 / ratio - 1.0) * (s * s)) / (2.0 * knee_db)
    } else {
        x_g
    }
}

/// The gain reduction `x_l = x_g - y_g` asked for by the static curve (eq. 23), in decibels, in
/// `f64`: `0.0` if `2.0 * (x_g - threshold_db) < -knee_db`, and otherwise
/// `x_g - gain_computer_f64(x_g, threshold_db, ratio, knee_db)`
/// (`compressor.gain_reduction_f64_eq`).
///
/// Below the knee it does not compute `x_g - x_g`, so silence (`x_g = -∞`) gives 0, not NaN.
#[inline]
pub fn gain_reduction_f64(x_g: f64, threshold_db: f64, ratio: f64, knee_db: f64) -> f64 {
    if 2.0 * (x_g - threshold_db) < -knee_db {
        0.0
    } else {
        x_g - gain_computer_f64(x_g, threshold_db, ratio, knee_db)
    }
}

/// One step of the smooth decoupled peak detector (eq. 17), in `f64`: moves `state` on by one
/// value `x_l` of gain reduction and returns the smoothed gain reduction `y_l`.
///
/// Computes `t = alpha_r * state.y1 + (1.0 - alpha_r) * x_l`, then
/// `state.y1 = if x_l > t { x_l } else { t }`, then
/// `state.y_l = alpha_a * state.y_l + (1.0 - alpha_a) * state.y1`, and returns `state.y_l`
/// (`compressor.detector_step_f64_eq`).
#[inline]
pub fn detector_step_f64(state: &mut StateF64, x_l: f64, alpha_a: f64, alpha_r: f64) -> f64 {
    let t = alpha_r * state.y1 + (1.0 - alpha_r) * x_l;
    let y1 = if x_l > t { x_l } else { t };
    let y_l = alpha_a * state.y_l + (1.0 - alpha_a) * y1;
    state.y1 = y1;
    state.y_l = y_l;
    y_l
}

/// One step of the smooth branching peak detector (eq. 16), in `f64`, the paper's alternative to
/// [`detector_step_f64`]: returns the smoothed gain reduction `y_l`, and leaves `state.y1`
/// unchanged.
///
/// Computes `state.y_l = alpha * state.y_l + (1.0 - alpha) * x_l`, with `alpha = alpha_a` if
/// `x_l > state.y_l` and `alpha = alpha_r` otherwise, and returns `state.y_l`
/// (`compressor.detector_branching_step_f64_eq`). [`step_f64`] does not use it.
#[inline]
pub fn detector_branching_step_f64(
    state: &mut StateF64,
    x_l: f64,
    alpha_a: f64,
    alpha_r: f64,
) -> f64 {
    let y_l = if x_l > state.y_l {
        alpha_a * state.y_l + (1.0 - alpha_a) * x_l
    } else {
        alpha_r * state.y_l + (1.0 - alpha_r) * x_l
    };
    state.y_l = y_l;
    y_l
}

/// One sample of the side chain, in `f64`: moves `state` on by the side-chain sample `side` and
/// returns the linear gain for the audio sample at the same time.
///
/// Computes `x_g = level_db_f64(side)`,
/// `x_l = gain_reduction_f64(x_g, p.threshold_db, p.ratio, p.knee_db)`,
/// `y_l = detector_step_f64(state, x_l, p.alpha_a, p.alpha_r)`, and returns
/// `libm::exp10((-y_l + p.makeup_db) / 20.0)` (`compressor.step_f64_eq`).
#[inline]
pub fn step_f64(p: &ParamsF64, state: &mut StateF64, side: f64) -> f64 {
    let x_g = level_db_f64(side);
    let x_l = gain_reduction_f64(x_g, p.threshold_db, p.ratio, p.knee_db);
    let y_l = detector_step_f64(state, x_l, p.alpha_a, p.alpha_r);
    libm::exp10((-y_l + p.makeup_db) / 20.0)
}

/// Compresses `audio` in place, in `f64`, each sample being its own side chain: sample `x` becomes
/// `x * step_f64(p, state, x)` (`compressor.process_f64_spec`). `state` is carried from block to
/// block; an empty block leaves it unchanged.
pub fn process_f64(p: &ParamsF64, state: &mut StateF64, audio: &mut [f64]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < audio.len() {
        let gain = step_f64(p, state, audio[i]);
        audio[i] *= gain;
        i += 1;
    }
}

/// Compresses `audio` in place, in `f64`, with the gain taken from `side`: for each
/// `i < min(side.len(), audio.len())`, `audio[i]` becomes `audio[i] * step_f64(p, state, side[i])`;
/// the rest of `audio` is unchanged (`compressor.process_sidechain_f64_spec`).
///
/// Filtering the side chain is the caller's job (for example with [`crate::svf`]).
pub fn process_sidechain_f64(p: &ParamsF64, state: &mut StateF64, side: &[f64], audio: &mut [f64]) {
    let n = if side.len() < audio.len() {
        side.len()
    } else {
        audio.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let gain = step_f64(p, state, side[i]);
        audio[i] *= gain;
        i += 1;
    }
}

/// The settings of the compressor, in `f32`: the same as [`ParamsF64`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ParamsF32 {
    /// Threshold `T`, in decibels.
    pub threshold_db: f32,
    /// Ratio `R`: at least 1, or `+∞` for a limiter.
    pub ratio: f32,
    /// Knee width `W`, in decibels: at least 0; 0 is a hard knee.
    pub knee_db: f32,
    /// Make-up gain `M`, in decibels.
    pub makeup_db: f32,
    /// Attack coefficient, in `[0, 1)`; 0 is instant (see [`coeff_f32`]).
    pub alpha_a: f32,
    /// Release coefficient, in `[0, 1)`; 0 is instant (see [`coeff_f32`]).
    pub alpha_r: f32,
}

impl ParamsF32 {
    /// Settings with the attack and release given as times in seconds:
    /// `alpha_a = coeff_f32(attack_s, sample_rate_hz)`,
    /// `alpha_r = coeff_f32(release_s, sample_rate_hz)`, and the other fields as given
    /// (`compressor.ParamsF32.new_eq`).
    pub fn new(
        threshold_db: f32,
        ratio: f32,
        knee_db: f32,
        makeup_db: f32,
        attack_s: f32,
        release_s: f32,
        sample_rate_hz: f32,
    ) -> Self {
        Self {
            threshold_db,
            ratio,
            knee_db,
            makeup_db,
            alpha_a: coeff_f32(attack_s, sample_rate_hz),
            alpha_r: coeff_f32(release_s, sample_rate_hz),
        }
    }
}

/// The detector's state for one channel, in `f32`, in decibels of gain reduction: the same as
/// [`StateF64`].
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct StateF32 {
    /// The output of the peak stage (instant attack, smooth release). Used by [`detector_step_f32`]
    /// only.
    pub y1: f32,
    /// The smoothed gain reduction.
    pub y_l: f32,
}

/// The coefficient of a time constant, in `f32`: the same as [`coeff_f64`], with `libm::expf`
/// (`compressor.coeff_f32_eq`).
pub fn coeff_f32(time_s: f32, sample_rate_hz: f32) -> f32 {
    libm::expf(-1.0 / (time_s * sample_rate_hz))
}

/// The level of a sample in decibels, in `f32`: the same as [`level_db_f64`], with `libm::log10f`
/// (`compressor.level_db_f32_eq`).
#[inline]
pub fn level_db_f32(x: f32) -> f32 {
    let a = if x < 0.0 { -x } else { x };
    20.0 * libm::log10f(a)
}

/// The static curve, in `f32`: the same as [`gain_computer_f64`]
/// (`compressor.gain_computer_f32_eq`).
#[inline]
pub fn gain_computer_f32(x_g: f32, threshold_db: f32, ratio: f32, knee_db: f32) -> f32 {
    let d = x_g - threshold_db;
    if 2.0 * d < -knee_db {
        x_g
    } else if 2.0 * d > knee_db {
        threshold_db + d / ratio
    } else if knee_db > 0.0 {
        let s = d + knee_db / 2.0;
        x_g + ((1.0 / ratio - 1.0) * (s * s)) / (2.0 * knee_db)
    } else {
        x_g
    }
}

/// The gain reduction asked for by the static curve, in `f32`: the same as [`gain_reduction_f64`]
/// (`compressor.gain_reduction_f32_eq`).
#[inline]
pub fn gain_reduction_f32(x_g: f32, threshold_db: f32, ratio: f32, knee_db: f32) -> f32 {
    if 2.0 * (x_g - threshold_db) < -knee_db {
        0.0
    } else {
        x_g - gain_computer_f32(x_g, threshold_db, ratio, knee_db)
    }
}

/// One step of the smooth decoupled peak detector, in `f32`: the same as [`detector_step_f64`]
/// (`compressor.detector_step_f32_eq`).
#[inline]
pub fn detector_step_f32(state: &mut StateF32, x_l: f32, alpha_a: f32, alpha_r: f32) -> f32 {
    let t = alpha_r * state.y1 + (1.0 - alpha_r) * x_l;
    let y1 = if x_l > t { x_l } else { t };
    let y_l = alpha_a * state.y_l + (1.0 - alpha_a) * y1;
    state.y1 = y1;
    state.y_l = y_l;
    y_l
}

/// One step of the smooth branching peak detector, in `f32`: the same as
/// [`detector_branching_step_f64`] (`compressor.detector_branching_step_f32_eq`).
#[inline]
pub fn detector_branching_step_f32(
    state: &mut StateF32,
    x_l: f32,
    alpha_a: f32,
    alpha_r: f32,
) -> f32 {
    let y_l = if x_l > state.y_l {
        alpha_a * state.y_l + (1.0 - alpha_a) * x_l
    } else {
        alpha_r * state.y_l + (1.0 - alpha_r) * x_l
    };
    state.y_l = y_l;
    y_l
}

/// One sample of the side chain, in `f32`: the same as [`step_f64`], with `libm::exp10f`
/// (`compressor.step_f32_eq`).
#[inline]
pub fn step_f32(p: &ParamsF32, state: &mut StateF32, side: f32) -> f32 {
    let x_g = level_db_f32(side);
    let x_l = gain_reduction_f32(x_g, p.threshold_db, p.ratio, p.knee_db);
    let y_l = detector_step_f32(state, x_l, p.alpha_a, p.alpha_r);
    libm::exp10f((-y_l + p.makeup_db) / 20.0)
}

/// Compresses `audio` in place, in `f32`: the same as [`process_f64`]
/// (`compressor.process_f32_spec`).
pub fn process_f32(p: &ParamsF32, state: &mut StateF32, audio: &mut [f32]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < audio.len() {
        let gain = step_f32(p, state, audio[i]);
        audio[i] *= gain;
        i += 1;
    }
}

/// Compresses `audio` in place, in `f32`, with the gain taken from `side`: the same as
/// [`process_sidechain_f64`] (`compressor.process_sidechain_f32_spec`).
pub fn process_sidechain_f32(p: &ParamsF32, state: &mut StateF32, side: &[f32], audio: &mut [f32]) {
    let n = if side.len() < audio.len() {
        side.len()
    } else {
        audio.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let gain = step_f32(p, state, side[i]);
        audio[i] *= gain;
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A small deterministic generator (xorshift64), so the "random" inputs are the same on
    /// every run and need no dependency.
    struct Rng(u64);

    impl Rng {
        /// A uniform `f64` in `[0, 1)`.
        fn unit(&mut self) -> f64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            (x >> 11) as f64 / (1u64 << 53) as f64
        }
    }

    /// Fails unless `got` is finite and within `tol` of `want`.
    #[track_caller]
    fn close(got: f64, want: f64, tol: f64) {
        assert!(got.is_finite(), "got {got}, want {want}");
        assert!((got - want).abs() <= tol, "got {got}, want {want}");
    }

    /// The same tests for both precisions. `$tol` is a tolerance in decibels for levels up to
    /// about 100 dB, a few hundred rounding errors.
    macro_rules! compressor_tests {
        ($name:ident, $t:ident, $params:ident, $state:ident, $coeff:ident, $level:ident,
            $curve:ident, $reduction:ident, $detector:ident, $branching:ident, $step:ident,
            $process:ident, $sidechain:ident, $tol:expr) => {
            mod $name {
                use super::*;

                const INF: $t = $t::INFINITY;

                #[test]
                fn static_curve_matches_eq_4() {
                    // T = -20, R = 4, W = 10: the values of eq. (4), worked out by hand.
                    for (x, y) in [
                        (-30.0, -30.0),
                        (-25.0, -25.0),
                        (-20.0, -20.9375),
                        (-15.0, -18.75),
                        (-10.0, -17.5),
                        (0.0, -15.0),
                    ] {
                        close($curve(x, -20.0, 4.0, 10.0) as f64, y, $tol);
                        close($reduction(x, -20.0, 4.0, 10.0) as f64, x as f64 - y, $tol);
                    }
                    // Just inside the upper knee edge, the knee's formula gives the same value.
                    close($curve(-15.001, -20.0, 4.0, 10.0) as f64, -18.75, 0.001);
                }

                #[test]
                fn a_zero_knee_is_the_hard_knee() {
                    let (t, r) = (-20.0, 4.0);
                    for i in -400..=100 {
                        let x = i as $t * 0.25;
                        let want = if x <= t { x } else { t + (x - t) / r };
                        assert_eq!($curve(x, t, r, 0.0), want);
                    }
                    assert_eq!($curve(-20.0, -20.0, 4.0, 0.0), -20.0);
                    assert_eq!($reduction(-20.0, -20.0, 4.0, 0.0), 0.0);
                }

                #[test]
                fn an_infinite_ratio_gives_the_threshold_above_the_knee() {
                    for x in [-14.9, -10.0, 0.0, 3.0, 100.0, 1.0e30] {
                        assert_eq!($curve(x, -20.0, INF, 10.0), -20.0);
                    }
                    assert_eq!($curve(-19.9, -20.0, INF, 0.0), -20.0);
                    // In the knee, eq. (4) with 1/R = 0.
                    close($curve(-20.0, -20.0, INF, 10.0) as f64, -21.25, $tol);
                    // A threshold of -0 comes back as +0.
                    let y = $curve(1.0, -0.0, INF, 0.0);
                    assert_eq!(y.to_bits(), (0.0 as $t).to_bits());
                }

                #[test]
                fn below_the_knee_nothing_changes() {
                    for x in [-INF, -1.0e30, -100.0, -25.1] {
                        assert_eq!($curve(x, -20.0, 4.0, 10.0), x);
                        assert_eq!(
                            $reduction(x, -20.0, 4.0, 10.0).to_bits(),
                            (0.0 as $t).to_bits()
                        );
                    }
                }

                #[test]
                fn silence_gives_the_make_up_gain() {
                    for side in [0.0, -0.0] {
                        assert_eq!($level(side), -INF);
                        for knee in [0.0, 6.0] {
                            let p = $params::new(-20.0, 4.0, knee, 6.0, 0.01, 0.1, 48_000.0);
                            let mut s = $state::default();
                            let g = $step(&p, &mut s, side) as f64;
                            close(g, 10f64.powf(0.3), 1e3 * $t::EPSILON as f64);
                            assert_eq!(s, $state::default());
                        }
                    }
                }

                #[test]
                fn the_level_is_in_decibels() {
                    for (x, db) in [(1.0, 0.0), (-1.0, 0.0), (10.0, 20.0), (-0.001, -60.0)] {
                        close($level(x) as f64, db, $tol);
                    }
                }

                #[test]
                fn the_time_constant_is_the_time_to_reach_1_minus_1_over_e() {
                    // tau * fs = 480 samples (eqs. 6 and 7).
                    let a = $coeff(0.01, 48_000.0);
                    close(a as f64, (-1.0f64 / 480.0).exp(), 1e-7);
                    // The attack stage alone: an instant release and a constant input.
                    let mut s = $state::default();
                    let mut last = 0.0;
                    let (mut t10, mut t90) = (0.0, 0.0);
                    for n in 1..=2000 {
                        let y = $detector(&mut s, 1.0, a, 0.0) as f64;
                        // Every step against the closed form 1 - e^(-n/480).
                        close(y, 1.0 - (-(n as f64) / 480.0).exp(), 2e-5);
                        if n == 480 {
                            close(y, 1.0 - (-1.0f64).exp(), 2e-5);
                        }
                        // The times of 10 % and 90 %, interpolated between samples.
                        for (level, time) in [(0.1, &mut t10), (0.9, &mut t90)] {
                            if last < level && y >= level {
                                *time = (n - 1) as f64 + (level - last) / (y - last);
                            }
                        }
                        last = y;
                    }
                    // Eq. (8): tau * ln 9.
                    close(t90 - t10, 480.0 * 9f64.ln(), 0.2);
                    assert_eq!($coeff(0.0, 48_000.0), 0.0);
                }

                #[test]
                fn the_detectors_follow_their_equations_up_and_down() {
                    // Closed forms of eqs. (17) and (16) for a step from 0 to `top` held for `up`
                    // samples, then down to the plateau `low`.
                    let (aa, ar): ($t, $t) = (0.9, 0.99);
                    let (a, r) = (aa as f64, ar as f64);
                    let (top, low, up) = (12.0, 5.0, 30);
                    let mut s = $state::default();
                    let mut b = $state::default();
                    for n in 1..=up {
                        let want = top * (1.0 - a.powi(n));
                        close($detector(&mut s, 12.0, aa, ar) as f64, want, $tol);
                        close(s.y1 as f64, top, $tol);
                        close($branching(&mut b, 12.0, aa, ar) as f64, want, $tol);
                    }
                    let y0 = top * (1.0 - a.powi(up));
                    let mut last = y0;
                    for n in 1..=3000 {
                        let (an, rn) = (a.powi(n), r.powi(n));
                        let y = $detector(&mut s, 5.0, aa, ar) as f64;
                        let peak = (1.0 - a) * (top - low) * r * (rn - an) / (r - a);
                        close(y, low + an * (y0 - low) + peak, $tol);
                        close(s.y1 as f64, low + (top - low) * rn, $tol);
                        // No jump: no step is larger than the attack's first one would be.
                        assert!((y - last).abs() <= (1.0 - a) * (top - low));
                        last = y;
                        let z = $branching(&mut b, 5.0, aa, ar) as f64;
                        close(z, low + (y0 - low) * rn, $tol);
                    }
                    // Both end on the plateau.
                    close(s.y_l as f64, low, $tol);
                    close(b.y_l as f64, low, $tol);
                    assert_eq!(b.y1, 0.0);
                }

                #[test]
                fn the_detector_stays_at_or_above_0_and_y1_at_or_above_its_input() {
                    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
                    let mut s = $state::default();
                    let mut b = $state::default();
                    for i in 0..100_000 {
                        let aa = rng.unit() as $t;
                        let ar = rng.unit() as $t;
                        let x = if i % 7 == 0 {
                            0.0
                        } else {
                            40.0 * rng.unit() as $t
                        };
                        let y = $detector(&mut s, x, aa, ar);
                        assert!(y >= 0.0 && s.y1 >= x, "{y} {} {x}", s.y1);
                        assert!($branching(&mut b, x, aa, ar) >= 0.0);
                    }
                }

                #[test]
                fn a_steady_sine_settles_on_the_static_curve() {
                    // 1 kHz at 48 kHz: 48 samples a period, so sample 12 is the exact peak. An
                    // attack of 1 ms and a release of 1 s, over 1 s.
                    let (t, r, w, m) = (-20.0, 4.0, 10.0, 3.0);
                    let p = $params::new(t, r, w, m, 0.001, 1.0, 48_000.0);
                    for db in [-30.0, -20.0, -6.0] {
                        let amp = 10f64.powf(db / 20.0);
                        let mut s = $state::default();
                        let mut peak = 0.0f64;
                        for n in 0..1000 {
                            let mut block: [$t; 48] = core::array::from_fn(|i| {
                                let phase = 2.0 * core::f64::consts::PI * i as f64 / 48.0;
                                (amp * phase.sin()) as $t
                            });
                            $process(&p, &mut s, &mut block);
                            assert!(block.iter().all(|y| y.is_finite()));
                            if n == 999 {
                                peak = block.iter().fold(0.0, |a, &y| a.max((y as f64).abs()));
                            }
                        }
                        // Eq. (4), in f64.
                        let d = db - t as f64;
                        let y_g = if 2.0 * d < -10.0 {
                            db
                        } else if 2.0 * d > 10.0 {
                            t as f64 + d / 4.0
                        } else {
                            db - 0.75 * (d + 5.0) * (d + 5.0) / 20.0
                        };
                        close(20.0 * peak.log10(), y_g + 3.0, 0.02);
                    }
                }

                #[test]
                fn blocks_match_single_steps_and_the_side_chain_sets_the_gain() {
                    let mut rng = Rng(5);
                    let side: [$t; 9] = core::array::from_fn(|_| (2.0 * rng.unit() - 1.0) as $t);
                    let audio: [$t; 12] = core::array::from_fn(|_| (2.0 * rng.unit() - 1.0) as $t);
                    let p = $params::new(-20.0, 4.0, 6.0, 2.0, 0.0005, 0.002, 48_000.0);

                    let mut s = $state::default();
                    let mut want = audio;
                    for i in 0..9 {
                        want[i] = audio[i] * $step(&p, &mut s, side[i]);
                    }
                    let mut s2 = $state::default();
                    let mut got = audio;
                    $sidechain(&p, &mut s2, &side, &mut got);
                    assert_eq!((got, s2), (want, s));
                    assert_eq!(got[9..], audio[9..]);
                    assert!((0..9).all(|i| got[i] != audio[i]));

                    // A side chain longer than the audio: the extra samples are not used.
                    let mut s3 = $state::default();
                    let mut short: [$t; 4] = [audio[0], audio[1], audio[2], audio[3]];
                    $sidechain(&p, &mut s3, &side, &mut short);
                    assert_eq!(short[..], want[..4]);

                    // Each sample as its own side chain, in one block or two.
                    let mut a = audio;
                    let mut sa = $state::default();
                    $sidechain(&p, &mut sa, &audio, &mut a);
                    let mut b = audio;
                    let mut sb = $state::default();
                    let (b1, b2) = b.split_at_mut(5);
                    $process(&p, &mut sb, b1);
                    $process(&p, &mut sb, &mut []);
                    $process(&p, &mut sb, b2);
                    assert_eq!((a, sa), (b, sb));
                }

                #[test]
                fn a_nan_or_infinite_sample_leaves_nan_in_the_state() {
                    for ratio in [1.0, 4.0, INF] {
                        for bad in [$t::NAN, INF, -INF] {
                            let p = $params::new(-20.0, ratio, 6.0, 0.0, 0.01, 0.1, 48_000.0);
                            let mut s = $state::default();
                            assert!($step(&p, &mut s, bad).is_nan());
                            assert!(s.y1.is_nan() && s.y_l.is_nan());
                            assert!($step(&p, &mut s, 0.5).is_nan());
                        }
                    }
                }

                #[test]
                fn extreme_arguments_do_not_panic() {
                    let v = [
                        0.0,
                        -0.0,
                        1.0,
                        -1.0,
                        $t::MAX,
                        $t::MIN,
                        $t::MIN_POSITIVE,
                        INF,
                        -INF,
                        $t::NAN,
                    ];
                    for &a in &v {
                        for &b in &v {
                            $coeff(a, b);
                            for &c in &v {
                                for &d in &v {
                                    $curve(a, b, c, d);
                                    $reduction(a, b, c, d);
                                    let mut s = $state { y1: a, y_l: b };
                                    $detector(&mut s, c, d, a);
                                    $branching(&mut s, c, d, a);
                                    let p = $params::new(a, b, c, d, a, b, c);
                                    $process(&p, &mut s, &mut [a, b, c, d]);
                                    $sidechain(&p, &mut s, &[a, b], &mut [c, d, a]);
                                }
                            }
                        }
                    }
                }
            }
        };
    }

    compressor_tests!(
        f64_tests,
        f64,
        ParamsF64,
        StateF64,
        coeff_f64,
        level_db_f64,
        gain_computer_f64,
        gain_reduction_f64,
        detector_step_f64,
        detector_branching_step_f64,
        step_f64,
        process_f64,
        process_sidechain_f64,
        1e-11
    );
    compressor_tests!(
        f32_tests,
        f32,
        ParamsF32,
        StateF32,
        coeff_f32,
        level_db_f32,
        gain_computer_f32,
        gain_reduction_f32,
        detector_step_f32,
        detector_branching_step_f32,
        step_f32,
        process_f32,
        process_sidechain_f32,
        1e-3
    );

    #[test]
    fn a_ratio_near_1_can_round_to_a_reduction_below_0() {
        // T + (x - T)/1 rounds to a value above x.
        let mut rng = Rng(1);
        let mut below = 0;
        for _ in 0..10_000 {
            let x = -40.0 * rng.unit();
            let x_l = gain_reduction_f64(x, -40.1, 1.0, 0.0);
            assert!(x_l.abs() <= 1e-14);
            below += (x_l < 0.0) as usize;
        }
        assert!(below > 0);
    }

    #[test]
    fn the_f32_detector_is_within_its_proved_bound() {
        // The bound of `compressor.detectorRun_f32_error`, checked against the same detector in
        // f64 on the stored coefficients, with X = 60 and B = 61.
        let (aa, ar): (f32, f32) = (0.99, 0.9999);
        let (a, r) = (aa as f64, ar as f64);
        let bound = 4.0 * (2f64.powi(-24) * 61.0) * (1.0 / (1.0 - a) + 1.0 / (1.0 - r));
        assert!(bound < 1.0);
        let mut rng = Rng(77);
        let mut s = StateF32::default();
        let (mut y1, mut y_l) = (0.0f64, 0.0f64);
        for i in 0..200_000 {
            // Bursts of 1000 samples, quiet for the next 1000.
            let top = if i % 2000 < 1000 { 60.0 } else { 5.0 };
            let x = (top * rng.unit()) as f32;
            let got = detector_step_f32(&mut s, x, aa, ar) as f64;
            y1 = (r * y1 + (1.0 - r) * x as f64).max(x as f64);
            y_l = a * y_l + (1.0 - a) * y1;
            close(got, y_l, bound);
        }
    }
}
