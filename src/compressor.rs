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
//! above 0, and finite samples. Outside these ranges a gain may be infinite or NaN; the state stays
//! finite (see below).
//!
//! - **`W = 0`** is the hard knee (eq. 3): the knee's formula, which would divide by 0, is not
//!   used.
//! - **Silence** gives `x_g = -∞` (a property of the code, not proved; checked by the tests), which
//!   is below the knee, so `x_l` is 0.
//! - **A NaN or infinite side-chain sample** counts as no gain reduction, like silence: its
//!   gain and the ones after it are finite (a property of the code, not proved; checked by the
//!   tests). In [`process_f64`] the sample itself still comes out NaN or infinite.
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
//! - **The state stays finite.** One step of [`detector_step_f64`] leaves both parts of the state
//!   finite, for any coefficients, any state and any `x_l`, infinite ones and NaN included
//!   (`compressor.detectorStep_f64_finite`; for [`detector_branching_step_f64`] and `y_l`,
//!   `compressor.branchingStep_f64_finite`). So a block leaves a finite state, for any settings and
//!   samples, if the state was finite or the block (and the side chain) is not empty
//!   (`compressor.process_f64_state_finite`, `compressor.process_sidechain_f64_state_finite`). An
//!   `x_l` that is not finite does what 0 does (`compressor.detectorStep_f64_not_finite`,
//!   `compressor.branchingStep_f64_not_finite`).
//! - **The state stays at least 0.** For finite coefficients in `[0, 1]`, a finite state at least 0
//!   and an `x_l` that is at least 0, infinite or NaN, one step of either detector leaves the
//!   state at least 0, and [`detector_step_f64`] leaves `y1 >= x_l` for a finite `x_l`
//!   (`compressor.detectorStep_f64_nonneg`, `compressor.branchingStep_f64_nonneg`).
//! - **The gain reduction is never below 0.** For `R >= 1` or `R = +∞`, `W >= 0`, and finite `T`,
//!   `W` and `x_g` at most `2^40` in size, [`gain_reduction_f64`] returns `+∞` or a finite value at
//!   least 0 (`compressor.gainReduction_f64_nonneg`). With `R = 1` it returns 0
//!   (`compressor.gainReduction_f64_ratio_one`).
//! - **Accuracy of the detector.** Let both coefficients be in `[0, 1)`, and the starting state and
//!   every `x_l` at most `X` in size, all finite. If `X + E <= B` for some `0 <= B <= 2^1020`
//!   (`2^124`), with `E = 4·(u·B + η)·(1/(1 - alpha_a) + 1/(1 - alpha_r))`, `u = 2^-53` and
//!   `η = 2^-1075` (`2^-24` and `2^-150`), then over a run of any length every `y_l` is finite and
//!   within `E` of the detector run in exact arithmetic on the same stored coefficients, state and
//!   inputs (`compressor.detectorRun_f64_error`). For example, for coefficients up to 0.9999 and
//!   sizes up to 100 dB, `E` with `B = 101` is at most `1e-9` dB (`0.5` dB in `f32`)
//!   (`compressor.detectorRun_f64_error_example`).
//!
//!   `E` grows with the times. A coefficient of 0.9999 is `τ·fs = 10,000`, a release of only 0.21 s
//!   at 48 kHz. In `f32` at 48 kHz, an attack of 5 ms and a release of 1 s give 0.23 dB for
//!   `X = 20`, and no `B` meets the condition once `1/(1 - alpha_a) + 1/(1 - alpha_r)` reaches
//!   `2^22`, a release of about 78 s (worked out outside Lean, not proved; checked by the tests).
//!
//!   Long `f32` releases also stop short of their target: at 48 kHz, with an attack of 5 ms, a gain
//!   reduction going from 20 to 12 dB stops 0.046 dB above 12 with a release of 1 s, and 2.7 dB
//!   above it with 60 s (measured, not proved). Use `f64` for long releases.
//! - **The curve in exact arithmetic**, for `R >= 1` or `R = +∞` (`1/R` taken as 0): it never
//!   decreases, for `W >= 0` (`compressor.gainComputer_real_mono`), and `y_g <= x_g`, so `x_l >= 0`
//!   (`compressor.gainComputer_real_le`). For `W > 0` it is continuous and has a continuous slope,
//!   1 up to the knee and `1/R` from its end (`compressor.gainComputer_real_continuous`,
//!   `compressor.gainComputer_real_hasDerivAt`, `compressor.curveSlope_real_continuous`,
//!   `compressor.curveSlope_real_below`, `compressor.curveSlope_real_above`). For `W = 0` it is
//!   eq. (3) (`compressor.gainComputer_real_hard`). The formulas of [`gain_reduction_f64`] are
//!   `x_g - y_g` for this curve, for all real `T`, `R`, `W` and `x_g`
//!   (`compressor.sub_gainComputer_real_one_div`).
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
//! floating point.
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
/// With `n = time_s * sample_rate_hz`, returns `libm::exp(-1.0 / n)` if `n > 0.0`, and 0, an
/// instant response, otherwise (`compressor.coeff_f64_eq`). So a time of `0.0` or `-0.0` gives 0,
/// for a finite sample rate (`compressor.coeffOut_f64_zero`). See the module documentation for what
/// `τ` means. It never panics, assuming libm's `exp` never panics.
///
/// A very long time, from `τ·fs` of about `2^54`, gives exactly 1, outside `[0, 1)`: as the release
/// time, the release never happens (a property of the code, not proved; checked by the tests).
pub fn coeff_f64(time_s: f64, sample_rate_hz: f64) -> f64 {
    let samples = time_s * sample_rate_hz;
    if samples > 0.0 {
        libm::exp(-1.0 / samples)
    } else {
        0.0
    }
}

/// The level of a sample in decibels, `20·log10|x|`, in `f64`.
///
/// Computed as `20.0 * libm::log10(a)` with `a = if x < 0.0 { -x } else { x }`
/// (`compressor.level_db_f64_eq`). `x = 0` gives `-∞` (a property of the code, not proved; checked
/// by the tests).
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
pub fn gain_computer_f64(threshold_db: f64, ratio: f64, knee_db: f64, x_g: f64) -> f64 {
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
/// `f64`.
///
/// With `d = x_g - threshold_db`, returns, in this order of tests
/// (`compressor.gain_reduction_f64_eq`):
///
/// - `0.0` if `2.0 * d < -knee_db`;
/// - `(1.0 - 1.0 / ratio) * d` if `2.0 * d > knee_db`;
/// - `((1.0 - 1.0 / ratio) * (s * s)) / (2.0 * knee_db)`, with `s = d + knee_db / 2.0`, if
///   `knee_db > 0.0`;
/// - `0.0` otherwise.
///
/// In exact arithmetic these are `x_g - y_g` for the curve of eq. (4)
/// (`compressor.sub_gainComputer_real_one_div`). It does not subtract `y_g` from `x_g`, so silence
/// (`x_g = -∞`) gives 0, not NaN, and a ratio of 1 gives exactly 0 (see the module documentation).
#[inline]
pub fn gain_reduction_f64(threshold_db: f64, ratio: f64, knee_db: f64, x_g: f64) -> f64 {
    let d = x_g - threshold_db;
    if 2.0 * d < -knee_db {
        0.0
    } else if 2.0 * d > knee_db {
        (1.0 - 1.0 / ratio) * d
    } else if knee_db > 0.0 {
        let s = d + knee_db / 2.0;
        ((1.0 - 1.0 / ratio) * (s * s)) / (2.0 * knee_db)
    } else {
        0.0
    }
}

/// `v` if it is finite, and `other` if it is infinite or NaN.
#[inline]
#[allow(clippy::manual_range_contains)]
pub(crate) fn finite_or_f64(v: f64, other: f64) -> f64 {
    if v >= -f64::MAX && v <= f64::MAX {
        v
    } else {
        other
    }
}

/// One step of eq. (5), `alpha * y + (1.0 - alpha) * x`, or `x` where that is infinite or NaN.
#[inline]
fn one_pole_f64(alpha: f64, y: f64, x: f64) -> f64 {
    finite_or_f64(alpha * y + (1.0 - alpha) * x, x)
}

/// One step of the smooth decoupled peak detector (eq. 17), in `f64`: moves `state` on by one
/// value `x_l` of gain reduction and returns the smoothed gain reduction `y_l`.
///
/// Computes `t = alpha_r * state.y1 + (1.0 - alpha_r) * x_l`, then
/// `state.y1 = if x_l > t { x_l } else { t }`, then
/// `state.y_l = alpha_a * state.y_l + (1.0 - alpha_a) * state.y1`, and returns `state.y_l`. An
/// `x_l` that is infinite or NaN counts as 0, and either sum that is infinite or NaN is replaced by
/// the value it moves toward (`x_l`, or `state.y1`), so the new state is always finite
/// (`compressor.detector_step_f64_eq`, `compressor.detectorStep_f64_finite`).
#[inline]
pub fn detector_step_f64(alpha_a: f64, alpha_r: f64, state: &mut StateF64, x_l: f64) -> f64 {
    let x = finite_or_f64(x_l, 0.0);
    let t = one_pole_f64(alpha_r, state.y1, x);
    let y1 = if x > t { x } else { t };
    let y_l = one_pole_f64(alpha_a, state.y_l, y1);
    state.y1 = y1;
    state.y_l = y_l;
    y_l
}

/// One step of the smooth branching peak detector (eq. 16), in `f64`, the paper's alternative to
/// [`detector_step_f64`]: returns the smoothed gain reduction `y_l`, and leaves `state.y1`
/// unchanged.
///
/// Computes `state.y_l = alpha * state.y_l + (1.0 - alpha) * x_l`, with `alpha = alpha_a` if
/// `x_l > state.y_l` and `alpha = alpha_r` otherwise, and returns `state.y_l`. An `x_l` that is
/// infinite or NaN counts as 0, and a sum that is infinite or NaN is replaced by `x_l`, so the new
/// `y_l` is always finite (`compressor.detector_branching_step_f64_eq`,
/// `compressor.branchingStep_f64_finite`). [`step_f64`] does not use it.
#[inline]
pub fn detector_branching_step_f64(
    alpha_a: f64,
    alpha_r: f64,
    state: &mut StateF64,
    x_l: f64,
) -> f64 {
    let x = finite_or_f64(x_l, 0.0);
    let alpha = if x > state.y_l { alpha_a } else { alpha_r };
    let y_l = one_pole_f64(alpha, state.y_l, x);
    state.y_l = y_l;
    y_l
}

/// One sample of the side chain, in `f64`: moves `state` on by the side-chain sample `side` and
/// returns the linear gain for the audio sample at the same time.
///
/// Computes `x_g = level_db_f64(side)`,
/// `x_l = gain_reduction_f64(p.threshold_db, p.ratio, p.knee_db, x_g)`,
/// `y_l = detector_step_f64(p.alpha_a, p.alpha_r, state, x_l)`, and returns
/// `libm::exp10((-y_l + p.makeup_db) / 20.0)` (`compressor.step_f64_eq`).
#[inline]
pub fn step_f64(p: &ParamsF64, state: &mut StateF64, side: f64) -> f64 {
    let x_g = level_db_f64(side);
    let x_l = gain_reduction_f64(p.threshold_db, p.ratio, p.knee_db, x_g);
    let y_l = detector_step_f64(p.alpha_a, p.alpha_r, state, x_l);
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
/// (`compressor.coeff_f32_eq`). It gives exactly 1 from `τ·fs` of about `2^25` (700 s at 48 kHz) (a
/// property of the code, not proved; checked by the tests).
pub fn coeff_f32(time_s: f32, sample_rate_hz: f32) -> f32 {
    let samples = time_s * sample_rate_hz;
    if samples > 0.0 {
        libm::expf(-1.0 / samples)
    } else {
        0.0
    }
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
pub fn gain_computer_f32(threshold_db: f32, ratio: f32, knee_db: f32, x_g: f32) -> f32 {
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
pub fn gain_reduction_f32(threshold_db: f32, ratio: f32, knee_db: f32, x_g: f32) -> f32 {
    let d = x_g - threshold_db;
    if 2.0 * d < -knee_db {
        0.0
    } else if 2.0 * d > knee_db {
        (1.0 - 1.0 / ratio) * d
    } else if knee_db > 0.0 {
        let s = d + knee_db / 2.0;
        ((1.0 - 1.0 / ratio) * (s * s)) / (2.0 * knee_db)
    } else {
        0.0
    }
}

/// `v` if it is finite, and `other` if it is infinite or NaN.
#[inline]
#[allow(clippy::manual_range_contains)]
pub(crate) fn finite_or_f32(v: f32, other: f32) -> f32 {
    if v >= -f32::MAX && v <= f32::MAX {
        v
    } else {
        other
    }
}

/// One step of eq. (5), `alpha * y + (1.0 - alpha) * x`, or `x` where that is infinite or NaN.
#[inline]
fn one_pole_f32(alpha: f32, y: f32, x: f32) -> f32 {
    finite_or_f32(alpha * y + (1.0 - alpha) * x, x)
}

/// One step of the smooth decoupled peak detector, in `f32`: the same as [`detector_step_f64`]
/// (`compressor.detector_step_f32_eq`).
#[inline]
pub fn detector_step_f32(alpha_a: f32, alpha_r: f32, state: &mut StateF32, x_l: f32) -> f32 {
    let x = finite_or_f32(x_l, 0.0);
    let t = one_pole_f32(alpha_r, state.y1, x);
    let y1 = if x > t { x } else { t };
    let y_l = one_pole_f32(alpha_a, state.y_l, y1);
    state.y1 = y1;
    state.y_l = y_l;
    y_l
}

/// One step of the smooth branching peak detector, in `f32`: the same as
/// [`detector_branching_step_f64`] (`compressor.detector_branching_step_f32_eq`).
#[inline]
pub fn detector_branching_step_f32(
    alpha_a: f32,
    alpha_r: f32,
    state: &mut StateF32,
    x_l: f32,
) -> f32 {
    let x = finite_or_f32(x_l, 0.0);
    let alpha = if x > state.y_l { alpha_a } else { alpha_r };
    let y_l = one_pole_f32(alpha, state.y_l, x);
    state.y_l = y_l;
    y_l
}

/// One sample of the side chain, in `f32`: the same as [`step_f64`], with `libm::exp10f`
/// (`compressor.step_f32_eq`).
#[inline]
pub fn step_f32(p: &ParamsF32, state: &mut StateF32, side: f32) -> f32 {
    let x_g = level_db_f32(side);
    let x_l = gain_reduction_f32(p.threshold_db, p.ratio, p.knee_db, x_g);
    let y_l = detector_step_f32(p.alpha_a, p.alpha_r, state, x_l);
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
                        close($curve(-20.0, 4.0, 10.0, x) as f64, y, $tol);
                        close($reduction(-20.0, 4.0, 10.0, x) as f64, x as f64 - y, $tol);
                    }
                    // Just inside the upper knee edge, the knee's formula gives the same value.
                    close($curve(-20.0, 4.0, 10.0, -15.001) as f64, -18.75, 0.001);
                }

                #[test]
                fn a_zero_knee_is_the_hard_knee() {
                    let (t, r) = (-20.0, 4.0);
                    for i in -400..=100 {
                        let x = i as $t * 0.25;
                        let want = if x <= t { x } else { t + (x - t) / r };
                        assert_eq!($curve(t, r, 0.0, x), want);
                    }
                    assert_eq!($curve(-20.0, 4.0, 0.0, -20.0), -20.0);
                    assert_eq!($reduction(-20.0, 4.0, 0.0, -20.0), 0.0);
                }

                #[test]
                fn an_infinite_ratio_gives_the_threshold_above_the_knee() {
                    for x in [-14.9, -10.0, 0.0, 3.0, 100.0, 1.0e30] {
                        assert_eq!($curve(-20.0, INF, 10.0, x), -20.0);
                    }
                    assert_eq!($curve(-20.0, INF, 0.0, -19.9), -20.0);
                    // In the knee, eq. (4) with 1/R = 0.
                    close($curve(-20.0, INF, 10.0, -20.0) as f64, -21.25, $tol);
                    // A threshold of -0 comes back as +0.
                    let y = $curve(-0.0, INF, 0.0, 1.0);
                    assert_eq!(y.to_bits(), (0.0 as $t).to_bits());
                }

                #[test]
                fn below_the_knee_nothing_changes() {
                    for x in [-INF, -1.0e30, -100.0, -25.1] {
                        assert_eq!($curve(-20.0, 4.0, 10.0, x), x);
                        assert_eq!(
                            $reduction(-20.0, 4.0, 10.0, x).to_bits(),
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
                        let y = $detector(a, 0.0, &mut s, 1.0) as f64;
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
                        close($detector(aa, ar, &mut s, 12.0) as f64, want, $tol);
                        close(s.y1 as f64, top, $tol);
                        close($branching(aa, ar, &mut b, 12.0) as f64, want, $tol);
                    }
                    let y0 = top * (1.0 - a.powi(up));
                    let mut last = y0;
                    for n in 1..=3000 {
                        let (an, rn) = (a.powi(n), r.powi(n));
                        let y = $detector(aa, ar, &mut s, 5.0) as f64;
                        let peak = (1.0 - a) * (top - low) * r * (rn - an) / (r - a);
                        close(y, low + an * (y0 - low) + peak, $tol);
                        close(s.y1 as f64, low + (top - low) * rn, $tol);
                        // No jump: no step is larger than the attack's first one would be.
                        assert!((y - last).abs() <= (1.0 - a) * (top - low));
                        last = y;
                        let z = $branching(aa, ar, &mut b, 5.0) as f64;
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
                        let y = $detector(aa, ar, &mut s, x);
                        assert!(y >= 0.0 && s.y1 >= x, "{y} {} {x}", s.y1);
                        assert!($branching(aa, ar, &mut b, x) >= 0.0);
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
                fn a_nan_or_infinite_sample_counts_as_no_gain_reduction() {
                    // Next to a run with silence instead of the bad samples, every gain and every
                    // state is the same, so the outputs differ at the bad samples only.
                    let mut rng = Rng(11);
                    let x: [$t; 400] = core::array::from_fn(|_| (2.0 * rng.unit() - 1.0) as $t);
                    for ratio in [1.0, 4.0, INF] {
                        for knee in [0.0, 6.0] {
                            for bad in [$t::NAN, INF, -INF] {
                                let p =
                                    $params::new(-23.0, ratio, knee, 1.0, 0.001, 0.01, 48_000.0);
                                let (mut got, mut want) = (x, x);
                                for i in [0, 57, 58, 200] {
                                    got[i] = bad;
                                    want[i] = 0.0;
                                }
                                let (mut s, mut s0) = ($state::default(), $state::default());
                                $process(&p, &mut s, &mut got);
                                $process(&p, &mut s0, &mut want);
                                assert!(s.y1.is_finite() && s.y_l.is_finite());
                                assert_eq!(s, s0);
                                assert!(ratio == 1.0 || s.y_l > 1.0);
                                for i in 0..400 {
                                    if [0, 57, 58, 200].contains(&i) {
                                        assert!(!got[i].is_finite());
                                    } else {
                                        assert!(got[i].is_finite());
                                        assert_eq!(got[i], want[i]);
                                    }
                                }
                            }
                        }
                    }
                }

                #[test]
                fn a_step_leaves_a_finite_state_whatever_the_arguments() {
                    let v = [0.0, 0.7, -3.0, 1.0, $t::MAX, $t::MIN, INF, -INF, $t::NAN];
                    for &aa in &v {
                        for &ar in &v {
                            for &y1 in &v {
                                for &y_l in &v {
                                    for &x in &v {
                                        let mut s = $state { y1, y_l };
                                        assert!($detector(aa, ar, &mut s, x).is_finite());
                                        assert!(s.y1.is_finite() && s.y_l.is_finite());
                                        let mut s = $state { y1, y_l };
                                        assert!($branching(aa, ar, &mut s, x).is_finite());
                                    }
                                }
                            }
                        }
                    }
                }

                #[test]
                fn a_ratio_of_1_gives_no_gain_reduction() {
                    let mut rng = Rng(1);
                    for knee in [0.0, 0.3, 7.0, 50.0] {
                        for _ in 0..10_000 {
                            let (t, x) = (-60.0 * rng.unit() as $t, -60.0 * rng.unit() as $t);
                            assert_eq!($reduction(t, 1.0, knee, x), 0.0);
                        }
                    }
                    let p = $params::new(-40.1, 1.0, 7.0, 0.0, 0.001, 0.01, 48_000.0);
                    let mut s = $state::default();
                    for _ in 0..1000 {
                        assert_eq!($step(&p, &mut s, rng.unit() as $t), 1.0);
                    }
                }

                #[test]
                fn the_gain_reduction_is_accurate_and_not_negative() {
                    // Next to `x - y` with `y` from eq. (4), in f64 on the stored arguments.
                    let mut rng = Rng(2);
                    let mut reduced = 0;
                    for ratio in [1.0, 1.01, 1.7, 4.0, 19.0, INF] {
                        for knee in [0.0, 0.3, 7.0] {
                            for _ in 0..10_000 {
                                let (t, x) = (-60.0 * rng.unit() as $t, -60.0 * rng.unit() as $t);
                                let (r, w) = (ratio as f64, knee as f64);
                                let (t64, x64) = (t as f64, x as f64);
                                let d = x64 - t64;
                                let s = d + w / 2.0;
                                let curve = if 2.0 * d < -w {
                                    x64
                                } else if 2.0 * d.abs() <= w && w > 0.0 {
                                    x64 + (1.0 / r - 1.0) * s * s / (2.0 * w)
                                } else {
                                    t64 + d / r
                                };
                                let want = x64 - curve;
                                let got = $reduction(t, ratio, knee, x) as f64;
                                assert!(got >= 0.0);
                                // `1/R` is rounded before it is taken from 1, and `s` near 0 is a
                                // difference of rounded numbers. The reference subtracts levels up
                                // to 60 dB in f64.
                                let eps = $t::EPSILON as f64;
                                let near = eps * (4.0 * want.abs() + d.abs() + 8.0 * s.abs());
                                close(got, want, near + 240.0 * f64::EPSILON);
                                reduced += (got > 0.0) as usize;
                            }
                        }
                    }
                    assert!(reduced > 50_000);
                }

                #[test]
                fn a_time_that_is_not_above_0_is_instant() {
                    for time in [0.0, -0.0, -0.1, $t::NAN] {
                        assert_eq!($coeff(time, 48_000.0).to_bits(), (0.0 as $t).to_bits());
                    }
                    // The same gains as with a time of 0.
                    let run = |attack, release| {
                        let p = $params::new(-21.0, 3.0, 6.0, 0.0, attack, release, 48_000.0);
                        let mut s = $state::default();
                        [0.0, 0.7, 0.01, 0.9].map(|side| $step(&p, &mut s, side))
                    };
                    for (attack, release) in [(-0.0, 0.1), (0.01, -0.0), (-0.0, -0.0)] {
                        let gains = run(attack, release);
                        assert!(gains.iter().all(|g| g.is_finite()));
                        assert_eq!(gains, run(attack + 0.0, release + 0.0));
                        assert!(gains[1] < 1.0);
                    }
                }

                #[test]
                fn a_very_long_release_never_happens() {
                    // The coefficient is exactly 1 from tau * fs = 4 / epsilon, and below 1 at half
                    // of that.
                    assert!($coeff(2.0 / $t::EPSILON, 1.0) < 1.0);
                    let ar = $coeff(4.0 / $t::EPSILON, 1.0);
                    assert_eq!(ar, 1.0);
                    let mut s = $state {
                        y1: 12.0,
                        y_l: 12.0,
                    };
                    for _ in 0..100_000 {
                        assert_eq!($detector(0.0, ar, &mut s, 0.0), 12.0);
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
                                    $curve(b, c, d, a);
                                    $reduction(b, c, d, a);
                                    let mut s = $state { y1: a, y_l: b };
                                    $detector(d, a, &mut s, c);
                                    $branching(d, a, &mut s, c);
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
            let got = detector_step_f32(aa, ar, &mut s, x) as f64;
            y1 = (r * y1 + (1.0 - r) * x as f64).max(x as f64);
            y_l = a * y_l + (1.0 - a) * y1;
            close(got, y_l, bound);
        }
    }

    #[test]
    fn the_f32_bound_at_long_times() {
        // The figures of the module documentation on `E`, for tau * fs in samples.
        let n = |time: f32| 1.0 / (1.0 - coeff_f32(time, 48_000.0) as f64);
        close(0.9999f64.ln().recip() / -48_000.0, 0.21, 0.005);
        // The least `B` is `X + E`: with k = 4 u (1/(1 - alpha_a) + 1/(1 - alpha_r)), E = k B.
        let k = |release: f32| 4.0 * 2f64.powi(-24) * (n(0.005) + n(release));
        close(20.0 * k(1.0) / (1.0 - k(1.0)), 0.23, 0.005);
        // No `B` is left once k = 1, the sum at 2^22.
        assert!(k(77.0) < 1.0 && k(78.0) >= 1.0);
    }

    #[test]
    fn long_f32_releases_stop_short() {
        // From 20 to 12 dB at 48 kHz, until the state no longer changes.
        for (release, short, tol) in [(1.0, 0.046, 0.0005), (60.0, 2.7, 0.05)] {
            let aa = coeff_f32(0.005, 48_000.0);
            let ar = coeff_f32(release, 48_000.0);
            let mut s = StateF32 {
                y1: 20.0,
                y_l: 20.0,
            };
            let mut last = StateF32::default();
            let mut steps = 0;
            while s != last {
                last = s;
                detector_step_f32(aa, ar, &mut s, 12.0);
                steps += 1;
                assert!(steps < 3_000_000);
            }
            close(s.y_l as f64 - 12.0, short, tol);
        }
    }
}
