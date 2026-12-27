//! Stereo output stage: an output gain, a left/right position, a polarity per channel and the law
//! that turns the position into gains, each gliding to its new value, applied to a stereo block in
//! place.
//!
//! With `p` the position, from -1 (full left) to +1 (full right) and clamped to that range, a law
//! ([`PanLaw`]) gives the two channels' position gains:
//!
//! ```text
//! Balance:        g_left  = 1 - p  if p > 0, else 1
//!                 g_right = 1 + p  if p < 0, else 1
//! ConstantPower:  g_left  = sin((1 - p)·π/4)
//!                 g_right = sin((1 + p)·π/4)
//!                 (1, 0) at p = -1 and (0, 1) at p = 1
//! ```
//!
//! `Balance` turns the far channel of a stereo signal down in a straight line to silence and
//! leaves the near one at full level. `ConstantPower` places a signal between two loudspeakers
//! with gains whose squares add to 1, the left one being also `cos((1 + p)·π/4)`: it is the
//! constant-power law of "Loudness Concepts & Panning
//! Laws", course notes for *Introduction to Computer Music*, Carnegie Mellon University,
//! <https://www.cs.cmu.edu/~music/icm-online/readings/panlaws/>. V. Pulkki, "Virtual Sound Source
//! Positioning Using Vector Base Amplitude Panning", J. Audio Eng. Soc. 45(6), 456–466, 1997,
//! normalizes loudspeaker gains the same way; see also D. Rocchesso, "Spatial Effects", chapter 6
//! of U. Zölzer (ed.), *DAFX – Digital Audio Effects*, Wiley, 2002, section "Panorama".
//!
//! **What each function computes.** [`pan_gains_f64`] first clamps `p` by comparisons: `1.0` if
//! `p > 1.0`, `-1.0` if `p < -1.0`, else `p` itself. Then, for `Balance`, it computes `1.0 - p`
//! and `1.0 + p` under the conditions above; for `ConstantPower` it returns `(1.0, 0.0)` if
//! `p <= -1.0`, `(0.0, 1.0)` if `p >= 1.0`, and otherwise
//! `(sin((1.0 - p) * FRAC_PI_4), sin((1.0 + p) * FRAC_PI_4))`, with libm's `sin`
//! (`output_stage.pan_gains_f64_eq`).
//!
//! [`blend_gains_f64`] blends the two laws, so that one can glide into the other: with `blend` at
//! or below 0 it returns the `Balance` gains, at or above 1 the `ConstantPower` gains, and in
//! between `b + blend * (c - b)` for each channel, `b` and `c` being its gains under `Balance` and
//! `ConstantPower` (`output_stage.blend_gains_f64_eq`).
//!
//! [`process_f64`] runs over the first `min(left.len(), right.len())` samples. For each it moves
//! the five smoothers of [`OutputStateF64`] (see [`crate::linear_smoother`]) one step on, takes
//! `(g_left, g_right)` from [`blend_gains_f64`] at the new blend and position, and sets
//!
//! ```text
//! left[i]  = ((gain * g_left)  * sign_left)  * left[i]
//! right[i] = ((gain * g_right) * sign_right) * right[i]
//! ```
//!
//! multiplying in that order, the last time with [`crate::gain::apply_f64`]
//! (`output_stage.process_f64_spec`). The rest of the longer slice is left unchanged, and the
//! smoothers do not advance for it. The `f32` functions are the same in `f32`, with libm's `sinf`
//! (the `_f32` theorems).
//!
//! **Polarity.** `sign_left` and `sign_right` are `1.0` for normal and `-1.0` for inverted. A
//! change started with `set_target` over 2 or more steps passes through 0 (up to rounding; between
//! two samples if the number of steps is odd), so the channel fades out and back in (a property
//! of the code, not proved). With 0 or 1 steps it jumps.
//!
//! **Setting up.** Give each smoother its starting `value`, then start glides with
//! [`crate::linear_smoother::set_target_f64`] (and its `f32` version), which takes the length in
//! samples; a few milliseconds is typical. `blend` is `0.0` for `Balance` and `1.0` for
//! `ConstantPower`, so changing the law is a glide between the two. Give `pan` and `blend` finite
//! targets: a glide to `+∞` or `-∞` over several steps makes the control NaN until it lands
//! (follows from IEEE 754 rounding, not proved).
//!
//! ```
//! use conjure_dsp_lib::linear_smoother::{set_target_f32, StateF32};
//! use conjure_dsp_lib::output_stage::{process_f32, OutputStateF32};
//!
//! let at = |value| StateF32 { value, ..Default::default() };
//! let mut state = OutputStateF32 {
//!     blend: at(0.0), // the `Balance` law
//!     gain: at(1.0),
//!     pan: at(0.0),
//!     sign_left: at(1.0),
//!     sign_right: at(1.0),
//! };
//! set_target_f32(&mut state.gain, 0.5, 240); // to half, over 5 ms at 48 kHz
//! set_target_f32(&mut state.sign_right, -1.0, 240); // invert the right channel
//! set_target_f32(&mut state.blend, 1.0, 240); // change to the `ConstantPower` law
//!
//! let (mut left, mut right) = ([0.25_f32; 256], [0.25_f32; 256]);
//! process_f32(&mut state, &mut left, &mut right);
//! let g = 0.25 * 0.5 * core::f32::consts::FRAC_1_SQRT_2; // -3 dB at the center
//! assert!((left[255] - g).abs() < 1e-7 && (right[255] + g).abs() < 1e-7);
//! ```
//!
//! Proved in Lean (`proofs/ConjureDSPLib/OutputStage/`), under the assumptions in
//! `proofs/README.md` (libm's `sin` is an unknown function there):
//!
//! - **Never panics**, given that libm's `sin` never panics, for any arguments, any
//!   state and any slice lengths, empty slices included
//!   (`output_stage.pan_gains_f64_eq`, `output_stage.blend_gains_f64_eq`,
//!   `output_stage.process_f64_ok`).
//! - **Balance.** The gains are exactly `(1, 1)` at `p = ±0`, `(0, 1)` for `p >= 1` and `(1, 0)`
//!   for `p <= -1`, infinities included (`output_stage.balance_f64_center`,
//!   `output_stage.balance_f64_right`, `output_stage.balance_f64_left`). For every `p` that is not
//!   NaN both are finite and in `[0, 1]` (`output_stage.balance_f64_range`), and as `p` increases
//!   `g_left` never increases and `g_right` never decreases (`output_stage.balance_f64_mono`). For
//!   `1/2 <= |p| <= 1` the falling gain is exactly `1 - |p|`, with no rounding
//!   (`output_stage.balance_f64_exact_right`, `output_stage.balance_f64_exact_left`).
//! - **Constant power.** The gains are exactly `(1, 0)` for `p <= -1` and `(0, 1)` for `p >= 1`
//!   (`output_stage.constantPower_f64_left`, `output_stage.constantPower_f64_right`). In exact
//!   arithmetic, with the real `sin`, the squares of the two gains add to 1 for every
//!   `p` (`output_stage.constantPower_real_sq_add_sq`), and at the ends the formula itself gives
//!   `(1, 0)` and `(0, 1)` (`output_stage.constantPower_real_left`,
//!   `output_stage.constantPower_real_right`). For every `p` that is not NaN both computed gains
//!   are finite and in `[0, 1]`, if libm's `sin` gives a finite value in `[0, 1]` for every finite
//!   number from 0 to 2 (`output_stage.constantPower_f64_range`). For every `p` that is
//!   not NaN the gains at `-p` are those at `p` exchanged, bit for bit
//!   (`output_stage.constantPower_f64_neg`).
//! - **Between the laws.** For every `blend` and `p` that are not NaN both blended gains are
//!   finite and in `[0, 1]`, under the same assumption about libm's `sin`
//!   (`output_stage.blendGains_f64_range`).
//! - **Transparent at rest.** With no glide in progress, `blend` at `0.0`, the gain at `1.0`,
//!   both polarities at `1.0` and the position at `±0.0`, `process_f64` leaves the state and every
//!   sample as they were, bit for bit (a NaN sample is only known to stay NaN)
//!   (`output_stage.process_f64_transparent`). With a channel's polarity at `-1.0` instead, that
//!   channel's first `min(left.len(), right.len())` samples come out exactly negated, in the same
//!   sense, and the rest unchanged (`output_stage.process_f64_polarity`).
//! - **Lands exactly.** From the sample at which every glide has ended, the factors applied are
//!   exactly those computed from the values the controls end on: a glide's target, or the value a
//!   control holds (`output_stage.process_f64_lands`, `output_stage.set_target_f64_landedValue`).
//! - **Blocks join.** Two calls one after the other give the same samples and the same state as
//!   one call on the joined blocks, when the first call's two slices have the same length
//!   (`output_stage.process_f64_append`).
//!
//! Not proved: how close the squares of the computed constant-power gains come to adding to 1,
//! which depends on libm's accuracy (at the 20,001 positions `k/10000` with `|k| <= 10000` they add
//! to 1 within `4e-16` in `f64` and `3e-7` in `f32`; measured, not proved). That libm's
//! `sin` and `sinf` stay in `[0, 1]` from 0 to 2 is not proved either; they do at the points
//! `k/500000` for `k` from 0 to 1,000,000, and at the 100,000 `f64` (`f32`) on each side of the one
//! nearest `π/2` (measured, not proved). Nothing is claimed about perceived position or loudness,
//! or about which glide length is inaudible.
//!
//! **NaN.** With `Balance`, a NaN position gives the gains `(1, 1)`
//! (`output_stage.balance_f64_nan`). With `ConstantPower`, or any `blend` above 0, it gives NaN
//! gains, because libm's `sin` of NaN is NaN (a property of the code, not proved). A NaN gain,
//! polarity or `blend` gives NaN output (follows from IEEE 754 rounding, not proved).
//!
//! Call these through the module, as `output_stage::process_f32`.

use crate::{gain, linear_smoother};

/// How the position sets the two channels' gains (formulas in the [module](self) documentation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PanLaw {
    /// For a stereo signal: the far channel falls in a straight line to 0, the near one stays at 1.
    Balance,
    /// For a signal placed between two loudspeakers: gains whose squares add to 1 in exact
    /// arithmetic.
    ConstantPower,
}

/// The state of one stereo output stage, in `f64`: one smoother per control. It has no
/// `Default`: smoothers at their default value 0 would silence both channels.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct OutputStateF64 {
    /// The law that turns the position into gains: `0.0` for [`PanLaw::Balance`], `1.0` for
    /// [`PanLaw::ConstantPower`], in between a blend of the two.
    pub blend: linear_smoother::StateF64,
    /// The output gain, a linear factor (1 leaves the level as it is).
    pub gain: linear_smoother::StateF64,
    /// The position, from -1 (full left) to +1 (full right).
    pub pan: linear_smoother::StateF64,
    /// The left channel's polarity: `1.0`, or `-1.0` for inverted.
    pub sign_left: linear_smoother::StateF64,
    /// The right channel's polarity: `1.0`, or `-1.0` for inverted.
    pub sign_right: linear_smoother::StateF64,
}

/// The state of one stereo output stage, in `f32`: one smoother per control. It has no
/// `Default`: smoothers at their default value 0 would silence both channels.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct OutputStateF32 {
    /// The law that turns the position into gains: `0.0` for [`PanLaw::Balance`], `1.0` for
    /// [`PanLaw::ConstantPower`], in between a blend of the two.
    pub blend: linear_smoother::StateF32,
    /// The output gain, a linear factor (1 leaves the level as it is).
    pub gain: linear_smoother::StateF32,
    /// The position, from -1 (full left) to +1 (full right).
    pub pan: linear_smoother::StateF32,
    /// The left channel's polarity: `1.0`, or `-1.0` for inverted.
    pub sign_left: linear_smoother::StateF32,
    /// The right channel's polarity: `1.0`, or `-1.0` for inverted.
    pub sign_right: linear_smoother::StateF32,
}

/// The position gains `(g_left, g_right)` at position `p`, in `f64`. `p` is clamped to `[-1, 1]`
/// by comparisons first. `Balance`: `g_left = 1.0 - p` if `p > 0.0`, else `1.0`, and
/// `g_right = 1.0 + p` if `p < 0.0`, else `1.0`. `ConstantPower`: `(1.0, 0.0)` if `p <= -1.0`,
/// `(0.0, 1.0)` if `p >= 1.0`, else `(sin((1.0 - p) * FRAC_PI_4), sin((1.0 + p) * FRAC_PI_4))`
/// (`output_stage.pan_gains_f64_eq`).
#[inline]
#[allow(clippy::manual_clamp)] // written out so that the translation shows each comparison
pub fn pan_gains_f64(law: PanLaw, p: f64) -> (f64, f64) {
    let p = if p > 1.0 {
        1.0
    } else if p < -1.0 {
        -1.0
    } else {
        p
    };
    match law {
        PanLaw::Balance => {
            let left = if p > 0.0 { 1.0 - p } else { 1.0 };
            let right = if p < 0.0 { 1.0 + p } else { 1.0 };
            (left, right)
        }
        PanLaw::ConstantPower => {
            if p <= -1.0 {
                (1.0, 0.0)
            } else if p >= 1.0 {
                (0.0, 1.0)
            } else {
                (
                    libm::sin((1.0 - p) * core::f64::consts::FRAC_PI_4),
                    libm::sin((1.0 + p) * core::f64::consts::FRAC_PI_4),
                )
            }
        }
    }
}

/// The position gains `(g_left, g_right)` at position `p`, in `f64`, of a blend of the two laws.
/// With `blend <= 0.0` they are those of [`PanLaw::Balance`], with `blend >= 1.0` those of
/// [`PanLaw::ConstantPower`], both exactly as [`pan_gains_f64`] gives them. Otherwise each is
/// `b + blend * (c - b)`, with `b` its gain under `Balance` and `c` under `ConstantPower`
/// (`output_stage.blend_gains_f64_eq`). A NaN `blend` gives NaN gains (follows from IEEE 754
/// rounding, not proved).
#[inline]
pub fn blend_gains_f64(blend: f64, p: f64) -> (f64, f64) {
    if blend <= 0.0 {
        pan_gains_f64(PanLaw::Balance, p)
    } else if blend >= 1.0 {
        pan_gains_f64(PanLaw::ConstantPower, p)
    } else {
        let (b_left, b_right) = pan_gains_f64(PanLaw::Balance, p);
        let (c_left, c_right) = pan_gains_f64(PanLaw::ConstantPower, p);
        (
            b_left + blend * (c_left - b_left),
            b_right + blend * (c_right - b_right),
        )
    }
}

/// Applies the output stage in place, in `f64`: for each `i < min(left.len(), right.len())`, moves
/// the five smoothers one step on, takes `(g_left, g_right)` from [`blend_gains_f64`] at the new
/// blend and position, and sets `left[i] = ((gain * g_left) * sign_left) * left[i]` and
/// `right[i] = ((gain * g_right) * sign_right) * right[i]`. Samples past the shorter slice's
/// length are left unchanged, and the smoothers do not advance for them
/// (`output_stage.process_f64_spec`).
pub fn process_f64(state: &mut OutputStateF64, left: &mut [f64], right: &mut [f64]) {
    let n = if left.len() < right.len() {
        left.len()
    } else {
        right.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let blend = linear_smoother::step_f64(&mut state.blend);
        let g = linear_smoother::step_f64(&mut state.gain);
        let pan = linear_smoother::step_f64(&mut state.pan);
        let sign_left = linear_smoother::step_f64(&mut state.sign_left);
        let sign_right = linear_smoother::step_f64(&mut state.sign_right);
        let (g_left, g_right) = blend_gains_f64(blend, pan);
        let weight_left = (g * g_left) * sign_left;
        left[i] = gain::apply_f64(weight_left, left[i]);
        let weight_right = (g * g_right) * sign_right;
        right[i] = gain::apply_f64(weight_right, right[i]);
        i += 1;
    }
}

/// The position gains `(g_left, g_right)` at position `p`, in `f32`: the same as
/// [`pan_gains_f64`], with libm's `sinf` (`output_stage.pan_gains_f32_eq`).
#[inline]
#[allow(clippy::manual_clamp)] // written out so that the translation shows each comparison
pub fn pan_gains_f32(law: PanLaw, p: f32) -> (f32, f32) {
    let p = if p > 1.0 {
        1.0
    } else if p < -1.0 {
        -1.0
    } else {
        p
    };
    match law {
        PanLaw::Balance => {
            let left = if p > 0.0 { 1.0 - p } else { 1.0 };
            let right = if p < 0.0 { 1.0 + p } else { 1.0 };
            (left, right)
        }
        PanLaw::ConstantPower => {
            if p <= -1.0 {
                (1.0, 0.0)
            } else if p >= 1.0 {
                (0.0, 1.0)
            } else {
                (
                    libm::sinf((1.0 - p) * core::f32::consts::FRAC_PI_4),
                    libm::sinf((1.0 + p) * core::f32::consts::FRAC_PI_4),
                )
            }
        }
    }
}

/// The position gains `(g_left, g_right)` at position `p`, in `f32`, of a blend of the two laws.
/// With `blend <= 0.0` they are those of [`PanLaw::Balance`], with `blend >= 1.0` those of
/// [`PanLaw::ConstantPower`], both exactly as [`pan_gains_f32`] gives them. Otherwise each is
/// `b + blend * (c - b)`, with `b` its gain under `Balance` and `c` under `ConstantPower`
/// (`output_stage.blend_gains_f32_eq`). A NaN `blend` gives NaN gains (follows from IEEE 754
/// rounding, not proved).
#[inline]
pub fn blend_gains_f32(blend: f32, p: f32) -> (f32, f32) {
    if blend <= 0.0 {
        pan_gains_f32(PanLaw::Balance, p)
    } else if blend >= 1.0 {
        pan_gains_f32(PanLaw::ConstantPower, p)
    } else {
        let (b_left, b_right) = pan_gains_f32(PanLaw::Balance, p);
        let (c_left, c_right) = pan_gains_f32(PanLaw::ConstantPower, p);
        (
            b_left + blend * (c_left - b_left),
            b_right + blend * (c_right - b_right),
        )
    }
}

/// Applies the output stage in place, in `f32`: the same as [`process_f64`]
/// (`output_stage.process_f32_spec`).
pub fn process_f32(state: &mut OutputStateF32, left: &mut [f32], right: &mut [f32]) {
    let n = if left.len() < right.len() {
        left.len()
    } else {
        right.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let blend = linear_smoother::step_f32(&mut state.blend);
        let g = linear_smoother::step_f32(&mut state.gain);
        let pan = linear_smoother::step_f32(&mut state.pan);
        let sign_left = linear_smoother::step_f32(&mut state.sign_left);
        let sign_right = linear_smoother::step_f32(&mut state.sign_right);
        let (g_left, g_right) = blend_gains_f32(blend, pan);
        let weight_left = (g * g_left) * sign_left;
        left[i] = gain::apply_f32(weight_left, left[i]);
        let weight_right = (g * g_right) * sign_right;
        right[i] = gain::apply_f32(weight_right, right[i]);
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The same tests for both precisions. `$tol` is the tolerance of the
    /// constant-power gains and `$power_tol` that of the sum of their squares.
    macro_rules! output_stage_tests {
        ($name:ident, $t:ident, $smoother:ident, $state:ident, $set:ident, $gains:ident,
         $blend:ident, $process:ident, $sin:path, $tol:expr, $power_tol:expr) => {
            mod $name {
                use super::*;
                use linear_smoother::{$set, $smoother};

                fn at(value: $t) -> $smoother {
                    $smoother {
                        value,
                        ..Default::default()
                    }
                }

                fn rest(blend: $t, gain: $t, pan: $t, l: $t, r: $t) -> $state {
                    $state {
                        blend: at(blend),
                        gain: at(gain),
                        pan: at(pan),
                        sign_left: at(l),
                        sign_right: at(r),
                    }
                }

                /// Values with every kind of bit pattern but NaN.
                fn samples() -> [$t; 12] {
                    [
                        0.0,
                        -0.0,
                        1.0,
                        -0.3,
                        <$t>::from_bits(1),
                        -<$t>::from_bits(1),
                        <$t>::MIN_POSITIVE / 2.0,
                        <$t>::MIN_POSITIVE,
                        <$t>::MAX,
                        <$t>::MIN,
                        <$t>::INFINITY,
                        <$t>::NEG_INFINITY,
                    ]
                }

                #[test]
                fn gains_match_the_formulas() {
                    for &(p, l, r) in &[
                        (-1.0, 1.0, 0.0),
                        (-0.5, 1.0, 0.5),
                        (0.0, 1.0, 1.0),
                        (-0.0, 1.0, 1.0),
                        (0.5, 0.5, 1.0),
                        (1.0, 0.0, 1.0),
                        (3.0, 0.0, 1.0),
                        (<$t>::NEG_INFINITY, 1.0, 0.0),
                    ] {
                        assert_eq!($gains(PanLaw::Balance, p), (l, r), "{p}");
                    }
                    for &p in &[-1.0, -0.5, 0.0, 0.5, 1.0] {
                        let (l, r) = $gains(PanLaw::ConstantPower, p);
                        let theta = (p as f64 + 1.0) * core::f64::consts::FRAC_PI_4;
                        assert!((l as f64 - libm::cos(theta)).abs() <= $tol, "{p}");
                        assert!((r as f64 - libm::sin(theta)).abs() <= $tol, "{p}");
                    }
                }

                #[test]
                fn constant_power_ends_are_exact() {
                    for p in [-1.0, -7.0, <$t>::NEG_INFINITY] {
                        let (l, r) = $gains(PanLaw::ConstantPower, p);
                        assert_eq!((l, r.to_bits()), (1.0, 0));
                    }
                    for p in [1.0, 7.0, <$t>::INFINITY] {
                        let (l, r) = $gains(PanLaw::ConstantPower, p);
                        assert_eq!((l.to_bits(), r), (0, 1.0));
                    }
                }

                /// What the proof that the gains are in `[0, 1]` assumes of libm.
                #[test]
                fn sine_is_in_range_from_0_to_2() {
                    let check = |x: $t| {
                        let y = $sin(x);
                        assert!((0.0..=1.0).contains(&y), "{x}: {y}");
                    };
                    for k in 0..=1_000_000 {
                        check(k as $t / 500_000.0);
                    }
                    let top = (core::f64::consts::FRAC_PI_2 as $t).to_bits();
                    for bits in top - 100_000..=top + 100_000 {
                        check(<$t>::from_bits(bits));
                    }
                }

                #[test]
                fn constant_power_squares_add_to_one() {
                    // Measured, not proved.
                    for k in -10_000..=10_000 {
                        let p = k as $t / 10_000.0;
                        let (l, r) = $gains(PanLaw::ConstantPower, p);
                        let (l, r) = (l as f64, r as f64);
                        assert!((l * l + r * r - 1.0).abs() <= $power_tol, "{p}");
                        // sin²θ = (1 + sin(p·π/2))/2 for θ = (p + 1)·π/4.
                        let half_pi = core::f64::consts::FRAC_PI_2;
                        let square = (1.0 + libm::sin(p as f64 * half_pi)) / 2.0;
                        assert!((r * r - square).abs() <= $power_tol, "{p}");
                    }
                }

                #[test]
                fn constant_power_gains_near_the_ends_are_not_negative() {
                    let one: $t = 1.0;
                    for k in 1..=100_000 {
                        // The `k`-th number below 1, and a point of a coarse grid.
                        let near = <$t>::from_bits(one.to_bits() - k);
                        for p in [near, -near, k as $t / 100_001.0, -(k as $t) / 100_001.0] {
                            let (l, r) = $gains(PanLaw::ConstantPower, p);
                            assert!(l > 0.0 && l <= 1.0 && r > 0.0 && r <= 1.0, "{p}: {l}, {r}");
                            // The far channel's gain is accurate near its zero too.
                            let far = libm::sin((1.0 - p as f64) * core::f64::consts::FRAC_PI_4);
                            assert!(
                                (l as f64 - far).abs() <= 2.0 * $tol * far,
                                "{p}: {l}, {far}"
                            );
                            assert_eq!((r, l), $gains(PanLaw::ConstantPower, -p), "{p}");
                        }
                    }
                }

                #[test]
                fn balance_gains_are_monotone_and_in_range() {
                    let mut last = (1.0, 0.0);
                    for k in -12_000..=12_000 {
                        let g = $gains(PanLaw::Balance, k as $t / 10_000.0);
                        assert!((0.0..=1.0).contains(&g.0) && (0.0..=1.0).contains(&g.1));
                        assert!(g.0 <= last.0 && g.1 >= last.1);
                        last = g;
                    }
                }

                #[test]
                fn transparent_at_rest_and_exactly_negated() {
                    for pan in [0.0, -0.0] {
                        let mut s = rest(0.0, 1.0, pan, 1.0, -1.0);
                        let before = s;
                        let (mut l, mut r) = (samples(), samples());
                        $process(&mut s, &mut l, &mut r);
                        for (i, x) in samples().iter().enumerate() {
                            assert_eq!(l[i].to_bits(), x.to_bits());
                            assert_eq!(r[i].to_bits(), (-x).to_bits());
                        }
                        assert_eq!(s, before);
                    }
                }

                /// The largest change between neighboring output samples of a steady sine when the
                /// gain goes from 1 to 0.1 at a peak, over `steps` samples.
                fn largest_change(steps: usize) -> f64 {
                    let mut s = rest(0.0, 1.0, 0.0, 1.0, 1.0);
                    let sine =
                        |i: usize| libm::sin(core::f64::consts::TAU * i as f64 / 480.0) as $t;
                    let (mut last, mut largest) = (0.0, 0.0);
                    for i in 0..2_000 {
                        if i == 600 {
                            $set(&mut s.gain, 0.1, steps);
                        }
                        let (mut l, mut r) = ([sine(i)], [sine(i)]);
                        $process(&mut s, &mut l, &mut r);
                        assert!(l[0].is_finite());
                        let change = (l[0] as f64 - last).abs();
                        if change > largest {
                            largest = change;
                        }
                        last = l[0] as f64;
                    }
                    largest
                }

                #[test]
                fn blend_is_exact_at_the_laws_and_between_them_elsewhere() {
                    for k in -110..=110 {
                        let p = k as $t / 100.0;
                        let (b, c) = ($gains(PanLaw::Balance, p), $gains(PanLaw::ConstantPower, p));
                        for blend in [0.0, -0.0, -1.0, <$t>::NEG_INFINITY] {
                            assert_eq!($blend(blend, p), b);
                        }
                        for blend in [1.0, 2.0, <$t>::INFINITY] {
                            assert_eq!($blend(blend, p), c);
                        }
                        let mut last = b;
                        for j in 1..100 {
                            let t = j as $t / 100.0;
                            let g = $blend(t, p);
                            for (g, b, c) in [(g.0, b.0, c.0), (g.1, b.1, c.1)] {
                                let want = (1.0 - t as f64) * b as f64 + t as f64 * c as f64;
                                assert!((g as f64 - want).abs() <= $tol, "{p} {t}: {g}, {want}");
                            }
                            // Each channel moves steadily from one law to the other.
                            for (g, last, b, c) in
                                [(g.0, last.0, b.0, c.0), (g.1, last.1, b.1, c.1)]
                            {
                                assert!((0.0..=1.0).contains(&g));
                                let toward = if c < b { last - g } else { g - last };
                                assert!(toward >= 0.0, "{p} {j}: {last} to {g}");
                            }
                            last = g;
                        }
                    }
                    let (l, r) = $blend(<$t>::NAN, 0.0);
                    assert!(l.is_nan() && r.is_nan());
                }

                #[test]
                fn a_glide_keeps_a_law_change_smooth() {
                    // Measured, not proved: with a constant input of 1 at the center, the largest
                    // change between neighboring output samples. In all the gain changes by
                    // `1 - 1/sqrt(2)`, about 0.293.
                    for (from, to) in [(0.0, 1.0), (1.0, 0.0)] {
                        for (steps, low, high) in [(240, 0.00122, 0.00123), (0, 0.292, 0.293)] {
                            let mut s = rest(from, 1.0, 0.0, 1.0, 1.0);
                            let mut last = $blend(from, 0.0).0;
                            $set(&mut s.blend, to, steps);
                            let (mut l, mut r): ([$t; 300], [$t; 300]) = ([1.0; 300], [1.0; 300]);
                            $process(&mut s, &mut l, &mut r);
                            let mut largest: $t = 0.0;
                            for y in l {
                                let change = (y - last).abs();
                                assert!(change <= high);
                                largest = largest.max(change);
                                last = y;
                            }
                            assert!(largest >= low);
                            assert_eq!(l, r);
                            assert_eq!(last, $blend(to, 0.0).0);
                        }
                    }
                }

                #[test]
                fn a_glide_keeps_a_gain_change_smooth() {
                    // Measured, not proved. The sine alone changes by at most 2π/480 < 0.0131 per
                    // sample, and the gain by 0.9/240 = 0.00375.
                    assert!(largest_change(240) <= 0.017);
                    assert!(largest_change(0) >= 0.89);
                }

                #[test]
                fn polarity_glides_through_zero_to_the_exact_negation() {
                    let mut s = rest(0.0, 1.0, 0.0, 1.0, 1.0);
                    $set(&mut s.sign_left, -1.0, 8);
                    let (mut l, mut r): ([$t; 12], [$t; 12]) = ([0.3; 12], [0.3; 12]);
                    $process(&mut s, &mut l, &mut r);
                    assert_eq!((l[3], l[0]), (0.0, 0.3 * 0.75));
                    for i in 1..8 {
                        assert!(l[i] < l[i - 1]);
                    }
                    assert_eq!(l[7..], [-0.3; 5]);
                    assert_eq!(r, [0.3; 12]);
                }

                #[test]
                fn landed_controls_apply_the_targets_gains() {
                    for (blend, law) in [(0.0, PanLaw::Balance), (1.0, PanLaw::ConstantPower)] {
                        let mut s = rest(1.0 - blend, 1.0, 0.0, 1.0, 1.0);
                        $set(&mut s.blend, blend, 6);
                        $set(&mut s.gain, 0.7, 5);
                        $set(&mut s.pan, -0.3, 7);
                        $set(&mut s.sign_right, -1.0, 3);
                        let (mut l, mut r): ([$t; 10], [$t; 10]) = ([0.9; 10], [0.8; 10]);
                        $process(&mut s, &mut l, &mut r);
                        let (gl, gr) = $gains(law, -0.3);
                        for i in 6..10 {
                            assert_eq!(l[i], (0.7 * gl) * 0.9);
                            assert_eq!(r[i], -(0.7 * gr) * 0.8);
                        }
                    }
                }

                #[test]
                fn blocks_join() {
                    let start = || {
                        let mut s = rest(1.0, 1.0, -0.8, 1.0, 1.0);
                        $set(&mut s.gain, 0.2, 9);
                        $set(&mut s.pan, 0.6, 15);
                        $set(&mut s.sign_left, -1.0, 4);
                        $set(&mut s.blend, 0.0, 11);
                        s
                    };
                    let (mut l, mut r): ([$t; 20], [$t; 20]) = ([0.5; 20], [-0.4; 20]);
                    let (mut l2, mut r2) = (l, r);
                    let (mut s, mut s2) = (start(), start());
                    $process(&mut s, &mut l, &mut r);
                    let (la, lb) = l2.split_at_mut(6);
                    let (ra, rb) = r2.split_at_mut(6);
                    $process(&mut s2, la, ra);
                    $process(&mut s2, lb, rb);
                    assert_eq!((l, r, s), (l2, r2, s2));
                }

                #[test]
                fn nan_mismatched_and_empty_slices_do_not_panic() {
                    assert_eq!($gains(PanLaw::Balance, <$t>::NAN), (1.0, 1.0));
                    let (l, r) = $gains(PanLaw::ConstantPower, <$t>::NAN);
                    assert!(l.is_nan() && r.is_nan());

                    let mut s = rest(0.0, 1.0, 0.0, 1.0, 1.0);
                    $set(&mut s.gain, 0.0, 4);
                    let (mut l, mut r): ([$t; 5], [$t; 2]) = ([1.0; 5], [1.0; 2]);
                    $process(&mut s, &mut l, &mut r);
                    assert_eq!(l, [0.75, 0.5, 1.0, 1.0, 1.0]);
                    assert_eq!(r, [0.75, 0.5]);
                    assert_eq!(s.gain.remaining, 2);
                    let before = s;
                    $process(&mut s, &mut [], &mut r);
                    $process(&mut s, &mut l, &mut []);
                    $process(&mut s, &mut [], &mut []);
                    assert_eq!(s, before);

                    let mut s = rest(0.0, <$t>::NAN, 0.0, 1.0, 1.0);
                    $process(&mut s, &mut l, &mut r);
                    assert!(l[0].is_nan() && r[0].is_nan());
                }
            }
        };
    }

    output_stage_tests!(
        f64_tests,
        f64,
        StateF64,
        OutputStateF64,
        set_target_f64,
        pan_gains_f64,
        blend_gains_f64,
        process_f64,
        libm::sin,
        2.5e-16,
        4e-16
    );
    output_stage_tests!(
        f32_tests,
        f32,
        StateF32,
        OutputStateF32,
        set_target_f32,
        pan_gains_f32,
        blend_gains_f32,
        process_f32,
        libm::sinf,
        1.2e-7,
        3e-7
    );
}
