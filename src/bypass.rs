//! Bypass: switches a processor's output between its processed ("wet") signal and its unprocessed
//! ("dry") input, with a crossfade in place of an instant switch, and with the dry signal delayed
//! by the processor's latency so that the two line up in time.
//!
//! For each block, run your processing on a copy of the input, then call [`process_f64`] with the
//! input as `dry` and the processed signal as `wet`. Over the first `n = min(dry.len(), wet.len())`
//! samples it
//!
//! 1. delays `dry` in place by `latency` samples, with [`delay::process_f64`] on your `dry_buffer`
//!    and `state.dry_position`;
//! 2. for each sample, takes the fade position `f` from one [`linear_smoother::step_f64`] of
//!    `state.fade` (0 is processed, 1 is bypassed) and writes one step of the crossfade from `wet`
//!    to the delayed `dry` into `wet`: [`crossfade::linear_step_f64`] or
//!    [`crossfade::equal_power_step_f64`], as `state.curve` says.
//!
//! Samples past `n` are left unchanged in both slices, and neither the delay nor the fade advances
//! for them (`bypass.process_f64_spec`, `bypass.process_f64_delay`). [`set_bypassed_f64`] starts a
//! fade to 1 or to 0 with [`linear_smoother::set_target_f64`] (`bypass.set_bypassed_f64_spec`). The
//! `f32` functions are the same in `f32` (the `_f32` theorems).
//!
//! The mix is the dry/wet mix of M. Fink, M. Holters and U. Zölzer, "Signal-Matched
//! Power-Complementary Cross-Fading and Dry-Wet Mixing", Proc. 19th Int. Conf. on Digital Audio
//! Effects (DAFx-16), Brno, 2016, pp. 109–112, eq. (21), with the crossfade's weights. For
//! processing whose output is close to its delayed input, use [`Curve::Linear`]: for identical
//! signals, the equal-power curve raises the level by up to `√2` (about 3 dB) in the middle of a
//! fade (in exact arithmetic; at the middle this is `crossfade.equalPower_real_mixPower_mid`, and
//! that no other position gives more is worked out outside Lean, not proved).
//!
//! **Latency.** `latency` is the processor's delay in whole samples. Use a `dry_buffer` of at least
//! `latency + 1` samples, filled with zeros before the first block; a shorter one gives the longest
//! delay it can hold, `dry_buffer.len() - 1`, and an empty one gives no delay. Call `process` on
//! every block, bypassed or not, so that the delayed dry signal is ready at any toggle. A new
//! `latency` takes effect at once, with no smoothing, so change it only while fully processed, or
//! accept a jump.
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Bypass/`), under the assumptions in `proofs/README.md`,
//! with `d = min(latency, dry_buffer.len() - 1)` the delay used (0 for an empty buffer) and
//! `u = 2^-53`, `η = 2^-1075` in `f64` (`u = 2^-24`, `η = 2^-150` in `f32`):
//!
//! - **Never panics**, for any arguments, given that libm's `cos` and `sin` never panic
//!   (`bypass.process_f64_ok`, `bypass.set_bypassed_f64_spec`).
//! - **Fully bypassed is the delayed input.** Wherever `f` is exactly 1, the output is the input
//!   `d` samples earlier, whatever `wet` holds, infinity and NaN included; bit for bit, except that
//!   a NaN is only known to stay NaN. Wherever `f` is `0.0` or `-0.0`, the output is `wet`,
//!   whatever `dry` and the buffer hold, in the same sense (`bypass.process_f64_ends`; with no fade
//!   in progress, `bypass.process_f64_at_rest`).
//! - **A toggle completes.** After `set_bypassed_f64(state, true, fade_samples)`, output sample
//!   `fade_samples - 1` (counting from 0) of the next block and every later one of it, up to `n`,
//!   are the delayed input, and after `set_bypassed_f64(state, false, fade_samples)` they are `wet`
//!   (from sample 0 when `fade_samples` is 0; `bypass.set_bypassed_process_f64_lands`). The same
//!   holds across any number of blocks, until the next `set_bypassed`, by applying
//!   `bypass.process_f64_lands` to each block in turn (no single theorem states it across blocks).
//! - **No time shift.** Suppose `wet` is the input delayed by exactly `latency` samples, `latency <
//!   dry_buffer.len()`, the curve is linear, and the fade starts at rest at a finite position from
//!   0 to 1 (as the default state does) and moves only by `set_bypassed` with at most `2^53` fade
//!   samples (`2^24` in `f32`). Then both signals crossfaded are the same, and wherever that signal
//!   is finite, of value `A` with `|A|` at most `2^1020` (`2^124` in `f32`), the output is within
//!   `4u·|A| + 4η` of `A`, during a toggle as well (`bypass.process_f64_no_shift`, with
//!   `linear_smoother.unitFade_f64_of_rest`, `bypass.set_bypassed_f64_unitFade` and
//!   `bypass.process_f64_unitFade` for the condition on `f`).
//! - **Blocks join.** Two blocks one after the other, with the same `latency`, give the same
//!   outputs and end in the same state and buffer as one block of both, when the first block's two
//!   slices have the same length (`bypass.process_f64_append`).
//!
//! That a toggle makes no audible click is not proved, and nothing is claimed for a `latency` that
//! is not the processor's.
//!
//! ```
//! use conjure_dsp_lib::bypass;
//!
//! const LATENCY: usize = 32; // your processor's delay, in samples
//! let mut dry_buffer = [0.0_f32; LATENCY + 1]; // one per channel, like `state`
//! let mut state = bypass::BypassStateF32::default(); // processed, linear curve
//!
//! // When the user presses bypass: fade over 480 samples (10 ms at 48 kHz).
//! bypass::set_bypassed_f32(&mut state, true, 480);
//!
//! // For each block:
//! let mut dry = [0.0_f32; 64]; // your audio
//! let mut wet = dry; // a copy, which your processor then works on
//! bypass::process_f32(LATENCY, &mut state, &mut dry_buffer, &mut dry, &mut wet);
//! // The output is in `wet`.
//! ```
//!
//! Call these through the module, as `bypass::process_f32`.

use crate::{crossfade, delay, linear_smoother};

/// The curve of the fade between the processed and the delayed dry signal, at the fade position
/// `f` (see [`crossfade`]). `Curve::default()` is `Linear`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub enum Curve {
    /// Weights `1 - f` (processed) and `f` (dry), for processing whose output is close to its
    /// delayed input.
    #[default]
    Linear,
    /// Weights `cos(f·π/2)` (processed) and `sin(f·π/2)` (dry), for processing whose output is
    /// unrelated to its input.
    EqualPower,
}

/// The state of one bypass, in `f64`; each channel needs its own, and its own dry buffer.
/// `BypassStateF64::default()` is fully processed, on the linear curve.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct BypassStateF64 {
    /// The fade position, from 0 (processed) to 1 (bypassed), moved by `set_bypassed`.
    pub fade: linear_smoother::StateF64,
    /// The curve of the fade. Changing it during a fade takes effect at once.
    pub curve: Curve,
    /// The write position in the dry buffer.
    pub dry_position: usize,
}

/// The state of one bypass, in `f32`; each channel needs its own, and its own dry buffer.
/// `BypassStateF32::default()` is fully processed, on the linear curve.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct BypassStateF32 {
    /// The fade position, from 0 (processed) to 1 (bypassed), moved by `set_bypassed`.
    pub fade: linear_smoother::StateF32,
    /// The curve of the fade. Changing it during a fade takes effect at once.
    pub curve: Curve,
    /// The write position in the dry buffer.
    pub dry_position: usize,
}

/// Starts a fade, in `f64`, from the current position to 1 (`bypassed` true) or 0 (false) over
/// `fade_samples` samples: `linear_smoother::set_target_f64(&mut state.fade, target,
/// fade_samples)`, with `target` `1.0` or `0.0` (`bypass.set_bypassed_f64_spec`). With
/// `fade_samples = 0` the position jumps to the target at once. Call it once for each toggle, not
/// for each block: every call starts a fade of `fade_samples` samples anew.
pub fn set_bypassed_f64(state: &mut BypassStateF64, bypassed: bool, fade_samples: usize) {
    let target = if bypassed { 1.0 } else { 0.0 };
    linear_smoother::set_target_f64(&mut state.fade, target, fade_samples);
}

/// Processes a block, in `f64`: over the first `n = min(dry.len(), wet.len())` samples, delays
/// `dry` in place by `delay::process_f64(dry_buffer, &mut state.dry_position, latency, &mut
/// dry[..n])`; then, for each `i < n` in order, `f = linear_smoother::step_f64(&mut state.fade)`
/// and `wet[i]` is set to `crossfade::linear_step_f64(f, wet[i], dry[i])`, or to
/// `crossfade::equal_power_step_f64(f, wet[i], dry[i])` on the equal-power curve. The other samples
/// of both slices are left unchanged (`bypass.process_f64_spec`).
pub fn process_f64(
    latency: usize,
    state: &mut BypassStateF64,
    dry_buffer: &mut [f64],
    dry: &mut [f64],
    wet: &mut [f64],
) {
    let n = if dry.len() < wet.len() {
        dry.len()
    } else {
        wet.len()
    };
    delay::process_f64(dry_buffer, &mut state.dry_position, latency, &mut dry[..n]);
    match state.curve {
        Curve::Linear => mix_linear_f64(&mut state.fade, dry, wet),
        Curve::EqualPower => mix_equal_power_f64(&mut state.fade, dry, wet),
    }
}

/// Crossfades from `wet` to `dry` on the linear curve, writing the mix into `wet`.
fn mix_linear_f64(fade: &mut linear_smoother::StateF64, dry: &[f64], wet: &mut [f64]) {
    let n = if dry.len() < wet.len() {
        dry.len()
    } else {
        wet.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let f = linear_smoother::step_f64(fade);
        let d = dry[i];
        wet[i] = crossfade::linear_step_f64(f, wet[i], d);
        i += 1;
    }
}

/// Crossfades from `wet` to `dry` on the equal-power curve, writing the mix into `wet`.
fn mix_equal_power_f64(fade: &mut linear_smoother::StateF64, dry: &[f64], wet: &mut [f64]) {
    let n = if dry.len() < wet.len() {
        dry.len()
    } else {
        wet.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let f = linear_smoother::step_f64(fade);
        let d = dry[i];
        wet[i] = crossfade::equal_power_step_f64(f, wet[i], d);
        i += 1;
    }
}

/// Starts a fade, in `f32`: the same as [`set_bypassed_f64`] (`bypass.set_bypassed_f32_spec`).
pub fn set_bypassed_f32(state: &mut BypassStateF32, bypassed: bool, fade_samples: usize) {
    let target = if bypassed { 1.0 } else { 0.0 };
    linear_smoother::set_target_f32(&mut state.fade, target, fade_samples);
}

/// Processes a block, in `f32`: the same as [`process_f64`] (`bypass.process_f32_spec`).
pub fn process_f32(
    latency: usize,
    state: &mut BypassStateF32,
    dry_buffer: &mut [f32],
    dry: &mut [f32],
    wet: &mut [f32],
) {
    let n = if dry.len() < wet.len() {
        dry.len()
    } else {
        wet.len()
    };
    delay::process_f32(dry_buffer, &mut state.dry_position, latency, &mut dry[..n]);
    match state.curve {
        Curve::Linear => mix_linear_f32(&mut state.fade, dry, wet),
        Curve::EqualPower => mix_equal_power_f32(&mut state.fade, dry, wet),
    }
}

/// Crossfades from `wet` to `dry` on the linear curve, writing the mix into `wet`.
fn mix_linear_f32(fade: &mut linear_smoother::StateF32, dry: &[f32], wet: &mut [f32]) {
    let n = if dry.len() < wet.len() {
        dry.len()
    } else {
        wet.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let f = linear_smoother::step_f32(fade);
        let d = dry[i];
        wet[i] = crossfade::linear_step_f32(f, wet[i], d);
        i += 1;
    }
}

/// Crossfades from `wet` to `dry` on the equal-power curve, writing the mix into `wet`.
fn mix_equal_power_f32(fade: &mut linear_smoother::StateF32, dry: &[f32], wet: &mut [f32]) {
    let n = if dry.len() < wet.len() {
        dry.len()
    } else {
        wet.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let f = linear_smoother::step_f32(fade);
        let d = dry[i];
        wet[i] = crossfade::equal_power_step_f32(f, wet[i], d);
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
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }

        /// Close to uniform in `[-1, 1)`.
        fn noise(&mut self) -> f64 {
            2.0 * ((self.next() >> 11) as f64 / (1u64 << 53) as f64) - 1.0
        }
    }

    const CURVES: [Curve; 2] = [Curve::Linear, Curve::EqualPower];

    /// The same tests for both precisions. `$u` is the unit roundoff's exponent and `$tol` the
    /// tolerance on the equal-power curve's level.
    macro_rules! bypass_tests {
        ($name:ident, $t:ty, $state:ident, $set:ident, $process:ident, $delay:ident,
         $linear:ident, $equal_power:ident,
         $svf_coeffs:ident, $svf_state:ident, $svf_process:ident, $u:expr, $tol:expr) => {
            mod $name {
                use super::*;

                const LATENCY: usize = 5;
                const BUFFER: usize = LATENCY + 1;

                fn state(curve: Curve) -> $state {
                    $state {
                        curve,
                        ..$state::default()
                    }
                }

                fn noise<const N: usize>(seed: u64) -> [$t; N] {
                    let mut rng = Rng(seed);
                    core::array::from_fn(|_| rng.noise() as $t)
                }

                /// `x` delayed by `latency` samples, with silence before it.
                fn delayed<const N: usize>(x: &[$t; N], latency: usize) -> [$t; N] {
                    core::array::from_fn(|i| if i < latency { 0.0 } else { x[i - latency] })
                }

                fn bits<const N: usize>(x: [$t; N]) -> [u64; N] {
                    x.map(|v| v.to_bits() as u64)
                }

                #[test]
                fn a_pure_delay_keeps_the_delayed_input_through_a_toggle_at_any_sample() {
                    const N: usize = 96;
                    const FADE: usize = 24;
                    let x: [$t; N] = noise(7);
                    let a = delayed(&x, LATENCY);
                    for at in 0..N {
                        for to in [true, false] {
                            let mut s = state(Curve::Linear);
                            let mut buffer = [0.0; BUFFER];
                            $set(&mut s, !to, 0);
                            let (mut dry, mut wet) = (x, a);
                            let (d0, d1) = dry.split_at_mut(at);
                            let (w0, w1) = wet.split_at_mut(at);
                            $process(LATENCY, &mut s, &mut buffer, d0, w0);
                            $set(&mut s, to, FADE);
                            $process(LATENCY, &mut s, &mut buffer, d1, w1);
                            for i in 0..N {
                                if i < at || i + 1 >= at + FADE {
                                    assert_eq!(wet[i].to_bits(), a[i].to_bits(), "{at} {i}");
                                } else {
                                    let error = (wet[i] as f64 - a[i] as f64).abs();
                                    let bound = 4.0 * 2f64.powi($u) * (a[i] as f64).abs();
                                    assert!(error <= bound, "{at} {i}");
                                }
                            }
                        }
                    }
                }

                #[test]
                fn a_pure_delay_rises_by_up_to_root_two_on_the_equal_power_curve() {
                    const N: usize = 64;
                    let x: [$t; N] = [0.5; N];
                    let mut s = state(Curve::EqualPower);
                    $set(&mut s, true, N);
                    let (mut dry, mut wet) = (x, x);
                    $process(0, &mut s, &mut [0.0; 1], &mut dry, &mut wet);
                    // Sample N/2 - 1 is at position 1/2.
                    let root2 = core::f64::consts::SQRT_2 as $t;
                    assert!((wet[N / 2 - 1] / 0.5 - root2).abs() <= $tol);
                    for y in wet {
                        assert!(y / 0.5 <= root2 + $tol && y / 0.5 >= 1.0 - $tol);
                    }
                }

                #[test]
                fn a_wrong_latency_jumps_at_the_toggle() {
                    // Measured, not proved. The input climbs by 1 per sample.
                    const N: usize = 40;
                    const AT: usize = 20;
                    let x: [$t; N] = core::array::from_fn(|i| i as $t);
                    let largest_step = |latency: usize| {
                        let mut s = state(Curve::Linear);
                        let mut buffer = [0.0; BUFFER];
                        let (mut dry, mut wet) = (x, delayed(&x, LATENCY));
                        let (d0, d1) = dry.split_at_mut(AT);
                        let (w0, w1) = wet.split_at_mut(AT);
                        $process(latency, &mut s, &mut buffer, d0, w0);
                        $set(&mut s, true, 0);
                        $process(latency, &mut s, &mut buffer, d1, w1);
                        assert!(wet.iter().all(|y| y.is_finite()));
                        wet.windows(2)
                            .fold(0.0 as $t, |m, w| m.max((w[1] - w[0]).abs()))
                    };
                    assert_eq!(largest_step(LATENCY), 1.0);
                    assert_eq!(largest_step(LATENCY - 1), 2.0);
                }

                #[test]
                fn fully_bypassed_is_the_delayed_input_whatever_wet_holds() {
                    const N: usize = 32;
                    let x: [$t; N] = noise(9);
                    for curve in CURVES {
                        for bad in [<$t>::NAN, <$t>::INFINITY, <$t>::NEG_INFINITY] {
                            let mut s = state(curve);
                            $set(&mut s, true, 0);
                            let (mut dry, mut wet) = (x, [bad; N]);
                            $process(LATENCY, &mut s, &mut [0.0; BUFFER], &mut dry, &mut wet);
                            assert_eq!(bits(wet), bits(delayed(&x, LATENCY)));
                            assert_eq!(bits(dry), bits(delayed(&x, LATENCY)));
                        }
                    }
                }

                #[test]
                fn fully_processed_is_wet_whatever_dry_holds() {
                    const N: usize = 32;
                    let x: [$t; N] = noise(9);
                    for curve in CURVES {
                        for bad in [<$t>::NAN, <$t>::INFINITY, <$t>::NEG_INFINITY] {
                            let mut s = state(curve);
                            let (mut dry, mut wet) = ([bad; N], x);
                            $process(LATENCY, &mut s, &mut [0.0; BUFFER], &mut dry, &mut wet);
                            assert_eq!(bits(wet), bits(x));
                        }
                    }
                }

                #[test]
                fn a_toggle_completes_and_goes_back() {
                    const N: usize = 48;
                    let x: [$t; N] = noise(3);
                    let y: [$t; N] = noise(4);
                    for curve in CURVES {
                        for fade in [0usize, 1, 2, 7, 33, N] {
                            let first = fade.saturating_sub(1);
                            let mut s = state(curve);
                            let mut buffer = [0.0; BUFFER];
                            $set(&mut s, true, fade);
                            let (mut dry, mut wet) = (x, y);
                            $process(LATENCY, &mut s, &mut buffer, &mut dry, &mut wet);
                            let a = delayed(&x, LATENCY);
                            assert_eq!(wet[first..], a[first..]);
                            for i in 0..first {
                                assert_ne!(wet[i], a[i], "{fade} {i}");
                            }

                            $set(&mut s, false, fade);
                            let (mut dry, mut wet) = (x, y);
                            $process(LATENCY, &mut s, &mut buffer, &mut dry, &mut wet);
                            assert_eq!(wet[first..], y[first..]);
                        }
                    }
                }

                #[test]
                fn a_toggle_in_the_middle_of_a_fade_starts_from_the_current_position() {
                    // With 1 as `dry` and 0 as `wet`, the output is the fade position.
                    let mut s = state(Curve::Linear);
                    $set(&mut s, true, 40);
                    let (mut dry, mut wet) = ([1.0; 10], [0.0; 10]);
                    $process(0, &mut s, &mut [0.0; 1], &mut dry, &mut wet);
                    assert!((wet[9] - 0.25).abs() <= $tol);
                    $set(&mut s, false, 20);
                    let (mut dry, mut wet) = ([1.0; 20], [0.0; 20]);
                    $process(0, &mut s, &mut [0.0; 1], &mut dry, &mut wet);
                    for (i, y) in wet.iter().enumerate() {
                        let expected = 0.25 * (19 - i) as $t / 20.0;
                        assert!((y - expected).abs() <= $tol, "{i}");
                    }
                }

                #[test]
                fn a_fade_limits_the_jump_of_a_filtered_sine() {
                    // Measured, not proved: a 1 kHz sine at 48 kHz through a 500 Hz low-pass,
                    // bypassed at a peak of the dry sine. The sine alone moves by at most
                    // 2·sin(π/48) < 0.131 per sample, and the fade adds at most about 2/480.
                    const N: usize = 1200;
                    const AT: usize = 588;
                    let x: [$t; N] = core::array::from_fn(|i| {
                        libm::sin(core::f64::consts::PI * i as f64 / 24.0) as $t
                    });
                    let coeffs = crate::svf::$svf_coeffs::low_pass(500.0, 48_000.0, 0.7);
                    let mut filtered = x;
                    let mut filter = crate::svf::$svf_state::default();
                    crate::svf::$svf_process(&coeffs, &mut filter, &mut filtered);
                    let largest_step = |curve: Curve, fade: usize| {
                        let mut s = state(curve);
                        let (mut dry, mut wet) = (x, filtered);
                        let (d0, d1) = dry.split_at_mut(AT);
                        let (w0, w1) = wet.split_at_mut(AT);
                        $process(0, &mut s, &mut [0.0; 1], d0, w0);
                        $set(&mut s, true, fade);
                        $process(0, &mut s, &mut [0.0; 1], d1, w1);
                        assert!(wet.iter().all(|y| y.is_finite()));
                        wet.windows(2)
                            .fold(0.0 as $t, |m, w| m.max((w[1] - w[0]).abs()))
                    };
                    for curve in CURVES {
                        assert!(largest_step(curve, 480) < 0.14);
                        assert!(largest_step(curve, 0) > 0.5);
                    }
                }

                #[test]
                fn blocks_match_the_parts_and_any_split_gives_the_same_output() {
                    const N: usize = 50;
                    let x: [$t; N] = noise(11);
                    let y: [$t; N] = noise(12);
                    for curve in CURVES {
                        let mut start = state(curve);
                        start.dry_position = 3;
                        $set(&mut start, true, 37);
                        let start_buffer: [$t; BUFFER] = noise(13);

                        let (mut s, mut buffer) = (start, start_buffer);
                        let (mut dry, mut wet) = (x, y);
                        $process(LATENCY, &mut s, &mut buffer, &mut dry, &mut wet);

                        // `delay`, then `crossfade` from `wet` to the delayed dry signal.
                        let (mut p, mut b2, mut mix) = (3, start_buffer, x);
                        delay::$delay(&mut b2, &mut p, LATENCY, &mut mix);
                        assert_eq!(dry, mix);
                        let mut fade = start.fade;
                        match curve {
                            Curve::Linear => crossfade::$linear(&mut fade, &y, &mut mix),
                            Curve::EqualPower => crossfade::$equal_power(&mut fade, &y, &mut mix),
                        }
                        assert_eq!(bits(wet), bits(mix));
                        assert_eq!((s.fade, s.dry_position, buffer), (fade, p, b2));

                        for size in [1usize, 3, 16, 49] {
                            let (mut s2, mut b3) = (start, start_buffer);
                            let (mut dry2, mut wet2) = (x, y);
                            for (d, w) in dry2.chunks_mut(size).zip(wet2.chunks_mut(size)) {
                                $process(LATENCY, &mut s2, &mut b3, d, w);
                            }
                            assert_eq!((dry2, wet2, s2, b3), (dry, wet, s, buffer));
                        }
                    }
                }

                #[test]
                fn short_buffers_and_mismatched_lengths_do_not_panic() {
                    for curve in CURVES {
                        let mut s = state(curve);
                        $set(&mut s, true, 0);

                        // Only the shared length is delayed and mixed.
                        let mut buffer = [0.0; BUFFER];
                        let (mut dry, mut wet) = ([1.0, 2.0, 3.0], [9.0]);
                        $process(1, &mut s, &mut buffer, &mut dry, &mut wet);
                        assert_eq!((dry, wet), ([0.0, 2.0, 3.0], [0.0]));
                        assert_eq!(s.dry_position, 1);
                        let (mut dry, mut wet) = ([4.0], [7.0, 8.0, 9.0]);
                        $process(1, &mut s, &mut buffer, &mut dry, &mut wet);
                        assert_eq!((dry, wet), ([1.0], [1.0, 8.0, 9.0]));
                        $process(1, &mut s, &mut buffer, &mut [], &mut wet);
                        $process(1, &mut s, &mut buffer, &mut dry, &mut []);
                        assert_eq!((dry, wet), ([1.0], [1.0, 8.0, 9.0]));
                        assert_eq!(s.dry_position, 2);

                        // An empty buffer gives no delay; a short one its longest delay.
                        s.dry_position = 7;
                        let (mut dry, mut wet) = ([1.0, 2.0, 3.0], [0.0; 3]);
                        $process(2, &mut s, &mut [], &mut dry, &mut wet);
                        assert_eq!((wet, s.dry_position), ([1.0, 2.0, 3.0], 7));
                        let (mut dry, mut wet) = ([1.0, 2.0, 3.0], [0.0; 3]);
                        $process(usize::MAX, &mut s, &mut [0.0; 2], &mut dry, &mut wet);
                        assert_eq!(wet, [0.0, 1.0, 2.0]);
                    }
                }
            }
        };
    }

    bypass_tests!(
        f64_tests,
        f64,
        BypassStateF64,
        set_bypassed_f64,
        process_f64,
        process_f64,
        linear_f64,
        equal_power_f64,
        CoeffsF64,
        StateF64,
        process_f64,
        -53,
        1e-15
    );
    bypass_tests!(
        f32_tests,
        f32,
        BypassStateF32,
        set_bypassed_f32,
        process_f32,
        process_f32,
        linear_f32,
        equal_power_f32,
        CoeffsF32,
        StateF32,
        process_f32,
        -24,
        3e-7
    );
}
