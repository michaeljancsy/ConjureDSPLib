//! The state-variable filter ([`svf`]) with a cutoff, `Q` and gain that glide to new values, its
//! coefficients recomputed from the gliding values every `control_period` samples.
//!
//! The state ([`SmoothedSvfF64`], [`SmoothedSvfF32`]) holds one [`linear_smoother`] state for each
//! of `cutoff_hz`, `q` and `gain_db`, the filter's shape, its current coefficients, its [`svf`]
//! state, and a countdown to the next redesign. The caller starts a glide with
//! `linear_smoother::set_target_*`, for example over the number of samples [`ramp_steps_f64`]
//! gives, and runs blocks with [`process_f64`]:
//!
//! ```
//! use conjure_dsp_lib::{linear_smoother, svf, svf_smoothed};
//!
//! let at = |value| linear_smoother::StateF64 { value, step: 0.0, remaining: 0, target: value };
//! let mut f = svf_smoothed::SmoothedSvfF64 {
//!     shape: svf::Shape::LowPass,
//!     cutoff_hz: at(200.0),
//!     q: at(0.7071),
//!     gain_db: at(0.0),
//!     coeffs: svf::CoeffsF64::low_pass(200.0, 48_000.0, 0.7071),
//!     filter: svf::StateF64::default(),
//!     countdown: 0, // redesign at the first sample
//! };
//! // Glide to 4 kHz, at 1 sample per hertz and over at most 4800 samples (0.1 s).
//! let steps = svf_smoothed::ramp_steps_f64(f.cutoff_hz.value, 4_000.0, 1.0, 4_800);
//! linear_smoother::set_target_f64(&mut f.cutoff_hz, 4_000.0, steps);
//! let mut block = [0.0_f64; 64]; // your audio
//! svf_smoothed::process_f64(48_000.0, 32, &mut f, &mut block); // filters in place
//! ```
//!
//! **What each sample does**, in order:
//!
//! 1. Step the smoothers of `cutoff_hz`, `q` and `gain_db` once each, in that order
//!    (`linear_smoother::step_*`).
//! 2. If `countdown` is 0, set `coeffs` to `svf::CoeffsF64::design(shape, cutoff_hz,
//!    sample_rate_hz, q, gain_db)` (or the `f32` one) of the three values just returned, and
//!    `countdown` to `control_period`, or to 1 if that is 0.
//! 3. Take one off `countdown`.
//! 4. Filter the sample with `coeffs` (`svf::step_*`).
//!
//! The countdown is part of the state, so where the redesigns fall does not depend on how the
//! signal is cut into blocks (`svf_smoothed.process_f64_append`). A new `control_period` takes
//! effect at the next redesign (`svf_smoothed.process_f64_eq_svf`).
//!
//! Proved in Lean (`proofs/ConjureDSPLib/SvfSmoothed/`), under the assumptions in
//! `proofs/README.md`, for any state, sample rate and `control_period`; each `_f64` theorem has an
//! `_f32` one. `P` is `control_period`, or 1 if that is 0.
//!
//! - **Never panics**, and computes exactly the four steps above for each sample in turn
//!   (`svf_smoothed.process_f64_spec`), assuming libm's `tan`, `pow` and `sqrt` never panic.
//! - **Blocks join.** Two blocks in turn give the outputs and the final state of one block of
//!   both, with the same sample rate and `control_period` (`svf_smoothed.process_f64_append`).
//! - **When redesigns happen.** With `c` the starting `countdown`, sample `n` (counted from 0) is a
//!   redesign (it finds the countdown at 0) exactly when `n >= c` and `n - c` is a multiple of `P`
//!   (`svf_smoothed.redesignsAt_f64_iff`). At every other sample the coefficients are those of the
//!   sample before, or at sample 0 the starting `coeffs`
//!   (`svf_smoothed.coeffsAt_f64_eq_of_not_redesign`).
//! - **The plain filter in between.** On a block of at most `countdown` samples, `process_f64`
//!   gives the outputs and the filter state of `svf::process_f64` with the coefficients `coeffs`
//!   (`svf_smoothed.process_f64_eq_svf`). With `countdown = 0`, on a block of 1 to `P` samples, it
//!   gives those with the coefficients designed at its first sample
//!   (`svf_smoothed.process_f64_eq_svf_of_redesign`). So the error bounds of [`svf`], under their
//!   conditions, apply to each such run by itself.
//! - **Lands exactly.** Suppose each smoother with `remaining = 0` at the start has `value` equal
//!   to `target` bit for bit (so not `-0.0` for `0.0`), as `linear_smoother::set_target_f64` leaves
//!   it (`linear_smoother.set_target_f64_headingTo`), and sample `n` is a redesign with every
//!   starting `remaining <= n + 1`. Then from sample `n` on the coefficients are those of
//!   `design(shape, targets...)`, bit for bit (a NaN is only known to stay NaN)
//!   (`svf_smoothed.coeffsAt_f64_landed`).
//! - **No growth without input, in exact arithmetic.** For the [`svf`] step on real numbers, with
//!   zero input, `s1² + s2²` of the filter's state never grows from one sample to the next, however
//!   the coefficients change, when at every sample `g >= 0`, `k >= 0` and `d = 1/(1 + g·(g + k))`
//!   exactly (`svf.svfStep_real_sumSq`, `svf.df1RunVarying_svfStep_real_sumSq_le`). Nothing is
//!   proved about this for the rounded code.
//!
//! Not proved:
//!
//! - An error bound across runs with different coefficients.
//! - That the filter's state dies away once the input stops while its coefficients change, which
//!   holds in exact arithmetic when `g` and `k` each stay between two fixed positive bounds (a
//!   standard result, not proved in Lean: A. Wishnick, "Time-Varying Filters for Musical
//!   Applications", DAFx-14, 2014, section 5).
//! - That a glide avoids clicks and zipper noise. For one sine (252 Hz, at 48 kHz) through a
//!   low-pass with `Q` 0.75 whose cutoff goes from 200 Hz to 4 kHz, the largest step between output
//!   samples is smaller with a glide of 4096 samples than with a jump, and the energy from 3 to 12
//!   kHz during that glide is smaller when redesigning every 32 samples than every 512 (measured,
//!   not proved).
//! - Anything about the frequency response while the coefficients change. For the exact designs of
//!   fixed settings, see [`svf`].
//!
//! Intended arguments: those of the `svf` design functions at every value the smoothers pass
//! through (`0 < cutoff_hz < sample_rate_hz / 2`, `q > 0`, a finite `gain_db`). Nothing is checked.
//!
//! With the `std` feature, `step_fma_f64` / `process_fma_f64` (and the `f32` ones) do the same
//! with `svf::step_fma_*` in step 4. The coefficients are the same, and the theorems above hold
//! with `svf::process_fma_*` (`svf_smoothed.process_fma_f64_spec` and the others).
//!
//! Call these through the module, as `svf_smoothed::process_f32`.

use crate::linear_smoother;
use crate::svf;

/// The state of one smoothed filter, in `f64`. For a filter at rest, give each smoother
/// `remaining: 0` and its `value` as its `target`; with `countdown: 0` the first sample recomputes
/// `coeffs`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SmoothedSvfF64 {
    /// The design function that computes the coefficients.
    pub shape: svf::Shape,
    /// The smoother of the cutoff, in hertz.
    pub cutoff_hz: linear_smoother::StateF64,
    /// The smoother of `Q`.
    pub q: linear_smoother::StateF64,
    /// The smoother of the gain in decibels, used by the bell and the shelves only.
    pub gain_db: linear_smoother::StateF64,
    /// The current coefficients.
    pub coeffs: svf::CoeffsF64,
    /// The state of the filter.
    pub filter: svf::StateF64,
    /// The number of samples to filter before the next redesign: with 0, the next sample
    /// recomputes `coeffs`.
    pub countdown: usize,
}

/// Steps 1 to 3 of the module documentation, in `f64`: everything but the filtering.
fn control_f64(sample_rate_hz: f64, control_period: usize, f: &mut SmoothedSvfF64) {
    let cutoff_hz = linear_smoother::step_f64(&mut f.cutoff_hz);
    let q = linear_smoother::step_f64(&mut f.q);
    let gain_db = linear_smoother::step_f64(&mut f.gain_db);
    if f.countdown == 0 {
        f.coeffs = svf::CoeffsF64::design(f.shape, cutoff_hz, sample_rate_hz, q, gain_db);
        f.countdown = if control_period == 0 {
            1
        } else {
            control_period
        };
    }
    f.countdown -= 1;
}

/// One sample of the filter, in `f64`: the four steps of the module documentation. Returns the
/// output and updates `f` (`svf_smoothed.step_f64_eq`).
#[inline]
pub fn step_f64(sample_rate_hz: f64, control_period: usize, f: &mut SmoothedSvfF64, x: f64) -> f64 {
    control_f64(sample_rate_hz, control_period, f);
    svf::step_f64(&f.coeffs, &mut f.filter, x)
}

/// Filters `buf` in place, in `f64`: [`step_f64`] for each sample in turn, carrying `f` from block
/// to block (`svf_smoothed.process_f64_spec`). An empty block leaves `f` unchanged.
pub fn process_f64(
    sample_rate_hz: f64,
    control_period: usize,
    f: &mut SmoothedSvfF64,
    buf: &mut [f64],
) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_f64(sample_rate_hz, control_period, f, buf[i]);
        i += 1;
    }
}

/// [`step_f64`] with `svf::step_fma_f64` in step 4. Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn step_fma_f64(
    sample_rate_hz: f64,
    control_period: usize,
    f: &mut SmoothedSvfF64,
    x: f64,
) -> f64 {
    control_f64(sample_rate_hz, control_period, f);
    svf::step_fma_f64(&f.coeffs, &mut f.filter, x)
}

/// [`process_f64`] with [`step_fma_f64`] for each sample. Needs the `std` feature. An empty block
/// leaves `f` unchanged (`svf_smoothed.process_fma_f64_spec`).
#[cfg(feature = "std")]
pub fn process_fma_f64(
    sample_rate_hz: f64,
    control_period: usize,
    f: &mut SmoothedSvfF64,
    buf: &mut [f64],
) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_fma_f64(sample_rate_hz, control_period, f, buf[i]);
        i += 1;
    }
}

/// The number of samples for a glide from `from` to `to`, in `f64`, in proportion to the size of
/// the jump, for `linear_smoother::set_target_f64`: `|to - from| * samples_per_unit` rounded up,
/// and at most `max_steps`.
///
/// Computed as `steps = (to - from).abs() * samples_per_unit`, then `max_steps` if `steps` is NaN,
/// and otherwise the smaller of `max_steps` and `libm::ceil(steps) as usize`, Rust's conversion,
/// which gives 0 for a negative number and saturates at `usize::MAX`
/// (`svf_smoothed.ramp_steps_f64_eq`). The result is at most `max_steps` for every argument
/// (`svf_smoothed.ramp_steps_f64_le`). A negative product, which needs a negative
/// `samples_per_unit`, gives 0 and an infinite one `max_steps` (worked out outside Lean, not
/// proved; checked by the tests).
///
/// Intended arguments: `samples_per_unit >= 0` and finite.
pub fn ramp_steps_f64(from: f64, to: f64, samples_per_unit: f64, max_steps: usize) -> usize {
    let steps = (to - from).abs() * samples_per_unit;
    if steps.is_nan() {
        return max_steps;
    }
    let n = libm::ceil(steps) as usize;
    if n > max_steps {
        max_steps
    } else {
        n
    }
}

/// The state of one smoothed filter, in `f32`. For a filter at rest, give each smoother
/// `remaining: 0` and its `value` as its `target`; with `countdown: 0` the first sample recomputes
/// `coeffs`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SmoothedSvfF32 {
    /// The design function that computes the coefficients.
    pub shape: svf::Shape,
    /// The smoother of the cutoff, in hertz.
    pub cutoff_hz: linear_smoother::StateF32,
    /// The smoother of `Q`.
    pub q: linear_smoother::StateF32,
    /// The smoother of the gain in decibels, used by the bell and the shelves only.
    pub gain_db: linear_smoother::StateF32,
    /// The current coefficients.
    pub coeffs: svf::CoeffsF32,
    /// The state of the filter.
    pub filter: svf::StateF32,
    /// The number of samples to filter before the next redesign: with 0, the next sample
    /// recomputes `coeffs`.
    pub countdown: usize,
}

/// Steps 1 to 3 of the module documentation, in `f32`: everything but the filtering.
fn control_f32(sample_rate_hz: f32, control_period: usize, f: &mut SmoothedSvfF32) {
    let cutoff_hz = linear_smoother::step_f32(&mut f.cutoff_hz);
    let q = linear_smoother::step_f32(&mut f.q);
    let gain_db = linear_smoother::step_f32(&mut f.gain_db);
    if f.countdown == 0 {
        f.coeffs = svf::CoeffsF32::design(f.shape, cutoff_hz, sample_rate_hz, q, gain_db);
        f.countdown = if control_period == 0 {
            1
        } else {
            control_period
        };
    }
    f.countdown -= 1;
}

/// One sample of the filter, in `f32`: the four steps of the module documentation. Returns the
/// output and updates `f` (`svf_smoothed.step_f32_eq`).
#[inline]
pub fn step_f32(sample_rate_hz: f32, control_period: usize, f: &mut SmoothedSvfF32, x: f32) -> f32 {
    control_f32(sample_rate_hz, control_period, f);
    svf::step_f32(&f.coeffs, &mut f.filter, x)
}

/// Filters `buf` in place, in `f32`: [`step_f32`] for each sample in turn, carrying `f` from block
/// to block (`svf_smoothed.process_f32_spec`). An empty block leaves `f` unchanged.
pub fn process_f32(
    sample_rate_hz: f32,
    control_period: usize,
    f: &mut SmoothedSvfF32,
    buf: &mut [f32],
) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_f32(sample_rate_hz, control_period, f, buf[i]);
        i += 1;
    }
}

/// [`step_f32`] with `svf::step_fma_f32` in step 4. Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn step_fma_f32(
    sample_rate_hz: f32,
    control_period: usize,
    f: &mut SmoothedSvfF32,
    x: f32,
) -> f32 {
    control_f32(sample_rate_hz, control_period, f);
    svf::step_fma_f32(&f.coeffs, &mut f.filter, x)
}

/// [`process_f32`] with [`step_fma_f32`] for each sample. Needs the `std` feature. An empty block
/// leaves `f` unchanged (`svf_smoothed.process_fma_f32_spec`).
#[cfg(feature = "std")]
pub fn process_fma_f32(
    sample_rate_hz: f32,
    control_period: usize,
    f: &mut SmoothedSvfF32,
    buf: &mut [f32],
) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_fma_f32(sample_rate_hz, control_period, f, buf[i]);
        i += 1;
    }
}

/// The number of samples for a glide from `from` to `to`, in `f32`, in proportion to the size of
/// the jump, for `linear_smoother::set_target_f32`: `|to - from| * samples_per_unit` rounded up,
/// and at most `max_steps`.
///
/// Computed as `steps = (to - from).abs() * samples_per_unit`, then `max_steps` if `steps` is NaN,
/// and otherwise the smaller of `max_steps` and `libm::ceilf(steps) as usize`, Rust's conversion,
/// which gives 0 for a negative number and saturates at `usize::MAX`
/// (`svf_smoothed.ramp_steps_f32_eq`). The result is at most `max_steps` for every argument
/// (`svf_smoothed.ramp_steps_f32_le`). A negative product, which needs a negative
/// `samples_per_unit`, gives 0 and an infinite one `max_steps` (worked out outside Lean, not
/// proved; checked by the tests).
///
/// Intended arguments: `samples_per_unit >= 0` and finite.
pub fn ramp_steps_f32(from: f32, to: f32, samples_per_unit: f32, max_steps: usize) -> usize {
    let steps = (to - from).abs() * samples_per_unit;
    if steps.is_nan() {
        return max_steps;
    }
    let n = libm::ceilf(steps) as usize;
    if n > max_steps {
        max_steps
    } else {
        n
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The same tests for both precisions.
    macro_rules! smoothed_tests {
        ($name:ident, $t:ty, $f:ident, $coeffs:ident, $state:ident, $set:ident, $ls_step:ident,
         $svf_process:path, $step:ident, $process:ident, $ramp:ident) => {
            mod $name {
                use super::*;

                const FS: $t = 48_000.0;

                fn at(value: $t) -> linear_smoother::$state {
                    linear_smoother::$state {
                        value,
                        step: 0.0,
                        remaining: 0,
                        target: value,
                    }
                }

                fn at_rest(shape: svf::Shape, cutoff_hz: $t, q: $t, gain_db: $t) -> $f {
                    $f {
                        shape,
                        cutoff_hz: at(cutoff_hz),
                        q: at(q),
                        gain_db: at(gain_db),
                        coeffs: svf::$coeffs::new(0.0, 1.0, 0.0, 0.0, 0.0),
                        filter: svf::$state::default(),
                        countdown: 0,
                    }
                }

                /// A bell with all three parameters gliding, for different numbers of samples.
                fn gliding() -> $f {
                    let mut f = at_rest(svf::Shape::Bell, 300.0, 0.7, -5.0);
                    linear_smoother::$set(&mut f.cutoff_hz, 5_000.0, 700);
                    linear_smoother::$set(&mut f.q, 3.3, 450);
                    linear_smoother::$set(&mut f.gain_db, 7.1, 901);
                    f
                }

                fn bits(c: &svf::$coeffs) -> [u64; 6] {
                    [c.g, c.k, c.d, c.m_hp, c.m_bp, c.m_lp].map(|v| v.to_bits() as u64)
                }

                /// 2144 varied samples in [-0.5, 0.5).
                fn input() -> [$t; 2144] {
                    let mut x = [0.0; 2144];
                    for (n, x) in x.iter_mut().enumerate() {
                        *x = ((n * 37 % 101) as $t) / 101.0 - 0.5;
                    }
                    x
                }

                #[test]
                fn follows_the_documented_steps() {
                    for period in [0, 1, 7, 32] {
                        let mut f = gliding();
                        f.countdown = 5;
                        let mut buf = input();
                        $process(FS, period, &mut f, &mut buf);

                        let start = gliding();
                        let (mut fc, mut q, mut db) = (start.cutoff_hz, start.q, start.gain_db);
                        let (mut c, mut s) = (start.coeffs, start.filter);
                        let p = if period == 0 { 1 } else { period };
                        for (n, (y, x)) in buf.iter().zip(input()).enumerate() {
                            linear_smoother::$ls_step(&mut fc);
                            linear_smoother::$ls_step(&mut q);
                            linear_smoother::$ls_step(&mut db);
                            if n >= 5 && (n - 5) % p == 0 {
                                c = svf::$coeffs::bell(fc.value, FS, q.value, db.value);
                            }
                            let mut one = [x];
                            $svf_process(&c, &mut s, &mut one);
                            assert_eq!(y.to_bits(), one[0].to_bits(), "period {period}, {n}");
                        }
                        assert_eq!((f.cutoff_hz, f.q, f.gain_db), (fc, q, db));
                        assert_eq!((f.coeffs, f.filter), (c, s));
                    }
                }

                #[test]
                fn block_sizes_do_not_matter() {
                    let mut whole = input();
                    let mut f1 = gliding();
                    $process(FS, 32, &mut f1, &mut whole);
                    for size in [1, 7, 64, 1000] {
                        let mut split = input();
                        let mut f2 = gliding();
                        for block in split.chunks_mut(size) {
                            $process(FS, 32, &mut f2, block);
                        }
                        assert!(whole
                            .iter()
                            .zip(split)
                            .all(|(a, b)| a.to_bits() == b.to_bits()));
                        assert_eq!(f1, f2);
                    }
                }

                #[test]
                fn coefficients_land_on_the_targets_design() {
                    // The last smoother lands at sample 900; the redesigns are at multiples of 32,
                    // so the first one from then on is at sample 928.
                    let target = svf::$coeffs::bell(5_000.0, FS, 3.3, 7.1);
                    let mut f = gliding();
                    for (n, x) in input().iter().enumerate() {
                        $step(FS, 32, &mut f, *x);
                        assert_eq!(bits(&f.coeffs) == bits(&target), n >= 928, "{n}");
                    }
                }

                #[test]
                fn period_zero_is_period_one() {
                    let (mut a, mut b) = (input(), input());
                    let (mut f0, mut f1) = (gliding(), gliding());
                    $process(FS, 0, &mut f0, &mut a);
                    $process(FS, 1, &mut f1, &mut b);
                    assert_eq!(a, b);
                    assert_eq!(f0, f1);
                }

                #[test]
                fn empty_block_changes_nothing() {
                    let mut f = gliding();
                    $process(FS, 32, &mut f, &mut []);
                    assert_eq!(f, gliding());
                }

                #[test]
                fn ramp_steps_values() {
                    const MAX: usize = 48_000;
                    // 3800 Hz at half a sample per hertz; 2.5 rounds up, in either direction.
                    assert_eq!($ramp(200.0, 4_000.0, 0.5, MAX), 1_900);
                    assert_eq!($ramp(1.0, 2.25, 2.0, MAX), 3);
                    assert_eq!($ramp(2.25, 1.0, 2.0, MAX), 3);
                    assert_eq!($ramp(0.0, 1e-30, 1.0, MAX), 1);
                    assert_eq!($ramp(200.0, 4_000.0, 0.5, 1_900), 1_900);
                    assert_eq!($ramp(200.0, 4_000.0, 0.5, 1_899), 1_899);
                    // Nothing to do.
                    assert_eq!($ramp(3.0, 3.0, 10.0, MAX), 0);
                    assert_eq!($ramp(-0.0, 0.0, 10.0, MAX), 0);
                    assert_eq!($ramp(1.0, 2.0, 0.0, MAX), 0);
                    assert_eq!($ramp(1.0, 2.0, 5.0, 0), 0);
                    // Outside the intended arguments.
                    let (inf, nan) = (<$t>::INFINITY, <$t>::NAN);
                    assert_eq!($ramp(1.0, 2.0, -0.5, MAX), 0);
                    assert_eq!($ramp(1.0, 2.0, -5.0, MAX), 0);
                    assert_eq!($ramp(1.0, 2.0, -inf, MAX), 0);
                    assert_eq!($ramp(1.0, 2.0, inf, MAX), MAX);
                    assert_eq!($ramp(1.0, inf, 1.0, MAX), MAX);
                    assert_eq!($ramp(1.0, 2.0, inf, usize::MAX), usize::MAX);
                    for (a, b, s) in [
                        (nan, 1.0, 1.0),
                        (1.0, nan, 1.0),
                        (1.0, 2.0, nan),
                        (inf, inf, 1.0),
                        (1.0, 1.0, inf),
                        (0.0, <$t>::MAX, <$t>::MAX),
                        (<$t>::MIN, <$t>::MAX, 1.0),
                        (0.0, 1e30, 1.0),
                    ] {
                        assert_eq!($ramp(a, b, s, MAX), MAX, "{a} {b} {s}");
                    }
                }

                /// The sine's frequency: bin 43 of 8192 samples, 251.95 Hz.
                const BIN: usize = 43;

                /// A sine through a low-pass whose cutoff goes from 200 Hz to 4 kHz at sample
                /// 2048, over `steps` samples: the output, 8192 samples after the start-up.
                fn cutoff_jump(steps: usize, period: usize) -> [f64; 8192] {
                    let w = 2.0 * core::f64::consts::PI * BIN as f64 / 8192.0;
                    let mut f = at_rest(svf::Shape::LowPass, 200.0, 0.75, 0.0);
                    let mut out = [0.0; 8192];
                    for n in 0..2 * 8192 {
                        if n == 8192 + 2048 {
                            linear_smoother::$set(&mut f.cutoff_hz, 4_000.0, steps);
                        }
                        let x = libm::sin(w * n as f64) as $t;
                        let y = $step(FS, period, &mut f, x);
                        if n >= 8192 {
                            out[n - 8192] = y as f64;
                        }
                    }
                    out
                }

                /// The largest step between samples, all of which must be finite.
                fn largest_step(y: &[f64]) -> f64 {
                    // `max` would skip a NaN.
                    assert!(y.iter().all(|y| y.is_finite()));
                    y.windows(2)
                        .fold(0.0, |m, w| f64::max(m, (w[1] - w[0]).abs()))
                }

                /// The energy of the Hann-windowed output in every fourth bin from 512 (3 kHz) to
                /// 2048 (12 kHz).
                fn energy_away_from_the_sine(y: &[f64]) -> f64 {
                    let w = 2.0 * core::f64::consts::PI / 8192.0;
                    let mut energy = 0.0;
                    for k in (512..2048).step_by(4) {
                        let (mut re, mut im) = (0.0, 0.0);
                        for (n, y) in y.iter().enumerate() {
                            let v = y * (0.5 - 0.5 * libm::cos(w * n as f64));
                            let a = w * ((k * n) % 8192) as f64;
                            re += v * libm::cos(a);
                            im -= v * libm::sin(a);
                        }
                        energy += re * re + im * im;
                    }
                    energy
                }

                #[test]
                fn a_glide_has_smaller_steps_than_a_jump() {
                    let glide = largest_step(&cutoff_jump(4096, 32));
                    let jump = largest_step(&cutoff_jump(0, 32));
                    assert!(glide < 0.036, "{glide}");
                    assert!(jump > 0.036, "{jump}");
                }

                #[test]
                fn a_shorter_period_has_less_zipper_noise() {
                    let short = energy_away_from_the_sine(&cutoff_jump(4096, 32));
                    let long = energy_away_from_the_sine(&cutoff_jump(4096, 512));
                    assert!(10.0 * short < long, "{short} vs {long}");
                }
            }
        };
    }

    smoothed_tests!(
        f64_tests,
        f64,
        SmoothedSvfF64,
        CoeffsF64,
        StateF64,
        set_target_f64,
        step_f64,
        svf::process_f64,
        step_f64,
        process_f64,
        ramp_steps_f64
    );
    smoothed_tests!(
        f32_tests,
        f32,
        SmoothedSvfF32,
        CoeffsF32,
        StateF32,
        set_target_f32,
        step_f32,
        svf::process_f32,
        step_f32,
        process_f32,
        ramp_steps_f32
    );
    #[cfg(feature = "std")]
    smoothed_tests!(
        f64_fma_tests,
        f64,
        SmoothedSvfF64,
        CoeffsF64,
        StateF64,
        set_target_f64,
        step_f64,
        svf::process_fma_f64,
        step_fma_f64,
        process_fma_f64,
        ramp_steps_f64
    );
    #[cfg(feature = "std")]
    smoothed_tests!(
        f32_fma_tests,
        f32,
        SmoothedSvfF32,
        CoeffsF32,
        StateF32,
        set_target_f32,
        step_f32,
        svf::process_fma_f32,
        step_fma_f32,
        process_fma_f32,
        ramp_steps_f32
    );
}
