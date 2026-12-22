//! Crossfade: a blend from one signal to another over a number of samples, by weighting the two
//! and adding them, `y = w_from·from + w_to·to`, with the weights moving from `(1, 0)` to
//! `(0, 1)`.
//!
//! The weights follow a fade position `f` from 0 (`from` alone) to 1 (`to` alone), on one of two
//! curves:
//!
//! ```text
//! linear:       w_from = 1 - f           w_to = f
//! equal power:  w_from = cos(f·π/2)      w_to = sin(f·π/2)
//! ```
//!
//! They are the curves of M. Fink, M. Holters and U. Zölzer, "Signal-Matched Power-Complementary
//! Cross-Fading and Dry-Wet Mixing", Proc. 19th Int. Conf. on Digital Audio Effects (DAFx-16),
//! Brno, 2016, pp. 109–112: the crossfade is eq. (1), the linear curve eq. (17) with `r = 1`, and
//! the equal-power curve eq. (16) with `r = 0`, where `r` is the correlation of the two signals
//! (1 for identical ones, 0 for uncorrelated ones). For two zero-mean signals of the same power, the
//! mix has `w_from² + 2·w_from·w_to·r + w_to²` times that power (eqs. (2)–(11); a standard result,
//! not proved in Lean). In exact arithmetic that factor is
//!
//! - 1 at every `f` for the linear curve with `r = 1` (`crossfade.linear_real_mixPower`) and for
//!   the equal-power curve with `r = 0` (`crossfade.equalPower_real_mixPower`);
//! - at the middle, `f = 1/2`: 1/2 (about -3 dB) for the linear curve with `r = 0`
//!   (`crossfade.linear_real_mixPower_mid`), and 2 (about +3 dB) for the equal-power curve with
//!   `r = 1` (`crossfade.equalPower_real_mixPower_mid`).
//!
//! So use the linear curve for signals that are nearly the same, such as one signal through two
//! similar filters, and the equal-power curve for unrelated ones. The paper's curves for other `r`
//! are not included.
//!
//! **What each function computes.** [`linear_step_f64`] returns `from` itself when `f == 0.0`,
//! `to` itself when `f == 1.0`, and otherwise `(1.0 - f) * from + f * to`, each operation rounded
//! in `f64` (`crossfade.linear_step_f64_eq`). [`equal_power_step_f64`] selects the ends the same
//! way, and otherwise computes `a = f * FRAC_PI_2` and returns `cos(a) * from + sin(a) * to`, with
//! libm's `cos` and `sin` (`crossfade.equal_power_step_f64_eq`). The block functions [`linear_f64`]
//! and [`equal_power_f64`] take `f` for each sample from a [`linear_smoother`] state: one
//! [`linear_smoother::step_f64`] and then one step of the curve, over the first
//! `min(from.len(), to.len())` samples, writing the mix into `to`. Samples of `to` past the
//! shorter length are left unchanged, and the fade does not advance for them
//! (`crossfade.linear_f64_spec`, `crossfade.equal_power_f64_spec`). The `f32` functions are the
//! same in `f32` (the `_f32` theorems).
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Crossfade/`), under the assumptions in
//! `proofs/README.md`, with `F`, `A`, `B` the values of `f`, `from`, `to`, `u = 2^-53` and
//! `η = 2^-1075` in `f64` (`u = 2^-24`, `η = 2^-150` in `f32`):
//!
//! - **Never panics**, for any arguments, state and slice lengths, given that libm's `cos` and
//!   `sin` never panic (the theorems above).
//! - **Exact ends.** At `f = 0.0` or `-0.0` the output is `from`, and at `f = 1.0` it is `to`,
//!   whatever the other input holds, infinity and NaN included; bit for bit, except that a NaN is
//!   only known to stay NaN (`crossfade.linMix_f64_zero`, `crossfade.linMix_f64_negZero`,
//!   `crossfade.linMix_f64_one` and the `eqpMix` ones).
//! - **A fade completes.** After `linear_smoother::set_target_f64(fade, 1.0, n)`, output sample
//!   `n - 1` (counting from 0) of the next block and every later one of it are `to`, in the same
//!   sense, and after `set_target_f64(fade, 0.0, n)` they are `from` (within the shorter of the
//!   two lengths)
//!   (`crossfade.set_target_linear_f64_lands`, `crossfade.set_target_equal_power_f64_lands`). The
//!   same holds across any number of blocks, until the next `set_target`, by applying
//!   `crossfade.linear_f64_lands` or `crossfade.equal_power_f64_lands` to each block in turn (no
//!   single theorem states it across blocks).
//! - **Blocks join.** Two blocks one after the other give the same outputs and end in the same fade
//!   state as one block of both, when the first block's two slices have the same length
//!   (`crossfade.linear_f64_append`, `crossfade.equal_power_f64_append`).
//! - **The linear weights sum to 1.** For a finite `f` with `1/2 <= F <= 1`, `1.0 - f` is computed
//!   with no rounding, so the two weights add to exactly 1; for `0 <= F < 1/2` they add to 1
//!   within `u/2` (`crossfade.linFrom_f64_exact`, `crossfade.linWeights_f64_sum`).
//! - **Error of the linear curve.** When `f`, `from` and `to` are finite, `0 <= F <= 1`, and `|A|`
//!   and `|B|` are at most `2^1020` (`2^124` in `f32`), the output is finite and within
//!   `4u·((1 - F)·|A| + F·|B|) + 4η` of `(1 - F)·A + F·B` (`crossfade.linMix_f64_error`), so
//!   when `from` and `to` are the same sample the output is within `4u·|A| + 4η` of it.
//!
//! No error bound is proved for the equal-power curve, nor that its computed weights' squares sum
//! to 1: both depend on the accuracy of libm's `cos` and `sin`. That a fade makes no audible click
//! is not proved.
//!
//! `f` is meant to be from 0 to 1 and is not clamped: outside that range the linear weights
//! extrapolate and the equal-power weights follow `cos` and `sin` (a property of the code, not
//! proved). On the linear curve a NaN `f` gives NaN, and for `0 < f < 1` an infinity or NaN in
//! either input makes the output infinite or NaN (follows from IEEE 754 rounding, not proved). On
//! the equal-power curve a NaN `f` gives NaN because libm's `cos` and `sin` of NaN are NaN (a
//! property of the code, not proved).
//!
//! **Switching between two filters.** Run both on copies of the input, in two buffers of your own,
//! and crossfade from the old one's output to the new one's:
//!
//! ```
//! use conjure_dsp_lib::{crossfade, linear_smoother, svf};
//!
//! let old = svf::CoeffsF32::low_pass(1_000.0, 48_000.0, 0.7071);
//! let new = svf::CoeffsF32::low_pass(4_000.0, 48_000.0, 0.7071);
//! let mut old_state = svf::StateF32::default();
//! let mut new_state = svf::StateF32::default();
//!
//! // Position 0: the old filter alone. Start a fade to the new one over 480 samples (10 ms).
//! let mut fade = linear_smoother::StateF32::default();
//! linear_smoother::set_target_f32(&mut fade, 1.0, 480);
//!
//! // For each block, until `fade.remaining` is 0; after that the old filter can stop.
//! let mut block = [0.0_f32; 64]; // your audio
//! let mut from = block; // the second buffer
//! svf::process_f32(&old, &mut old_state, &mut from);
//! svf::process_f32(&new, &mut new_state, &mut block);
//! crossfade::linear_f32(&mut fade, &from, &mut block); // the mix is in `block`
//! ```
//!
//! Call these through the module, as `crossfade::linear_f32`.

use crate::linear_smoother;

/// One sample of a linear crossfade, in `f64`: returns `from` when `f == 0.0`, `to` when
/// `f == 1.0`, and otherwise `(1.0 - f) * from + f * to` (`crossfade.linear_step_f64_eq`).
#[inline]
pub fn linear_step_f64(f: f64, from: f64, to: f64) -> f64 {
    if f == 0.0 {
        from
    } else if f == 1.0 {
        to
    } else {
        (1.0 - f) * from + f * to
    }
}

/// One sample of an equal-power crossfade, in `f64`: returns `from` when `f == 0.0`, `to` when
/// `f == 1.0`, and otherwise `cos(a) * from + sin(a) * to` with `a = f * FRAC_PI_2`
/// (`crossfade.equal_power_step_f64_eq`).
#[inline]
pub fn equal_power_step_f64(f: f64, from: f64, to: f64) -> f64 {
    if f == 0.0 {
        from
    } else if f == 1.0 {
        to
    } else {
        let a = f * core::f64::consts::FRAC_PI_2;
        let w_from = libm::cos(a);
        let w_to = libm::sin(a);
        w_from * from + w_to * to
    }
}

/// Crossfades a block on the linear curve, in `f64`, writing the mix into `to`: for each
/// `i < min(from.len(), to.len())`, in order, `f = linear_smoother::step_f64(fade)` and
/// `to[i] = linear_step_f64(f, from[i], to[i])`. Samples of `to` past the shorter length are left
/// unchanged, and the fade does not advance for them (`crossfade.linear_f64_spec`).
pub fn linear_f64(fade: &mut linear_smoother::StateF64, from: &[f64], to: &mut [f64]) {
    let n = if from.len() < to.len() {
        from.len()
    } else {
        to.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let f = linear_smoother::step_f64(fade);
        to[i] = linear_step_f64(f, from[i], to[i]);
        i += 1;
    }
}

/// Crossfades a block on the equal-power curve, in `f64`: the same as [`linear_f64`] with
/// [`equal_power_step_f64`] (`crossfade.equal_power_f64_spec`).
pub fn equal_power_f64(fade: &mut linear_smoother::StateF64, from: &[f64], to: &mut [f64]) {
    let n = if from.len() < to.len() {
        from.len()
    } else {
        to.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let f = linear_smoother::step_f64(fade);
        to[i] = equal_power_step_f64(f, from[i], to[i]);
        i += 1;
    }
}

/// One sample of a linear crossfade with a fused multiply-add, in `f64`: the ends as in
/// [`linear_step_f64`], and otherwise `f.mul_add(to, (1.0 - f) * from)`
/// (`crossfade.linear_step_fma_f64_eq`). It meets the error bound of [`linear_step_f64`], under the
/// same conditions (`crossfade.linMixFma_f64_error`).
#[cfg(feature = "std")]
#[inline]
pub fn linear_step_fma_f64(f: f64, from: f64, to: f64) -> f64 {
    if f == 0.0 {
        from
    } else if f == 1.0 {
        to
    } else {
        f.mul_add(to, (1.0 - f) * from)
    }
}

/// One sample of an equal-power crossfade with a fused multiply-add, in `f64`: the ends as in
/// [`equal_power_step_f64`], and otherwise `sin(a).mul_add(to, cos(a) * from)` with
/// `a = f * FRAC_PI_2` (`crossfade.equal_power_step_fma_f64_eq`).
#[cfg(feature = "std")]
#[inline]
pub fn equal_power_step_fma_f64(f: f64, from: f64, to: f64) -> f64 {
    if f == 0.0 {
        from
    } else if f == 1.0 {
        to
    } else {
        let a = f * core::f64::consts::FRAC_PI_2;
        let w_from = libm::cos(a);
        let w_to = libm::sin(a);
        w_to.mul_add(to, w_from * from)
    }
}

/// Crossfades a block on the linear curve with fused multiply-adds, in `f64`: the same as
/// [`linear_f64`] with [`linear_step_fma_f64`] (`crossfade.linear_fma_f64_spec`).
#[cfg(feature = "std")]
pub fn linear_fma_f64(fade: &mut linear_smoother::StateF64, from: &[f64], to: &mut [f64]) {
    let n = if from.len() < to.len() {
        from.len()
    } else {
        to.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let f = linear_smoother::step_f64(fade);
        to[i] = linear_step_fma_f64(f, from[i], to[i]);
        i += 1;
    }
}

/// Crossfades a block on the equal-power curve with fused multiply-adds, in `f64`: the same as
/// [`linear_f64`] with [`equal_power_step_fma_f64`] (`crossfade.equal_power_fma_f64_spec`).
#[cfg(feature = "std")]
pub fn equal_power_fma_f64(fade: &mut linear_smoother::StateF64, from: &[f64], to: &mut [f64]) {
    let n = if from.len() < to.len() {
        from.len()
    } else {
        to.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let f = linear_smoother::step_f64(fade);
        to[i] = equal_power_step_fma_f64(f, from[i], to[i]);
        i += 1;
    }
}

/// One sample of a linear crossfade, in `f32`: returns `from` when `f == 0.0`, `to` when
/// `f == 1.0`, and otherwise `(1.0 - f) * from + f * to` (`crossfade.linear_step_f32_eq`).
#[inline]
pub fn linear_step_f32(f: f32, from: f32, to: f32) -> f32 {
    if f == 0.0 {
        from
    } else if f == 1.0 {
        to
    } else {
        (1.0 - f) * from + f * to
    }
}

/// One sample of an equal-power crossfade, in `f32`: returns `from` when `f == 0.0`, `to` when
/// `f == 1.0`, and otherwise `cos(a) * from + sin(a) * to` with `a = f * FRAC_PI_2`
/// (`crossfade.equal_power_step_f32_eq`).
#[inline]
pub fn equal_power_step_f32(f: f32, from: f32, to: f32) -> f32 {
    if f == 0.0 {
        from
    } else if f == 1.0 {
        to
    } else {
        let a = f * core::f32::consts::FRAC_PI_2;
        let w_from = libm::cosf(a);
        let w_to = libm::sinf(a);
        w_from * from + w_to * to
    }
}

/// Crossfades a block on the linear curve, in `f32`, writing the mix into `to`: for each
/// `i < min(from.len(), to.len())`, in order, `f = linear_smoother::step_f32(fade)` and
/// `to[i] = linear_step_f32(f, from[i], to[i])`. Samples of `to` past the shorter length are left
/// unchanged, and the fade does not advance for them (`crossfade.linear_f32_spec`).
pub fn linear_f32(fade: &mut linear_smoother::StateF32, from: &[f32], to: &mut [f32]) {
    let n = if from.len() < to.len() {
        from.len()
    } else {
        to.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let f = linear_smoother::step_f32(fade);
        to[i] = linear_step_f32(f, from[i], to[i]);
        i += 1;
    }
}

/// Crossfades a block on the equal-power curve, in `f32`: the same as [`linear_f32`] with
/// [`equal_power_step_f32`] (`crossfade.equal_power_f32_spec`).
pub fn equal_power_f32(fade: &mut linear_smoother::StateF32, from: &[f32], to: &mut [f32]) {
    let n = if from.len() < to.len() {
        from.len()
    } else {
        to.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let f = linear_smoother::step_f32(fade);
        to[i] = equal_power_step_f32(f, from[i], to[i]);
        i += 1;
    }
}

/// One sample of a linear crossfade with a fused multiply-add, in `f32`: the ends as in
/// [`linear_step_f32`], and otherwise `f.mul_add(to, (1.0 - f) * from)`
/// (`crossfade.linear_step_fma_f32_eq`). It meets the error bound of [`linear_step_f32`], under the
/// same conditions (`crossfade.linMixFma_f32_error`).
#[cfg(feature = "std")]
#[inline]
pub fn linear_step_fma_f32(f: f32, from: f32, to: f32) -> f32 {
    if f == 0.0 {
        from
    } else if f == 1.0 {
        to
    } else {
        f.mul_add(to, (1.0 - f) * from)
    }
}

/// One sample of an equal-power crossfade with a fused multiply-add, in `f32`: the ends as in
/// [`equal_power_step_f32`], and otherwise `sin(a).mul_add(to, cos(a) * from)` with
/// `a = f * FRAC_PI_2` (`crossfade.equal_power_step_fma_f32_eq`).
#[cfg(feature = "std")]
#[inline]
pub fn equal_power_step_fma_f32(f: f32, from: f32, to: f32) -> f32 {
    if f == 0.0 {
        from
    } else if f == 1.0 {
        to
    } else {
        let a = f * core::f32::consts::FRAC_PI_2;
        let w_from = libm::cosf(a);
        let w_to = libm::sinf(a);
        w_to.mul_add(to, w_from * from)
    }
}

/// Crossfades a block on the linear curve with fused multiply-adds, in `f32`: the same as
/// [`linear_f32`] with [`linear_step_fma_f32`] (`crossfade.linear_fma_f32_spec`).
#[cfg(feature = "std")]
pub fn linear_fma_f32(fade: &mut linear_smoother::StateF32, from: &[f32], to: &mut [f32]) {
    let n = if from.len() < to.len() {
        from.len()
    } else {
        to.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let f = linear_smoother::step_f32(fade);
        to[i] = linear_step_fma_f32(f, from[i], to[i]);
        i += 1;
    }
}

/// Crossfades a block on the equal-power curve with fused multiply-adds, in `f32`: the same as
/// [`linear_f32`] with [`equal_power_step_fma_f32`] (`crossfade.equal_power_fma_f32_spec`).
#[cfg(feature = "std")]
pub fn equal_power_fma_f32(fade: &mut linear_smoother::StateF32, from: &[f32], to: &mut [f32]) {
    let n = if from.len() < to.len() {
        from.len()
    } else {
        to.len()
    };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let f = linear_smoother::step_f32(fade);
        to[i] = equal_power_step_fma_f32(f, from[i], to[i]);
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

        /// Close to uniform in `[0, 1)`.
        fn unit(&mut self) -> f64 {
            (self.next() >> 11) as f64 / (1u64 << 53) as f64
        }

        /// Close to uniform in `[-1, 1)`.
        fn noise(&mut self) -> f64 {
            2.0 * self.unit() - 1.0
        }
    }

    /// The same tests for both precisions and for the unfused and fused functions. `$u` is the
    /// unit roundoff's exponent and `$tol` the tolerance on levels that are constant in exact
    /// arithmetic.
    macro_rules! crossfade_tests {
        ($name:ident, $t:ty, $state:ident, $set:ident, $process:ident,
         $lin_step:ident, $eqp_step:ident, $lin:ident, $eqp:ident, $u:expr, $tol:expr) => {
            mod $name {
                use super::*;
                use linear_smoother::{$process, $set, $state};

                type Step = fn($t, $t, $t) -> $t;
                type Block = fn(&mut $state, &[$t], &mut [$t]);
                const CURVES: [(Step, Block); 2] = [($lin_step, $lin), ($eqp_step, $eqp)];

                const AWKWARD: [$t; 9] = [
                    0.0,
                    -0.0,
                    0.1,
                    -1.0e30,
                    <$t>::MAX,
                    <$t>::from_bits(1),
                    <$t>::INFINITY,
                    <$t>::NEG_INFINITY,
                    <$t>::NAN,
                ];

                fn same(a: $t, b: $t) -> bool {
                    a.to_bits() == b.to_bits() || (a.is_nan() && b.is_nan())
                }

                #[test]
                fn ends_are_selected_whatever_the_other_signal_holds() {
                    for (step, _) in CURVES {
                        for x in AWKWARD {
                            for y in AWKWARD {
                                assert!(same(step(0.0, x, y), x), "{x} {y}");
                                assert!(same(step(-0.0, x, y), x), "{x} {y}");
                                assert!(same(step(1.0, x, y), y), "{x} {y}");
                            }
                        }
                    }
                }

                #[test]
                fn silent_nan_and_infinity_do_not_leak_from_blocks() {
                    let good: [$t; 4] = [0.5, -0.0, 0.0, -0.25];
                    let bad: [$t; 4] = [<$t>::NAN, <$t>::INFINITY, <$t>::NEG_INFINITY, <$t>::NAN];
                    for (_, block) in CURVES {
                        let mut fade = $state::default();
                        let mut to = bad;
                        block(&mut fade, &good, &mut to);
                        assert_eq!(to.map(<$t>::to_bits), good.map(<$t>::to_bits));

                        $set(&mut fade, 1.0, 0);
                        let mut to = good;
                        block(&mut fade, &bad, &mut to);
                        assert_eq!(to.map(<$t>::to_bits), good.map(<$t>::to_bits));
                    }
                }

                #[test]
                fn a_nan_position_gives_nan() {
                    for (step, _) in CURVES {
                        assert!(step(<$t>::NAN, 0.5, 0.25).is_nan());
                    }
                }

                #[test]
                fn a_fade_lands_on_the_new_signal_and_back() {
                    let mut rng = Rng(5);
                    let from: [$t; 64] = core::array::from_fn(|_| rng.noise() as $t);
                    let to: [$t; 64] = core::array::from_fn(|_| rng.noise() as $t);
                    for (_, block) in CURVES {
                        for n in [0usize, 1, 2, 7, 49, 64] {
                            let mut fade = $state::default();
                            $set(&mut fade, 1.0, n);
                            let mut out = to;
                            block(&mut fade, &from, &mut out);
                            let first = n.saturating_sub(1);
                            for i in first..64 {
                                assert_eq!(out[i].to_bits(), to[i].to_bits(), "{n} {i}");
                            }
                            // Before that, both signals count.
                            for i in 0..first {
                                assert_ne!(out[i], to[i], "{n} {i}");
                            }

                            $set(&mut fade, 0.0, n);
                            let mut out = to;
                            block(&mut fade, &from, &mut out);
                            for i in first..64 {
                                assert_eq!(out[i].to_bits(), from[i].to_bits(), "{n} {i}");
                            }
                        }
                    }
                }

                #[test]
                fn blocks_match_the_steps_and_any_split_gives_the_same_output() {
                    let mut rng = Rng(11);
                    let from: [$t; 50] = core::array::from_fn(|_| rng.noise() as $t);
                    let to: [$t; 50] = core::array::from_fn(|_| rng.noise() as $t);
                    for (step, block) in CURVES {
                        let mut start = $state::default();
                        $set(&mut start, 1.0, 37);

                        let mut s = start;
                        let mut whole = to;
                        block(&mut s, &from, &mut whole);

                        let mut positions: [$t; 50] = [0.0; 50];
                        let mut p = start;
                        $process(&mut p, &mut positions);
                        for i in 0..50 {
                            let y = step(positions[i], from[i], to[i]);
                            assert_eq!(whole[i].to_bits(), y.to_bits());
                        }
                        assert_eq!(s, p);

                        for size in [1usize, 3, 16, 49] {
                            let mut s2 = start;
                            let mut split = to;
                            for (f, t) in from.chunks(size).zip(split.chunks_mut(size)) {
                                block(&mut s2, f, t);
                            }
                            assert_eq!(whole, split);
                            assert_eq!(s, s2);
                        }
                    }
                }

                #[test]
                fn mismatched_and_empty_slices_do_not_panic() {
                    for (_, block) in CURVES {
                        let mut start = $state::default();
                        $set(&mut start, 1.0, 4);

                        let mut fade = start;
                        let mut to: [$t; 3] = [1.0, 2.0, 3.0];
                        block(&mut fade, &[], &mut to);
                        assert_eq!((to, fade), ([1.0, 2.0, 3.0], start));
                        block(&mut fade, &[1.0, 2.0], &mut []);
                        assert_eq!(fade, start);

                        // Only the shared length is written and counted.
                        block(&mut fade, &[0.0, 0.0], &mut to);
                        assert_eq!(to[2], 3.0);
                        assert_ne!(to[1], 2.0);
                        assert_eq!(fade.remaining, 2);
                        let mut one: [$t; 1] = [1.0];
                        block(&mut fade, &[0.0, 0.0, 0.0], &mut one);
                        assert_eq!(fade.remaining, 1);
                    }
                }

                #[test]
                fn equal_power_weights_are_cos_and_sin() {
                    // cos(π/8) and sin(π/8).
                    let (cos, sin): (f64, f64) = (0.9238795325112867, 0.3826834323650898);
                    assert!(($eqp_step(0.25, 1.0, 0.0) - cos as $t).abs() <= $tol);
                    assert!(($eqp_step(0.25, 0.0, 1.0) - sin as $t).abs() <= $tol);
                }

                #[test]
                fn linear_weights_sum_to_one() {
                    let mut rng = Rng(3);
                    for _ in 0..100_000 {
                        // Sums of f32 weights are exact in f64. For the f64 ones the exact sum
                        // is within 2^-54 of 1, and rounds to 1.
                        let f = rng.unit() as $t;
                        let (w_from, w_to) = ($lin_step(f, 1.0, 0.0), $lin_step(f, 0.0, 1.0));
                        assert_eq!(w_to, f);
                        let (w_from, w_to) = (w_from as f64, w_to as f64);
                        if f >= 0.5 {
                            assert_eq!(1.0 - w_from, w_to);
                        } else {
                            assert!((w_from + w_to - 1.0).abs() <= 2f64.powi($u - 1));
                        }
                    }
                }

                #[test]
                fn linear_error_is_within_the_proved_bound() {
                    // Measured, not proved: the bound is the one proved in Lean, checked on
                    // random inputs in f64 arithmetic, whose own error the extra 4·2^-53 covers.
                    let k = 4.0 * 2f64.powi($u) + 4.0 * 2f64.powi(-53);
                    let mut rng = Rng(9);
                    for _ in 0..100_000 {
                        let f = rng.unit() as $t;
                        let x = rng.noise() as $t;
                        let y = rng.noise() as $t;
                        let (ff, a, b) = (f as f64, x as f64, y as f64);
                        let exact = (1.0 - ff) * a + ff * b;
                        let bound = k * ((1.0 - ff) * a.abs() + ff * b.abs());
                        assert!((($lin_step(f, x, y) as f64) - exact).abs() <= bound);
                    }
                }

                #[test]
                fn identical_sines_keep_their_level_on_the_linear_curve() {
                    // Correlation 1: constant with the linear curve, up by √2 (about 3 dB) at
                    // the middle with equal power (both weights are cos(π/4)).
                    const N: usize = 4096;
                    let sine: [$t; N] = core::array::from_fn(|i| {
                        libm::sin(2.0 * core::f64::consts::PI * 5.0 * i as f64 / 64.0) as $t
                    });
                    let mut fade = $state::default();
                    $set(&mut fade, 1.0, N);
                    let mut out = sine;
                    $lin(&mut fade, &sine, &mut out);
                    for i in 0..N {
                        assert!((out[i] - sine[i]).abs() <= $tol);
                    }

                    let mut fade = $state::default();
                    $set(&mut fade, 1.0, N);
                    let mut out = sine;
                    $eqp(&mut fade, &sine, &mut out);
                    // Sample N/2 - 1 is at position 1/2.
                    let gain = out[N / 2 - 1] / sine[N / 2 - 1];
                    let sqrt2: $t = core::f64::consts::SQRT_2 as $t;
                    assert!((gain - sqrt2).abs() <= $tol);
                    let db = 20.0 * libm::log10(gain as f64);
                    assert!((db - 3.01).abs() < 0.01, "{db}");
                }

                #[test]
                fn unrelated_noise_keeps_its_power_on_the_equal_power_curve() {
                    // Correlation near 0 (measured, not proved): over windows of a sixteenth of
                    // the fade, the power stays within 0.3 dB with equal power and dips by about
                    // 3 dB at the middle with the linear curve.
                    const N: usize = 1 << 18;
                    const WINDOW: usize = N / 16;
                    let middle = |block: Block| {
                        let mut rng_a = Rng(0x9E37_79B9_7F4A_7C15);
                        let mut rng_b = Rng(0x0123_4567_89AB_CDEF);
                        let mut fade = $state::default();
                        $set(&mut fade, 1.0, N);
                        let mut worst: f64 = 0.0;
                        let mut lowest: f64 = 0.0;
                        for _ in 0..16 {
                            let mut sum = 0.0;
                            for _ in 0..WINDOW / 64 {
                                let from: [$t; 64] = core::array::from_fn(|_| rng_a.noise() as $t);
                                let mut to: [$t; 64] =
                                    core::array::from_fn(|_| rng_b.noise() as $t);
                                block(&mut fade, &from, &mut to);
                                sum += to.iter().map(|y| (*y as f64) * (*y as f64)).sum::<f64>();
                            }
                            // Uniform noise in [-1, 1) has mean square 1/3.
                            let db = 10.0 * libm::log10(3.0 * sum / WINDOW as f64);
                            assert!(db.is_finite());
                            worst = worst.max(db.abs());
                            lowest = lowest.min(db);
                        }
                        (worst, lowest)
                    };
                    let (worst, _) = middle($eqp);
                    assert!(worst < 0.3, "{worst}");
                    let (_, lowest) = middle($lin);
                    assert!((lowest + 3.0).abs() < 0.3, "{lowest}");
                }
            }
        };
    }

    crossfade_tests!(
        f64_tests,
        f64,
        StateF64,
        set_target_f64,
        process_f64,
        linear_step_f64,
        equal_power_step_f64,
        linear_f64,
        equal_power_f64,
        -53,
        1e-15
    );
    crossfade_tests!(
        f32_tests,
        f32,
        StateF32,
        set_target_f32,
        process_f32,
        linear_step_f32,
        equal_power_step_f32,
        linear_f32,
        equal_power_f32,
        -24,
        3e-7
    );
    #[cfg(feature = "std")]
    crossfade_tests!(
        f64_fma_tests,
        f64,
        StateF64,
        set_target_f64,
        process_f64,
        linear_step_fma_f64,
        equal_power_step_fma_f64,
        linear_fma_f64,
        equal_power_fma_f64,
        -53,
        1e-15
    );
    #[cfg(feature = "std")]
    crossfade_tests!(
        f32_fma_tests,
        f32,
        StateF32,
        set_target_f32,
        process_f32,
        linear_step_fma_f32,
        equal_power_step_fma_f32,
        linear_fma_f32,
        equal_power_fma_f32,
        -24,
        3e-7
    );
}
