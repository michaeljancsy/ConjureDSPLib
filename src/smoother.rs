//! One-pole smoother: `y[n] = y[n-1] + (1 - a) * (x[n] - y[n-1])`.
//!
//! Each step moves the state (the previous output `y[n-1]`, kept by the caller and carried from
//! block to block) the fraction `1 - a` of the way toward the input. `a` near 1 is a slow glide;
//! a common choice is `a = exp(-1 / (time_constant_seconds * sample_rate))` (computed by the
//! caller).
//!
//! **Settling.** In exact arithmetic, with `|a| < 1`, a steady input settles on itself, unlike
//! `one_pole::process_*`, which settles at `x / (1 - a)` (`smoother.tendsto_filt_real_replicate`,
//! `one_pole.tendsto_filt_real_replicate`).
//! In floating point the state comes to rest close to the input but not always exactly on it,
//! because with `a` near 1 the last steps round away (worked out outside Lean, not proved; only an
//! upper bound on how far off it can be is proved), so do not test `state == target`.
//!
//! How far off it can be is proved in Lean (`smoother.process_f64_settle_of_inputs`,
//! `smoother.process_f32_settle_of_inputs`), under the assumptions in `proofs/README.md`. Let
//! `c = 1.0 - a` as computed (exactly `1 - a` when `0.5 <= a <= 2`, `smoother.coeff_f64_exact`)
//! and `A = 1 - c`. If `a`, the starting state `start` and `x` are finite, `|a| <= 1`, `A` passes
//! the stability condition `|A| + errGrowth A u < 1` (in `proofs/README.md`), which implies
//! `|A| < 1`, and, for a bound `M >= |x|`, an explicit size condition on `M`, the start and `E`
//! (given in `proofs/README.md`) holds, then after `n` samples of `x` the state is within
//! `|A|^n * |start - x| + E` of `x`, where `E` is a rounding bound given there. For example, with
//! `a = 0.999`, `|x| <= 1` and `start = 0`, `E <= 1.12e-13`, and the stability and size conditions
//! hold (`smoother.table_row_le_of_le_0999_f64`, `smoother.sizeCondition_of_le_0999_f64`; this uses
//! the value `f64` stores for 0.999, worked out outside Lean, not proved).
//!
//! **`f32` audio.** The `f32` functions keep the state and the coefficient in `f64`, so the bound
//! on the state is the same, and round each output once to `f32`: under the conditions in
//! `proofs/README.md`, an output with the exact value `e` is within `E + 2^-24*(|e| + E) + 2^-150`
//! of it (`smoother.process_f32_block_error_of_inputs`). With `a = 0.999`, inputs at most 1 in size
//! and a start from 0, that is at most `5.97e-8` (`smoother.output_row_of_le_0999_f32`; the value
//! `f64` stores for 0.999 worked out outside Lean, not proved).
//!
//! **Stability.** In exact arithmetic it is stable for `|a| < 1`: with every input at most `M` in
//! size, every output is at most `|state| + |1 - a| * M / (1 - |a|)` in size, where `state` is the
//! starting state (`smoother.filt_real_abs_le_outBound`). For a steady target `X` from state `r`,
//! output `k` is `X + a^(k+1) * (r - X)` (`smoother.filt_real_replicate`). So, in exact
//! arithmetic, `0 <= a < 1` gives a glide with no overshoot: each output lies between `X` and `r`
//! and is no farther from `X` than the one before (`smoother.replicate_output_between`,
//! `smoother.replicate_output_closer`).
//! And `a < 0` makes it alternate around the target, unless the state is already on it:
//! consecutive outputs are on opposite sides of `X` (`smoother.replicate_output_alternates`).
//!
//! **Subnormals.** A state decaying toward 0 drifts into subnormal numbers, which are slow on
//! some processors (the drift worked out outside Lean, not proved; the slowness a hardware fact).
//! This module does nothing about that: flushing subnormals to zero is the caller's job (if the
//! caller turns on the processor's flush-to-zero mode, the error bounds are not proved for that
//! mode; see `proofs/README.md`).
//!
//! **Relation to the one-pole filter.** In exact arithmetic it is the same filter as
//! `one_pole::step_*` fed `(1 - a) * target` (`smoother.filt_real_eq_one_pole_filt_real`); in
//! floating point the results can differ (different operation order; worked out outside Lean,
//! not proved).
//!
//! **With the coefficient given directly.** `step_coeff_f64` and `process_coeff_*` take the
//! fraction `c` itself instead of `a`, and compute `state + c * (target - state)` with `c` as
//! given, so no `1 - a` is rounded inside (`smoother.step_coeff_f64_eq`,
//! `smoother.process_coeff_f64_spec`). With `c = 1.0 - a` they give exactly the results of
//! `step_f64` and `process_*` (`smoother.step_f64_eq_step_coeff`,
//! `smoother.process_f64_eq_process_coeff`). The whole-block error and settling bounds above hold
//! for `process_coeff_*` with `C` the value of the given `c` and `A = 1 - C`
//! (`smoother.process_coeff_f64_block_error`, `smoother.process_coeff_f64_block_error_of_inputs`,
//! `smoother.process_coeff_f64_settle_of_inputs`, and the `f32` versions of the last two).
//!
//! **Fused multiply-add.** With the `std` feature, `step_fma_f64`, `process_fma_*`,
//! `step_coeff_fma_f64` and `process_coeff_fma_*` compute the same with one fused multiply-add per
//! sample, `c.mul_add(x - state, state)` (`smoother.process_fma_f64_spec`,
//! `smoother.process_coeff_fma_f64_spec`), with the same whole-block error and settling bounds
//! (`smoother.process_fma_f64_block_error_of_inputs`, `smoother.process_fma_f64_settle_of_inputs`,
//! the `process_coeff_fma` ones and their `f32` versions).
//! Where the build cannot assume a fused multiply-add instruction, `mul_add` is expected to be a
//! call to the C library's `fma`, which can be much slower (expected, not measured).
//!
//! Call these through the module, as `smoother::process_f32` or `smoother::process_coeff_f64`.

/// One sample of the smoother, in `f64`: moves `state` (the previous output) the fraction
/// `1 - a` of the way toward `target`, returning `state + (1.0 - a) * (target - state)`, computed
/// in that order.
#[inline]
pub fn step_f64(a: f64, state: f64, target: f64) -> f64 {
    state + (1.0 - a) * (target - state)
}

/// Smooths `buf` in place, in `f64`, starting from `state` (the previous output) and leaving the
/// last output in `state`. Each sample is the target for that sample: with `c = 1.0 - a`
/// computed once per block, `y = state + c * (x - state)`. An empty block leaves `state`
/// unchanged (`smoother.process_f64_spec`).
pub fn process_f64(a: f64, state: &mut f64, buf: &mut [f64]) {
    let c = 1.0 - a;
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        let y = *state + c * (buf[i] - *state);
        buf[i] = y;
        *state = y;
        i += 1;
    }
}

/// Smooths the `f32` samples `buf` in place, with the state in `f64`: each sample is converted to
/// `f64`, goes through [`step_f64`]'s operations, and the new state, rounded to `f32`, is written
/// back. So the outputs are those of [`process_f64`] on the converted samples, each rounded once,
/// and the state left is the same (`smoother.process_f32_spec`). An empty block leaves `state`
/// unchanged.
pub fn process_f32(a: f64, state: &mut f64, buf: &mut [f32]) {
    let c = 1.0 - a;
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        let y = *state + c * (buf[i] as f64 - *state);
        buf[i] = y as f32;
        *state = y;
        i += 1;
    }
}

/// One sample of the smoother with the coefficient given directly, in `f64`: moves `state` (the
/// previous output) the fraction `c` of the way toward `target`, returning
/// `state + c * (target - state)`, computed in that order: the difference `target - state`, then
/// the product with `c`, then the sum, each rounded once (`smoother.step_coeff_f64_eq`). With
/// `c = 1.0 - a` it is exactly `step_f64(a, state, target)` (`smoother.step_f64_eq_step_coeff`).
#[inline]
pub fn step_coeff_f64(c: f64, state: f64, target: f64) -> f64 {
    state + c * (target - state)
}

/// Smooths `buf` in place, in `f64`, with the coefficient `c` given directly, starting from
/// `state` (the previous output) and leaving the last output in `state`. Each sample `x` is the
/// target for that sample: `y = state + c * (x - state)`, as in `step_coeff_f64`. An empty block
/// leaves `state` unchanged (`smoother.process_coeff_f64_spec`). With `c = 1.0 - a` it gives
/// exactly the outputs and state of `process_f64(a, ..)`
/// (`smoother.process_f64_eq_process_coeff`).
pub fn process_coeff_f64(c: f64, state: &mut f64, buf: &mut [f64]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        let y = *state + c * (buf[i] - *state);
        buf[i] = y;
        *state = y;
        i += 1;
    }
}

/// [`process_f32`] with the coefficient `c` given directly: the outputs are those of
/// [`process_coeff_f64`] on the samples converted to `f64`, each rounded to `f32`, and the state
/// left is the same (`smoother.process_coeff_f32_spec`). An empty block leaves `state` unchanged.
pub fn process_coeff_f32(c: f64, state: &mut f64, buf: &mut [f32]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        let y = *state + c * (buf[i] as f64 - *state);
        buf[i] = y as f32;
        *state = y;
        i += 1;
    }
}

/// One sample of the smoother, in `f64`, with one fused multiply-add:
/// `(1.0 - a).mul_add(target - state, state)`, the difference and `1 - a` each rounded once, then
/// `(1 - a)·(target - state) + state` rounded once. This is how clang compiles
/// `state + (1.0 - a) * (target - state)` on Apple silicon (its default `-ffp-contract=on`;
/// worked out outside Lean, not proved: checked against Apple clang 17, arm64, -O2). Needs the
/// `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn step_fma_f64(a: f64, state: f64, target: f64) -> f64 {
    (1.0 - a).mul_add(target - state, state)
}

/// [`process_f64`] with one fused multiply-add per sample: with `c = 1.0 - a` computed once per
/// block, `y = c.mul_add(x - state, state)`. Needs the `std` feature. An empty block leaves
/// `state` unchanged (`smoother.process_fma_f64_spec`).
#[cfg(feature = "std")]
pub fn process_fma_f64(a: f64, state: &mut f64, buf: &mut [f64]) {
    let c = 1.0 - a;
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        let y = c.mul_add(buf[i] - *state, *state);
        buf[i] = y;
        *state = y;
        i += 1;
    }
}

/// [`step_coeff_f64`] with one fused multiply-add: `c.mul_add(target - state, state)`, the
/// difference rounded once, then `c·(target - state) + state` rounded once. This is how clang
/// compiles `state + c * (target - state)` on Apple silicon (its default `-ffp-contract=on`;
/// worked out outside Lean, not proved: checked against Apple clang 17, arm64, -O2). Needs the
/// `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn step_coeff_fma_f64(c: f64, state: f64, target: f64) -> f64 {
    c.mul_add(target - state, state)
}

/// [`process_coeff_f64`] with one fused multiply-add per sample: `y = c.mul_add(x - state, state)`.
/// Needs the `std` feature. An empty block leaves `state` unchanged
/// (`smoother.process_coeff_fma_f64_spec`).
#[cfg(feature = "std")]
pub fn process_coeff_fma_f64(c: f64, state: &mut f64, buf: &mut [f64]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        let y = c.mul_add(buf[i] - *state, *state);
        buf[i] = y;
        *state = y;
        i += 1;
    }
}

/// [`process_f32`] with one fused multiply-add per sample: the outputs are those of
/// [`process_fma_f64`] on the samples converted to `f64`, each rounded to `f32`, and the state left
/// is the same (`smoother.process_fma_f32_spec`). Needs the `std` feature. An empty block leaves
/// `state` unchanged.
#[cfg(feature = "std")]
pub fn process_fma_f32(a: f64, state: &mut f64, buf: &mut [f32]) {
    let c = 1.0 - a;
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        let y = c.mul_add(buf[i] as f64 - *state, *state);
        buf[i] = y as f32;
        *state = y;
        i += 1;
    }
}

/// [`process_coeff_f32`] with one fused multiply-add per sample: the outputs are those of
/// [`process_coeff_fma_f64`] on the samples converted to `f64`, each rounded to `f32`, and the
/// state left is the same (`smoother.process_coeff_fma_f32_spec`). Needs the `std` feature. An
/// empty block leaves `state` unchanged.
#[cfg(feature = "std")]
pub fn process_coeff_fma_f32(c: f64, state: &mut f64, buf: &mut [f32]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        let y = c.mul_add(buf[i] as f64 - *state, *state);
        buf[i] = y as f32;
        *state = y;
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    mod f64_tests {
        use super::*;

        #[test]
        fn settles_on_a_steady_input_with_a_half() {
            // Exact in binary with a = 0.5: each step halves the distance to 1.
            let mut state: f64 = 0.0;
            let mut buf: [f64; 4] = [1.0; 4];
            process_f64(0.5, &mut state, &mut buf);
            assert_eq!(buf, [0.5, 0.75, 0.875, 0.9375]);
            assert_eq!(state, 0.9375);

            // Long enough, it lands exactly on 1.0: with a = 0.5 the last step adds half
            // the gap between 1.0 and the float just below it, a tie that rounds to the
            // even neighbor, 1.0.
            let mut buf: [f64; 200] = [1.0; 200];
            process_f64(0.5, &mut state, &mut buf);
            assert_eq!(state, 1.0);
        }

        #[test]
        fn slow_glide_comes_to_rest_just_below_the_target() {
            // With a near 1, once the remaining gap times (1 - a) is less than half a
            // float gap, each step rounds back to the same state: it stops short.
            let a: f64 = 0.9999;
            let mut state: f64 = 0.0;
            for _ in 0..1000 {
                let mut buf: [f64; 1000] = [1.0; 1000];
                process_f64(a, &mut state, &mut buf);
            }
            assert!(state < 1.0);
            assert!(1.0 - state <= f64::EPSILON / (1.0 - a));

            // It has come to rest: more of the same input changes nothing.
            let rest = state;
            let mut buf: [f64; 1000] = [1.0; 1000];
            process_f64(a, &mut state, &mut buf);
            assert_eq!(state, rest);
            assert!(buf.iter().all(|&y| y == rest));
        }

        #[test]
        fn state_carries_across_blocks() {
            let input: [f64; 5] = [1.0, 2.0, 3.0, 4.0, 5.0];
            let mut whole = input;
            let mut s1: f64 = 0.25;
            process_f64(0.9, &mut s1, &mut whole);

            let mut split = input;
            let mut s2: f64 = 0.25;
            let (first, second) = split.split_at_mut(2);
            process_f64(0.9, &mut s2, first);
            process_f64(0.9, &mut s2, second);

            assert_eq!(whole, split);
            assert_eq!(s1, s2);
        }

        #[test]
        fn empty_block_leaves_state_alone() {
            let mut state: f64 = 0.3;
            process_f64(0.9, &mut state, &mut []);
            assert_eq!(state, 0.3);
        }

        #[test]
        fn process_matches_step() {
            let a: f64 = 0.99;
            let input: [f64; 5] = [0.1, -0.2, 0.3, 1.0, -1.0];
            let mut buf = input;
            let mut state: f64 = -0.5;
            process_f64(a, &mut state, &mut buf);
            let mut y: f64 = -0.5;
            for (out, x) in buf.iter().zip(input) {
                y = step_f64(a, y, x);
                assert_eq!(out.to_bits(), y.to_bits());
            }
            assert_eq!(state.to_bits(), y.to_bits());
        }

        #[test]
        fn process_matches_reference_bit_for_bit() {
            // Inexact values: compare with the formula written out, one rounding at a
            // time in the stated order.
            let a: f64 = 0.7;
            let input: [f64; 6] = [0.1, 0.2, -0.3, 1.0 / 3.0, 2.5, -7.1];
            let mut buf = input;
            let mut state: f64 = 0.05;
            process_f64(a, &mut state, &mut buf);
            let c: f64 = 1.0 - a;
            let mut y: f64 = 0.05;
            for (out, x) in buf.iter().zip(input) {
                let d: f64 = x - y;
                let p: f64 = c * d;
                y += p;
                assert_eq!(out.to_bits(), y.to_bits());
            }
            assert_eq!(state.to_bits(), y.to_bits());
        }

        #[test]
        fn coeff_versions_match_when_one_minus_a_is_exact() {
            // For a between 1/2 and 2, `1.0 - a` is exactly 1 - a (Sterbenz's lemma), so
            // passing c = 1 - a gives the same bits as passing a.
            let input: [f64; 6] = [0.1, 0.2, -0.3, 1.0 / 3.0, 2.5, -7.1];
            for a in [0.5_f64, 0.75, 0.9, 0.99, 0.999, 1.0, 1.5] {
                let c: f64 = 1.0 - a;
                let mut y: f64 = 0.05;
                for x in input {
                    let want = step_f64(a, y, x);
                    let got = step_coeff_f64(c, y, x);
                    assert_eq!(got.to_bits(), want.to_bits());
                    y = got;
                }

                let mut want = input;
                let mut want_state: f64 = 0.05;
                process_f64(a, &mut want_state, &mut want);
                let mut got = input;
                let mut got_state: f64 = 0.05;
                process_coeff_f64(c, &mut got_state, &mut got);
                for (g, w) in got.iter().zip(want) {
                    assert_eq!(g.to_bits(), w.to_bits());
                }
                assert_eq!(got_state.to_bits(), want_state.to_bits());
            }
        }

        #[test]
        fn process_coeff_matches_reference_bit_for_bit() {
            // The coefficient is used as given: no `1 - a` is computed.
            let c: f64 = 0.3;
            let input: [f64; 6] = [0.1, 0.2, -0.3, 1.0 / 3.0, 2.5, -7.1];
            let mut buf = input;
            let mut state: f64 = 0.05;
            process_coeff_f64(c, &mut state, &mut buf);
            let mut y: f64 = 0.05;
            for (out, x) in buf.iter().zip(input) {
                let step = step_coeff_f64(c, y, x);
                let d: f64 = x - y;
                let p: f64 = c * d;
                y += p;
                assert_eq!(out.to_bits(), y.to_bits());
                assert_eq!(step.to_bits(), y.to_bits());
            }
            assert_eq!(state.to_bits(), y.to_bits());
        }

        #[test]
        fn process_coeff_empty_block_leaves_state_alone() {
            let mut state: f64 = 0.3;
            process_coeff_f64(0.1, &mut state, &mut []);
            assert_eq!(state, 0.3);
        }
    }

    mod f32_tests {
        use super::*;

        const INPUT: [f32; 8] = [0.1, 0.2, -0.3, 1.0 / 3.0, 2.5, -7.1, 0.0, f32::MIN_POSITIVE];

        #[test]
        fn is_the_f64_smoother_with_rounded_outputs() {
            let same = |f32_block: fn(f64, &mut f64, &mut [f32]),
                        f64_block: fn(f64, &mut f64, &mut [f64]),
                        k: f64| {
                let (mut s32, mut s64) = (0.05, 0.05);
                for _ in 0..50 {
                    let (mut out, mut want) = (INPUT, INPUT.map(f64::from));
                    f32_block(k, &mut s32, &mut out);
                    f64_block(k, &mut s64, &mut want);
                    assert_eq!(out.map(f32::to_bits), want.map(|y| (y as f32).to_bits()));
                    assert_eq!(s32.to_bits(), s64.to_bits());
                }
            };
            for a in [0.0, 0.3, 0.7, 0.999, 0.999_999] {
                same(process_f32, process_f64, a);
                same(process_coeff_f32, process_coeff_f64, 1.0 - a);
            }
        }

        #[test]
        fn slow_glide_lands_on_the_target() {
            // Time constants of 0.1 s and 1 s at 48 kHz, for 40 of them.
            for samples in [4_800.0, 48_000.0] {
                let a = libm::exp(-1.0 / samples);
                let mut state = 0.0;
                let mut last = 0.0;
                for _ in 0..(40.0 * samples / 1000.0) as usize {
                    let mut buf = [0.3_f32; 1000];
                    process_f32(a, &mut state, &mut buf);
                    last = buf[999];
                }
                assert_eq!(last, 0.3);
            }
        }

        #[test]
        fn empty_block_leaves_state_alone() {
            let mut state = 0.3;
            process_f32(0.9, &mut state, &mut []);
            process_coeff_f32(0.1, &mut state, &mut []);
            assert_eq!(state, 0.3);
        }
    }
}

#[cfg(all(test, feature = "std"))]
mod fma_tests {
    use super::*;

    mod f64_tests {
        use super::*;

        const INPUT: [f64; 8] = [1.0, 1.0, 1.0, -0.5, 0.25, 0.0, 0.75, 0.3];

        #[test]
        fn steps_are_one_mul_add() {
            for &(a, s, x) in &[(0.9, -0.5, 0.1), (0.3, 1.0e-3, 0.7), (0.999, 2.0, -1.0)] {
                let (a, s, x): (f64, f64, f64) = (a, s, x);
                let c = 1.0 - a;
                assert_eq!(
                    step_fma_f64(a, s, x).to_bits(),
                    c.mul_add(x - s, s).to_bits()
                );
                assert_eq!(
                    step_coeff_fma_f64(c, s, x).to_bits(),
                    c.mul_add(x - s, s).to_bits()
                );
            }
        }

        #[test]
        fn process_is_the_documented_grouping() {
            let a: f64 = 0.9;
            let c = 1.0 - a;
            let mut buf1 = INPUT;
            let mut buf2 = INPUT;
            let (mut s1, mut s2): (f64, f64) = (-0.5, -0.5);
            process_fma_f64(a, &mut s1, &mut buf1);
            process_coeff_fma_f64(c, &mut s2, &mut buf2);
            let mut y: f64 = -0.5;
            for ((o1, o2), x) in buf1.iter().zip(buf2).zip(INPUT) {
                y = c.mul_add(x - y, y);
                assert_eq!(o1.to_bits(), y.to_bits());
                assert_eq!(o2.to_bits(), y.to_bits());
            }
            assert_eq!(s1.to_bits(), y.to_bits());
            assert_eq!(s2.to_bits(), y.to_bits());
        }

        #[test]
        fn close_to_unfused() {
            let a: f64 = 0.95;
            let mut fused = INPUT;
            let mut plain = INPUT;
            let (mut s1, mut s2): (f64, f64) = (0.25, 0.25);
            process_fma_f64(a, &mut s1, &mut fused);
            process_f64(a, &mut s2, &mut plain);
            for (f, p) in fused.iter().zip(plain) {
                assert!((f - p).abs() <= 1e-13, "{f} vs {p}");
            }
            assert!((s1 - s2).abs() <= 1e-13);
        }

        #[test]
        fn empty_block_leaves_state_alone() {
            let mut state: f64 = 0.3;
            process_fma_f64(0.9, &mut state, &mut []);
            process_coeff_fma_f64(0.1, &mut state, &mut []);
            assert_eq!(state, 0.3);
        }
    }

    #[test]
    fn f32_is_the_f64_smoother_with_rounded_outputs() {
        let input = [0.1_f32, 0.2, -0.3, 1.0 / 3.0, 2.5, -7.1, 0.0, 1.0];
        for a in [0.0, 0.3, 0.7, 0.999, 0.999_999] {
            let (mut s, mut t, mut s64) = (0.05, 0.05, 0.05);
            for _ in 0..50 {
                let (mut out, mut out2, mut want) = (input, input, input.map(f64::from));
                process_fma_f32(a, &mut s, &mut out);
                process_coeff_fma_f32(1.0 - a, &mut t, &mut out2);
                process_fma_f64(a, &mut s64, &mut want);
                let want = want.map(|y| (y as f32).to_bits());
                assert_eq!(out.map(f32::to_bits), want);
                assert_eq!(out2.map(f32::to_bits), want);
                assert_eq!((s.to_bits(), t.to_bits()), (s64.to_bits(), s64.to_bits()));
            }
        }
        let mut state = 0.3;
        process_fma_f32(0.9, &mut state, &mut []);
        process_coeff_fma_f32(0.1, &mut state, &mut []);
        assert_eq!(state, 0.3);
    }
}
