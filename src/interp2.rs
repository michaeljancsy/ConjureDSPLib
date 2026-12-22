//! Interpolation to twice the sample rate with an FIR filter `h`, split into its even-indexed and
//! odd-indexed taps (its two polyphase branches), so that no work is spent on inserted zeros.
//!
//! For input `x[m]`, the output at twice the rate is
//!
//! ```text
//! y[2m]     = Σ_n h[2n]     · x[m - n]
//! y[2m + 1] = Σ_n h[2n + 1] · x[m - n]
//! ```
//!
//! the 1-to-`L` interpolator of R. E. Crochiere and L. R. Rabiner, "Interpolation and decimation of
//! digital signals — a tutorial review", *Proc. IEEE* 69(3), pp. 300–331, March 1981,
//! <https://doi.org/10.1109/PROC.1981.11969>, §III-C, with `L = 2`: the polyphase filters of
//! eq. (58), `p_ρ(n) = h(nL + ρ)`, in the structure of Fig. 14. Polyphase networks for changing the
//! sample rate are due to M. G. Bellanger, G. Bonnerot and M. Coudreuse, "Digital filtering by
//! polyphase network: application to sample-rate alteration and filter banks", *IEEE Trans.
//! Acoustics, Speech, and Signal Processing* 24(2), pp. 109–114, April 1976,
//! <https://doi.org/10.1109/TASSP.1976.1162788>.
//!
//! ```
//! use conjure_dsp_lib::interp2;
//!
//! let h = [0.5, 1.0, 0.5]; // linear interpolation: a gain of 2 at DC
//! let mut history = [0.0; 2]; // at least half of h.len(), rounded up; one per channel
//! let mut position = 0;
//!
//! let mut twice = [0.0; 6];
//! interp2::process_f64(&h, &mut history, &mut position, &[1.0, 2.0, 3.0], &mut twice);
//! assert_eq!(twice, [0.5, 1.0, 1.5, 2.0, 2.5, 3.0]);
//! ```
//!
//! **The filter.** Any `h` works; design it at the higher rate. Inserting a zero after every sample
//! halves the signal's level, so an interpolation filter needs a pass-band gain of 2 (a standard
//! result, not proved in Lean): for example, a low-pass with its cutoff at a quarter of the higher
//! rate and every tap doubled. These functions apply no gain of their own. How well `h` suppresses
//! images above the original band is a property of the caller's filter; nothing about it is proved.
//!
//! **Delay.** A symmetric `h` of `N` taps delays every frequency by `(N - 1)/2` samples at the
//! higher rate, in exact arithmetic (linear phase; `kaiser.symm_response_real`).
//! [`halfband`](crate::halfband) also doubles the rate, with a delay that is small at low
//! frequencies but varies with frequency, and halves it.
//!
//! **State.** The caller owns the last inputs, in the circular buffer `history`, and its write
//! index `position`; pass the same ones every time, one pair per channel. `history` needs at least
//! half of `h.len()` samples, rounded up, all zeros for silence before the first block. Processing
//! one block and then the next gives the same outputs, `history` and `position` as one call on the
//! two joined, when the first block's `output` holds exactly twice as many samples as its `input`
//! (`interp2.process_f64_append`).
//!
//! **Exactly the filter at the higher rate.** Put a zero after every input sample (and after every
//! sample of `history`) and run `h` over the result as a plain FIR filter: `acc = h[0] * v[k]`,
//! then `acc = acc + h[j] * v[k - j]` for `j = 1, 2, …` in order, `v` being the signal with the
//! zeros. When every tap is finite and `history` has at least half of `h.len()` samples, rounded
//! up, that gives each output sample exactly, rounding included, except that where the output is
//! zero the two zeros may have opposite signs (`interp2.process_f64_eq_zero_stuffed`; a NaN is only
//! known to stay NaN). The inputs may be anything.
//!
//! **Rounding error.** With `K` the number of taps used in the branch (all of them when `history`
//! has at least half of `h.len()` samples, rounded up), `u = 2^-53` and `η = 2^-1075` (`2^-24` and
//! `2^-150` in `f32`), and `γ = K·u/(1 - K·u)`, each finite output is within
//! `γ·Σ_n |h[2n + p]|·|x[m - n]| + 2·K·(1 + γ)·η` of the exact sum over those `K` taps (`p` is 0
//! for the even output and 1 for the odd one), when `K·u < 1` (`interp2.process_f64_error`).
//!
//! With the `std` feature, `process_fma_f64` and `process_fma_f32` do each step after the first
//! product with one fused multiply-add. Everything above holds for them too, with the filter at the
//! higher rate fused in the same way (`interp2.process_fma_f64_eq_zero_stuffed`,
//! `interp2.process_fma_f64_append`, `interp2.process_fma_f64_error`).
//!
//! No function here fails, whatever its arguments (`interp2.process_f64_ok`). The theorems, with
//! all their conditions and assumptions, are in `proofs/README.md`; each has an `f32` version.
//!
//! Call these through the module, as `interp2::process_f32`.

use crate::delay::{write_f32, write_f64};

/// The index before `index` in a circular buffer of `len > 0` samples.
#[inline]
fn previous(index: usize, len: usize) -> usize {
    if index == 0 {
        len - 1
    } else {
        index - 1
    }
}

/// The smaller of `a` and `b`.
#[inline]
fn min_usize(a: usize, b: usize) -> usize {
    if a < b {
        a
    } else {
        b
    }
}

/// One output sample: the first `count` taps `h[parity]`, `h[parity + 2]`, … applied to the inputs
/// in `history`, newest first, `position` being the index after the newest.
#[inline]
fn branch_f64(h: &[f64], history: &[f64], position: usize, parity: usize, count: usize) -> f64 {
    if count == 0 {
        return 0.0;
    }
    let len = history.len();
    let mut r = previous(position, len);
    let mut acc = h[parity] * history[r];
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut n = 1;
    while n < count {
        r = previous(r, len);
        acc += h[2 * n + parity] * history[r];
        n += 1;
    }
    acc
}

/// Doubles the sample rate of `input` with the filter `h`, in `f64`, writing two samples of
/// `output` for each input sample (`interp2.process_f64_eq`).
///
/// With `L = history.len()`, for each `m` from 0 below `min(input.len(), output.len() / 2)`:
///
/// 1. `input[m]` is written to `history` at `position`, which moves on by one
///    ([`delay::write_f64`](crate::delay::write_f64));
/// 2. `output[2m]` is computed as `acc = h[0] * x[m]`, then `acc = acc + h[2n] * x[m - n]` for
///    `n = 1, 2, …` in order, up to the last even-indexed tap, every operation rounded in `f64`;
/// 3. `output[2m + 1]` in the same way from the odd-indexed taps: `acc = h[1] * x[m]`, then
///    `acc = acc + h[2n + 1] * x[m - n]`.
///
/// `x[m - n]` is the input `n` samples earlier, read from `history` (its content before the call
/// for `n > m`).
///
/// - If `history` is shorter than half of `h.len()`, rounded up, only the first `L` taps of each
///   branch are used.
/// - A branch with no taps gives `0.0`: both of them if `h` or `history` is empty, the odd one if
///   `h` has one tap.
/// - The rest of `input` is not used, and the rest of `output` is left as it was.
/// - `position` is first replaced by `position mod L`, so that afterwards `position < L`; with an
///   empty `history` it is left unchanged.
///
/// It never panics (`interp2.process_f64_ok`).
pub fn process_f64(
    h: &[f64],
    history: &mut [f64],
    position: &mut usize,
    input: &[f64],
    output: &mut [f64],
) {
    let len = history.len();
    if len != 0 {
        *position %= len;
    }
    let odd = h.len() / 2;
    let even = odd + h.len() % 2;
    let even_count = min_usize(even, len);
    let odd_count = min_usize(odd, len);
    let samples = min_usize(input.len(), output.len() / 2);
    let mut m = 0;
    while m < samples {
        write_f64(history, position, input[m]);
        output[2 * m] = branch_f64(h, history, *position, 0, even_count);
        output[2 * m + 1] = branch_f64(h, history, *position, 1, odd_count);
        m += 1;
    }
}

/// One output sample: the first `count` taps `h[parity]`, `h[parity + 2]`, … applied to the inputs
/// in `history`, newest first, `position` being the index after the newest, with one fused
/// multiply-add for each step after the first product.
#[cfg(feature = "std")]
#[inline]
fn branch_fma_f64(h: &[f64], history: &[f64], position: usize, parity: usize, count: usize) -> f64 {
    if count == 0 {
        return 0.0;
    }
    let len = history.len();
    let mut r = previous(position, len);
    let mut acc = h[parity] * history[r];
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut n = 1;
    while n < count {
        r = previous(r, len);
        acc = h[2 * n + parity].mul_add(history[r], acc);
        n += 1;
    }
    acc
}

/// [`process_f64`] with one fused multiply-add for each step after the first product:
/// `acc = h[0] * x[m]`, then `acc = h[2n].mul_add(x[m - n], acc)`, and in the same way for the odd
/// taps (`interp2.process_fma_f64_eq`). Everything else is the same. Needs the `std` feature.
#[cfg(feature = "std")]
pub fn process_fma_f64(
    h: &[f64],
    history: &mut [f64],
    position: &mut usize,
    input: &[f64],
    output: &mut [f64],
) {
    let len = history.len();
    if len != 0 {
        *position %= len;
    }
    let odd = h.len() / 2;
    let even = odd + h.len() % 2;
    let even_count = min_usize(even, len);
    let odd_count = min_usize(odd, len);
    let samples = min_usize(input.len(), output.len() / 2);
    let mut m = 0;
    while m < samples {
        write_f64(history, position, input[m]);
        output[2 * m] = branch_fma_f64(h, history, *position, 0, even_count);
        output[2 * m + 1] = branch_fma_f64(h, history, *position, 1, odd_count);
        m += 1;
    }
}

/// One output sample: the first `count` taps `h[parity]`, `h[parity + 2]`, … applied to the inputs
/// in `history`, newest first, `position` being the index after the newest.
#[inline]
fn branch_f32(h: &[f32], history: &[f32], position: usize, parity: usize, count: usize) -> f32 {
    if count == 0 {
        return 0.0;
    }
    let len = history.len();
    let mut r = previous(position, len);
    let mut acc = h[parity] * history[r];
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut n = 1;
    while n < count {
        r = previous(r, len);
        acc += h[2 * n + parity] * history[r];
        n += 1;
    }
    acc
}

/// Doubles the sample rate of `input` with the filter `h`, in `f32`: the same as [`process_f64`],
/// in `f32` (`interp2.process_f32_eq`).
pub fn process_f32(
    h: &[f32],
    history: &mut [f32],
    position: &mut usize,
    input: &[f32],
    output: &mut [f32],
) {
    let len = history.len();
    if len != 0 {
        *position %= len;
    }
    let odd = h.len() / 2;
    let even = odd + h.len() % 2;
    let even_count = min_usize(even, len);
    let odd_count = min_usize(odd, len);
    let samples = min_usize(input.len(), output.len() / 2);
    let mut m = 0;
    while m < samples {
        write_f32(history, position, input[m]);
        output[2 * m] = branch_f32(h, history, *position, 0, even_count);
        output[2 * m + 1] = branch_f32(h, history, *position, 1, odd_count);
        m += 1;
    }
}

/// One output sample: the first `count` taps `h[parity]`, `h[parity + 2]`, … applied to the inputs
/// in `history`, newest first, `position` being the index after the newest, with one fused
/// multiply-add for each step after the first product.
#[cfg(feature = "std")]
#[inline]
fn branch_fma_f32(h: &[f32], history: &[f32], position: usize, parity: usize, count: usize) -> f32 {
    if count == 0 {
        return 0.0;
    }
    let len = history.len();
    let mut r = previous(position, len);
    let mut acc = h[parity] * history[r];
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut n = 1;
    while n < count {
        r = previous(r, len);
        acc = h[2 * n + parity].mul_add(history[r], acc);
        n += 1;
    }
    acc
}

/// [`process_f32`] with one fused multiply-add for each step after the first product:
/// `acc = h[0] * x[m]`, then `acc = h[2n].mul_add(x[m - n], acc)`, and in the same way for the odd
/// taps (`interp2.process_fma_f32_eq`). Everything else is the same. Needs the `std` feature.
#[cfg(feature = "std")]
pub fn process_fma_f32(
    h: &[f32],
    history: &mut [f32],
    position: &mut usize,
    input: &[f32],
    output: &mut [f32],
) {
    let len = history.len();
    if len != 0 {
        *position %= len;
    }
    let odd = h.len() / 2;
    let even = odd + h.len() % 2;
    let even_count = min_usize(even, len);
    let odd_count = min_usize(odd, len);
    let samples = min_usize(input.len(), output.len() / 2);
    let mut m = 0;
    while m < samples {
        write_f32(history, position, input[m]);
        output[2 * m] = branch_fma_f32(h, history, *position, 0, even_count);
        output[2 * m + 1] = branch_fma_f32(h, history, *position, 1, odd_count);
        m += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A tiny deterministic random number generator (xorshift64), so the tests give the same
    /// numbers on every run and need no dependency.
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

        /// A number in `[-1, 1)`.
        fn sample(&mut self) -> f64 {
            (self.next() >> 11) as f64 / (1u64 << 53) as f64 * 2.0 - 1.0
        }
    }

    const INPUTS: usize = 200;

    /// The same tests for both precisions, and for the plain and the fused functions; `$mac` is one
    /// step of the sum.
    macro_rules! interp2_tests {
        ($name:ident, $t:ident, $process:ident, $mac:expr) => {
            mod $name {
                use super::*;

                /// `Σ_j taps[j]·x[k - j]`, in increasing `j`, started from the first product, with
                /// `x` zero before index 0.
                fn direct(taps: &[$t], x: &[$t], k: usize) -> $t {
                    let mac: fn($t, $t, $t) -> $t = $mac;
                    let at = |j: usize| if j <= k { x[k - j] } else { 0.0 };
                    let mut acc = taps[0] * at(0);
                    for j in 1..taps.len() {
                        acc = mac(acc, taps[j], at(j));
                    }
                    acc
                }

                /// The sum of every second tap from `parity`, in the code's order and with the
                /// constant input `c`.
                fn branch_on_constant(h: &[$t], parity: usize, c: $t) -> $t {
                    let mac: fn($t, $t, $t) -> $t = $mac;
                    let mut acc = h[parity] * c;
                    let mut j = parity + 2;
                    while j < h.len() {
                        acc = mac(acc, h[j], c);
                        j += 2;
                    }
                    acc
                }

                #[test]
                fn equals_zero_stuffing_then_the_direct_form() {
                    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
                    for taps in [1usize, 2, 3, 8, 63, 64] {
                        for extra in [0, 5] {
                            let mut h = [0.0 as $t; 64];
                            for v in h.iter_mut() {
                                *v = rng.sample() as $t;
                            }
                            let h = &h[..taps];
                            let mut input = [0.0 as $t; INPUTS];
                            let mut stuffed = [0.0 as $t; 2 * INPUTS];
                            for m in 0..INPUTS {
                                input[m] = rng.sample() as $t;
                                stuffed[2 * m] = input[m];
                            }
                            let mut history = [0.0 as $t; 37];
                            let history = &mut history[..taps.div_ceil(2) + extra];
                            let mut position = rng.next() as usize;
                            let mut output = [0.0 as $t; 2 * INPUTS];
                            let mut start = 0;
                            while start < INPUTS {
                                let end = INPUTS.min(start + (rng.next() % 17) as usize);
                                $process(
                                    h,
                                    history,
                                    &mut position,
                                    &input[start..end],
                                    &mut output[2 * start..2 * end],
                                );
                                start = end;
                            }
                            for k in 0..2 * INPUTS {
                                let want = direct(h, &stuffed, k);
                                assert!(output[k].is_finite());
                                if taps == 1 && k % 2 == 1 {
                                    // No odd taps: both are zero, the direct form's of either sign.
                                    assert_eq!(output[k].to_bits(), 0);
                                    assert_eq!(want, 0.0);
                                } else {
                                    assert!(output[k] != 0.0);
                                    assert_eq!(output[k].to_bits(), want.to_bits());
                                }
                            }
                        }
                    }
                }

                #[test]
                fn a_zero_can_have_the_other_sign() {
                    let h: [$t; 2] = [1.0, 1.0];
                    let (mut history, mut position) = ([0.0], 0);
                    let mut output: [$t; 2] = [1.0; 2];
                    $process(&h, &mut history, &mut position, &[-0.0], &mut output);
                    assert_eq!(output[0].to_bits(), (-0.0 as $t).to_bits());
                    assert_eq!(direct(&h, &[-0.0, 0.0], 0).to_bits(), 0);
                }

                #[test]
                fn an_impulse_gives_the_filter() {
                    let mut rng = Rng(77);
                    let mut h = [0.0 as $t; 21];
                    for v in h.iter_mut() {
                        *v = rng.sample() as $t;
                    }
                    let mut input = [0.0 as $t; 15];
                    input[0] = 1.0;
                    let (mut history, mut position) = ([0.0; 11], 0);
                    let mut output = [9.0 as $t; 30];
                    $process(&h, &mut history, &mut position, &input, &mut output);
                    assert_eq!(output[..21], h);
                    assert_eq!(output[21..], [0.0; 9]);
                }

                #[test]
                fn a_constant_gives_the_sum_of_each_branch() {
                    let mut rng = Rng(78);
                    let mut h = [0.0 as $t; 21];
                    for v in h.iter_mut() {
                        *v = rng.sample() as $t;
                    }
                    let c: $t = 0.3;
                    let (mut history, mut position) = ([0.0; 11], 0);
                    let mut output = [0.0 as $t; 60];
                    $process(&h, &mut history, &mut position, &[c; 30], &mut output);
                    let want = [branch_on_constant(&h, 0, c), branch_on_constant(&h, 1, c)];
                    assert!(want[0] != want[1]);
                    // From the 11th input on, every sample in the history is `c`.
                    for m in 10..30 {
                        assert_eq!(output[2 * m..2 * m + 2], want);
                    }
                    assert!(output[18] != want[0]);
                }

                #[test]
                fn a_kaiser_low_pass_keeps_a_sine() {
                    use core::f64::consts::PI;
                    // 127 taps, cutoff a quarter of the higher rate, every tap doubled. With
                    // beta = 8, Kaiser's formula beta = 0.1102·(A - 8.7) gives A = 81.3 dB, a
                    // ripple of 8.6e-5, which doubling the taps doubles too.
                    const TAPS: usize = 127;
                    const BETA: f64 = 8.0;
                    const N: usize = 1000;
                    let center = (TAPS / 2) as f64;
                    let mut h = [0.0 as $t; TAPS];
                    for (j, v) in h.iter_mut().enumerate() {
                        let d = j as f64 - center;
                        let ideal = if d == 0.0 {
                            0.5
                        } else {
                            libm::sin(PI / 2.0 * d) / (PI * d)
                        };
                        let r = d / center;
                        let window = crate::special::bessel_i0_f64(BETA * libm::sqrt(1.0 - r * r))
                            / crate::special::bessel_i0_f64(BETA);
                        *v = (2.0 * ideal * window) as $t;
                    }
                    // A sine at 0.15 of the lower rate, 0.075 of the higher one.
                    let sine = |k: f64| libm::sin(2.0 * PI * 0.075 * k);
                    let mut input = [0.0 as $t; N];
                    for (m, x) in input.iter_mut().enumerate() {
                        *x = sine(2.0 * m as f64) as $t;
                    }
                    let (mut history, mut position) = ([0.0; TAPS.div_ceil(2)], 0);
                    let mut output = [0.0 as $t; 2 * N];
                    $process(&h, &mut history, &mut position, &input, &mut output);
                    // Once the history is full, the sine delayed by 63 samples.
                    for (k, y) in output.iter().enumerate().skip(TAPS) {
                        let y = *y as f64;
                        assert!(y.is_finite());
                        assert!(
                            (y - sine(k as f64 - center)).abs() < 2.0 * 8.6e-5,
                            "{k}: {y}"
                        );
                    }
                }

                #[test]
                fn a_short_history_uses_the_first_taps() {
                    let mut rng = Rng(79);
                    let mut h = [0.0 as $t; 9];
                    for v in h.iter_mut() {
                        *v = rng.sample() as $t;
                    }
                    let mut input = [0.0 as $t; 20];
                    for x in input.iter_mut() {
                        *x = rng.sample() as $t;
                    }
                    // Three of the five even taps and three of the four odd ones: the first six.
                    let (mut history, mut position) = ([0.0; 3], 0);
                    let mut got = [0.0 as $t; 40];
                    $process(&h, &mut history, &mut position, &input, &mut got);
                    let (mut history, mut position) = ([0.0; 3], 0);
                    let mut want = [1.0 as $t; 40];
                    $process(&h[..6], &mut history, &mut position, &input, &mut want);
                    assert_eq!(got, want);
                    assert_eq!(got[0], h[0] * input[0]);
                    assert!(got[39] != 0.0);
                }

                #[test]
                fn empty_filter_or_history_gives_zeros() {
                    let input: [$t; 3] = [1.0, 2.0, 3.0];
                    let (mut history, mut position) = ([5.0; 2], 7);
                    let mut output = [9.0 as $t; 6];
                    $process(&[], &mut history, &mut position, &input, &mut output);
                    assert_eq!(output, [0.0; 6]);
                    // Three writes from index 7 mod 2.
                    assert_eq!((history, position), ([2.0, 3.0], 0));

                    let mut position = 7;
                    let mut output = [9.0 as $t; 6];
                    $process(&[1.0, 2.0], &mut [], &mut position, &input, &mut output);
                    assert_eq!(output, [0.0; 6]);
                    assert_eq!(position, 7);
                }

                #[test]
                fn a_short_output_stops_early() {
                    let h: [$t; 2] = [1.0, 2.0];
                    let input: [$t; 4] = [1.0, 2.0, 3.0, 4.0];
                    let (mut history, mut position) = ([0.0; 4], 0);
                    let mut output = [9.0 as $t; 5];
                    $process(&h, &mut history, &mut position, &input, &mut output);
                    assert_eq!(output, [1.0, 2.0, 2.0, 4.0, 9.0]);
                    assert_eq!((history, position), ([1.0, 2.0, 0.0, 0.0], 2));
                    // And a long one keeps its end.
                    let mut output = [9.0 as $t; 4];
                    $process(&h, &mut history, &mut position, &input[..1], &mut output);
                    assert_eq!(output, [1.0, 2.0, 9.0, 9.0]);
                    // No output at all: only the position is reduced.
                    let mut position = 6;
                    $process(&h, &mut history, &mut position, &input, &mut []);
                    assert_eq!((history, position), ([1.0, 2.0, 1.0, 0.0], 2));
                }
            }
        };
    }

    interp2_tests!(f64_tests, f64, process_f64, |acc, t, x| acc + t * x);
    interp2_tests!(f32_tests, f32, process_f32, |acc, t, x| acc + t * x);
    #[cfg(feature = "std")]
    interp2_tests!(fma_f64_tests, f64, process_fma_f64, |acc, t, x| t
        .mul_add(x, acc));
    #[cfg(feature = "std")]
    interp2_tests!(fma_f32_tests, f32, process_fma_f32, |acc, t, x| t
        .mul_add(x, acc));
}
