//! Soft clippers: fixed curves applied to each sample, close to a straight line for small signals
//! and leveling off for large ones, each with a gain before and after the curve.
//!
//! Every block function computes `y = post·f(pre·x)`, with `pre` the gain before the curve and
//! `post` the gain after it. The four curves:
//!
//! ```text
//! cubic:      f(v) = -2/3           if v ≤ -1
//!                    v - v³/3       if -1 < v < 1
//!                    2/3            if v ≥ 1
//! tanh:       f(v) = tanh(v)
//! algebraic:  f(v) = v/√(1 + v²)
//! arctan:     f(v) = (2/π)·arctan((π/2)·v)
//! ```
//!
//! The cubic is eq. (9.5) of J. O. Smith III, *Physical Audio Signal Processing*, W3K Publishing,
//! 2010, section "Soft Clipping", <https://ccrma.stanford.edu/~jos/pasp/Soft_Clipping.html>. The
//! other three are the curves of Fig. 1 of M. Vicanek, "Waveshaper Harmonics", 2021,
//! <https://www.vicanek.de/articles/WaveshaperHarmonix.pdf> (`tanh` in §2, the algebraic curve in
//! §3, `arctan` in §4). `tanh` with an input gain is also the example of J. D. Parker,
//! V. Zavalishin and E. Le Bivic, "Reducing the aliasing of nonlinear waveshaping using
//! continuous-time convolution", *Proc. 19th Int. Conference on Digital Audio Effects* (DAFx-16),
//! 2016, §5.1.
//!
//! **Aliasing.** The curves add harmonics, and those above half the sample rate come back at other
//! frequencies (a standard result, not proved in Lean). The usual remedy is to run the curve at a
//! higher sample rate (Parker et al., §1; a standard result, not proved in Lean). That is left to
//! the caller: this module does not change the sample rate (a property of the code, not proved);
//! the filters of [`halfband`](crate::halfband) double and halve it.
//!
//! **What each function computes**, each operation rounded in `f64`, in this order:
//!
//! - [`cubic_f64`]: `-(2.0 / 3.0)` if `v <= -1.0`, `2.0 / 3.0` if `v >= 1.0`, and otherwise
//!   `y = v - ((v * v) * v) / 3.0`, limited by comparisons to `2.0 / 3.0` in size
//!   (`clip.cubic_f64_eq`).
//! - [`tanh_f64`]: `libm::tanh(v)` (`clip.tanh_f64_eq`).
//! - [`algebraic_f64`]: with `s = 1.0 + v * v`, `v / libm::sqrt(s)`, except that when `s` is `+∞`
//!   it returns `1.0` if `v > 0.0` and `-1.0` if not (`clip.algebraic_f64_eq`). For a finite such
//!   `v`, `f(v)` rounds to that same `±1` (worked out outside Lean, not proved).
//! - [`arctan_f64`]: `(2.0 / PI) * libm::atan((PI / 2.0) * v)`, `PI` the `f64` nearest `π`
//!   (`clip.arctan_f64_eq`).
//! - [`process_cubic_f64`], [`process_tanh_f64`], [`process_algebraic_f64`],
//!   [`process_arctan_f64`]: in place, `buf[i] = post * f(pre * buf[i])` for every `i`, with `f`
//!   the function above (`clip.process_cubic_f64_spec` and the others).
//!
//! The `f32` functions are the same in `f32`, with `libm::tanhf`, `sqrtf` and `atanf` (the `_f32`
//! theorems), except that [`cubic_f32`] does not compare `y` with the limit: in `f32` rounding
//! never takes it past (`clip.abs_cubic_f32_le`).
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Clip/`), under the assumptions in `proofs/README.md`:
//!
//! - **Never panics**, for any arguments, NaN and infinities included, and any slice length (the
//!   theorems above).
//! - **The computed cubic's limit.** `cubic_f64(v)` is exactly `2.0 / 3.0` for every `v >= 1.0`
//!   and exactly `-(2.0 / 3.0)` for every `v <= -1.0`, infinities included
//!   (`clip.cubic_f64_of_one_le`, `clip.cubic_f64_of_le_neg_one`). For every `v` that is not NaN
//!   the result is finite and at most the computed `2.0 / 3.0` in size (`clip.abs_cubic_f64_le`).
//! - **The computed cubic's accuracy.** For every finite `v`, the result is within
//!   `(13/12)·2^-53` of `f(v)` in `f64` (`clip.cubic_f64_error`), and `(13/12)·2^-24` in `f32`
//!   (`clip.cubic_f32_error`).
//! - **The computed curves are odd.** `cubic(-v)` is `-cubic(v)`, bit for bit, for every `v`
//!   except the two zeros (`clip.cubic_f64_neg`), which both give `+0.0`
//!   (`clip.cubic_f64_zero`, `clip.cubic_f64_negZero`). `algebraic(-v)` is `-algebraic(v)`, bit
//!   for bit, for every `v`, zeros included (`clip.algebraic_f64_neg`). NaN bit patterns are not
//!   modeled, so for a NaN `v` both say only that both sides are NaN.
//! - **The exact formulas** (real numbers, no rounding). Each `f` is odd, continuous and never
//!   decreasing, with slope 1 at 0 (`clip.cubic_real_neg`, `clip.continuous_cubic_real`,
//!   `clip.cubic_real_monotone`, `clip.hasDerivAt_cubic_real_zero`, and the same for `tanh_real`,
//!   `algebraic_real` and `arctan_real`, which always increase: `clip.tanh_real_strictMono` and
//!   the others). `|f(v)| <= 2/3` for the cubic (`clip.abs_cubic_real_le`) and `|f(v)| < 1` for
//!   the others (`clip.abs_tanh_real_lt_one`, `clip.abs_algebraic_real_lt_one`,
//!   `clip.abs_arctan_real_lt_one`). The cubic's slope is `max(0, 1 - v²)` everywhere, which is
//!   continuous, at `±1` too (`clip.hasDerivAt_cubic_real`, `clip.continuous_deriv_cubic_real`).
//! - **The cubic's harmonics.** For `|A| <= 1`, `f(A·sin θ) = (A - A³/4)·sin θ +
//!   (A³/12)·sin 3θ` (`clip.cubic_real_sin`).
//!
//! Not proved: anything about the values of libm's `tanh`, `atan` and `sqrt`, so no bound, accuracy
//! or oddness of [`tanh_f64`] and [`arctan_f64`], and no bound or accuracy of [`algebraic_f64`].
//! The harmonics that Vicanek's eqs. (9), (21) and (32) give for the other three curves are a
//! standard result, not proved in Lean; the tests compare them with the harmonics measured.
//!
//! **Small decreases.** From one number to the next larger one, rounding can make the computed
//! `tanh` and algebraic curves decrease, and in `f32` the `arctan` curve too: the tests list
//! examples. No decrease of the computed cubic was found between neighbors, over every `f32` from
//! 1/4 to 1 and 200,000 pseudo-random `f64` between 0 and 1. On a grid of spacing 1/4096 from -4 to
//! 4 none of the four curves decreases (all measured, not proved).
//!
//! Intended arguments: finite `x`, `pre` and `post`, with `pre·x` of any size. Outside that, a NaN
//! sample gives NaN, and an infinite `pre * x` gives the curve's limit (`±2/3` or `±1`) for the
//! cubic and the algebraic curve, times `post` (follows from IEEE 754 rounding, not proved; checked
//! by the tests), and for the other two whatever libm gives. Nothing is checked at run time (a
//! property of the code, not proved).
//!
//! Call these through the module, as `clip::process_cubic_f32`.

/// `2.0 / 3.0` in `f64`: the cubic's limit.
const TWO_THIRDS_F64: f64 = 2.0 / 3.0;

/// `2.0 / PI` in `f64`.
const TWO_OVER_PI_F64: f64 = 2.0 / core::f64::consts::PI;

/// `PI / 2.0` in `f64`.
const PI_OVER_2_F64: f64 = core::f64::consts::PI / 2.0;

/// `2.0 / 3.0` in `f32`: the cubic's limit.
const TWO_THIRDS_F32: f32 = 2.0 / 3.0;

/// `2.0 / PI` in `f32`.
const TWO_OVER_PI_F32: f32 = 2.0 / core::f32::consts::PI;

/// `PI / 2.0` in `f32`.
const PI_OVER_2_F32: f32 = core::f32::consts::PI / 2.0;

/// The cubic soft clipper of one sample, in `f64`: returns `-(2.0 / 3.0)` if `v <= -1.0`,
/// `2.0 / 3.0` if `v >= 1.0`, and otherwise `y = v - ((v * v) * v) / 3.0`, or the nearer of
/// `±(2.0 / 3.0)` if `y` is beyond them; NaN gives NaN (`clip.cubic_f64_eq`).
#[inline]
#[allow(clippy::manual_clamp)] // written out so that the translation shows each comparison
pub fn cubic_f64(v: f64) -> f64 {
    if v <= -1.0 {
        -TWO_THIRDS_F64
    } else if v >= 1.0 {
        TWO_THIRDS_F64
    } else {
        // Near 1 rounding can take the difference one step past the limit.
        let y = v - ((v * v) * v) / 3.0;
        if y > TWO_THIRDS_F64 {
            TWO_THIRDS_F64
        } else if y < -TWO_THIRDS_F64 {
            -TWO_THIRDS_F64
        } else {
            y
        }
    }
}

/// The hyperbolic tangent of one sample, in `f64`: returns `libm::tanh(v)`
/// (`clip.tanh_f64_eq`).
#[inline]
pub fn tanh_f64(v: f64) -> f64 {
    libm::tanh(v)
}

/// The algebraic curve `v/√(1 + v²)` of one sample, in `f64`: with `s = 1.0 + v * v`, returns
/// `v / libm::sqrt(s)`, except that when `s` is `+∞` it returns `1.0` if `v > 0.0` and `-1.0` if
/// not (`clip.algebraic_f64_eq`).
#[inline]
pub fn algebraic_f64(v: f64) -> f64 {
    let s = 1.0 + v * v;
    if s == f64::INFINITY {
        if v > 0.0 {
            1.0
        } else {
            -1.0
        }
    } else {
        v / libm::sqrt(s)
    }
}

/// The scaled arctangent `(2/π)·arctan((π/2)·v)` of one sample, in `f64`: returns
/// `(2.0 / PI) * libm::atan((PI / 2.0) * v)` (`clip.arctan_f64_eq`).
#[inline]
pub fn arctan_f64(v: f64) -> f64 {
    TWO_OVER_PI_F64 * libm::atan(PI_OVER_2_F64 * v)
}

/// The cubic soft clipper on a block, in place, in `f64`:
/// `buf[i] = post * cubic_f64(pre * buf[i])` for every `i`
/// (`clip.process_cubic_f64_spec`). An empty block is left unchanged.
pub fn process_cubic_f64(pre: f64, post: f64, buf: &mut [f64]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = post * cubic_f64(pre * buf[i]);
        i += 1;
    }
}

/// The hyperbolic tangent on a block, in place, in `f64`:
/// `buf[i] = post * tanh_f64(pre * buf[i])` for every `i`
/// (`clip.process_tanh_f64_spec`). An empty block is left unchanged.
pub fn process_tanh_f64(pre: f64, post: f64, buf: &mut [f64]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = post * tanh_f64(pre * buf[i]);
        i += 1;
    }
}

/// The algebraic curve on a block, in place, in `f64`:
/// `buf[i] = post * algebraic_f64(pre * buf[i])` for every `i`
/// (`clip.process_algebraic_f64_spec`). An empty block is left unchanged.
pub fn process_algebraic_f64(pre: f64, post: f64, buf: &mut [f64]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = post * algebraic_f64(pre * buf[i]);
        i += 1;
    }
}

/// The scaled arctangent on a block, in place, in `f64`:
/// `buf[i] = post * arctan_f64(pre * buf[i])` for every `i`
/// (`clip.process_arctan_f64_spec`). An empty block is left unchanged.
pub fn process_arctan_f64(pre: f64, post: f64, buf: &mut [f64]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = post * arctan_f64(pre * buf[i]);
        i += 1;
    }
}

/// The cubic soft clipper of one sample, in `f32`: returns `-(2.0 / 3.0)` if `v <= -1.0`,
/// `2.0 / 3.0` if `v >= 1.0`, and `v - ((v * v) * v) / 3.0` otherwise, a NaN included
/// (`clip.cubic_f32_eq`).
#[inline]
pub fn cubic_f32(v: f32) -> f32 {
    if v <= -1.0 {
        -TWO_THIRDS_F32
    } else if v >= 1.0 {
        TWO_THIRDS_F32
    } else {
        v - ((v * v) * v) / 3.0
    }
}

/// The hyperbolic tangent of one sample, in `f32`: returns `libm::tanhf(v)`
/// (`clip.tanh_f32_eq`).
#[inline]
pub fn tanh_f32(v: f32) -> f32 {
    libm::tanhf(v)
}

/// The algebraic curve `v/√(1 + v²)` of one sample, in `f32`: with `s = 1.0 + v * v`, returns
/// `v / libm::sqrtf(s)`, except that when `s` is `+∞` it returns `1.0` if `v > 0.0` and `-1.0` if
/// not (`clip.algebraic_f32_eq`).
#[inline]
pub fn algebraic_f32(v: f32) -> f32 {
    let s = 1.0 + v * v;
    if s == f32::INFINITY {
        if v > 0.0 {
            1.0
        } else {
            -1.0
        }
    } else {
        v / libm::sqrtf(s)
    }
}

/// The scaled arctangent `(2/π)·arctan((π/2)·v)` of one sample, in `f32`: returns
/// `(2.0 / PI) * libm::atanf((PI / 2.0) * v)` (`clip.arctan_f32_eq`).
#[inline]
pub fn arctan_f32(v: f32) -> f32 {
    TWO_OVER_PI_F32 * libm::atanf(PI_OVER_2_F32 * v)
}

/// The cubic soft clipper on a block, in place, in `f32`:
/// `buf[i] = post * cubic_f32(pre * buf[i])` for every `i`
/// (`clip.process_cubic_f32_spec`). An empty block is left unchanged.
pub fn process_cubic_f32(pre: f32, post: f32, buf: &mut [f32]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = post * cubic_f32(pre * buf[i]);
        i += 1;
    }
}

/// The hyperbolic tangent on a block, in place, in `f32`:
/// `buf[i] = post * tanh_f32(pre * buf[i])` for every `i`
/// (`clip.process_tanh_f32_spec`). An empty block is left unchanged.
pub fn process_tanh_f32(pre: f32, post: f32, buf: &mut [f32]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = post * tanh_f32(pre * buf[i]);
        i += 1;
    }
}

/// The algebraic curve on a block, in place, in `f32`:
/// `buf[i] = post * algebraic_f32(pre * buf[i])` for every `i`
/// (`clip.process_algebraic_f32_spec`). An empty block is left unchanged.
pub fn process_algebraic_f32(pre: f32, post: f32, buf: &mut [f32]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = post * algebraic_f32(pre * buf[i]);
        i += 1;
    }
}

/// The scaled arctangent on a block, in place, in `f32`:
/// `buf[i] = post * arctan_f32(pre * buf[i])` for every `i`
/// (`clip.process_arctan_f32_spec`). An empty block is left unchanged.
pub fn process_arctan_f32(pre: f32, post: f32, buf: &mut [f32]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = post * arctan_f32(pre * buf[i]);
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::f64::consts::PI;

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
    }

    /// Samples in one period of the test tones.
    const N: usize = 1024;

    /// The amplitude of `cos(n·φ)` in `f(a·cos φ)`, by a DFT over one whole period.
    fn cos_harmonic(f: impl Fn(f64) -> f64, a: f64, n: usize) -> f64 {
        let mut sum = 0.0;
        for i in 0..N {
            let phase = 2.0 * PI * i as f64 / N as f64;
            let shifted = 2.0 * PI * ((i * n) % N) as f64 / N as f64;
            sum += f(a * libm::cos(phase)) * libm::cos(shifted);
        }
        2.0 * sum / N as f64
    }

    /// The amplitude of `sin(n·θ)` in `f(a·sin θ)`, by a DFT over one whole period.
    fn sin_harmonic(f: impl Fn(f64) -> f64, a: f64, n: usize) -> f64 {
        let mut sum = 0.0;
        for i in 0..N {
            let phase = 2.0 * PI * i as f64 / N as f64;
            let shifted = 2.0 * PI * ((i * n) % N) as f64 / N as f64;
            sum += f(a * libm::sin(phase)) * libm::sin(shifted);
        }
        2.0 * sum / N as f64
    }

    fn sign(n: usize) -> f64 {
        if n.is_multiple_of(2) {
            1.0
        } else {
            -1.0
        }
    }

    /// Harmonic `2n + 1` of `tanh(a·cos φ)`: Vicanek, eq. (9), with the rest of the sum replaced
    /// by the integral of eq. (10).
    fn tanh_series(a: f64, n: usize) -> f64 {
        let m = (2 * n + 1) as f64;
        let term = |r: f64| {
            let s = libm::sqrt(r * r + 1.0);
            (s, libm::pow(r + s, m))
        };
        let last = 20_000;
        let mut sum = 0.0;
        for k in (0..=last).rev() {
            let (s, p) = term((k as f64 + 0.5) * PI / a);
            sum += 1.0 / (s * p);
        }
        let (_, p) = term((last + 1) as f64 * PI / a);
        sign(n) * (4.0 / a) * (sum + a / (m * PI * p))
    }

    /// Harmonic `2n + 1` of `a·cos φ/√(1 + (a·cos φ)²)`: Vicanek, eqs. (15), (18) and (21).
    fn algebraic_series(a: f64, n: usize) -> f64 {
        const TERMS: usize = 400;
        let v = a * a / (a * a + 2.0 + 2.0 * libm::sqrt(a * a + 1.0));
        let mut beta = [1.0; TERMS + 16];
        for k in 0..TERMS + 15 {
            beta[k + 1] = -((k as f64 + 0.5) / (k as f64 + 1.0)) * beta[k];
        }
        let mut sum = 0.0;
        for k in (0..TERMS).rev() {
            let p = libm::pow(v, (2 * k) as f64);
            sum += beta[k] * (beta[k + n] * p + beta[k + n + 1] * p * v);
        }
        2.0 * libm::pow(v, n as f64 + 0.5) * sum
    }

    /// Harmonic `2n + 1` of `(2/π)·arctan((π/2)·a·cos φ)`: Vicanek, eqs. (18) and (32), scaled.
    fn arctan_series(a: f64, n: usize) -> f64 {
        let a = PI / 2.0 * a;
        let v = a * a / (a * a + 2.0 + 2.0 * libm::sqrt(a * a + 1.0));
        let h = n as f64 + 0.5;
        (2.0 / PI) * sign(n) * libm::pow(v, h) / h
    }

    #[test]
    fn cubic_never_passes_its_limit() {
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        for i in 0..200_000u64 {
            // Near 1, where the cubic is near its limit, and anywhere in [0, 1).
            let near = f64::from_bits(1.0f64.to_bits() - 1 - i);
            let any = (rng.next() >> 11) as f64 / (1u64 << 53) as f64;
            for v in [near, any] {
                assert!(cubic_f64(v) <= TWO_THIRDS_F64, "{v}");
                assert!(cubic_f64(-v) >= -TWO_THIRDS_F64, "{v}");
            }
            let near = f32::from_bits(1.0f32.to_bits() - 1 - i as u32);
            let any = (rng.next() >> 40) as f32 / (1u32 << 24) as f32;
            assert!(cubic_f32(near) <= TWO_THIRDS_F32 && cubic_f32(any) <= TWO_THIRDS_F32);
        }
    }

    #[test]
    fn cubic_never_decreases_between_neighbors() {
        let mut last = cubic_f32(0.25);
        for bits in 0.25f32.to_bits() + 1..=1.0f32.to_bits() {
            let y = cubic_f32(f32::from_bits(bits));
            assert!(y >= last, "{}", f32::from_bits(bits));
            last = y;
        }
        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        for _ in 0..200_000 {
            let v = (rng.next() >> 11) as f64 / (1u64 << 53) as f64;
            assert!(cubic_f64(v.next_up()) >= cubic_f64(v), "{v}");
        }
    }

    /// Rounding makes these curves decrease from each of these numbers to the next larger one.
    #[test]
    fn examples_of_small_decreases() {
        for v in [0.3132107737397878, 0.2809653391268392] {
            assert!(tanh_f64(f64::next_up(v)) < tanh_f64(v), "tanh {v}");
        }
        for v in [1.8163136813028984, 3.287580590594295] {
            assert!(algebraic_f64(f64::next_up(v)) < algebraic_f64(v), "{v}");
        }
        for v in [0.25607017, 0.2561434] {
            assert!(tanh_f32(f32::next_up(v)) < tanh_f32(v), "tanh {v}");
        }
        for v in [0.00042286393, 1.0002441] {
            assert!(algebraic_f32(f32::next_up(v)) < algebraic_f32(v), "{v}");
        }
        assert!(arctan_f32(42722824.0f32.next_up()) < arctan_f32(42722824.0));
    }

    #[test]
    fn cubic_f32_is_within_its_proved_error() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        for _ in 0..200_000 {
            let v = (rng.next() >> 40) as f32 / (1u32 << 24) as f32;
            let x = v as f64;
            let error = (cubic_f32(v) as f64 - (x - x * x * x / 3.0)).abs();
            assert!(
                error <= 13.0 / 12.0 / (1u32 << 24) as f64 + 1e-15,
                "{v}: {error}"
            );
        }
    }

    /// The same tests for both precisions. `$tol` is what rounding may add to a harmonic,
    /// `$huge` a finite number whose square overflows.
    macro_rules! clip_tests {
        ($name:ident, $t:ident, $bits:ty, $tol:expr, $huge:expr,
         $cubic:ident, $tanh:ident, $algebraic:ident, $arctan:ident,
         $pcubic:ident, $ptanh:ident, $palgebraic:ident, $parctan:ident) => {
            mod $name {
                use super::*;

                const CURVES: [fn($t) -> $t; 4] = [$cubic, $tanh, $algebraic, $arctan];

                fn wide(f: fn($t) -> $t) -> impl Fn(f64) -> f64 {
                    move |x| f(x as $t) as f64
                }

                fn close(got: f64, want: f64, tol: f64) {
                    assert!(
                        (got - want).abs() <= tol,
                        "{got} is not within {tol} of {want}"
                    );
                }

                #[test]
                fn values_at_chosen_points() {
                    let inf = $t::INFINITY;
                    for v in [1.0, 1.5, $huge, inf] {
                        assert_eq!($cubic(v), 2.0 / 3.0);
                        assert_eq!($cubic(-v), -(2.0 / 3.0));
                    }
                    assert_eq!($cubic(0.5), 0.5 - 0.125 / 3.0);
                    assert_eq!($cubic(-0.5), -(0.5 - 0.125 / 3.0));
                    for v in [0.0, 0.5, 1.0] {
                        for v in [v, -v] {
                            let x = v as f64;
                            let tol = 4.0 * $t::EPSILON as f64;
                            close($tanh(v) as f64, libm::tanh(x), tol);
                            close($algebraic(v) as f64, x / libm::sqrt(1.0 + x * x), tol);
                            close($arctan(v) as f64, libm::atan(PI / 2.0 * x) * 2.0 / PI, tol);
                        }
                    }
                    for v in [$huge, inf] {
                        for f in [$tanh, $algebraic] {
                            assert_eq!(f(v), 1.0);
                            assert_eq!(f(-v), -1.0);
                        }
                        close($arctan(v) as f64, 1.0, 2.0 * $t::EPSILON as f64);
                        close($arctan(-v) as f64, -1.0, 2.0 * $t::EPSILON as f64);
                    }
                    // Both zeros give +0 through the cubic; the others keep the sign.
                    assert_eq!($cubic(0.0).to_bits(), 0);
                    assert_eq!($cubic(-0.0).to_bits(), 0);
                    for f in [$tanh, $algebraic, $arctan] {
                        let zero: $t = 0.0;
                        assert_eq!(f(zero).to_bits(), zero.to_bits());
                        assert_eq!(f(-zero).to_bits(), (-zero).to_bits());
                    }
                    for f in CURVES {
                        assert!(f($t::NAN).is_nan());
                    }
                }

                #[test]
                fn odd_bit_for_bit() {
                    let mut rng = Rng(0xD1B5_4A32_D192_ED03);
                    for i in 0..100_000 {
                        // Any bit pattern, and values in [0, 2), where the curves bend.
                        let v = if i % 2 == 0 {
                            $t::from_bits(rng.next() as $bits)
                        } else {
                            (rng.next() >> 40) as $t / (1u32 << 23) as $t
                        };
                        if v.is_nan() || v == 0.0 {
                            continue;
                        }
                        for f in CURVES {
                            assert_eq!(f(-v).to_bits(), (-f(v)).to_bits(), "at {v}");
                        }
                    }
                }

                #[test]
                fn never_decreasing_on_a_fine_grid() {
                    for f in CURVES {
                        let mut last = f(-4.0);
                        for i in -16_383..=16_384 {
                            let y = f(i as $t / 4096.0);
                            assert!(y >= last, "at {i}/4096");
                            last = y;
                        }
                    }
                }

                #[test]
                fn cubic_harmonics_of_a_sine() {
                    for a in [0.25, 0.5, 1.0] {
                        let a3 = a * a * a;
                        for n in 1..12 {
                            let want = match n {
                                1 => a - a3 / 4.0,
                                3 => a3 / 12.0,
                                _ => 0.0,
                            };
                            close(sin_harmonic(wide($cubic), a, n), want, $tol);
                        }
                    }
                }

                #[test]
                fn harmonics_of_a_cosine_match_the_series() {
                    for a in [0.5, 1.0, 3.0] {
                        for n in 0..6 {
                            let m = 2 * n + 1;
                            close(cos_harmonic(wide($tanh), a, m), tanh_series(a, n), $tol);
                            close(
                                cos_harmonic(wide($algebraic), a, m),
                                algebraic_series(a, n),
                                $tol,
                            );
                            close(cos_harmonic(wide($arctan), a, m), arctan_series(a, n), $tol);
                            // Even harmonics are absent.
                            for f in [$tanh, $algebraic, $arctan] {
                                close(cos_harmonic(wide(f), a, m + 1), 0.0, $tol);
                            }
                        }
                    }
                }

                #[test]
                fn harmonics_of_a_quiet_cosine_match_the_low_order_series() {
                    // Vicanek, eqs. (5) and (16); what they leave out is below a^7/5. A harmonic
                    // smaller than the tolerance is skipped: comparing it would prove nothing.
                    for a in [0.01, 0.05, 0.1] {
                        let (a3, a5) = (libm::pow(a, 3.0), libm::pow(a, 5.0));
                        let tol = libm::pow(a, 7.0) / 5.0 + a * $tol;
                        let tanh = [a - a3 / 4.0 + a5 / 12.0, -a3 / 12.0 + a5 / 24.0, a5 / 120.0];
                        let algebraic = [
                            a - 3.0 * a3 / 8.0 + 15.0 * a5 / 64.0,
                            -a3 / 8.0 + 15.0 * a5 / 128.0,
                            3.0 * a5 / 128.0,
                        ];
                        for n in 0..3 {
                            let m = 2 * n + 1;
                            for (f, want) in
                                [($tanh as fn($t) -> $t, tanh[n]), ($algebraic, algebraic[n])]
                            {
                                if want.abs() > tol {
                                    close(cos_harmonic(wide(f), a, m), want, tol);
                                }
                            }
                        }
                    }
                }

                #[test]
                fn blocks_apply_the_gains_and_the_curve_to_every_sample() {
                    type Block = fn($t, $t, &mut [$t]);
                    let blocks: [Block; 4] = [$pcubic, $ptanh, $palgebraic, $parctan];
                    let mut rng = Rng(0xA076_1D64_78BD_642F);
                    let mut input = [0.0; 33];
                    for x in &mut input {
                        *x = (rng.next() >> 40) as $t / (1u32 << 22) as $t - 2.0;
                    }
                    input[5] = $t::NAN;
                    input[6] = $t::INFINITY;
                    input[7] = -$t::INFINITY;
                    for (process, f) in blocks.iter().zip(CURVES) {
                        for len in [0, 1, 2, 33] {
                            let mut buf = input;
                            process(1.7, 0.6, &mut buf[..len]);
                            for i in 0..33 {
                                let want = if i < len {
                                    0.6 * f(1.7 * input[i])
                                } else {
                                    input[i]
                                };
                                assert!(
                                    buf[i].to_bits() == want.to_bits()
                                        || (buf[i].is_nan() && want.is_nan())
                                );
                            }
                        }
                        // Gains that are not finite do not panic.
                        for g in [$t::NAN, $t::INFINITY, 0.0] {
                            process(g, g, &mut input.clone());
                        }
                    }
                }
            }
        };
    }

    clip_tests!(
        in_f64,
        f64,
        u64,
        1e-14,
        1e200,
        cubic_f64,
        tanh_f64,
        algebraic_f64,
        arctan_f64,
        process_cubic_f64,
        process_tanh_f64,
        process_algebraic_f64,
        process_arctan_f64
    );
    clip_tests!(
        in_f32,
        f32,
        u32,
        2e-7,
        1e30,
        cubic_f32,
        tanh_f32,
        algebraic_f32,
        arctan_f32,
        process_cubic_f32,
        process_tanh_f32,
        process_algebraic_f32,
        process_arctan_f32
    );
}
