//! Poles, zeros and gains of normalized analog low-pass filters (prototypes): Butterworth
//! ([`butterworth_f64`]), Chebyshev type I ([`chebyshev1_f64`]) and type II ([`chebyshev2_f64`]).
//! They are the starting point for low-, high- and band-pass filters: make sections of them with
//! [`analog::sections_from_poles_f64`](crate::analog::sections_from_poles_f64), move these to a
//! frequency with the transforms of [`analog`](crate::analog), and make them digital with
//! [`biquad::CoeffsF64::bilinear`](crate::biquad::CoeffsF64::bilinear), or
//! [`bilinear1`](crate::biquad::CoeffsF64::bilinear1) for the first-order section of an odd order.
//!
//! **Layout.** A filter of order `n` has `n / 2` conjugate pairs of poles and, when `n` is odd, a
//! real pole. The caller passes a slice `poles` of at least `n / 2 + n % 2` entries:
//!
//! - entry `i < n / 2` is the pole of pair `i` with positive imaginary part, standing for the
//!   pair. Pair 0 is the one nearest the imaginary axis;
//! - for odd `n`, entry `n / 2` is the real pole, with `im` exactly `0.0`;
//! - later entries are not touched.
//!
//! A filter with zeros also has a slice `zeros` of at least `n / 2` entries: entry `i < n / 2` is a
//! real `w`, standing for the zeros `±j·w` (`j` the imaginary unit) that belong with pole pair `i`;
//! later entries are not touched.
//!
//! The return value is the gain. With `s` the Laplace variable, `p` a pole, `conj(p)` its
//! conjugate and `r` the real pole, the filter is
//!
//! ```text
//! H(s) = gain / (∏ over pairs of (s - p)·(s - conj(p)) · (s - r) for odd n)
//! ```
//!
//! with, for a filter with zeros, `gain` multiplied by `s² + w²` for each pair.
//!
//! When `n` is 0 or a slice is too short, nothing is written and the return value is `0.0`.
//!
//! **Butterworth.** The low-pass with `|H(jω)|² = 1/(1 + ω^(2n))` (`ω` the frequency in radians per
//! second), so `|H|² = 1/2`, about -3 dB, at 1 rad/s: the maximally flat low-pass (a standard
//! result, not proved in Lean) of S. Butterworth, "On the Theory of Filter Amplifiers",
//! *Experimental Wireless and the Wireless Engineer*, vol. 7, pp. 536–541, October 1930, eqs. (1),
//! (4) and (5). Its poles lie on the unit circle, at `e^(j·(2k + n - 1)·π/(2n))`
//! for `k = 1, …, n` ("Butterworth filter", Wikipedia, section "Transfer function",
//! <https://en.wikipedia.org/wiki/Butterworth_filter>). With `k = i + 1` and
//! `θ_i = (2i + 1)·π/(2n)`, that is `-sin(θ_i) + j·cos(θ_i)`.
//!
//! [`butterworth_f64`] computes, each operation rounded in `f64`, in this order and grouping,
//! with `nf = n as f64` and `PI = core::f64::consts::PI`, for each `i < n / 2`:
//!
//! ```text
//! theta    = PI * ((2 * i + 1) as f64) / (2.0 * nf)
//! poles[i] = (-libm::sin(theta), libm::cos(theta))
//! ```
//!
//! For odd `n` the real pole is written as exactly `(-1.0, 0.0)`. The gain is `1.0`. The `f32`
//! function is the same in `f32`, with `sinf` and `cosf`. Meant for `1 <= n <= 64`.
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Prototype/`), under the assumptions in
//! `proofs/README.md`; each `_f64` theorem named here has an `_f32` version:
//!
//! - **Never panics, and computes exactly the operations above**, for any arguments: the first
//!   `n / 2 + n % 2` entries are the stated poles, the others are unchanged, and the result is
//!   `1.0`; when `n` is 0 or `poles` is too short, `poles` is unchanged and the result is `0.0`
//!   (`prototype.butterworth_f64_spec`). libm's `sin` and `cos` are modeled as unknown functions
//!   that always return.
//! - **Exact arithmetic**, for the formula with the real `sin` and `cos`: for `i < n / 2`, the pole
//!   has magnitude 1, a negative real part and a positive imaginary part
//!   (`prototype.norm_butterworthPole_real`, `prototype.butterworthPole_real_re_neg`,
//!   `prototype.butterworthPole_real_im_pos`), and the real part decreases as `i` grows, so pair 0
//!   is nearest the axis (`prototype.butterworthPole_real_re_lt`). For `n >= 1`, it is Wikipedia's
//!   pole above with `k = i + 1` (`prototype.butterworthPole_real_eq_exp`), and for odd `n` the
//!   formula at `i = n / 2` gives -1 (`prototype.butterworthPole_real_middle`). For `n >= 1`, with
//!   the poles in the layout above and a gain of 1, `H(s)·H(-s) = 1/(1 + (-s²)^n)` for every
//!   complex `s` (`prototype.butterworth_real_transfer_mul_neg`; where a denominator is zero,
//!   Lean's division gives zero on both sides) and `|H(jω)|² = 1/(1 + ω^(2n))` for every real `ω`
//!   (`prototype.butterworth_real_power`).
//!
//! Not proved: how close the stored poles are to the exact ones, which rests on the accuracy of
//! libm's `sin` and `cos`. For `n` from 1 to 64, each stored pole's magnitude is within `4e-16` of
//! 1 in `f64`, and within `2e-7` in `f32` (measured, not proved).
//!
//! **Chebyshev.** With `T_n` the Chebyshev polynomial of the first kind and
//! `ε = sqrt(10^(db/10) - 1)` the ripple factor of `db` decibels, so that `1/(1 + ε²)` is a level
//! of `-db` dB:
//!
//! - **Type I** ripples in the pass band. `|H(jω)|² = 1/(1 + ε²·T_n(ω)²)`, with `ε` of `ripple_db`:
//!   between `-ripple_db` and 0 dB for `|ω| <= 1`, and `-ripple_db` at 1 rad/s, the end of the pass
//!   band. At `ω = 0` it is 0 dB for odd `n` and `-ripple_db` for even `n`.
//! - **Type II** (inverse Chebyshev) ripples in the stop band. With `e` the ripple factor of
//!   `stop_db`, `|H(jω)|² = T_n(1/ω)²/(T_n(1/ω)² + e²)` for `ω ≠ 0`, and 1 at `ω = 0`:
//!   `-stop_db` at 1 rad/s, the start of the stop band, and at or below it for `|ω| >= 1`.
//!
//! The poles are those of D. Rowell, *2.161 Signal Processing: Continuous and Discrete*, Lecture 7
//! notes, MIT OpenCourseWare, Fall 2008, section 2 (eqs. (7)–(11), "Design Procedure" and section
//! 2.2;
//! <https://ocw.mit.edu/courses/2-161-signal-processing-continuous-and-discrete-fall-2008/4dc3c856841a896bbcb8726c3dd4b41b_lecture_07.pdf>),
//! and of "Chebyshev filter", Wikipedia, sections "Poles and zeroes"
//! (<https://en.wikipedia.org/wiki/Chebyshev_filter>). With `θ_i` as above and
//! `p'_i = -sinh(a)·sin(θ_i) + j·cosh(a)·cos(θ_i)`, the type I pole of pair `i` is `p'_i`, with
//! `a = asinh(1/ε)/n`; the type II one is `p'_i/|p'_i|²`, the conjugate of `1/p'_i`, with
//! `a = asinh(e)/n`, and its zeros are `±j/cos(θ_i)`. For odd `n` the real pole is `-sinh(a)`
//! (type I) or `-1/sinh(a)` (type II).
//!
//! [`chebyshev1_f64`] computes, each operation rounded in `f64`, in this order and grouping, with
//! `LN_10 = core::f64::consts::LN_10` and `theta` and `nf` as above:
//!
//! ```text
//! eps  = libm::sqrt(libm::expm1(ripple_db * LN_10 / 10.0))
//! a    = libm::asinh(1.0 / eps) / nf
//! sh   = libm::sinh(a),  ch = libm::cosh(a)
//! gain = 1.0 for odd n,  1.0 / libm::sqrt(1.0 + eps * eps) for even n
//! for each i < n / 2, in order:
//!     re       = -(sh * libm::sin(theta)),  im = ch * libm::cos(theta)
//!     poles[i] = (re, im)
//!     gain     = gain * (re * re + im * im)
//! for odd n:
//!     poles[n / 2] = (-sh, 0.0)
//!     gain         = gain * -(-sh)
//! ```
//!
//! and [`chebyshev2_f64`]:
//!
//! ```text
//! es   = libm::sqrt(libm::expm1(stop_db * LN_10 / 10.0))
//! a    = libm::asinh(es) / nf
//! sh   = libm::sinh(a),  ch = libm::cosh(a)
//! gain = 1.0
//! for each i < n / 2, in order:
//!     c        = libm::cos(theta)
//!     pr       = -(sh * libm::sin(theta)),  pi = ch * c,  m = pr * pr + pi * pi
//!     re       = pr / m,  im = pi / m,  w = 1.0 / c
//!     poles[i] = (re, im),  zeros[i] = w
//!     gain     = gain * ((re * re + im * im) / (w * w))
//! for odd n:
//!     poles[n / 2] = (-(1.0 / sh), 0.0)
//!     gain         = gain * -(-(1.0 / sh))
//! ```
//!
//! The `f32` functions are the same in `f32`, with `sqrtf`, `expm1f`, `asinhf`, `sinhf`, `coshf`,
//! `sinf` and `cosf`. Meant for `1 <= n <= 64` and `ripple_db` or `stop_db` finite and above 0.
//! Far outside the typical levels (above about 3082 dB, or 385 dB in `f32`, where `expm1`
//! overflows, or so close to 0 that it rounds to 0), and for other values, the results may be 0,
//! infinite or NaN (measured, not proved).
//!
//! Proved in Lean, as above:
//!
//! - **Never panics, and computes exactly the operations above**, for any arguments, and leaves the
//!   other entries unchanged; when `n` is 0 or a slice is too short, every slice is unchanged and
//!   the result is `0.0` (`prototype.chebyshev1_f64_spec`, `prototype.chebyshev2_f64_spec`). libm's
//!   functions are modeled as unknown functions that always return.
//! - **Exact arithmetic**, for the formulas with real functions, `n >= 1`, `ε > 0` and `e > 0`: the
//!   responses above, for every real `ω` (`prototype.chebyshev1_real_power`,
//!   `prototype.chebyshev2_real_power`, `prototype.chebyshev2_real_at_zero`; `T_n(0)²` is 0 for odd
//!   `n` and 1 for even `n`, `prototype.chebyshevT_real_zero_sq`), with their bounds in the pass
//!   band or stop band and their values at 1 rad/s (`prototype.chebyshev1_real_pass_band`,
//!   `prototype.chebyshev1_real_edge`, `prototype.chebyshev2_real_stop_band`,
//!   `prototype.chebyshev2_real_edge`); `1/(1 + ε²) = 10^(-db/10)` for `db >= 0`
//!   (`prototype.rippleFactor_real_power`); the type I gain is `1/(2^(n-1)·ε)`
//!   (`prototype.chebyshev1Gain_real_eq`); the type II poles of the pairs are the conjugates of
//!   `1/p'_i`, and for odd `n` the formulas at `i = n / 2` give the real poles above
//!   (`prototype.chebyshev2Pole_real_eq`, `prototype.chebyshevPole_real_middle`,
//!   `prototype.chebyshev2Pole_real_middle`); the poles have negative real parts, those of the
//!   pairs positive imaginary parts, and pair 0 is nearest the axis
//!   (`prototype.chebyshev1Pole_real_re_neg`, `prototype.chebyshevPole_real_im_pos`,
//!   `prototype.chebyshevPole_real_re_lt`, `prototype.chebyshev2Pole_real_re_neg`,
//!   `prototype.chebyshev2Pole_real_im_pos`, `prototype.chebyshev2Pole_real_re_lt`); and `H` is 0
//!   at the type II zeros, which are above 1 rad/s (`prototype.chebyshev2_real_zero`,
//!   `prototype.one_lt_chebyshev2Zero_real`).
//!
//! Not proved: how close the stored values are to the exact ones, which rests on the accuracy of
//! libm's functions. For `n` from 1 to 12, `|H(j)|²` evaluated in `f64` from the stored `f64`
//! values is within a relative `1e-12` of `1/(1 + ε²)` for ripples of 0.01, 0.5 and 3 dB, and
//! within `1e-10` of `1/(1 + e²)` for attenuations of 20, 60 and 120 dB (measured, not proved).
//!
//! ```
//! use conjure_dsp_lib::{analog, complex::ComplexF64, prototype};
//!
//! // A fifth-order Butterworth low-pass at 1 rad/s: two pairs and a real pole.
//! let n = 5;
//! let mut poles = [ComplexF64::default(); 3];
//! let gain = prototype::butterworth_f64(n, &mut poles);
//!
//! let mut sections = [analog::SectionF64::default(); 3];
//! analog::sections_from_poles_f64(&poles, &[], gain, n % 2 == 1, &mut sections);
//! let half = analog::cascade_power_f64(&sections, 1.0);
//! assert!((half - 0.5).abs() < 1e-14);
//! ```
//!
//! Call these through the module, as `prototype::butterworth_f64`.

mod butterworth;
pub use butterworth::{butterworth_f32, butterworth_f64};

mod chebyshev;
pub use chebyshev::{chebyshev1_f32, chebyshev1_f64, chebyshev2_f32, chebyshev2_f64};

/// The number of entries of `poles` a filter of order `n` needs: `n / 2 + n % 2`, which cannot
/// overflow.
fn pole_count(n: usize) -> usize {
    n / 2 + n % 2
}

/// The angle `θ_i` of pair `i` of a filter of order `n`, in `f64`:
/// `PI * ((2 * i + 1) as f64) / (2.0 * (n as f64))`. For `i < n / 2`, `2 * i + 1` cannot overflow.
fn pair_angle_f64(n: usize, i: usize) -> f64 {
    core::f64::consts::PI * ((2 * i + 1) as f64) / (2.0 * (n as f64))
}

/// The angle `θ_i` of pair `i` of a filter of order `n`, in `f32`: the same as
/// [`pair_angle_f64`].
fn pair_angle_f32(n: usize, i: usize) -> f32 {
    core::f32::consts::PI * ((2 * i + 1) as f32) / (2.0 * (n as f32))
}

/// The ripple factor of `db` decibels, `sqrt(10^(db/10) - 1)`, in `f64`:
/// `libm::sqrt(libm::expm1(db * LN_10 / 10.0))`, multiplication first
/// (`prototype.ripple_factor_f64_eq`).
fn ripple_factor_f64(db: f64) -> f64 {
    libm::sqrt(libm::expm1(db * core::f64::consts::LN_10 / 10.0))
}

/// The ripple factor of `db` decibels, in `f32`: the same as [`ripple_factor_f64`] in `f32`, with
/// `sqrtf` and `expm1f` (`prototype.ripple_factor_f32_eq`).
fn ripple_factor_f32(db: f32) -> f32 {
    libm::sqrtf(libm::expm1f(db * core::f32::consts::LN_10 / 10.0))
}
