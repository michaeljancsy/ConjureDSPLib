//! Poles of normalized analog low-pass filters (prototypes): Butterworth ([`butterworth_f64`]).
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
//! The return value is the gain. With `s` the Laplace variable, `p` a pole, `conj(p)` its
//! conjugate and `r` the real pole, the filter is
//!
//! ```text
//! H(s) = gain / (∏ over pairs of (s - p)·(s - conj(p)) · (s - r) for odd n)
//! ```
//!
//! When `n` is 0 or `poles` is too short, nothing is written and the return value is `0.0`,
//! which is never the gain of a filter.
//!
//! **Butterworth.** The low-pass with `|H(jω)|² = 1/(1 + ω^(2n))` (`j` the imaginary unit, `ω` the
//! frequency in radians per second), so `|H|² = 1/2`, about -3 dB, at 1 rad/s: the maximally flat
//! low-pass (a standard result, not proved in Lean) of S. Butterworth, "On the Theory of Filter
//! Amplifiers", *Experimental Wireless and the Wireless Engineer*, vol. 7, pp. 536–541, October
//! 1930, eqs. (1), (4) and (5). Its poles lie on the unit circle, at `e^(j·(2k + n - 1)·π/(2n))`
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
