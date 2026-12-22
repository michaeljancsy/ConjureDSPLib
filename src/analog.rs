//! Analog (Laplace-domain) filter sections of order one or two, [`SectionF64`] and
//! [`SectionF32`], and their frequency response: `H(jω)`, the squared magnitude `|H(jω)|²`, and
//! the same for a cascade (sections in series).
//!
//! **The section.** A section is the transfer function
//!
//! ```text
//! H(s) = (n2·s² + n1·s + n0) / (d2·s² + d1·s + d0)
//! ```
//!
//! Each coefficient's digit is the power of `s` it multiplies: `n2` and `d2` multiply `s²`. A
//! first-order section has `n2 = d2 = 0`. `s` is the Laplace variable and `j` the imaginary unit.
//! The frequency `w` (`ω`) is in radians per second, or in any unit the coefficients are designed
//! for (for a prototype normalized to a cutoff of 1, `w` is the frequency divided by the cutoff).
//! A cascade is a slice of sections in series; its transfer function is the product of theirs
//! (J. O. Smith III, *Introduction to Digital Filters with Audio Applications*, W3K Publishing,
//! 2007, "Series and Parallel Transfer Functions", subsection "Series Case"; a standard result,
//! not proved in Lean). On `s = jω` a transfer function is evaluated as
//! a ratio of complex numbers (A. Antoniou, *Digital Signal Processing: Signals, Systems, and
//! Filters*, McGraw-Hill, 2005, ch. 10).
//!
//! **What each function computes.** On `s = jω`, `(jω)² = -ω²`, so, each operation rounded in
//! `f64`, in this order and grouping:
//!
//! ```text
//! w2 = w * w
//! nr = n0 - n2 * w2        ni = n1 * w
//! dr = d0 - d2 * w2        di = d1 * w
//! response_f64(s, w) = complex::div_f64((nr, ni), (dr, di))
//! power_f64(s, w)    = (nr * nr + ni * ni) / (dr * dr + di * di)
//! ```
//!
//! [`cascade_response_f64`] starts from `h = (1, 0)` and, for each section in index order, sets
//! `h = complex::mul_f64(h, response_f64(section, w))`; [`cascade_power_f64`] starts from
//! `p = 1.0` and sets `p = p * power_f64(section, w)`. An empty cascade gives `(1, 0)` and `1.0`.
//! The squared magnitude is computed from the real and imaginary parts, not from the expanded
//! polynomial `n2²·w⁴ + (n1² - 2·n2·n0)·w² + n0²`, whose middle coefficient can cancel. The level
//! in decibels is `10·log10(|H|²)`, left to the caller. The `f32` functions are the same in
//! `f32`.
//!
//! **When the computed denominator is zero.** When the computed `dr` and `di` are both zero
//! (for example at a pole on the axis whose frequency is exactly representable), `response_f64`
//! divides by zero and gives NaN in both parts; when `dr * dr + di * di` is zero (such a pole, or
//! underflow), `power_f64` gives `+∞` for a positive numerator and NaN for a zero one (follows
//! from IEEE 754 rounding, not proved; checked by the tests). Nothing is checked at run time (a
//! property of the code, not proved).
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Analog/`), under the assumptions in `proofs/README.md`,
//! with `N2`, `N1`, `N0`, `D2`, `D1`, `D0`, `W` the values of `n2`, `n1`, `n0`, `d2`, `d1`, `d0`,
//! `w`, `u = 2^-53` and `η = 2^-1075` in `f64` (`u = 2^-24`, `η = 2^-150` in `f32`); each
//! `_f64` theorem named here has an `_f32` version:
//!
//! - **Never panics, and computes exactly the operations above**, for any arguments, an empty
//!   cascade included, with the cascade a left-to-right product over the slice
//!   (`analog.response_f64_eq`, `analog.power_f64_eq`, `analog.cascade_response_f64_spec`,
//!   `analog.cascade_power_f64_spec`). `response_f64` calls
//!   `complex::div_f64`, which calls libm's `ilogb` and `scalbn`; the proofs model them as
//!   unknown functions that always return.
//! - **Exact arithmetic.** On real numbers, the formula of `response` is `H(s)` at `s = jω`
//!   (Mathlib's complex numbers), and that of `power` is the squared magnitude of the formula of
//!   `response`, when `(D0 - D2·W², D1·W)` is not zero in exact arithmetic
//!   (`analog.response_real_eq`, `analog.power_real_eq`). The cascade's power formula is the
//!   product of the sections' powers, for any list (`analog.cascadePower_real_eq`). When no
//!   section's denominator at `s = jω` is zero in exact arithmetic, the cascade's response
//!   formula is the product of the sections' `H(jω)`, and its power is the squared magnitude of
//!   its response (`analog.cascadeResponse_real_eq`, `analog.cascadePower_real_eq_normSq`).
//! - **Error of the numerator and denominator of `power`.** Let `NUM = (N0 - N2·W²)² + (N1·W)²`,
//!   `S_N = (|N0| + |N2|·W²)² + (N1·W)²`, `β_N = (2·|N2| + 3)·η` and
//!   `E_N = 12u·S_N + 4·β_N·(|N0| + |N2|·W² + |N1·W|) + 5·β_N² + 4η`. When the computed
//!   `nr * nr + ni * ni` is finite, its value is within `E_N` of `NUM`
//!   (`analog.magSq_f64_error`). When `N0·N2 <= 0`, so that `n0 - n2 * w2` does not cancel,
//!   `S_N = NUM` and the bound is relative: `12u·NUM` plus the underflow terms
//!   (`analog.magSqSize_real_eq_of_no_cancel`). The same holds for the denominator, with `DEN`,
//!   `S_D`, `β_D` and `E_D` from `D2`, `D1`, `D0`.
//! - **Error of `power`.** When, in addition, the computed denominator and `power_f64` itself are
//!   finite and `E_D < DEN`, the value of `power_f64` is within
//!   `u·P + (1 + u)·(E_N + P·E_D)/(DEN - E_D) + η` of `P = NUM/DEN` (`analog.power_f64_error`).
//!
//! Not proved: an error bound for `response_f64` or the cascades against exact arithmetic on
//! the coefficients. `response_f64` is `complex::div_f64` of the computed `(nr, ni)` and
//! `(dr, di)`, so the division's error bounds (`complex.cdiv_f64_re_error`,
//! `complex.cdiv_f64_im_error`) apply to it against exact division of those computed parts, under
//! their conditions. When finite, `nr` is within `4u·(|N0| + |N2|·W²) + (2·|N2| + 3)·η` of
//! `N0 - N2·W²` (`analog.magPart_f64_error`), and the same for `dr`; `ni` and `di` are each one
//! rounded product.
//!
//! **Constant-slope filters.** [`fractional_slope_f64`] writes the sections of a filter whose
//! magnitude approximately follows a straight line of slope `alpha` (about `6.02·alpha` dB per
//! octave, `-1 < alpha < 1`) across a band, from interleaved real poles and zeros, and
//! [`fractional_slope_slope_f64`] gives the slope at one frequency; their documentation says what
//! they compute and what is proved.
//!
//! **Butterworth shelving filters.** [`butterworth_low_shelf_f64`] writes the sections of a low
//! shelf of any order with its corner at 1 rad/s; the frequency transformations below place it, as
//! a low shelf, a high shelf or a band shelf (a peaking filter). Its documentation says what it
//! computes and what is proved.
//!
//! **Frequency transformations.** A normalized analog low-pass prototype (cutoff 1 rad/s), given
//! as a cascade of first- and second-order sections, becomes a low-pass or a high-pass with cutoff
//! `w0` ([`lp_to_lp_f64`], [`lp_to_hp_f64`]), or a band-pass centered on `w0` with quality factor
//! `q` ([`lp_to_bp_f64`]), by a substitution for `s` (A. Antoniou, *Digital Signal Processing:
//! Signals, Systems, and Filters*, McGraw-Hill, 2005, §10.8, "Analog-Filter Transformations";
//! "Prototype filter", Wikipedia, sections "Lowpass to highpass" and "Lowpass to bandpass"):
//!
//! ```text
//! low-pass    s → s/w0
//! high-pass   s → w0/s
//! band-pass   s → (s² + w0²)/(B·s),  B = w0/q,  the same as q·(s/w0 + w0/s)
//! ```
//!
//! A section is first-order when `n2 == 0.0 && d2 == 0.0` (IEEE comparisons, so `-0.0` counts as
//! zero) and second-order otherwise. The output sections, each operation rounded in `f64`,
//! products grouped from the left (`n0 * w0 * w0` is `(n0 * w0) * w0`), with `b = w0 / q` and
//! `w2 = w0 * w0`:
//!
//! ```text
//! lp_to_lp_f64, any section:    (n2, n1 * w0, n0 * w0 * w0) / (d2, d1 * w0, d0 * w0 * w0)
//! lp_to_hp_f64, first-order:    (0, n0, n1 * w0) / (0, d0, d1 * w0)
//!               second-order:   (n0, n1 * w0, n2 * w0 * w0) / (d0, d1 * w0, d2 * w0 * w0)
//! lp_to_bp_f64, first-order:    (n1, n0 * b, n1 * w0 * w0) / (d1, d0 * b, d1 * w0 * w0)
//!               second-order:   two sections X, Y, below
//! ```
//!
//! For a second-order section, `F(c2, c1, c0)` splits the quadratic `c2·x² + c1·x + c0` into
//! `(e1, e0, f1, f0)`, with [`complex::quad_roots_f64`] (its roots `x1`, `x2`) and the operations
//! of [`crate::complex`]:
//!
//! ```text
//! r1, r2 = x1, x2 of quad_roots_f64((c2, 0), (c1, 0), (c0, 0))
//! if r1.im == 0.0:  e1 = -(r1.re * b),  e0 = w2,  f1 = -(r2.re * b),  f0 = w2
//! otherwise:        ρ1, ρ2 = x1, x2 of quad_roots_f64((1, 0), neg(scale(r1, b)), (w2, 0))
//!                   e1 = (-2.0) * ρ1.re, e0 = norm_sqr(ρ1), f1 = (-2.0) * ρ2.re, f0 = norm_sqr(ρ2)
//! ```
//!
//! With `(e1, e0, f1, f0) = F(d2, d1, d0)`, `X` has the denominator `(d2, d2 * e1, d2 * e0)` and
//! `Y` the denominator `(1, f1, f0)`. The numerators:
//!
//! ```text
//! n2 != 0.0:              (e1', e0', f1', f0') = F(n2, n1, n0)
//!                         X: (n2, n2 * e1', n2 * e0'),   Y: (1, f1', f0')
//! n2 == 0.0, n1 != 0.0:   X: (n1, n0 * b, n1 * w2),      Y: (0, b, 0)
//! n2 == 0.0, n1 == 0.0:   X: (0, n0 * b, 0),             Y: (0, b, 0)
//! ```
//!
//! So numerator factor `X` goes with denominator factor `X`, and `Y` with `Y`. The reason: with
//! `S = (s² + w0²)/(B·s)`, `B·s·(S - r) = s² - r·B·s + w0²`, so each root `r` of the prototype's
//! quadratic gives that factor. A real `r` gives a real section directly. A complex `r1` (then
//! `r2 = conj(r1)` in exact arithmetic; the computed `r2` is not used) gives a factor with complex
//! coefficients, whose roots `ρ1`, `ρ2`, with their conjugates, make two real sections
//! `(s - ρ)(s - conj(ρ)) = s² - 2·Re(ρ)·s + |ρ|²`. A zero of the prototype at infinity becomes
//! zeros at 0 and at infinity, the factor `(0, b, 0)`. Each prototype pole `p` becomes the two
//! roots of `s² - p·B·s + w0²`: a real pole stays real or becomes a conjugate pair, and a
//! conjugate pair becomes two conjugate pairs (worked out outside Lean, not proved).
//!
//! [`sections_from_poles_f64`] makes the prototype's sections from one pole `p` per conjugate pair
//! (the one in the upper half-plane), then the real pole of an odd order, and optionally a value
//! `z` per pair for zeros at `±j·z`, each operation rounded in `f64`:
//!
//! ```text
//! pair i:     (1, 0, z * z) with z = zeros[i] if i < zeros.len(), else (0, 0, 1),
//!             over (1, (-2.0) * p.re, p.re * p.re + p.im * p.im)        (s - p)(s - conj(p))
//! real pole:  (0, 0, 1) / (0, 1, -p.re)                                  1/(s - Re(p))
//! gain:       the first section's numerator becomes (n2 * gain, n1 * gain, n0 * gain)
//! ```
//!
//! **Buffers.** Each function writes its sections to the start of `out` and returns how many it
//! needs: `proto.len()` for the low-pass and high-pass, [`bp_sections_needed_f64`] (1 per
//! first-order section, 2 per other section) for the band-pass, and `poles.len()` from poles.
//! When `out` is shorter, it writes nothing and returns the same number, so the caller can size a
//! buffer; sections of `out` past that number are left as they were. A `proto` longer than
//! `usize::MAX / 2` gives `usize::MAX` for the band-pass and writes nothing.
//!
//! **Intended range.** Finite coefficients, `w0 > 0`, `q > 0`, and sections either first-order
//! with `d1 ≠ 0` or second-order with `d2 ≠ 0`; for the band-pass, the products in
//! [`complex::quad_roots_f64`] must stay in its intended range (normal numbers). Outside it the
//! results may be infinite or NaN; nothing is checked at run time (a property of the code, not
//! proved). For example, `w0 * w0` overflows to `+∞` for `w0` above about `1.3e154` (`1.8e19` in
//! `f32`), and `q = 0` gives `b = ±∞` (follows from IEEE 754 rounding, not proved); `d2 = 0` with
//! `n2 ≠ 0` is treated as second-order, and then `X`'s `d2` is 0 and its `d1`, `d0` are each zero
//! or NaN, so its response is infinite or NaN (a property of the code, not proved; checked by the
//! tests for one finite case).
//!
//! **Accuracy (measured, not proved).** At the sections, `w0`, `q` and frequencies the tests list,
//! each transform's `|H(jω)|²` is within a relative `1e-13` of the prototype's for low-pass and
//! high-pass, `1e-12` for band-pass and `1e-4` in `f32`, and the band-pass poles of the
//! Butterworth prototype are within `1e-14·|ρ|`.
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Analog/Transform*.lean`), under the assumptions in
//! `proofs/README.md`; each `_f64` theorem named here has an `_f32` version:
//!
//! - **Never panics, and computes exactly the operations above**, for any arguments; returns the
//!   number of sections needed; `out` is unchanged when it is too short, and otherwise its first
//!   sections are the stated formulas of the prototype's sections, in order, and the rest are
//!   unchanged (`analog.lp_to_lp_f64_spec`, `analog.lp_to_hp_f64_spec`,
//!   `analog.bp_sections_needed_f64_spec`, `analog.lp_to_bp_f64_spec`,
//!   `analog.sections_from_poles_f64_spec`). The band-pass calls [`complex::quad_roots_f64`],
//!   which calls libm's `sqrt`, `hypot`, `ilogb` and `scalbn`; the proofs model them as unknown
//!   functions that always return.
//! - **Exact arithmetic**, on real numbers and Mathlib's complex numbers, for each section of the
//!   formulas above with exact operations, wherever the prototype's denominator at the substituted
//!   point is nonzero: `H_out(s) = H_in(s/w0)` for `w0 ≠ 0` (`analog.lpSection_real_transfer`);
//!   `H_out(s) = H_in(w0/s)` for `w0 ≠ 0` and `s ≠ 0`, first- and second-order
//!   (`analog.hpSection_real_transfer`); for `b ≠ 0` and `s ≠ 0`, a first-order section's
//!   `H_out(s) = H_in((s² + w0²)/(b·s))` (`analog.bpFirst_real_transfer`), and for a second-order
//!   section with `d2 ≠ 0`, when `r1`, `r2` are exact roots of the denominator's quadratic and, if
//!   `r1` is not real, `ρ1`, `ρ2` exact roots of `s² - r1·b·s + w0²` (and the same for the
//!   numerator's when `n2 ≠ 0`), `H_X(s)·H_Y(s) = H_in((s² + w0²)/(b·s))`
//!   (`analog.bpSecond_real_transfer`). On the axis, for `ω ≠ 0`, `w0 ≠ 0`, `q ≠ 0` and
//!   `b = w0/q`, the band-pass section, or the product of two under the same conditions on `d2`
//!   and the roots, at `s = jω` equals `H_in(j·q·(ω/w0 - w0/ω))` (`analog.bpFirst_real_axis`,
//!   `analog.bpSecond_real_axis`). From poles, for every complex `s`: a pair's denominator is
//!   `(s - p)(s - conj(p))`, a pair's numerator with `z` is `(s - j·z)(s + j·z)`, the real pole's
//!   denominator is `s - Re(p)`, and, where `H` is defined, the gain multiplies `H`
//!   (`analog.poleSection_real_pair_den`, `analog.poleSection_real_zero_num`,
//!   `analog.poleSection_real_real_den`, `analog.gainNum_real_transfer`). Lean's division by zero
//!   gives zero, so the theorems also hold, trivially, where a denominator is zero.
//!
//! Not proved: an error bound for any of the computed sections against exact arithmetic.
//!
//! **Band edges and bandwidth.** [`band_edges_f64`] gives the two edge frequencies of a band from
//! its center frequency and `Q`, and [`q_from_edges_f64`] the center and `Q` from the edges;
//! [`octaves_from_q_f64`] and [`q_from_octaves_f64`] convert between `Q` and the bandwidth in
//! octaves. The documentation of [`band_edges_f64`] says what they compute and what is proved.
//!
//! Call these through the module, as `analog::power_f32`.

use crate::complex::{self, ComplexF32, ComplexF64};

pub mod cookbook;

mod band;
pub use band::{
    band_edges_f32, band_edges_f64, octaves_from_q_f32, octaves_from_q_f64, q_from_edges_f32,
    q_from_edges_f64, q_from_octaves_f32, q_from_octaves_f64,
};

mod extrema;
pub use extrema::{extrema_f32, extrema_f64, ExtremaF32, ExtremaF64, ExtremumF32, ExtremumF64};

mod shelf;
pub use shelf::{butterworth_low_shelf_f32, butterworth_low_shelf_f64, shelf_sections_needed};

mod slope;
pub use slope::{
    fractional_slope_f32, fractional_slope_f64, fractional_slope_slope_f32,
    fractional_slope_slope_f64,
};

mod transform;
pub use transform::{
    bp_sections_needed_f32, bp_sections_needed_f64, lp_to_bp_f32, lp_to_bp_f64, lp_to_hp_f32,
    lp_to_hp_f64, lp_to_lp_f32, lp_to_lp_f64, sections_from_poles_f32, sections_from_poles_f64,
};

/// An analog filter section `(n2·s² + n1·s + n0) / (d2·s² + d1·s + d0)`, in `f64`. A
/// first-order section has `n2 = d2 = 0`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct SectionF64 {
    /// The numerator's coefficient of `s²`.
    pub n2: f64,
    /// The numerator's coefficient of `s`.
    pub n1: f64,
    /// The numerator's constant term.
    pub n0: f64,
    /// The denominator's coefficient of `s²`.
    pub d2: f64,
    /// The denominator's coefficient of `s`.
    pub d1: f64,
    /// The denominator's constant term.
    pub d0: f64,
}

/// An analog filter section `(n2·s² + n1·s + n0) / (d2·s² + d1·s + d0)`, in `f32`. A
/// first-order section has `n2 = d2 = 0`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct SectionF32 {
    /// The numerator's coefficient of `s²`.
    pub n2: f32,
    /// The numerator's coefficient of `s`.
    pub n1: f32,
    /// The numerator's constant term.
    pub n0: f32,
    /// The denominator's coefficient of `s²`.
    pub d2: f32,
    /// The denominator's coefficient of `s`.
    pub d1: f32,
    /// The denominator's constant term.
    pub d0: f32,
}

/// `H(jω)` of one section, in `f64`: with `w2 = w * w`,
/// `complex::div_f64((n0 - n2 * w2, n1 * w), (d0 - d2 * w2, d1 * w))`
/// (`analog.response_f64_eq`).
pub fn response_f64(s: &SectionF64, w: f64) -> ComplexF64 {
    let w2 = w * w;
    let num = ComplexF64 {
        re: s.n0 - s.n2 * w2,
        im: s.n1 * w,
    };
    let den = ComplexF64 {
        re: s.d0 - s.d2 * w2,
        im: s.d1 * w,
    };
    complex::div_f64(num, den)
}

/// `|H(jω)|²` of one section, in `f64`: with `w2 = w * w`, `nr = n0 - n2 * w2`, `ni = n1 * w`,
/// `dr = d0 - d2 * w2` and `di = d1 * w`, `(nr * nr + ni * ni) / (dr * dr + di * di)`
/// (`analog.power_f64_eq`).
pub fn power_f64(s: &SectionF64, w: f64) -> f64 {
    let w2 = w * w;
    let nr = s.n0 - s.n2 * w2;
    let ni = s.n1 * w;
    let dr = s.d0 - s.d2 * w2;
    let di = s.d1 * w;
    (nr * nr + ni * ni) / (dr * dr + di * di)
}

/// `H(jω)` of a cascade, in `f64`: starting from `(1, 0)`, multiplied by
/// [`response_f64`] of each section in index order with `complex::mul_f64`; `(1, 0)` for an
/// empty slice (`analog.cascade_response_f64_spec`).
pub fn cascade_response_f64(sections: &[SectionF64], w: f64) -> ComplexF64 {
    let mut h = ComplexF64 { re: 1.0, im: 0.0 };
    let mut i = 0;
    while i < sections.len() {
        h = complex::mul_f64(h, response_f64(&sections[i], w));
        i += 1;
    }
    h
}

/// `|H(jω)|²` of a cascade, in `f64`: starting from `1.0`, multiplied by [`power_f64`] of each
/// section in index order; `1.0` for an empty slice (`analog.cascade_power_f64_spec`).
pub fn cascade_power_f64(sections: &[SectionF64], w: f64) -> f64 {
    let mut p = 1.0;
    let mut i = 0;
    while i < sections.len() {
        p *= power_f64(&sections[i], w);
        i += 1;
    }
    p
}

/// `H(jω)` of one section, in `f32`: the same as [`response_f64`], with `complex::div_f32`
/// (`analog.response_f32_eq`).
pub fn response_f32(s: &SectionF32, w: f32) -> ComplexF32 {
    let w2 = w * w;
    let num = ComplexF32 {
        re: s.n0 - s.n2 * w2,
        im: s.n1 * w,
    };
    let den = ComplexF32 {
        re: s.d0 - s.d2 * w2,
        im: s.d1 * w,
    };
    complex::div_f32(num, den)
}

/// `|H(jω)|²` of one section, in `f32`: the same as [`power_f64`] (`analog.power_f32_eq`).
pub fn power_f32(s: &SectionF32, w: f32) -> f32 {
    let w2 = w * w;
    let nr = s.n0 - s.n2 * w2;
    let ni = s.n1 * w;
    let dr = s.d0 - s.d2 * w2;
    let di = s.d1 * w;
    (nr * nr + ni * ni) / (dr * dr + di * di)
}

/// `H(jω)` of a cascade, in `f32`: the same as [`cascade_response_f64`], with
/// `complex::mul_f32` (`analog.cascade_response_f32_spec`).
pub fn cascade_response_f32(sections: &[SectionF32], w: f32) -> ComplexF32 {
    let mut h = ComplexF32 { re: 1.0, im: 0.0 };
    let mut i = 0;
    while i < sections.len() {
        h = complex::mul_f32(h, response_f32(&sections[i], w));
        i += 1;
    }
    h
}

/// `|H(jω)|²` of a cascade, in `f32`: the same as [`cascade_power_f64`]
/// (`analog.cascade_power_f32_spec`).
pub fn cascade_power_f32(sections: &[SectionF32], w: f32) -> f32 {
    let mut p = 1.0;
    let mut i = 0;
    while i < sections.len() {
        p *= power_f32(&sections[i], w);
        i += 1;
    }
    p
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

        /// A finite `f64` of random sign and mantissa, with the exponent between `-e` and `e`.
        fn finite_f64(&mut self, e: i32) -> f64 {
            let m = (self.next() >> 11) as f64 / (1u64 << 53) as f64; // in [0, 1)
            let k = (self.next() % (2 * e as u64 + 1)) as i32 - e;
            let s = if self.next() & 1 == 0 { 1.0 } else { -1.0 };
            s * (1.0 + m) * f64::from_bits(((1023 + k) as u64) << 52)
        }

        /// A section with random coefficients of exponent between `-e` and `e`.
        fn section_f64(&mut self, e: i32) -> SectionF64 {
            SectionF64 {
                n2: self.finite_f64(e),
                n1: self.finite_f64(e),
                n0: self.finite_f64(e),
                d2: self.finite_f64(e),
                d1: self.finite_f64(e),
                d0: self.finite_f64(e),
            }
        }

        fn section_f32(&mut self, e: i32) -> SectionF32 {
            let s = self.section_f64(e);
            SectionF32 {
                n2: s.n2 as f32,
                n1: s.n1 as f32,
                n0: s.n0 as f32,
                d2: s.d2 as f32,
                d1: s.d1 as f32,
                d0: s.d0 as f32,
            }
        }
    }

    /// `|x - y|` in units of `eps·|y|`.
    fn rel_f64(x: f64, y: f64) -> f64 {
        (x - y).abs() / (y.abs() * f64::EPSILON)
    }

    fn rel_f32(x: f32, y: f32) -> f64 {
        (x as f64 - y as f64).abs() / (y.abs() as f64 * f32::EPSILON as f64)
    }

    fn sec64(n: [f64; 3], d: [f64; 3]) -> SectionF64 {
        SectionF64 {
            n2: n[0],
            n1: n[1],
            n0: n[2],
            d2: d[0],
            d1: d[1],
            d0: d[2],
        }
    }

    fn sec32(n: [f32; 3], d: [f32; 3]) -> SectionF32 {
        SectionF32 {
            n2: n[0],
            n1: n[1],
            n0: n[2],
            d2: d[0],
            d1: d[1],
            d0: d[2],
        }
    }

    #[test]
    fn second_order_low_pass_closed_forms() {
        for q in [0.5, 0.6, 1.0, 2.5, 10.0] {
            let s = sec64([0.0, 0.0, 1.0], [1.0, 1.0 / q, 1.0]);
            assert!(rel_f64(power_f64(&s, 1.0), q * q) <= 4.0, "{q}");
            assert_eq!(power_f64(&s, 0.0), 1.0);
            let mut w = 1.0 / 64.0;
            while w < 64.0 {
                let exact = 1.0 / ((1.0 - w * w) * (1.0 - w * w) + w * w / (q * q));
                assert!(rel_f64(power_f64(&s, w), exact) <= 16.0, "{q} {w}");
                w *= 1.1;
            }

            let qf = q as f32;
            let s = sec32([0.0, 0.0, 1.0], [1.0, 1.0 / qf, 1.0]);
            assert!(rel_f32(power_f32(&s, 1.0), qf * qf) <= 4.0, "{q}");
            assert_eq!(power_f32(&s, 0.0), 1.0);
            let mut w = 1.0f32 / 64.0;
            while w < 64.0 {
                let exact = 1.0 / ((1.0 - w * w) * (1.0 - w * w) + w * w / (qf * qf));
                assert!(rel_f32(power_f32(&s, w), exact) <= 16.0, "{q} {w}");
                w *= 1.1;
            }
        }
    }

    #[test]
    fn notch_and_all_pass_closed_forms() {
        for q in [0.5, 0.6, 1.0, 2.5, 10.0] {
            let notch = sec64([1.0, 0.0, 1.0], [1.0, 1.0 / q, 1.0]);
            assert_eq!(power_f64(&notch, 1.0), 0.0);
            let all_pass = sec64([1.0, -1.0 / q, 1.0], [1.0, 1.0 / q, 1.0]);
            let qf = q as f32;
            let notch32 = sec32([1.0, 0.0, 1.0], [1.0, 1.0 / qf, 1.0]);
            assert_eq!(power_f32(&notch32, 1.0), 0.0);
            let all_pass32 = sec32([1.0, -1.0 / qf, 1.0], [1.0, 1.0 / qf, 1.0]);
            let mut w = 1.0 / 1024.0;
            while w < 1024.0 {
                assert!(rel_f64(power_f64(&all_pass, w), 1.0) <= 4.0, "{q} {w}");
                assert!(
                    rel_f32(power_f32(&all_pass32, w as f32), 1.0) <= 4.0,
                    "{q} {w}"
                );
                w *= 1.1;
            }
        }
    }

    #[test]
    fn first_order_low_pass_at_its_corner() {
        let s = sec64([0.0, 0.0, 1.0], [0.0, 1.0, 1.0]);
        assert_eq!(power_f64(&s, 1.0), 0.5);
        let h = response_f64(&s, 1.0);
        // Phase -π/4: equal and opposite parts.
        assert_eq!(h, ComplexF64::new(0.5, -0.5));

        let s = sec32([0.0, 0.0, 1.0], [0.0, 1.0, 1.0]);
        assert_eq!(power_f32(&s, 1.0), 0.5);
        assert_eq!(response_f32(&s, 1.0), ComplexF32::new(0.5, -0.5));
    }

    #[test]
    fn empty_cascade() {
        assert_eq!(cascade_response_f64(&[], 3.0), ComplexF64::new(1.0, 0.0));
        assert_eq!(cascade_power_f64(&[], 3.0), 1.0);
        assert_eq!(cascade_response_f32(&[], 3.0), ComplexF32::new(1.0, 0.0));
        assert_eq!(cascade_power_f32(&[], 3.0), 1.0);
    }

    #[test]
    fn pole_on_the_axis() {
        // d0 - d2·w² = 0 and d1 = 0 at w = 1.
        let s = sec64([0.0, 0.0, 1.0], [1.0, 0.0, 1.0]);
        let h = response_f64(&s, 1.0);
        assert!(h.re.is_nan() && h.im.is_nan());
        assert_eq!(power_f64(&s, 1.0), f64::INFINITY);
        let zero = sec64([1.0, 0.0, 1.0], [1.0, 0.0, 1.0]);
        assert!(power_f64(&zero, 1.0).is_nan());

        let s = sec32([0.0, 0.0, 1.0], [1.0, 0.0, 1.0]);
        let h = response_f32(&s, 1.0);
        assert!(h.re.is_nan() && h.im.is_nan());
        assert_eq!(power_f32(&s, 1.0), f32::INFINITY);
        let zero = sec32([1.0, 0.0, 1.0], [1.0, 0.0, 1.0]);
        assert!(power_f32(&zero, 1.0).is_nan());
    }

    #[test]
    fn power_matches_squared_magnitude_of_response() {
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        let (mut worst64, mut worst32) = (0.0f64, 0.0f64);
        for _ in 0..200_000 {
            let s = rng.section_f64(8);
            let w = rng.finite_f64(8);
            let p = power_f64(&s, w);
            worst64 = worst64.max(rel_f64(complex::norm_sqr_f64(response_f64(&s, w)), p));

            let s = rng.section_f32(4);
            let w = rng.finite_f64(4) as f32;
            let p = power_f32(&s, w);
            worst32 = worst32.max(rel_f32(complex::norm_sqr_f32(response_f32(&s, w)), p));
        }
        assert!(worst64 < 16.0, "{worst64}");
        assert!(worst32 < 16.0, "{worst32}");
    }

    #[test]
    fn cascades() {
        let mut rng = Rng(12345);
        let (mut worst64, mut worst32) = (0.0f64, 0.0f64);
        for _ in 0..50_000 {
            let s = rng.section_f64(4);
            let w = rng.finite_f64(4);
            let p = power_f64(&s, w);
            assert_eq!(cascade_power_f64(&[s, s], w), p * p);

            let sections = [rng.section_f64(4), rng.section_f64(4), rng.section_f64(4)];
            let p = cascade_power_f64(&sections, w);
            let h = cascade_response_f64(&sections, w);
            worst64 = worst64.max(rel_f64(complex::norm_sqr_f64(h), p));

            let s = rng.section_f32(3);
            let w = rng.finite_f64(3) as f32;
            let p = power_f32(&s, w);
            assert_eq!(cascade_power_f32(&[s, s], w), p * p);

            let sections = [rng.section_f32(3), rng.section_f32(3), rng.section_f32(3)];
            let p = cascade_power_f32(&sections, w);
            let h = cascade_response_f32(&sections, w);
            worst32 = worst32.max(rel_f32(complex::norm_sqr_f32(h), p));
        }
        assert!(worst64 < 32.0, "{worst64}");
        assert!(worst32 < 32.0, "{worst32}");
    }
}
