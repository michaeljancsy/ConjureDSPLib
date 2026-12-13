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
//! Call these through the module, as `analog::power_f32`.

use crate::complex::{self, ComplexF32, ComplexF64};

pub mod cookbook;

mod extrema;
pub use extrema::{extrema_f32, extrema_f64, ExtremaF32, ExtremaF64, ExtremumF32, ExtremumF64};

mod slope;
pub use slope::{
    fractional_slope_f32, fractional_slope_f64, fractional_slope_slope_f32,
    fractional_slope_slope_f64,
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
