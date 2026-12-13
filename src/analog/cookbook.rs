//! The analog prototype sections of R. Bristow-Johnson's *Audio EQ Cookbook* (ed. R. Toy, W3C
//! Working Group Note NOTE-audio-eq-cookbook-20210608, 8 June 2021, section 2, "Biquad Filter
//! Formulae", <https://www.w3.org/TR/audio-eq-cookbook/>), normalized to a centre or corner
//! frequency of 1 rad/s, as [`SectionF64`] and [`SectionF32`].
//!
//! **The sections.** The Cookbook lists, for each filter type, the analog prototype `H(s)` "for
//! normalized frequency", with `A = 10^(gain_db/40)` (the Cookbook's `dBgain`) and `Q > 0`:
//!
//! ```text
//! low_pass        H(s) = 1 / (s² + s/Q + 1)
//! high_pass       H(s) = s² / (s² + s/Q + 1)
//! band_pass_skirt H(s) = s / (s² + s/Q + 1)          constant skirt gain, peak gain Q
//! band_pass_peak  H(s) = (s/Q) / (s² + s/Q + 1)      constant 0 dB peak gain
//! notch           H(s) = (s² + 1) / (s² + s/Q + 1)
//! all_pass        H(s) = (s² - s/Q + 1) / (s² + s/Q + 1)
//! peaking         H(s) = (s² + s·(A/Q) + 1) / (s² + s/(A·Q) + 1)
//! low_shelf       H(s) = A · (s² + (√A/Q)·s + A) / (A·s² + (√A/Q)·s + 1)
//! high_shelf      H(s) = A · (A·s² + (√A/Q)·s + 1) / (s² + (√A/Q)·s + A)
//! ```
//!
//! Each function returns the section `(n2, n1, n0) / (d2, d1, d0)` (see [`super`] for the
//! convention), with the shelves' leading factor `A` multiplied into the numerator:
//!
//! ```text
//! low_pass        (0, 0, 1)            / (1, k, 1)
//! high_pass       (1, 0, 0)            / (1, k, 1)
//! band_pass_skirt (0, 1, 0)            / (1, k, 1)
//! band_pass_peak  (0, k, 0)            / (1, k, 1)
//! notch           (1, 0, 1)            / (1, k, 1)
//! all_pass        (1, -k, 1)           / (1, k, 1)
//! peaking         (1, a / q, 1)        / (1, 1 / (a * q), 1)
//! low_shelf       (a, a * ks, a * a)   / (a, ks, 1)
//! high_shelf      (a * a, a * ks, a)   / (1, ks, a)
//! ```
//!
//! each operation rounded in `f64`, with `k = 1.0 / q`, `a = libm::pow(10.0, gain_db / 40.0)`
//! and `ks = libm::sqrt(a) / q` (first `sqrt`, then the division). `-k` is exact. The `f32`
//! functions are the same in `f32`, with `libm::powf` and `libm::sqrtf`.
//!
//! **The shelf slope.** The Cookbook's shelf slope `S` gives `1/Q = √((A + 1/A)·(1/S - 1) + 2)`;
//! `S = 1` is the steepest slope for which the shelf's level stays monotonic (the Cookbook's
//! statement; a standard result, not proved in Lean). In exact arithmetic the formula gives
//! `Q = 1/√2` for `S = 1` and every gain (worked out outside Lean, not proved).
//! [`q_from_shelf_slope_f64`] computes
//! `a = libm::pow(10.0, gain_db / 40.0)`, then
//! `1.0 / libm::sqrt((a + 1.0 / a) * (1.0 / slope - 1.0) + 2.0)`, in that order and grouping.
//!
//! **At another frequency.** To place a section at `ω₀`, replace `s` by `s/ω₀`: divide `n2` and
//! `d2` by `ω₀²` and `n1` and `d1` by `ω₀`. Its response at `ω` is then the prototype's at
//! `ω/ω₀` (worked out outside Lean, not proved).
//!
//! **Intended arguments:** `q > 0` and finite, `gain_db` finite, and `0 < slope <= 1`. Nothing is
//! checked at run time (a property of the code, not proved). Outside that range the results can be
//! infinite or NaN (follows from IEEE 754 rounding, not proved; checked by the tests): `q = 0`
//! makes every coefficient that divides by `q` infinite, and a NaN argument makes those computed
//! from it NaN; `slope = +0.0` gives `0.0` (and `-0.0` gives NaN), and for `slope > 1` the result
//! is NaN when `(a + 1/a)·(1 - 1/slope) > 2`. Within it, `a * a` overflows to `+∞` above about
//! 6165 dB (770 dB in `f32`) and is subnormal below about -6153 dB (-759 dB in `f32`); `pow` and
//! `1 / a` overflow beyond about ±12330 dB (±1541 dB in `f32`), where `q_from_shelf_slope` returns
//! NaN for `slope = 1`; and a `q` at or below `2^-1024` (`2^-128` in `f32`) makes `1 / q` infinite
//! (worked out outside Lean, not proved).
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Analog/`), under the assumptions in `proofs/README.md`;
//! each `_f64` theorem named here has an `_f32` version:
//!
//! - **Never panics, and returns exactly the section above**, for any arguments, with libm's
//!   `pow` and `sqrt` modelled as unknown functions that always return
//!   (`analog.cookbook.low_pass_f64_eq` and one for each other function,
//!   `analog.cookbook.q_from_shelf_slope_f64_eq`).
//! - **Exact facts in floating point.** For every `q`, `all_pass`'s `n1` is `-d1`, `n2 = d2` and
//!   `n0 = d0` (`analog.cookbook.all_pass_f64_num_eq_den`), and `notch`'s numerator is
//!   `(1, 0, 1)` (`analog.cookbook.notch_f64_num`). When `pow` returns exactly 1 (libm's
//!   `pow(x, ±0)` returns 1: a property of the code, not proved), `peaking`'s numerator equals
//!   its denominator, for every `q` (`analog.cookbook.peaking_f64_num_eq_den`).
//! - **The exact formulas**, on real numbers with exact `A > 0`, `√A` and `Q > 0`, and `j` the
//!   imaginary unit (`proofs/ConjureDSPLib/Analog/CookbookExact.lean`): `peaking` has
//!   `|H(j)|² = A⁴`, `H(0) = 1` and `H(jω) → 1` as `ω → ∞`; `low_shelf` has `H(0) = A²`,
//!   `H(jω) → 1` as `ω → ∞` and `|H(j)|² = A²`; `high_shelf` has `H(0) = 1`, `H(jω) → A²` and
//!   `|H(j)|² = A²`; `notch` has `H(j) = 0`; `all_pass` has `|H(jω)| = 1` for every real `ω`;
//!   `band_pass_peak` has `|H(j)| = 1`; and `band_pass_skirt`, `low_pass` and `high_pass` have
//!   `|H(j)| = Q` (`analog.cookbook.peaking_real_normSq_at_j` and the others listed in
//!   `proofs/README.md`). `|H(j)|² = A⁴` is a level of `gain_db` decibels, and `A²` half of it
//!   (worked out outside Lean, not proved).
//!
//! Not proved: that the stored coefficients' responses are close to these values, which would
//! need an error bound for libm's `pow` and `sqrt`. They are within the tests' tolerances at the
//! frequencies tested (measured, not proved).
//!
//! Call these through the module, as `analog::cookbook::peaking_f64`.

use super::{SectionF32, SectionF64};

/// The Cookbook's low-pass prototype in `f64`: `(0, 0, 1) / (1, k, 1)` with `k = 1.0 / q`
/// (`analog.cookbook.low_pass_f64_eq`).
pub fn low_pass_f64(q: f64) -> SectionF64 {
    let k = 1.0 / q;
    SectionF64 {
        n2: 0.0,
        n1: 0.0,
        n0: 1.0,
        d2: 1.0,
        d1: k,
        d0: 1.0,
    }
}

/// The Cookbook's high-pass prototype in `f64`: `(1, 0, 0) / (1, k, 1)` with `k = 1.0 / q`
/// (`analog.cookbook.high_pass_f64_eq`).
pub fn high_pass_f64(q: f64) -> SectionF64 {
    let k = 1.0 / q;
    SectionF64 {
        n2: 1.0,
        n1: 0.0,
        n0: 0.0,
        d2: 1.0,
        d1: k,
        d0: 1.0,
    }
}

/// The Cookbook's band-pass prototype with constant skirt gain (peak gain `Q`) in `f64`:
/// `(0, 1, 0) / (1, k, 1)` with `k = 1.0 / q` (`analog.cookbook.band_pass_skirt_f64_eq`).
pub fn band_pass_skirt_f64(q: f64) -> SectionF64 {
    let k = 1.0 / q;
    SectionF64 {
        n2: 0.0,
        n1: 1.0,
        n0: 0.0,
        d2: 1.0,
        d1: k,
        d0: 1.0,
    }
}

/// The Cookbook's band-pass prototype with constant 0 dB peak gain in `f64`:
/// `(0, k, 0) / (1, k, 1)` with `k = 1.0 / q` (`analog.cookbook.band_pass_peak_f64_eq`).
pub fn band_pass_peak_f64(q: f64) -> SectionF64 {
    let k = 1.0 / q;
    SectionF64 {
        n2: 0.0,
        n1: k,
        n0: 0.0,
        d2: 1.0,
        d1: k,
        d0: 1.0,
    }
}

/// The Cookbook's notch prototype in `f64`: `(1, 0, 1) / (1, k, 1)` with `k = 1.0 / q`
/// (`analog.cookbook.notch_f64_eq`).
pub fn notch_f64(q: f64) -> SectionF64 {
    let k = 1.0 / q;
    SectionF64 {
        n2: 1.0,
        n1: 0.0,
        n0: 1.0,
        d2: 1.0,
        d1: k,
        d0: 1.0,
    }
}

/// The Cookbook's all-pass prototype in `f64`: `(1, -k, 1) / (1, k, 1)` with `k = 1.0 / q`
/// (`analog.cookbook.all_pass_f64_eq`).
pub fn all_pass_f64(q: f64) -> SectionF64 {
    let k = 1.0 / q;
    SectionF64 {
        n2: 1.0,
        n1: -k,
        n0: 1.0,
        d2: 1.0,
        d1: k,
        d0: 1.0,
    }
}

/// The Cookbook's peaking EQ prototype in `f64`: `(1, a / q, 1) / (1, 1.0 / (a * q), 1)` with
/// `a = libm::pow(10.0, gain_db / 40.0)` (`analog.cookbook.peaking_f64_eq`).
pub fn peaking_f64(q: f64, gain_db: f64) -> SectionF64 {
    let a = libm::pow(10.0, gain_db / 40.0);
    SectionF64 {
        n2: 1.0,
        n1: a / q,
        n0: 1.0,
        d2: 1.0,
        d1: 1.0 / (a * q),
        d0: 1.0,
    }
}

/// The Cookbook's low-shelf prototype in `f64`: `(a, a * ks, a * a) / (a, ks, 1)` with
/// `a = libm::pow(10.0, gain_db / 40.0)` and `ks = libm::sqrt(a) / q`
/// (`analog.cookbook.low_shelf_f64_eq`).
pub fn low_shelf_f64(q: f64, gain_db: f64) -> SectionF64 {
    let a = libm::pow(10.0, gain_db / 40.0);
    let ks = libm::sqrt(a) / q;
    SectionF64 {
        n2: a,
        n1: a * ks,
        n0: a * a,
        d2: a,
        d1: ks,
        d0: 1.0,
    }
}

/// The Cookbook's high-shelf prototype in `f64`: `(a * a, a * ks, a) / (1, ks, a)` with
/// `a = libm::pow(10.0, gain_db / 40.0)` and `ks = libm::sqrt(a) / q`
/// (`analog.cookbook.high_shelf_f64_eq`).
pub fn high_shelf_f64(q: f64, gain_db: f64) -> SectionF64 {
    let a = libm::pow(10.0, gain_db / 40.0);
    let ks = libm::sqrt(a) / q;
    SectionF64 {
        n2: a * a,
        n1: a * ks,
        n0: a,
        d2: 1.0,
        d1: ks,
        d0: a,
    }
}

/// The `Q` of a shelf with the Cookbook's shelf slope `slope`, in `f64`:
/// `1.0 / libm::sqrt((a + 1.0 / a) * (1.0 / slope - 1.0) + 2.0)` with
/// `a = libm::pow(10.0, gain_db / 40.0)` (`analog.cookbook.q_from_shelf_slope_f64_eq`). Meant for
/// `0 < slope <= 1`; see the module documentation.
pub fn q_from_shelf_slope_f64(gain_db: f64, slope: f64) -> f64 {
    let a = libm::pow(10.0, gain_db / 40.0);
    1.0 / libm::sqrt((a + 1.0 / a) * (1.0 / slope - 1.0) + 2.0)
}

/// The same as [`low_pass_f64`], in `f32` (`analog.cookbook.low_pass_f32_eq`).
pub fn low_pass_f32(q: f32) -> SectionF32 {
    let k = 1.0 / q;
    SectionF32 {
        n2: 0.0,
        n1: 0.0,
        n0: 1.0,
        d2: 1.0,
        d1: k,
        d0: 1.0,
    }
}

/// The same as [`high_pass_f64`], in `f32` (`analog.cookbook.high_pass_f32_eq`).
pub fn high_pass_f32(q: f32) -> SectionF32 {
    let k = 1.0 / q;
    SectionF32 {
        n2: 1.0,
        n1: 0.0,
        n0: 0.0,
        d2: 1.0,
        d1: k,
        d0: 1.0,
    }
}

/// The same as [`band_pass_skirt_f64`], in `f32` (`analog.cookbook.band_pass_skirt_f32_eq`).
pub fn band_pass_skirt_f32(q: f32) -> SectionF32 {
    let k = 1.0 / q;
    SectionF32 {
        n2: 0.0,
        n1: 1.0,
        n0: 0.0,
        d2: 1.0,
        d1: k,
        d0: 1.0,
    }
}

/// The same as [`band_pass_peak_f64`], in `f32` (`analog.cookbook.band_pass_peak_f32_eq`).
pub fn band_pass_peak_f32(q: f32) -> SectionF32 {
    let k = 1.0 / q;
    SectionF32 {
        n2: 0.0,
        n1: k,
        n0: 0.0,
        d2: 1.0,
        d1: k,
        d0: 1.0,
    }
}

/// The same as [`notch_f64`], in `f32` (`analog.cookbook.notch_f32_eq`).
pub fn notch_f32(q: f32) -> SectionF32 {
    let k = 1.0 / q;
    SectionF32 {
        n2: 1.0,
        n1: 0.0,
        n0: 1.0,
        d2: 1.0,
        d1: k,
        d0: 1.0,
    }
}

/// The same as [`all_pass_f64`], in `f32` (`analog.cookbook.all_pass_f32_eq`).
pub fn all_pass_f32(q: f32) -> SectionF32 {
    let k = 1.0 / q;
    SectionF32 {
        n2: 1.0,
        n1: -k,
        n0: 1.0,
        d2: 1.0,
        d1: k,
        d0: 1.0,
    }
}

/// The same as [`peaking_f64`], in `f32`, with `libm::powf` (`analog.cookbook.peaking_f32_eq`).
pub fn peaking_f32(q: f32, gain_db: f32) -> SectionF32 {
    let a = libm::powf(10.0, gain_db / 40.0);
    SectionF32 {
        n2: 1.0,
        n1: a / q,
        n0: 1.0,
        d2: 1.0,
        d1: 1.0 / (a * q),
        d0: 1.0,
    }
}

/// The same as [`low_shelf_f64`], in `f32`, with `libm::powf` and `libm::sqrtf`
/// (`analog.cookbook.low_shelf_f32_eq`).
pub fn low_shelf_f32(q: f32, gain_db: f32) -> SectionF32 {
    let a = libm::powf(10.0, gain_db / 40.0);
    let ks = libm::sqrtf(a) / q;
    SectionF32 {
        n2: a,
        n1: a * ks,
        n0: a * a,
        d2: a,
        d1: ks,
        d0: 1.0,
    }
}

/// The same as [`high_shelf_f64`], in `f32`, with `libm::powf` and `libm::sqrtf`
/// (`analog.cookbook.high_shelf_f32_eq`).
pub fn high_shelf_f32(q: f32, gain_db: f32) -> SectionF32 {
    let a = libm::powf(10.0, gain_db / 40.0);
    let ks = libm::sqrtf(a) / q;
    SectionF32 {
        n2: a * a,
        n1: a * ks,
        n0: a,
        d2: 1.0,
        d1: ks,
        d0: a,
    }
}

/// The same as [`q_from_shelf_slope_f64`], in `f32`, with `libm::powf` and `libm::sqrtf`
/// (`analog.cookbook.q_from_shelf_slope_f32_eq`).
pub fn q_from_shelf_slope_f32(gain_db: f32, slope: f32) -> f32 {
    let a = libm::powf(10.0, gain_db / 40.0);
    1.0 / libm::sqrtf((a + 1.0 / a) * (1.0 / slope - 1.0) + 2.0)
}

#[cfg(test)]
mod tests {
    use super::super::{power_f32, power_f64};
    use super::*;

    // A test value close to, but not equal to, 1/√2.
    #[allow(clippy::approx_constant)]
    const Q: f64 = 0.7071;
    const DB: f64 = 6.0;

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

    /// `|x - y| <= tol·|y|`.
    fn near(x: f64, y: f64, tol: f64) -> bool {
        (x - y).abs() <= tol * y.abs()
    }

    /// `s → s/w0`: `n2` and `d2` divided by `w0²`, `n1` and `d1` by `w0`.
    fn place_f64(s: &SectionF64, w0: f64) -> SectionF64 {
        let w2 = w0 * w0;
        sec64([s.n2 / w2, s.n1 / w0, s.n0], [s.d2 / w2, s.d1 / w0, s.d0])
    }

    fn place_f32(s: &SectionF32, w0: f32) -> SectionF32 {
        let w2 = w0 * w0;
        sec32([s.n2 / w2, s.n1 / w0, s.n0], [s.d2 / w2, s.d1 / w0, s.d0])
    }

    #[test]
    fn coefficients_match_the_closed_forms() {
        let k = 1.0 / Q;
        let a = libm::pow(10.0, DB / 40.0);
        let ks = libm::sqrt(a) / Q;
        let cases64 = [
            (low_pass_f64(Q), sec64([0.0, 0.0, 1.0], [1.0, k, 1.0])),
            (high_pass_f64(Q), sec64([1.0, 0.0, 0.0], [1.0, k, 1.0])),
            (
                band_pass_skirt_f64(Q),
                sec64([0.0, 1.0, 0.0], [1.0, k, 1.0]),
            ),
            (band_pass_peak_f64(Q), sec64([0.0, k, 0.0], [1.0, k, 1.0])),
            (notch_f64(Q), sec64([1.0, 0.0, 1.0], [1.0, k, 1.0])),
            (all_pass_f64(Q), sec64([1.0, -k, 1.0], [1.0, k, 1.0])),
            (
                peaking_f64(Q, DB),
                sec64([1.0, a / Q, 1.0], [1.0, 1.0 / (a * Q), 1.0]),
            ),
            (
                low_shelf_f64(Q, DB),
                sec64([a, a * ks, a * a], [a, ks, 1.0]),
            ),
            (
                high_shelf_f64(Q, DB),
                sec64([a * a, a * ks, a], [1.0, ks, a]),
            ),
        ];
        for (got, want) in cases64 {
            assert_eq!(got, want);
        }

        let (q, db) = (Q as f32, DB as f32);
        let k = 1.0 / q;
        let a = libm::powf(10.0, db / 40.0);
        let ks = libm::sqrtf(a) / q;
        let cases32 = [
            (low_pass_f32(q), sec32([0.0, 0.0, 1.0], [1.0, k, 1.0])),
            (high_pass_f32(q), sec32([1.0, 0.0, 0.0], [1.0, k, 1.0])),
            (
                band_pass_skirt_f32(q),
                sec32([0.0, 1.0, 0.0], [1.0, k, 1.0]),
            ),
            (band_pass_peak_f32(q), sec32([0.0, k, 0.0], [1.0, k, 1.0])),
            (notch_f32(q), sec32([1.0, 0.0, 1.0], [1.0, k, 1.0])),
            (all_pass_f32(q), sec32([1.0, -k, 1.0], [1.0, k, 1.0])),
            (
                peaking_f32(q, db),
                sec32([1.0, a / q, 1.0], [1.0, 1.0 / (a * q), 1.0]),
            ),
            (
                low_shelf_f32(q, db),
                sec32([a, a * ks, a * a], [a, ks, 1.0]),
            ),
            (
                high_shelf_f32(q, db),
                sec32([a * a, a * ks, a], [1.0, ks, a]),
            ),
        ];
        for (got, want) in cases32 {
            assert_eq!(got, want);
        }
    }

    #[test]
    fn responses_at_the_centre_and_the_limits_f64() {
        for q in [0.5, Q, 1.0, 2.5, 10.0] {
            for db in [-24.0, -6.0, -0.5, 0.5, 6.0, 24.0] {
                let a: f64 = libm::pow(10.0, db / 40.0);
                let a2 = a * a;
                let peaking = peaking_f64(q, db);
                assert!(near(power_f64(&peaking, 1.0), a2 * a2, 1e-14), "{q} {db}");
                assert!(near(power_f64(&peaking, 1e-6), 1.0, 1e-9), "{q} {db}");
                assert!(near(power_f64(&peaking, 1e6), 1.0, 1e-9), "{q} {db}");

                let low = low_shelf_f64(q, db);
                assert!(near(power_f64(&low, 1.0), a2, 1e-12), "{q} {db}");
                assert!(near(power_f64(&low, 1e-6), a2 * a2, 1e-9), "{q} {db}");
                assert!(near(power_f64(&low, 1e6), 1.0, 1e-9), "{q} {db}");

                let high = high_shelf_f64(q, db);
                assert!(near(power_f64(&high, 1.0), a2, 1e-12), "{q} {db}");
                assert!(near(power_f64(&high, 1e-6), 1.0, 1e-9), "{q} {db}");
                assert!(near(power_f64(&high, 1e6), a2 * a2, 1e-9), "{q} {db}");
            }
            assert_eq!(power_f64(&notch_f64(q), 1.0), 0.0);
            assert!(near(power_f64(&band_pass_peak_f64(q), 1.0), 1.0, 1e-15));
            for s in [band_pass_skirt_f64(q), low_pass_f64(q), high_pass_f64(q)] {
                assert!(near(power_f64(&s, 1.0), q * q, 1e-15), "{q}");
            }
            let all_pass = all_pass_f64(q);
            let mut w = 1e-6;
            while w < 1e6 {
                assert!(near(power_f64(&all_pass, w), 1.0, 1e-15), "{q} {w}");
                w *= 1.05;
            }
        }
    }

    #[test]
    fn responses_at_the_centre_and_the_limits_f32() {
        for q in [0.5f32, Q as f32, 1.0, 2.5, 10.0] {
            for db in [-24.0f32, -6.0, -0.5, 0.5, 6.0, 24.0] {
                let a = libm::powf(10.0, db / 40.0) as f64;
                let a2 = a * a;
                let peaking = peaking_f32(q, db);
                let p = |s: &SectionF32, w: f32| power_f32(s, w) as f64;
                assert!(near(p(&peaking, 1.0), a2 * a2, 2e-6), "{q} {db}");
                assert!(near(p(&peaking, 1e-6), 1.0, 1e-6), "{q} {db}");
                assert!(near(p(&peaking, 1e6), 1.0, 1e-6), "{q} {db}");

                let low = low_shelf_f32(q, db);
                assert!(near(p(&low, 1.0), a2, 2e-6), "{q} {db}");
                assert!(near(p(&low, 1e-6), a2 * a2, 1e-6), "{q} {db}");
                assert!(near(p(&low, 1e6), 1.0, 1e-6), "{q} {db}");

                let high = high_shelf_f32(q, db);
                assert!(near(p(&high, 1.0), a2, 2e-6), "{q} {db}");
                assert!(near(p(&high, 1e-6), 1.0, 1e-6), "{q} {db}");
                assert!(near(p(&high, 1e6), a2 * a2, 1e-6), "{q} {db}");
            }
            let qd = q as f64;
            assert_eq!(power_f32(&notch_f32(q), 1.0), 0.0);
            assert!(near(
                power_f32(&band_pass_peak_f32(q), 1.0) as f64,
                1.0,
                1e-6
            ));
            for s in [band_pass_skirt_f32(q), low_pass_f32(q), high_pass_f32(q)] {
                assert!(near(power_f32(&s, 1.0) as f64, qd * qd, 1e-6), "{q}");
            }
            let all_pass = all_pass_f32(q);
            let mut w = 1e-3f32;
            while w < 1e3 {
                assert!(near(power_f32(&all_pass, w) as f64, 1.0, 1e-6), "{q} {w}");
                w *= 1.05;
            }
        }
    }

    #[test]
    fn placed_at_one_kilohertz() {
        let w0 = 2.0 * core::f64::consts::PI * 1000.0;
        for db in [-12.0, -3.0, 3.0, 12.0] {
            let peaking = place_f64(&peaking_f64(Q, db), w0);
            let level = 10.0 * libm::log10(power_f64(&peaking, w0));
            assert!((level - db).abs() < 1e-12, "{db} {level}");
            for shelf in [low_shelf_f64(Q, db), high_shelf_f64(Q, db)] {
                let level = 10.0 * libm::log10(power_f64(&place_f64(&shelf, w0), w0));
                assert!((level - db / 2.0).abs() < 1e-12, "{db} {level}");
            }

            let (w0, db) = (w0 as f32, db as f32);
            let peaking = place_f32(&peaking_f32(Q as f32, db), w0);
            let level = 10.0 * libm::log10f(power_f32(&peaking, w0));
            assert!((level - db).abs() < 1e-4, "{db} {level}");
            for shelf in [low_shelf_f32(Q as f32, db), high_shelf_f32(Q as f32, db)] {
                let level = 10.0 * libm::log10f(power_f32(&place_f32(&shelf, w0), w0));
                assert!((level - db / 2.0).abs() < 1e-4, "{db} {level}");
            }
        }
    }

    /// The bilinear transform with prewarping, `s = (1/K)·(1 - z⁻¹)/(1 + z⁻¹)` with
    /// `K = tan(w0/2)`, applied by hand to a section: `(b0, b1, b2, a0, a1, a2)`.
    fn bilinear(s: &SectionF64, w0: f64) -> [f64; 6] {
        let kk = libm::tan(w0 / 2.0);
        let k2 = kk * kk;
        [
            s.n2 + s.n1 * kk + s.n0 * k2,
            2.0 * (s.n0 * k2 - s.n2),
            s.n2 - s.n1 * kk + s.n0 * k2,
            s.d2 + s.d1 * kk + s.d0 * k2,
            2.0 * (s.d0 * k2 - s.d2),
            s.d2 - s.d1 * kk + s.d0 * k2,
        ]
    }

    #[test]
    fn bilinear_low_pass_matches_the_cookbook_biquad() {
        // The Cookbook's digital low-pass: b0 = (1 - cos w0)/2, b1 = 1 - cos w0, b2 = b0,
        // a0 = 1 + alpha, a1 = -2 cos w0, a2 = 1 - alpha, alpha = sin w0 / (2Q).
        for f0 in [100.0, 1000.0, 5000.0, 15000.0] {
            for q in [0.5, Q, 2.0] {
                let w0 = 2.0 * core::f64::consts::PI * f0 / 48000.0;
                let (c, alpha) = (libm::cos(w0), libm::sin(w0) / (2.0 * q));
                let cookbook = [
                    (1.0 - c) / 2.0,
                    1.0 - c,
                    (1.0 - c) / 2.0,
                    1.0 + alpha,
                    -2.0 * c,
                    1.0 - alpha,
                ];
                // 1 - cos w0 loses up to about 1/(4(1 - cos w0)) ulps; 1 - alpha loses
                // 1/|1 - alpha|. Index 3 is 1 after normalizing, so it is skipped.
                let eps = f64::EPSILON;
                let tol = [
                    4.0 * eps * (1.0 + 0.25 / (1.0 - c)),
                    4.0 * eps * (1.0 + 0.25 / (1.0 - c)),
                    4.0 * eps * (1.0 + 0.25 / (1.0 - c)),
                    0.0,
                    4.0 * eps,
                    4.0 * eps * (1.0 + 1.0 / (1.0 - alpha).abs()),
                ];
                let ours = bilinear(&low_pass_f64(q), w0);
                for i in [0, 1, 2, 4, 5] {
                    let (x, y) = (ours[i] / ours[3], cookbook[i] / cookbook[3]);
                    assert!(near(x, y, tol[i]), "{f0} {q} {i}: {x} {y}");
                }
            }
        }
    }

    #[test]
    fn slope_one_gives_one_over_root_two() {
        for g in [-24.0, -6.0, 0.0, 3.0, 12.0, 48.0] {
            let q = q_from_shelf_slope_f64(g, 1.0);
            assert_eq!(q, 1.0 / libm::sqrt(2.0));
            assert!((q - core::f64::consts::FRAC_1_SQRT_2).abs() <= f64::EPSILON);
            let q = q_from_shelf_slope_f32(g as f32, 1.0);
            assert_eq!(q, 1.0 / libm::sqrtf(2.0));
            assert!((q - core::f32::consts::FRAC_1_SQRT_2).abs() <= f32::EPSILON);
        }
        // Gentler slopes give a lower Q.
        assert!(q_from_shelf_slope_f64(6.0, 0.5) < q_from_shelf_slope_f64(6.0, 1.0));
    }

    #[test]
    fn outside_the_intended_range() {
        let s = low_pass_f64(0.0);
        assert_eq!(s.d1, f64::INFINITY);
        let s = peaking_f64(0.0, 6.0);
        assert_eq!((s.n1, s.d1), (f64::INFINITY, f64::INFINITY));
        let s = low_shelf_f64(0.0, 6.0);
        assert_eq!((s.n1, s.d1), (f64::INFINITY, f64::INFINITY));
        let s = all_pass_f64(f64::NAN);
        assert!(s.n1.is_nan() && s.d1.is_nan());
        let s = high_shelf_f64(1.0, f64::NAN);
        assert!(s.n2.is_nan() && s.n1.is_nan() && s.n0.is_nan() && s.d1.is_nan());
        assert_eq!(q_from_shelf_slope_f64(6.0, 0.0), 0.0);
        assert!(q_from_shelf_slope_f64(6.0, -0.0).is_nan());
        assert!(q_from_shelf_slope_f64(12400.0, 1.0).is_nan());
        assert!(q_from_shelf_slope_f64(-12400.0, 1.0).is_nan());
        assert!(q_from_shelf_slope_f64(12300.0, 1.0).is_finite());
        assert_eq!(low_pass_f64(f64::from_bits(1)).d1, f64::INFINITY);
        // At 24 dB, a + 1/a is about 4.23: NaN for slope 3, finite for slope 1.5.
        assert!(q_from_shelf_slope_f64(24.0, 3.0).is_nan());
        assert!(q_from_shelf_slope_f64(24.0, 1.5).is_finite());
        assert_eq!(high_shelf_f64(1.0, 6170.0).n2, f64::INFINITY);
        assert!(high_shelf_f64(1.0, 6160.0).n2.is_finite());
        assert_eq!(high_shelf_f32(1.0, 771.0).n2, f32::INFINITY);
        assert!(high_shelf_f32(1.0, 770.0).n2.is_finite());

        let s = low_pass_f32(0.0);
        assert_eq!(s.d1, f32::INFINITY);
        let s = peaking_f32(0.0, 6.0);
        assert_eq!((s.n1, s.d1), (f32::INFINITY, f32::INFINITY));
        assert_eq!(q_from_shelf_slope_f32(6.0, 0.0), 0.0);
        assert!(q_from_shelf_slope_f32(24.0, 3.0).is_nan());
        assert!(q_from_shelf_slope_f32(1550.0, 1.0).is_nan());
        assert!(q_from_shelf_slope_f32(1530.0, 1.0).is_finite());
    }

    #[test]
    fn zero_db_peaking_is_the_identity() {
        // pow(10, 0) is exactly 1.
        for q in [0.5, Q, 1.0, 2.5, 10.0] {
            let s = peaking_f64(q, 0.0);
            assert_eq!((s.n2, s.n1, s.n0), (s.d2, s.d1, s.d0));
            let s = peaking_f32(q as f32, 0.0);
            assert_eq!((s.n2, s.n1, s.n0), (s.d2, s.d1, s.d0));
        }
    }
}
