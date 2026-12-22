//! Biquad coefficients from the closed forms of R. Bristow-Johnson's *Audio EQ Cookbook*; the
//! parent module documents the formulas and what is proved.

use super::{CoeffsF32, CoeffsF64};
use core::f32::consts::PI as PI_F32;
use core::f64::consts::PI as PI_F64;

impl CoeffsF64 {
    /// Band-pass whose gain at `center_hz` is 1 (0 dB) in exact arithmetic, for
    /// `0 < center_hz < sample_rate_hz / 2` and every `q > 0`; a higher `q` gives a narrower band.
    /// See the module documentation for the formula, the intended arguments and what is proved.
    /// Computed, each operation in `f64`, as `w0 = 2.0 * PI * center_hz / sample_rate_hz` (`PI` is
    /// `core::f64::consts::PI`; left to right), `alpha = libm::sin(w0) / (2.0 * q)`,
    /// `a0 = 1.0 + alpha`, then
    ///
    /// ```text
    /// b0 = alpha / a0
    /// b1 = 0.0
    /// b2 = -b0
    /// a1 = (-2.0 * libm::cos(w0)) / a0
    /// a2 = (1.0 - alpha) / a0
    /// ```
    ///
    /// (`biquad.CoeffsF64.band_pass_eq`).
    pub fn band_pass(center_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI_F64 * center_hz / sample_rate_hz;
        let alpha = libm::sin(w0) / (2.0 * q);
        let a0 = 1.0 + alpha;
        let b0 = alpha / a0;
        Self {
            b0,
            b1: 0.0,
            b2: -b0,
            a1: (-2.0 * libm::cos(w0)) / a0,
            a2: (1.0 - alpha) / a0,
        }
    }
}

impl CoeffsF32 {
    /// [`CoeffsF64::band_pass`] in `f32`, with `libm::sinf`, `libm::cosf` and
    /// `core::f32::consts::PI` (`biquad.CoeffsF32.band_pass_eq`).
    pub fn band_pass(center_hz: f32, sample_rate_hz: f32, q: f32) -> Self {
        let w0 = 2.0 * PI_F32 * center_hz / sample_rate_hz;
        let alpha = libm::sinf(w0) / (2.0 * q);
        let a0 = 1.0 + alpha;
        let b0 = alpha / a0;
        Self {
            b0,
            b1: 0.0,
            b2: -b0,
            a1: (-2.0 * libm::cosf(w0)) / a0,
            a2: (1.0 - alpha) / a0,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{process_f32, process_f64, StateF32, StateF64};
    use super::*;
    use crate::analog::cookbook::{band_pass_peak_f32, band_pass_peak_f64};

    const FS: f64 = 48000.0;
    const CENTERS: [f64; 5] = [100.0, 440.0, 1000.0, 8000.0, 20000.0];
    const QS: [f64; 4] = [0.5, core::f64::consts::FRAC_1_SQRT_2, 2.0, 10.0];

    /// `H(e^{jw})` of coefficients `[b0, b1, b2, a1, a2]`, evaluated in `f64`: `(re, im)`.
    fn response(c: [f64; 5], w: f64) -> (f64, f64) {
        let [b0, b1, b2, a1, a2] = c;
        // z⁻¹ = cos w - j·sin w and z⁻² = cos 2w - j·sin 2w.
        let (c1, s1) = (libm::cos(w), -libm::sin(w));
        let (c2, s2) = (libm::cos(2.0 * w), -libm::sin(2.0 * w));
        let (nr, ni) = (b0 + b1 * c1 + b2 * c2, b1 * s1 + b2 * s2);
        let (dr, di) = (1.0 + a1 * c1 + a2 * c2, a1 * s1 + a2 * s2);
        let d = dr * dr + di * di;
        ((nr * dr + ni * di) / d, (ni * dr - nr * di) / d)
    }

    fn magnitude(c: [f64; 5], w: f64) -> f64 {
        let (re, im) = response(c, w);
        libm::sqrt(re * re + im * im)
    }

    fn radians(freq_hz: f64) -> f64 {
        2.0 * PI_F64 * freq_hz / FS
    }

    fn arr64(c: &CoeffsF64) -> [f64; 5] {
        [c.b0, c.b1, c.b2, c.a1, c.a2]
    }

    /// `f32` coefficients widened to `f64` (exactly).
    fn arr32(c: &CoeffsF32) -> [f64; 5] {
        [c.b0, c.b1, c.b2, c.a1, c.a2].map(f64::from)
    }

    /// `|H(e^{jw})|` from an impulse response `h`, as `|Σ h[n]·e^{-jwn}|`.
    fn measured(h: impl Iterator<Item = f64>, w: f64) -> f64 {
        let (mut re, mut im) = (0.0, 0.0);
        for (n, x) in h.enumerate() {
            re += x * libm::cos(w * n as f64);
            im -= x * libm::sin(w * n as f64);
        }
        libm::sqrt(re * re + im * im)
    }

    /// The response at the center is 1 (magnitude 1 and phase 0) within `1e-11` in `f64` and
    /// `1e-2` in `f32`, and the magnitude at DC and Nyquist is at most `1e-12` and `1e-3`.
    #[test]
    fn unit_gain_at_center_and_zeros_at_dc_and_nyquist() {
        for f in CENTERS {
            for q in QS {
                let c64 = arr64(&CoeffsF64::band_pass(f, FS, q));
                let c32 = arr32(&CoeffsF32::band_pass(f as f32, FS as f32, q as f32));
                for (c, center_tol, zero_tol) in [(c64, 1e-11, 1e-12), (c32, 1e-2, 1e-3)] {
                    let (re, im) = response(c, radians(f));
                    assert!((re - 1.0).abs() <= center_tol, "{f} {q} {re}");
                    assert!(im.abs() <= center_tol, "{f} {q} {im}");
                    assert!(magnitude(c, 0.0) <= zero_tol, "{f} {q}");
                    assert!(magnitude(c, PI_F64) <= zero_tol, "{f} {q}");
                }
            }
        }
    }

    /// The same gains measured from 16384 samples of the impulse response, for centers from
    /// 440 Hz up: 1 at the center and 0 at DC and Nyquist, within `1e-10` in `f64` and `1e-3`
    /// in `f32`.
    #[test]
    fn impulse_response_gains() {
        for f in &CENTERS[1..] {
            for q in QS {
                let mut h64 = [0.0f64; 16384];
                h64[0] = 1.0;
                let c = CoeffsF64::band_pass(*f, FS, q);
                process_f64(&c, &mut StateF64::default(), &mut h64);
                let mut h32 = [0.0f32; 16384];
                h32[0] = 1.0;
                let c = CoeffsF32::band_pass(*f as f32, FS as f32, q as f32);
                process_f32(&c, &mut StateF32::default(), &mut h32);
                for (w, gain) in [(radians(*f), 1.0), (0.0, 0.0), (PI_F64, 0.0)] {
                    let g = measured(h64.iter().copied(), w);
                    assert!((g - gain).abs() <= 1e-10, "{f} {q} {w} {g}");
                    let g = measured(h32.iter().map(|&x| f64::from(x)), w);
                    assert!((g - gain).abs() <= 1e-3, "{f} {q} {w} {g}");
                }
            }
        }
    }

    /// The analog section has gain `1/√2` where `|x - 1/x| = 1/Q` (`x` the analog frequency over
    /// the center), at `x = √(1 + 1/(4Q²)) ± 1/(2Q)`. The digital frequencies are
    /// `w = 2·atan(x·tan(w0/2))`.
    #[test]
    fn minus_3_db_points() {
        for f in CENTERS {
            for q in QS {
                let c = arr64(&CoeffsF64::band_pass(f, FS, q));
                let half = 0.5 / q;
                let mid = libm::sqrt(1.0 + half * half);
                for x in [mid - half, mid + half] {
                    let w = 2.0 * libm::atan(x * libm::tan(radians(f) / 2.0));
                    let g = magnitude(c, w);
                    let expected = core::f64::consts::FRAC_1_SQRT_2;
                    assert!((g - expected).abs() <= 1e-11, "{f} {q} {g}");
                }
            }
        }
    }

    /// The coefficients agree with the bilinear transform of the Cookbook's analog section
    /// `(s/Q)/(s² + s/Q + 1)`, within 16 times the precision's `EPSILON`.
    #[test]
    fn matches_the_bilinear_transform() {
        for f in CENTERS {
            for q in QS {
                let a = arr64(&CoeffsF64::band_pass(f, FS, q));
                let b = arr64(&CoeffsF64::bilinear(&band_pass_peak_f64(q), f, FS));
                for (x, y) in a.iter().zip(b) {
                    assert!((x - y).abs() <= 16.0 * f64::EPSILON, "{f} {q} {x} {y}");
                }
                let (f, fs, q) = (f as f32, FS as f32, q as f32);
                let a = arr32(&CoeffsF32::band_pass(f, fs, q));
                let b = arr32(&CoeffsF32::bilinear(&band_pass_peak_f32(q), f, fs));
                for (x, y) in a.iter().zip(b) {
                    let tol = 16.0 * f64::from(f32::EPSILON);
                    assert!((x - y).abs() <= tol, "{f} {q} {x} {y}");
                }
            }
        }
    }

    /// In `f32`, rounding can break the stability conditions at very low frequencies: at
    /// 48 kHz, the stored coefficients fail `|a1| < 1 + a2` at 0.5 Hz for `Q` = 0.5, 1/√2, 2 and
    /// 10, and at 1 Hz for `Q` = 1/√2 and 10. Compared in `f64`, where `1 + a2` is exact here.
    #[test]
    fn stored_f32_coefficients_can_fail_at_low_frequencies() {
        const Q0: f32 = core::f32::consts::FRAC_1_SQRT_2;
        let cases: [(f32, &[f32]); 2] = [(0.5, &[0.5, Q0, 2.0, 10.0]), (1.0, &[Q0, 10.0])];
        for (f, qs) in cases {
            for &q in qs {
                let c = CoeffsF32::band_pass(f, 48000.0, q);
                assert!(f64::from(c.a1.abs()) >= 1.0 + f64::from(c.a2), "{f} {q}");
            }
        }
    }

    macro_rules! exact_tests {
        ($name:ident, $t:ty, $coeffs:ident, $sin:path, $cos:path, $pi:expr) => {
            mod $name {
                use super::*;

                const ODD: [$t; 10] = [
                    0.0,
                    -0.0,
                    -1.0,
                    1000.0,
                    24000.0,
                    48000.0,
                    1e30,
                    <$t>::INFINITY,
                    <$t>::NEG_INFINITY,
                    <$t>::NAN,
                ];

                #[test]
                fn matches_its_formula() {
                    for f in CENTERS {
                        for q in QS {
                            let (f, fs, q) = (f as $t, FS as $t, q as $t);
                            let w0 = 2.0 * $pi * f / fs;
                            let alpha = $sin(w0) / (2.0 * q);
                            let a0 = 1.0 + alpha;
                            let c = $coeffs::band_pass(f, fs, q);
                            assert_eq!(c.b0.to_bits(), (alpha / a0).to_bits());
                            // `b2 = -b0` is also `(-alpha) / a0`.
                            assert_eq!(c.b2.to_bits(), (-alpha / a0).to_bits());
                            assert_eq!(c.a1.to_bits(), (-2.0 * $cos(w0) / a0).to_bits());
                            assert_eq!(c.a2.to_bits(), ((1.0 - alpha) / a0).to_bits());
                        }
                    }
                }

                /// For ordinary and extreme arguments: no panic, `b1` is `+0.0`, and `b2` is
                /// `-b0`, bit for bit unless `b0` is NaN.
                #[test]
                fn numerator_is_exact() {
                    for f in ODD {
                        for fs in ODD {
                            for q in ODD {
                                let c = $coeffs::band_pass(f, fs, q);
                                assert_eq!(c.b1.to_bits(), (0.0 as $t).to_bits());
                                if c.b0.is_nan() {
                                    assert!(c.b2.is_nan());
                                } else {
                                    assert_eq!(c.b2.to_bits(), (-c.b0).to_bits());
                                }
                            }
                        }
                    }
                }

                #[test]
                fn outside_the_intended_ranges() {
                    // `q = 0` makes `alpha` infinite.
                    let c = $coeffs::band_pass(1000.0, 48000.0, 0.0);
                    assert!(c.b0.is_nan() && c.b2.is_nan() && c.a2.is_nan());
                    assert_eq!(c.a1, 0.0);
                    // A NaN argument makes every coefficient but `b1` NaN.
                    let nan = <$t>::NAN;
                    for (f, fs, q) in [
                        (nan, 48000.0, 1.0),
                        (1000.0, nan, 1.0),
                        (1000.0, 48000.0, nan),
                    ] {
                        let c = $coeffs::band_pass(f, fs, q);
                        assert!(c.b0.is_nan() && c.b2.is_nan());
                        assert!(c.a1.is_nan() && c.a2.is_nan());
                    }
                    // Above half the sample rate the coefficients can be finite but unstable.
                    let c = $coeffs::band_pass(30000.0, 48000.0, 1.0);
                    assert!((c.a2 - 2.09).abs() < 0.01 && c.a1.is_finite());
                    // At 0 Hz the numerator is 0 and both poles are at z = 1.
                    let c = $coeffs::band_pass(0.0, 48000.0, 1.0);
                    assert_eq!((c.b0, c.b2, c.a1, c.a2), (0.0, 0.0, -2.0, 1.0));
                }
            }
        };
    }

    exact_tests!(f64_exact, f64, CoeffsF64, libm::sin, libm::cos, PI_F64);
    exact_tests!(f32_exact, f32, CoeffsF32, libm::sinf, libm::cosf, PI_F32);
}
