//! The Chebyshev low-pass prototypes, type I and type II. See [`chebyshev1_f64`] and
//! [`chebyshev2_f64`].

use super::{pair_angle_f64, pole_count, ripple_factor_f64};
use crate::complex::{narrow, ComplexF32, ComplexF64};

/// Poles of the Chebyshev type I low-pass of order `n` with `ripple_db` decibels of ripple in the
/// pass band, which ends at 1 rad/s, in `f64`: writes them to the first `n / 2 + n % 2` entries of
/// `poles` and returns the gain. When `n` is 0 or `poles` is shorter than that, writes nothing and
/// returns `0.0`. The [module documentation](super) gives the layout and the exact operations
/// (`prototype.chebyshev1_f64_spec`). Meant for `1 <= n <= 64` and `ripple_db` above 0,
/// typically 0.01 to 3; see the module documentation for the limits.
pub fn chebyshev1_f64(n: usize, ripple_db: f64, poles: &mut [ComplexF64]) -> f64 {
    if n == 0 || poles.len() < pole_count(n) {
        return 0.0;
    }
    let eps = ripple_factor_f64(ripple_db);
    let a = libm::asinh(1.0 / eps) / (n as f64);
    let sh = libm::sinh(a);
    let ch = libm::cosh(a);
    let odd = n % 2 == 1;
    let mut g = if odd {
        1.0
    } else {
        1.0 / libm::sqrt(1.0 + eps * eps)
    };
    let pairs = n / 2;
    let mut i = 0;
    while i < pairs {
        let theta = pair_angle_f64(n, i);
        let re = -(sh * libm::sin(theta));
        let im = ch * libm::cos(theta);
        poles[i] = ComplexF64 { re, im };
        g *= re * re + im * im;
        i += 1;
    }
    if odd {
        let re = -sh;
        poles[pairs] = ComplexF64 { re, im: 0.0 };
        g *= -re;
    }
    g
}

/// Poles and zeros of the Chebyshev type II (inverse Chebyshev) low-pass of order `n` with at
/// least `stop_db` decibels of attenuation in the stop band, which starts at 1 rad/s, in `f64`:
/// writes the poles to the first `n / 2 + n % 2` entries of `poles` and the zeros to the first
/// `n / 2` entries of `zeros`, and returns the gain. When `n` is 0 or either slice is shorter than
/// that, writes nothing and returns `0.0`. The [module documentation](super) gives the layout and
/// the exact operations (`prototype.chebyshev2_f64_spec`). Meant for `1 <= n <= 64` and `stop_db`
/// above 0, typically 20 to 120; see the module documentation for the limits.
pub fn chebyshev2_f64(n: usize, stop_db: f64, poles: &mut [ComplexF64], zeros: &mut [f64]) -> f64 {
    let pairs = n / 2;
    if n == 0 || poles.len() < pole_count(n) || zeros.len() < pairs {
        return 0.0;
    }
    let es = ripple_factor_f64(stop_db);
    let a = libm::asinh(es) / (n as f64);
    let sh = libm::sinh(a);
    let ch = libm::cosh(a);
    let mut g = 1.0;
    let mut i = 0;
    while i < pairs {
        let theta = pair_angle_f64(n, i);
        let c = libm::cos(theta);
        let pr = -(sh * libm::sin(theta));
        let pi = ch * c;
        let m = pr * pr + pi * pi;
        let re = pr / m;
        let im = pi / m;
        let w = 1.0 / c;
        poles[i] = ComplexF64 { re, im };
        zeros[i] = w;
        g *= (re * re + im * im) / (w * w);
        i += 1;
    }
    if n % 2 == 1 {
        let re = -(1.0 / sh);
        poles[pairs] = ComplexF64 { re, im: 0.0 };
        g *= -re;
    }
    g
}

/// Poles of the Chebyshev type I low-pass of order `n`, in `f32`: computed in `f64` as
/// [`chebyshev1_f64`] does, then each pole and the gain rounded to `f32`
/// (`prototype.chebyshev1_f32_spec`).
pub fn chebyshev1_f32(n: usize, ripple_db: f32, poles: &mut [ComplexF32]) -> f32 {
    if n == 0 || poles.len() < pole_count(n) {
        return 0.0;
    }
    let eps = ripple_factor_f64(ripple_db as f64);
    let a = libm::asinh(1.0 / eps) / (n as f64);
    let sh = libm::sinh(a);
    let ch = libm::cosh(a);
    let odd = n % 2 == 1;
    let mut g = if odd {
        1.0
    } else {
        1.0 / libm::sqrt(1.0 + eps * eps)
    };
    let pairs = n / 2;
    let mut i = 0;
    while i < pairs {
        let theta = pair_angle_f64(n, i);
        let re = -(sh * libm::sin(theta));
        let im = ch * libm::cos(theta);
        poles[i] = narrow(ComplexF64 { re, im });
        g *= re * re + im * im;
        i += 1;
    }
    if odd {
        let re = -sh;
        poles[pairs] = narrow(ComplexF64 { re, im: 0.0 });
        g *= -re;
    }
    g as f32
}

/// Poles and zeros of the Chebyshev type II low-pass of order `n`, in `f32`: computed in `f64` as
/// [`chebyshev2_f64`] does, then each pole, each zero and the gain rounded to `f32`
/// (`prototype.chebyshev2_f32_spec`).
pub fn chebyshev2_f32(n: usize, stop_db: f32, poles: &mut [ComplexF32], zeros: &mut [f32]) -> f32 {
    let pairs = n / 2;
    if n == 0 || poles.len() < pole_count(n) || zeros.len() < pairs {
        return 0.0;
    }
    let es = ripple_factor_f64(stop_db as f64);
    let a = libm::asinh(es) / (n as f64);
    let sh = libm::sinh(a);
    let ch = libm::cosh(a);
    let mut g = 1.0;
    let mut i = 0;
    while i < pairs {
        let theta = pair_angle_f64(n, i);
        let c = libm::cos(theta);
        let pr = -(sh * libm::sin(theta));
        let pi = ch * c;
        let m = pr * pr + pi * pi;
        let re = pr / m;
        let im = pi / m;
        let w = 1.0 / c;
        poles[i] = narrow(ComplexF64 { re, im });
        zeros[i] = w as f32;
        g *= (re * re + im * im) / (w * w);
        i += 1;
    }
    if n % 2 == 1 {
        let re = -(1.0 / sh);
        poles[pairs] = narrow(ComplexF64 { re, im: 0.0 });
        g *= -re;
    }
    g as f32
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analog::{self, SectionF32, SectionF64};

    const MARK_F64: ComplexF64 = ComplexF64 { re: 7.0, im: -9.0 };
    const MARK_F32: ComplexF32 = ComplexF32 { re: 7.0, im: -9.0 };
    const RIPPLES: [f64; 3] = [0.01, 0.5, 3.0];
    const STOPS: [f64; 3] = [20.0, 60.0, 120.0];

    /// `10^(db/10)`, which is `1 + ε²`.
    fn power_ratio(db: f64) -> f64 {
        libm::pow(10.0, db / 10.0)
    }

    fn assert_near(got: f64, expected: f64, tol: f64) {
        assert!((got - expected).abs() <= tol, "{got} against {expected}");
    }

    fn assert_rel(got: f64, expected: f64, tol: f64, what: &str, n: usize, db: f64) {
        assert!(
            (got / expected - 1.0).abs() <= tol,
            "{what}, n = {n}, {db} dB: {got} against {expected}"
        );
    }

    fn type1_f64(n: usize, db: f64) -> (f64, [SectionF64; 32]) {
        let mut p = [ComplexF64::default(); 32];
        let mut s = [SectionF64::default(); 32];
        let used = pole_count(n);
        let g = chebyshev1_f64(n, db, &mut p);
        analog::sections_from_poles_f64(&p[..used], &[], g, n % 2 == 1, &mut s);
        (g, s)
    }

    fn type2_f64(n: usize, db: f64) -> ([f64; 32], [SectionF64; 32]) {
        let mut p = [ComplexF64::default(); 32];
        let mut z = [0.0; 32];
        let mut s = [SectionF64::default(); 32];
        let used = pole_count(n);
        let g = chebyshev2_f64(n, db, &mut p, &mut z);
        analog::sections_from_poles_f64(&p[..used], &z[..n / 2], g, n % 2 == 1, &mut s);
        (z, s)
    }

    /// D. Rowell, *2.161 Signal Processing: Continuous and Discrete*, Lecture 7 notes, MIT
    /// OpenCourseWare, Fall 2008, section 2, Example 1: order 3, `ε = 1/3`, edge 10 rad/s, poles
    /// `-3.219 ± j10.30` and `-6.438`, numerator 750. The exact real parts are `-3.21977…`
    /// and `-6.43954…`, so the last printed digits are off by up to 2.
    #[test]
    fn matches_rowell_example_1() {
        let mut p = [MARK_F64; 2];
        let g = chebyshev1_f64(3, 10.0 * libm::log10(10.0 / 9.0), &mut p);
        assert_near(p[0].re * 10.0, -3.219, 0.002);
        assert_near(p[0].im * 10.0, 10.30, 0.005);
        assert_near(p[1].re * 10.0, -6.438, 0.002);
        assert_near(g * 1000.0, 750.0, 1e-9);
    }

    /// The same notes, Example 2: type II, order 3, stop-band edge 20 rad/s, attenuation from
    /// `T_3(2)/3 = 26/3`, poles `-5.609 ± j13.117` and `-18.14`, zeros `±j23.07`, transfer function
    /// `6.9365(s² + 532.2)/((s + 18.14)(s² + 11.22s + 203.5))`. The printed zero is off in its last
    /// digits (exactly, it is `20/cos(π/6) = 23.094…`) and the printed gain goes with it, so the
    /// test compares gain times squared zero.
    #[test]
    fn matches_rowell_example_2() {
        let mut p = [MARK_F64; 2];
        let mut z = [0.0; 1];
        let e = 26.0 / 3.0;
        let g = chebyshev2_f64(3, 10.0 * libm::log10(1.0 + e * e), &mut p, &mut z);
        assert_near(p[0].re * 20.0, -5.609, 0.0005);
        assert_near(p[0].im * 20.0, 13.117, 0.0005);
        assert_near(p[1].re * 20.0, -18.14, 0.005);
        assert_near(z[0] * 20.0, 40.0 / libm::sqrt(3.0), 1e-13);
        assert_near(z[0] * 20.0, 23.07, 0.03);
        let w = z[0] * 20.0;
        assert_rel(g * 20.0 * w * w, 6.9365 * 532.2, 5e-4, "gain", 3, 0.0);
    }

    /// "Chebyshev filter", Wikipedia, "The transfer function": the type I gain is
    /// `1/(2^(n-1)·ε)`.
    #[test]
    fn type_1_gain() {
        for n in 1..=12 {
            for db in RIPPLES {
                let eps = libm::sqrt(libm::expm1(db * core::f64::consts::LN_10 / 10.0));
                let expected = 1.0 / (libm::ldexp(1.0, n as i32 - 1) * eps);
                let mut p = [MARK_F64; 6];
                let g = chebyshev1_f64(n, db, &mut p);
                assert_rel(g, expected, 4e-16 * (n + 3) as f64, "gain", n, db);
                let mut q = [MARK_F32; 6];
                let g = chebyshev1_f32(n, db as f32, &mut q) as f64;
                assert_rel(g, expected, 2e-7 * (n + 3) as f64, "gain (f32)", n, db);
            }
        }
    }

    #[test]
    fn type_1_response() {
        for n in 1..=12 {
            for db in RIPPLES {
                let floor = 1.0 / power_ratio(db);
                let (_, s) = type1_f64(n, db);
                let s = &s[..pole_count(n)];
                let h = |w| analog::cascade_power_f64(s, w);
                assert_rel(h(1.0), floor, 1e-12, "edge", n, db);
                let at_zero = if n % 2 == 1 { 1.0 } else { floor };
                assert_rel(h(0.0), at_zero, 1e-13, "zero", n, db);
                for k in 0..=1000 {
                    let p = h(k as f64 / 1000.0);
                    assert!(p >= floor * (1.0 - 1e-12) && p <= 1.0 + 1e-12);
                }
                // The extremes, at cos(kπ/n): in turn `1/(1 + ε²)` and, between them, 1.
                for k in 0..n {
                    let x = core::f64::consts::PI * (k as f64) / (n as f64);
                    assert_rel(h(libm::cos(x)), floor, 1e-12, "minimum", n, db);
                    let x = pair_angle_f64(n, k);
                    assert_rel(h(libm::cos(x)), 1.0, 1e-12, "maximum", n, db);
                }
                // Falling beyond the edge.
                assert!(h(1.1) < floor && h(2.0) < h(1.1));
            }
        }
    }

    #[test]
    fn type_2_response() {
        for n in 1..=12 {
            for db in STOPS {
                let ceiling = 1.0 / power_ratio(db);
                let (z, s) = type2_f64(n, db);
                let s = &s[..pole_count(n)];
                let h = |w| analog::cascade_power_f64(s, w);
                assert_rel(h(0.0), 1.0, 1e-13, "zero", n, db);
                assert_rel(h(1.0), ceiling, 1e-10, "edge", n, db);
                for k in 1..=1000 {
                    let p = h(1000.0 / k as f64);
                    assert!(p <= ceiling * (1.0 + 1e-10));
                }
                for (i, &w) in z[..n / 2].iter().enumerate() {
                    let exact = 1.0 / libm::cos(pair_angle_f64(n, i));
                    assert_rel(w, exact, 1e-15, "zero frequency", n, db);
                    assert!(w > 1.0);
                    assert!(h(w) <= 1e-25 * ceiling + 1e-40, "{n} {db} {w} {}", h(w));
                }
            }
        }
    }

    /// The `f32` functions against the `f64` ones.
    #[test]
    fn f32_agrees_with_f64() {
        let close = |x: f32, y: f64| (x as f64 - y).abs() <= 1e-6 * y.abs().max(1.0);
        for n in 1..=12 {
            let odd = n % 2 == 1;
            let used = pole_count(n);
            for (r, d) in RIPPLES.into_iter().zip(STOPS) {
                let mut p = [MARK_F64; 6];
                let mut q = [MARK_F32; 6];
                chebyshev1_f64(n, r, &mut p);
                let g = chebyshev1_f32(n, r as f32, &mut q);
                let mut s = [SectionF32::default(); 6];
                analog::sections_from_poles_f32(&q[..used], &[], g, odd, &mut s);
                let h0 = analog::cascade_power_f32(&s[..used], 0.0) as f64;
                let at_zero = if odd { 1.0 } else { 1.0 / power_ratio(r) };
                assert_rel(h0, at_zero, 1e-5, "zero (f32)", n, r);
                for i in 0..used {
                    assert!(close(q[i].re, p[i].re) && close(q[i].im, p[i].im));
                }

                let mut z = [0.0; 6];
                let mut y = [0.0; 6];
                chebyshev2_f64(n, d, &mut p, &mut z);
                let g = chebyshev2_f32(n, d as f32, &mut q, &mut y);
                analog::sections_from_poles_f32(&q[..used], &y[..n / 2], g, odd, &mut s);
                let h0 = analog::cascade_power_f32(&s[..used], 0.0) as f64;
                assert_rel(h0, 1.0, 1e-5, "zero (f32)", n, d);
                for i in 0..used {
                    assert!(close(q[i].re, p[i].re) && close(q[i].im, p[i].im));
                }
                for i in 0..n / 2 {
                    assert!(close(y[i], z[i]));
                }
            }
        }
    }

    #[test]
    fn poles_in_the_left_half_plane() {
        for n in 1..=64 {
            for (r, d) in RIPPLES.into_iter().zip(STOPS) {
                let mut p = [[MARK_F64; 34]; 2];
                let mut q = [[MARK_F32; 34]; 2];
                let mut z = [7.0; 34];
                let mut y = [7.0; 34];
                let used = pole_count(n);
                assert!(chebyshev1_f64(n, r, &mut p[0]) > 0.0);
                assert!(chebyshev2_f64(n, d, &mut p[1], &mut z) > 0.0);
                assert!(chebyshev1_f32(n, r as f32, &mut q[0]) > 0.0);
                assert!(chebyshev2_f32(n, d as f32, &mut q[1], &mut y) > 0.0);
                for (p, q) in p.iter().zip(&q) {
                    for i in 0..n / 2 {
                        assert!(p[i].re < 0.0 && p[i].im > 0.0);
                        assert!(q[i].re < 0.0 && q[i].im > 0.0);
                        if i > 0 {
                            // Pair 0 is nearest the imaginary axis.
                            assert!(p[i].re < p[i - 1].re && q[i].re < q[i - 1].re);
                        }
                    }
                    if n % 2 == 1 {
                        assert!(p[n / 2].re < 0.0 && q[n / 2].re < 0.0);
                        // `to_bits` tells `0.0` from `-0.0`.
                        assert_eq!(p[n / 2].im.to_bits(), 0.0f64.to_bits());
                        assert_eq!(q[n / 2].im.to_bits(), 0.0f32.to_bits());
                    }
                    assert!(p[used..].iter().all(|&x| x == MARK_F64));
                    assert!(q[used..].iter().all(|&x| x == MARK_F32));
                }
                assert!(z[n / 2..].iter().all(|&x| x == 7.0));
                assert!(y[n / 2..].iter().all(|&x| x == 7.0));
            }
        }
    }

    /// Order 1: the type I pole is `-1/ε` and the type II pole `-1/e` (`e` the stop-band factor).
    #[test]
    fn order_1() {
        let mut p = [MARK_F64; 1];
        for db in [0.01, 0.5, 3.0, 20.0, 60.0] {
            let e = libm::sqrt(power_ratio(db) - 1.0);
            let g = chebyshev1_f64(1, db, &mut p);
            assert_rel(p[0].re, -1.0 / e, 1e-12, "pole", 1, db);
            assert_eq!(g, -p[0].re);
            let g = chebyshev2_f64(1, db, &mut p, &mut []);
            assert_rel(p[0].re, -1.0 / e, 1e-12, "pole", 1, db);
            assert_eq!(g, -p[0].re);
        }
    }

    #[test]
    fn order_zero_and_short_slices_write_nothing() {
        let mut p = [MARK_F64; 4];
        let mut q = [MARK_F32; 4];
        let mut z = [7.0f64; 4];
        let mut y = [7.0f32; 4];
        for n in [0, 9, 10, usize::MAX - 1, usize::MAX] {
            assert_eq!(chebyshev1_f64(n, 1.0, &mut p).to_bits(), 0);
            assert_eq!(chebyshev1_f32(n, 1.0, &mut q).to_bits(), 0);
            assert_eq!(chebyshev2_f64(n, 40.0, &mut p, &mut z).to_bits(), 0);
            assert_eq!(chebyshev2_f32(n, 40.0, &mut q, &mut y).to_bits(), 0);
        }
        // Enough poles, too few zeros.
        assert_eq!(chebyshev2_f64(8, 40.0, &mut p, &mut z[..3]).to_bits(), 0);
        assert_eq!(chebyshev2_f32(8, 40.0, &mut q, &mut y[..3]).to_bits(), 0);
        assert_eq!(p, [MARK_F64; 4]);
        assert_eq!(q, [MARK_F32; 4]);
        assert_eq!((z, y), ([7.0; 4], [7.0; 4]));
        // Exactly long enough.
        for n in [7, 8] {
            assert!(chebyshev1_f64(n, 1.0, &mut p) > 0.0);
            assert!(chebyshev1_f32(n, 1.0, &mut q) > 0.0);
            assert!(chebyshev2_f64(n, 40.0, &mut p, &mut z[..n / 2]) > 0.0);
            assert!(chebyshev2_f32(n, 40.0, &mut q, &mut y[..n / 2]) > 0.0);
        }
    }

    /// Levels far outside the typical ones: finite, nonzero results up to 3082 dB and
    /// down to 1e-300 dB, and not beyond, where the ripple factor is infinite or 0; in `f32`, at
    /// 1e-37 and 385 dB.
    #[test]
    fn limits_of_the_level() {
        let mut p = [MARK_F64; 32];
        let mut q = [MARK_F32; 32];
        let mut z = [7.0; 32];
        let mut y = [7.0; 32];
        for n in 1..=64 {
            let used = pole_count(n);
            for db in [1e-300, 3082.0] {
                let g = [
                    chebyshev1_f64(n, db, &mut p),
                    chebyshev2_f64(n, db, &mut p, &mut z),
                ];
                assert!(g.iter().all(|&g| g > 0.0 && g.is_finite()), "{n} {db}");
                assert!(p[..used].iter().all(|p| p.re < 0.0 && p.re.is_finite()));
            }
            for db in [1e-37, 385.0] {
                let g = [
                    chebyshev1_f32(n, db, &mut q),
                    chebyshev2_f32(n, db, &mut q, &mut y),
                ];
                assert!(g.iter().all(|&g| g > 0.0 && g.is_finite()), "{n} {db}");
                assert!(q[..used].iter().all(|q| q.re < 0.0 && q.re.is_finite()));
            }
            // Beyond the overflow of `expm1`: the type I gain is 0.
            assert_eq!(chebyshev1_f64(n, 3083.0, &mut p), 0.0);
        }
        // Type II there: NaN poles for the pairs, and a real pole of 0.
        chebyshev2_f64(3, 3083.0, &mut p, &mut z);
        assert!(p[0].re.is_nan() && p[1].re == 0.0);
        // A level of 0, or one that rounds to 0: infinite real poles.
        for db in [0.0, 5e-324] {
            chebyshev1_f64(3, db, &mut p);
            assert_eq!(p[1].re, f64::NEG_INFINITY);
            chebyshev2_f64(3, db, &mut p, &mut z);
            assert_eq!(p[1].re, f64::NEG_INFINITY);
        }
    }

    /// The `f32` gain at high levels, for orders 1 to 64: a normal number up to 379 dB and above 0
    /// up to 523 dB; for type I of order 64, subnormal from 380 dB and 0 from 524 dB.
    #[test]
    fn f32_gain_at_high_levels() {
        let mut p = [MARK_F32; 32];
        let mut z = [7.0; 32];
        for n in 1..=64 {
            for (db, least) in [(379.0, f32::MIN_POSITIVE), (523.0, f32::from_bits(1))] {
                assert!(chebyshev1_f32(n, db, &mut p) >= least, "{n} {db}");
                assert!(chebyshev2_f32(n, db, &mut p, &mut z) >= least, "{n} {db}");
            }
        }
        assert!(chebyshev1_f32(64, 380.0, &mut p) < f32::MIN_POSITIVE);
        assert_eq!(chebyshev1_f32(64, 524.0, &mut p), 0.0);
    }

    /// Other values: nothing panics.
    #[test]
    fn odd_arguments() {
        let mut p = [MARK_F64; 4];
        let mut z = [7.0; 4];
        for db in [-1.0, 0.0, 1e9, f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
            for n in 1..=8 {
                chebyshev1_f64(n, db, &mut p);
                chebyshev2_f64(n, db, &mut p, &mut z);
                chebyshev1_f32(n, db as f32, &mut [MARK_F32; 4]);
                chebyshev2_f32(n, db as f32, &mut [MARK_F32; 4], &mut [0.0; 4]);
            }
        }
    }
}
