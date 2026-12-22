//! The Butterworth low-pass prototype. See [`butterworth_f64`].

use super::{pair_angle_f64, pole_count};
use crate::complex::{narrow, ComplexF32, ComplexF64};

/// Poles of the Butterworth low-pass of order `n` with its -3 dB point at 1 rad/s, in `f64`:
/// writes them to the first `n / 2 + n % 2` entries of `poles` and returns the gain, `1.0`. When
/// `n` is 0 or `poles` is shorter than that, writes nothing and returns `0.0`. Entry `i < n / 2`
/// is `(-libm::sin(theta), libm::cos(theta))` with
/// `theta = PI * ((2 * i + 1) as f64) / (2.0 * (n as f64))`; for odd `n`, entry `n / 2` is
/// `(-1.0, 0.0)` (`prototype.butterworth_f64_spec`). Meant for `1 <= n <= 64`. See the
/// [module documentation](super) for the layout.
pub fn butterworth_f64(n: usize, poles: &mut [ComplexF64]) -> f64 {
    if n == 0 || poles.len() < pole_count(n) {
        return 0.0;
    }
    let pairs = n / 2;
    let mut i = 0;
    while i < pairs {
        let theta = pair_angle_f64(n, i);
        poles[i] = ComplexF64 {
            re: -libm::sin(theta),
            im: libm::cos(theta),
        };
        i += 1;
    }
    if n % 2 == 1 {
        poles[pairs] = ComplexF64 { re: -1.0, im: 0.0 };
    }
    1.0
}

/// Poles of the Butterworth low-pass of order `n` with its -3 dB point at 1 rad/s, in `f32`:
/// computed in `f64` as [`butterworth_f64`] does, then rounded to `f32`
/// (`prototype.butterworth_f32_spec`).
pub fn butterworth_f32(n: usize, poles: &mut [ComplexF32]) -> f32 {
    if n == 0 || poles.len() < pole_count(n) {
        return 0.0;
    }
    let pairs = n / 2;
    let mut i = 0;
    while i < pairs {
        let theta = pair_angle_f64(n, i);
        poles[i] = narrow(ComplexF64 {
            re: -libm::sin(theta),
            im: libm::cos(theta),
        });
        i += 1;
    }
    if n % 2 == 1 {
        poles[pairs] = ComplexF32 { re: -1.0, im: 0.0 };
    }
    1.0
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analog::{self, SectionF32, SectionF64};

    const MARK_F64: ComplexF64 = ComplexF64 { re: 7.0, im: -9.0 };
    const MARK_F32: ComplexF32 = ComplexF32 { re: 7.0, im: -9.0 };

    fn poles_f64(n: usize) -> [ComplexF64; 40] {
        let mut poles = [MARK_F64; 40];
        assert_eq!(butterworth_f64(n, &mut poles), 1.0);
        poles
    }

    fn poles_f32(n: usize) -> [ComplexF32; 40] {
        let mut poles = [MARK_F32; 40];
        assert_eq!(butterworth_f32(n, &mut poles), 1.0);
        poles
    }

    fn assert_close(p: ComplexF64, re: f64, im: f64, tol: f64) {
        assert!(
            (p.re - re).abs() <= tol && (p.im - im).abs() <= tol,
            "{p:?} against ({re}, {im})"
        );
    }

    #[test]
    fn closed_forms() {
        let r2 = libm::sqrt(2.0);
        let r3 = libm::sqrt(3.0);
        // sin(π/8) and cos(π/8) from the half-angle formulas.
        let s8 = 0.5 * libm::sqrt(2.0 - r2);
        let c8 = 0.5 * libm::sqrt(2.0 + r2);
        let tol = 3e-16;

        assert_eq!(poles_f64(1)[0], ComplexF64 { re: -1.0, im: 0.0 });
        assert_close(poles_f64(2)[0], -r2 / 2.0, r2 / 2.0, tol);
        let p = poles_f64(3);
        assert_close(p[0], -0.5, r3 / 2.0, tol);
        assert_eq!(p[1], ComplexF64 { re: -1.0, im: 0.0 });
        let p = poles_f64(4);
        assert_close(p[0], -s8, c8, tol);
        assert_close(p[1], -c8, s8, tol);
    }

    /// D. Rowell, *2.161 Signal Processing: Continuous and Discrete*, Lecture 7 notes, MIT
    /// OpenCourseWare, Fall 2008, section 1: an order-4 design with poles `-5.04 ± j12.16` and
    /// `-12.16 ± j5.04` on a circle of radius 13.16.
    #[test]
    fn matches_rowell_order_4() {
        let p = poles_f64(4);
        let tol = 0.005 + 1e-9; // half of the last printed digit
        let scaled = |p: ComplexF64| ComplexF64 {
            re: p.re * 13.16,
            im: p.im * 13.16,
        };
        assert_close(scaled(p[0]), -5.04, 12.16, tol);
        assert_close(scaled(p[1]), -12.16, 5.04, tol);
    }

    #[test]
    fn poles_on_the_unit_circle_in_the_left_half_plane() {
        for n in 1..=64 {
            let p = poles_f64(n);
            let q = poles_f32(n);
            for i in 0..n / 2 {
                assert!((libm::hypot(p[i].re, p[i].im) - 1.0).abs() <= 4e-16);
                assert!(p[i].re < 0.0 && p[i].im > 0.0, "n = {n}, i = {i}");
                assert!((libm::hypotf(q[i].re, q[i].im) - 1.0).abs() <= 2e-7);
                assert!(q[i].re < 0.0 && q[i].im > 0.0, "n = {n}, i = {i}");
                if i > 0 {
                    // Pair 0 is nearest the imaginary axis.
                    assert!(p[i].re < p[i - 1].re && q[i].re < q[i - 1].re);
                }
            }
            let mut used = n / 2;
            if n % 2 == 1 {
                // `to_bits` tells `0.0` from `-0.0`.
                assert_eq!(p[used].re.to_bits(), (-1.0f64).to_bits());
                assert_eq!(p[used].im.to_bits(), 0.0f64.to_bits());
                assert_eq!(q[used].re.to_bits(), (-1.0f32).to_bits());
                assert_eq!(q[used].im.to_bits(), 0.0f32.to_bits());
                used += 1;
            }
            for i in used..40 {
                assert_eq!(p[i], MARK_F64);
                assert_eq!(q[i], MARK_F32);
            }
        }
    }

    /// `|H(jω)|² = 1/(1 + ω^(2n))`, with `H` evaluated from the poles through
    /// `analog::sections_from_poles_*`.
    #[test]
    fn butterworth_response() {
        for n in 1..=16 {
            let used = n / 2 + n % 2;
            let p = poles_f64(n);
            let q = poles_f32(n);
            let mut s = [SectionF64::default(); 8];
            let mut t = [SectionF32::default(); 8];
            let odd = n % 2 == 1;
            analog::sections_from_poles_f64(&p[..used], &[], 1.0, odd, &mut s);
            analog::sections_from_poles_f32(&q[..used], &[], 1.0, odd, &mut t);
            for w in [0.1, 0.5, 1.0, 2.0, 10.0] {
                let mut w2n = 1.0;
                for _ in 0..2 * n {
                    w2n *= w;
                }
                let expected = 1.0 / (1.0 + w2n);
                let got = analog::cascade_power_f64(&s[..used], w);
                assert!(
                    ((got - expected) / expected).abs() <= 1e-13,
                    "n = {n}, w = {w}: {got} against {expected}"
                );
                let got = analog::cascade_power_f32(&t[..used], w as f32) as f64;
                assert!(
                    ((got - expected) / expected).abs() <= 5e-5,
                    "n = {n}, w = {w}: {got} against {expected} (f32)"
                );
            }
        }
    }

    #[test]
    fn order_zero_and_short_slices_write_nothing() {
        let mut p = [MARK_F64; 4];
        let mut q = [MARK_F32; 4];
        for n in [0, 9, 10, usize::MAX - 1, usize::MAX] {
            assert_eq!(butterworth_f64(n, &mut p).to_bits(), 0.0f64.to_bits());
            assert_eq!(butterworth_f32(n, &mut q).to_bits(), 0.0f32.to_bits());
        }
        assert_eq!(p, [MARK_F64; 4]);
        assert_eq!(q, [MARK_F32; 4]);
        assert_eq!(butterworth_f64(1, &mut []), 0.0);
        assert_eq!(butterworth_f32(1, &mut []), 0.0);
        // Exactly long enough.
        assert_eq!(butterworth_f64(7, &mut p), 1.0);
        assert_eq!(butterworth_f64(8, &mut p), 1.0);
        assert_eq!(butterworth_f32(7, &mut q), 1.0);
        assert_eq!(butterworth_f32(8, &mut q), 1.0);
    }
}
