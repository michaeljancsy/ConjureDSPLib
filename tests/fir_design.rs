//! Tests of `fir_design` through its public functions, against closed forms and a direct DFT.

use conjure_dsp_lib::fft_real::{init_trig_f32, init_trig_f64, trig_len};
use conjure_dsp_lib::fir_design::*;
use core::f64::consts::PI;

/// A small deterministic generator (xorshift64), so the "random" inputs are the same on
/// every run and need no dependency.
struct Rng(u64);

impl Rng {
    /// A value in `[0, 1)`.
    fn next(&mut self) -> f64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        (x >> 11) as f64 / (1u64 << 53) as f64
    }
}

macro_rules! fir_tests {
    ($name:ident, $t:ident, $init:ident, $hann:ident, $design:ident, $respond:ident) => {
        mod $name {
            use super::*;

            fn hann(n: usize) -> Vec<$t> {
                let mut w = vec![9.0; n];
                $hann(&mut w);
                w
            }

            fn design(amplitude: &[$t], window: &[$t]) -> Vec<$t> {
                let n = window.len();
                let mut trig = vec![0.0; trig_len(n)];
                assert!($init(&mut trig, n));
                let (mut kernel, mut spectrum, mut scratch) =
                    (vec![9.0; n], vec![9.0; n], vec![9.0; n]);
                assert!($design(
                    amplitude,
                    window,
                    &mut kernel,
                    &mut spectrum,
                    &mut scratch,
                    &trig
                ));
                kernel
            }

            /// The kernel of `re + j·im`, with NaN in the unused `im[0]` and `im[n/2]`.
            fn respond(re: &[$t], im: &[$t], window: &[$t]) -> Vec<$t> {
                let n = window.len();
                let mut im = im.to_vec();
                (im[0], im[n / 2]) = ($t::NAN, $t::NAN);
                let mut trig = vec![0.0; trig_len(n)];
                assert!($init(&mut trig, n));
                let (mut kernel, mut spectrum, mut scratch) =
                    (vec![9.0; n], vec![9.0; n], vec![9.0; n]);
                assert!($respond(
                    re,
                    &im,
                    window,
                    &mut kernel,
                    &mut spectrum,
                    &mut scratch,
                    &trig
                ));
                kernel
            }

            /// The error the tests allow, for targets at most 1 in size: `4·log2(n)·ε`.
            fn tol(n: usize) -> f64 {
                4.0 * n.trailing_zeros() as f64 * $t::EPSILON as f64
            }

            /// A smooth pseudo-random target between 0 and 1 (random values, averaged).
            fn smooth(n: usize, seed: u64) -> Vec<$t> {
                let mut rng = Rng(seed);
                let r: Vec<f64> = (0..n / 2 + 9).map(|_| rng.next()).collect();
                r.windows(9)
                    .map(|w| (w.iter().sum::<f64>() / 9.0) as $t)
                    .collect()
            }

            /// `Σ kernel[i]·e^(-j2πki/n)`, as a real and an imaginary part.
            fn dft(kernel: &[$t], k: usize) -> (f64, f64) {
                let n = kernel.len();
                let mut sum = (0.0, 0.0);
                for (i, &h) in kernel.iter().enumerate() {
                    let angle = 2.0 * PI * (k * i % n) as f64 / n as f64;
                    sum.0 += h as f64 * libm::cos(angle);
                    sum.1 -= h as f64 * libm::sin(angle);
                }
                sum
            }

            #[test]
            fn flat_target_is_a_centered_impulse() {
                for bits in 1..=14 {
                    let n = 1usize << bits;
                    let kernel = design(&vec![1.0; n / 2 + 1], &vec![1.0; n]);
                    for (i, &h) in kernel.iter().enumerate() {
                        let want = if i == n / 2 { 1.0 } else { 0.0 };
                        assert!((h as f64 - want).abs() <= tol(n), "{n} {i} {h}");
                    }
                }
            }

            #[test]
            fn box_target_is_the_periodic_sinc() {
                for (n, cutoffs) in [
                    (4, vec![0, 1]),
                    (16, vec![0, 3, 7]),
                    (64, vec![1, 8, 31]),
                    (1024, vec![0, 5, 100, 256, 511]),
                    (8192, vec![17, 2000]),
                ] {
                    for cut in cutoffs {
                        let amplitude: Vec<$t> = (0..=n / 2)
                            .map(|k| if k <= cut { 1.0 } else { 0.0 })
                            .collect();
                        let kernel = design(&amplitude, &vec![1.0; n]);
                        for (i, &h) in kernel.iter().enumerate() {
                            let m = i as f64 - (n / 2) as f64;
                            let bins = (2 * cut + 1) as f64;
                            let nf = n as f64;
                            let want = if m == 0.0 {
                                bins / nf
                            } else {
                                libm::sin(PI * bins * m / nf) / (nf * libm::sin(PI * m / nf))
                            };
                            assert!((h as f64 - want).abs() <= tol(n), "{n} {cut} {i}");
                        }
                    }
                }
            }

            #[test]
            fn measured_response_at_every_bin() {
                for bits in 1..=11 {
                    let n = 1usize << bits;
                    let half = n / 2;
                    let a = smooth(n, 0x9E37_79B9_7F4A_7C15 + bits as u64);
                    let plain = design(&a, &vec![1.0; n]);
                    let hanned = design(&a, &hann(n));
                    for k in 0..=half {
                        let sign = if k % 2 == 0 { 1.0 } else { -1.0 };
                        let at = |k: usize| a[k] as f64;
                        let below = if k == 0 { at(1) } else { at(k - 1) };
                        let above = if k == half { at(half - 1) } else { at(k + 1) };
                        let (re, im) = dft(&plain, k);
                        assert!((re - sign * at(k)).abs() <= tol(n), "{n} {k}");
                        assert!(im.abs() <= tol(n), "{n} {k}");
                        let want = sign * (at(k) / 2.0 + below / 4.0 + above / 4.0);
                        let (re, im) = dft(&hanned, k);
                        assert!((re - want).abs() <= tol(n), "{n} {k}");
                        assert!(im.abs() <= tol(n), "{n} {k}");
                    }
                }
            }

            /// The largest difference between `v[i]` and `v[n - i]`, each of them finite.
            fn asymmetry(v: &[$t]) -> f64 {
                let mut largest = 0.0;
                for i in 1..v.len() {
                    let d = (v[i] as f64 - v[v.len() - i] as f64).abs();
                    assert!(d.is_finite(), "{} {i}", v.len());
                    largest = f64::max(largest, d);
                }
                largest
            }

            /// `Σ v[i]`, adding halves to keep the test's own rounding error small.
            fn sum(v: &[$t]) -> f64 {
                match v {
                    [x] => *x as f64,
                    _ => sum(&v[..v.len() / 2]) + sum(&v[v.len() / 2..]),
                }
            }

            #[test]
            fn symmetry_about_the_center() {
                for bits in 1..=20 {
                    let n = 1usize << bits;
                    let w = hann(n);
                    let a = smooth(n, 77 + bits as u64);
                    let plain = design(&a, &vec![1.0; n]);
                    let hanned = design(&a, &w);
                    // The kernels themselves: the sum of the taps is the DFT at bin 0.
                    let (a0, a1) = (a[0] as f64, a[1] as f64);
                    assert!((sum(&plain) - a0).abs() <= tol(n), "{n}");
                    assert!(
                        (sum(&hanned) - (a0 / 2.0 + a1 / 2.0)).abs() <= tol(n),
                        "{n}"
                    );
                    assert!(asymmetry(&w) <= 2.0 * f64::EPSILON);
                    if $t::MANTISSA_DIGITS == 24 {
                        assert_eq!(asymmetry(&w), 0.0);
                    }
                    assert!(asymmetry(&plain) <= 0.5 * $t::EPSILON as f64);
                    assert!(asymmetry(&hanned) <= 0.5 * $t::EPSILON as f64);
                }
            }

            #[test]
            fn hann_values() {
                $hann(&mut []);
                assert_eq!(hann(1), [0.0]);
                for bits in 1..=20 {
                    let n = 1usize << bits;
                    let w = hann(n);
                    assert_eq!(w[0], 0.0);
                    assert_eq!(w[n / 2], 1.0);
                    if n >= 4 {
                        assert!((w[n / 4] - 0.5).abs() <= 2.0 * $t::EPSILON);
                        assert!((w[3 * n / 4] - 0.5).abs() <= 2.0 * $t::EPSILON);
                    }
                }
            }

            #[test]
            fn wrong_sizes_change_nothing() {
                // Kernel, amplitude, window, spectrum, scratch and table lengths.
                let call = |n: usize, a: usize, w: usize, sp: usize, sc: usize, t: usize| {
                    let mut kernel = vec![7.0; n];
                    let ok = $design(
                        &vec![1.0; a],
                        &vec![1.0; w],
                        &mut kernel,
                        &mut vec![0.0; sp],
                        &mut vec![0.0; sc],
                        &vec![0.5; t],
                    );
                    assert!(ok || kernel.iter().all(|&h| h == 7.0));
                    ok
                };
                for n in 0..=70usize {
                    let t = trig_len(n);
                    let ok = call(n, n / 2 + 1, n, n, n, t);
                    assert_eq!(ok, n >= 2 && n.is_power_of_two(), "{n}");
                }
                assert!(call(32, 17, 32, 32, 40, 20));
                for (a, w, sp, sc, t) in [
                    (16, 32, 32, 32, 12),
                    (18, 32, 32, 32, 12),
                    (17, 31, 32, 32, 12),
                    (17, 33, 32, 32, 12),
                    (17, 32, 31, 32, 12),
                    (17, 32, 33, 32, 12),
                    (17, 32, 32, 31, 12),
                    (17, 32, 32, 32, 11),
                ] {
                    assert!(!call(32, a, w, sp, sc, t));
                }
            }

            #[test]
            fn pure_delay_is_a_shifted_impulse() {
                for bits in 1..=12 {
                    let n = 1usize << bits;
                    for d in [0i32, 1, -1, 2, -3, 7, -20] {
                        if d.unsigned_abs() as usize >= n / 2 && d != 0 {
                            continue;
                        }
                        let angle = |k: usize| 2.0 * PI * k as f64 * d as f64 / n as f64;
                        let re: Vec<$t> = (0..=n / 2).map(|k| libm::cos(angle(k)) as $t).collect();
                        let im: Vec<$t> = (0..=n / 2).map(|k| -libm::sin(angle(k)) as $t).collect();
                        let kernel = respond(&re, &im, &vec![1.0; n]);
                        let center = (n as i32 / 2 + d) as usize;
                        for (i, &h) in kernel.iter().enumerate() {
                            let want = if i == center { 1.0 } else { 0.0 };
                            assert!((h as f64 - want).abs() <= tol(n), "{n} {d} {i} {h}");
                        }
                    }
                }
            }

            /// The response `(c + e^(-jω))/(1 + c·e^(-jω))` of a first-order all-pass at `2πk/n`.
            fn all_pass(c: f64, k: usize, n: usize) -> (f64, f64) {
                let w = 2.0 * PI * k as f64 / n as f64;
                let (cos, sin) = (libm::cos(w), libm::sin(w));
                let (nr, ni, dr, di) = (c + cos, -sin, 1.0 + c * cos, -c * sin);
                let d = dr * dr + di * di;
                ((nr * dr + ni * di) / d, (ni * dr - nr * di) / d)
            }

            #[test]
            fn all_pass_phase_is_met_at_every_bin() {
                for bits in 1..=11 {
                    let n = 1usize << bits;
                    for c in [-0.9, -0.3, 0.5] {
                        let h: Vec<_> = (0..=n / 2).map(|k| all_pass(c, k, n)).collect();
                        let re: Vec<$t> = h.iter().map(|z| z.0 as $t).collect();
                        let im: Vec<$t> = h.iter().map(|z| z.1 as $t).collect();
                        let kernel = respond(&re, &im, &vec![1.0; n]);
                        for (k, z) in h.iter().enumerate() {
                            let sign = if k % 2 == 0 { 1.0 } else { -1.0 };
                            let got = dft(&kernel, k);
                            assert!((got.0 - sign * z.0).abs() <= tol(n), "{n} {c} {k}");
                            assert!((got.1 - sign * z.1).abs() <= tol(n), "{n} {c} {k}");
                        }
                    }
                }
            }

            #[test]
            fn hann_window_smooths_a_complex_target() {
                for bits in 1..=11 {
                    let n = 1usize << bits;
                    let half = n / 2;
                    let re = smooth(n, 5 + bits as u64);
                    let im = smooth(n, 500 + bits as u64);
                    let kernel = respond(&re, &im, &hann(n));
                    // The target at any bin: conjugate-symmetric, with period n, real at 0 and n/2.
                    let at = |k: usize| {
                        let k = k % n;
                        let (m, sign) = if k <= half { (k, 1.0) } else { (n - k, -1.0) };
                        let imag = if m % half == 0 { 0.0 } else { im[m] as f64 };
                        (re[m] as f64, sign * imag)
                    };
                    for k in 0..=half {
                        let sign = if k % 2 == 0 { 1.0 } else { -1.0 };
                        let (a, b, c) = (at(k), at(k + n - 1), at(k + 1));
                        let want = (
                            sign * (a.0 / 2.0 + b.0 / 4.0 + c.0 / 4.0),
                            sign * (a.1 / 2.0 + b.1 / 4.0 + c.1 / 4.0),
                        );
                        let got = dft(&kernel, k);
                        assert!((got.0 - want.0).abs() <= tol(n), "{n} {k}");
                        assert!((got.1 - want.1).abs() <= tol(n), "{n} {k}");
                    }
                }
            }

            #[test]
            fn zero_imaginary_part_is_the_linear_phase_design() {
                for bits in 1..=14 {
                    let n = 1usize << bits;
                    let a = smooth(n, 31 + bits as u64);
                    let w = hann(n);
                    let want = design(&a, &w);
                    // `==` takes 0.0 and -0.0 as equal, and fails for a NaN.
                    assert_eq!(respond(&a, &vec![0.0; n / 2 + 1], &w), want);
                    assert_eq!(respond(&a, &vec![-0.0; n / 2 + 1], &w), want);
                    let sum = sum(&want);
                    assert!((sum - (a[0] as f64 + a[1] as f64) / 2.0).abs() <= tol(n));
                }
            }

            #[test]
            fn wrong_sizes_of_a_complex_target_change_nothing() {
                // Kernel, real part, imaginary part, window, spectrum, scratch and table lengths.
                let call = |n: usize, [r, i, w, sp, sc, t]: [usize; 6]| {
                    let mut kernel = vec![7.0; n];
                    let ok = $respond(
                        &vec![1.0; r],
                        &vec![1.0; i],
                        &vec![1.0; w],
                        &mut kernel,
                        &mut vec![0.0; sp],
                        &mut vec![0.0; sc],
                        &vec![0.5; t],
                    );
                    assert!(ok || kernel.iter().all(|&h| h == 7.0));
                    ok
                };
                for n in 0..=70usize {
                    let ok = call(n, [n / 2 + 1, n / 2 + 1, n, n, n, trig_len(n)]);
                    assert_eq!(ok, n >= 2 && n.is_power_of_two(), "{n}");
                }
                let right = [17, 17, 32, 32, 32, 12];
                assert!(call(32, right));
                assert!(call(32, [17, 17, 32, 32, 40, 20]));
                for i in 0..6 {
                    let (mut short, mut long) = (right, right);
                    short[i] -= 1;
                    long[i] += 1;
                    assert!(!call(32, short), "{i}");
                    assert_eq!(call(32, long), i >= 4, "{i}");
                }
            }
        }
    };
}

fir_tests!(
    f64_tests,
    f64,
    init_trig_f64,
    hann_periodic_f64,
    linear_phase_f64,
    from_response_f64
);
fir_tests!(
    f32_tests,
    f32,
    init_trig_f32,
    hann_periodic_f32,
    linear_phase_f32,
    from_response_f32
);
