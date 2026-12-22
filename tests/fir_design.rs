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
    ($name:ident, $t:ident, $init:ident, $hann:ident, $design:ident) => {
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
        }
    };
}

fir_tests!(
    f64_tests,
    f64,
    init_trig_f64,
    hann_periodic_f64,
    linear_phase_f64
);
fir_tests!(
    f32_tests,
    f32,
    init_trig_f32,
    hann_periodic_f32,
    linear_phase_f32
);
