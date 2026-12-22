//! Tests of `fft_real` through its public functions, against closed forms and a direct DFT.

use conjure_dsp_lib::fft_real::*;
use core::f64::consts::PI;

/// A small deterministic generator (xorshift64), so the "random" inputs are the same on
/// every run and need no dependency.
struct Rng(u64);

impl Rng {
    /// A value in `[-1, 1)`.
    fn next(&mut self) -> f64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        (x >> 11) as f64 / (1u64 << 52) as f64 - 1.0
    }
}

#[test]
fn trig_len_counts_the_levels() {
    for n in 0..=1usize << 20 {
        // Levels l = 3, ..., bits - 1 have 2^(l-1) entries each.
        if n.is_power_of_two() {
            let bits = n.trailing_zeros();
            let total: usize = (3..bits).map(|l| 1 << (l - 1)).sum();
            assert_eq!(trig_len(n), total);
        }
        assert_eq!(trig_len(n), if n >= 16 { n / 2 - 4 } else { 0 });
    }
}

macro_rules! fft_tests {
    ($name:ident, $t:ident, $init:ident, $fwd:ident, $inv:ident, $rescale:ident) => {
        mod $name {
            use super::*;

            fn table(n: usize) -> Vec<$t> {
                let mut trig = vec![0.0; trig_len(n)];
                assert!($init(&mut trig, n));
                trig
            }

            fn forward(x: &[$t]) -> Vec<$t> {
                let n = x.len();
                let (mut f, mut scratch) = (vec![0.0; n], vec![0.0; n]);
                assert!($fwd(x, &mut f, &mut scratch, &table(n)));
                f
            }

            fn inverse(f: &[$t]) -> Vec<$t> {
                let n = f.len();
                let (mut x, mut scratch) = (vec![0.0; n], vec![0.0; n]);
                assert!($inv(f, &mut x, &mut scratch, &table(n)));
                x
            }

            /// `log2(n)·ε·n·max|x|` for inputs at most 1 in size (with 1 for `log2(1)`): the
            /// tests allow this much error.
            fn tol(n: usize) -> f64 {
                n.trailing_zeros().max(1) as f64 * $t::EPSILON as f64 * n as f64
            }

            fn random(n: usize, seed: u64) -> Vec<$t> {
                let mut rng = Rng(seed);
                (0..n).map(|_| rng.next() as $t).collect()
            }

            #[test]
            fn sizes_1_2_4_are_the_closed_forms() {
                let x = random(4, 1);
                let (a, b, c, d) = (x[0], x[1], x[2], x[3]);
                assert_eq!(forward(&[a]), [a]);
                assert_eq!(forward(&[a, b]), [a + b, a - b]);
                let (b0, b2) = (a + c, b + d);
                assert_eq!(forward(&x), [b0 + b2, a - c, b0 - b2, b - d]);
                assert_eq!(inverse(&[a]), [a]);
                assert_eq!(inverse(&[a, b]), [a + b, a - b]);
                let (b0, b2) = (a + c, a - c);
                assert_eq!(
                    inverse(&x),
                    [b0 + b * 2.0, b2 + d * 2.0, b0 - b * 2.0, b2 - d * 2.0]
                );
            }

            #[test]
            fn impulse_constant_and_cosine() {
                for bits in 3..=16 {
                    let n = 1usize << bits;
                    let mut x = vec![0.0; n];
                    x[0] = 1.0;
                    for (k, &v) in forward(&x).iter().enumerate() {
                        assert_eq!(v, if k <= n / 2 { 1.0 } else { 0.0 });
                    }

                    let f = forward(&vec![0.75; n]);
                    assert_eq!(f[0], 0.75 * n as $t);
                    assert!(f[1..].iter().all(|&v| v == 0.0));

                    for m in [0, 1, 2, 3, n / 4, n / 2 - 1, n / 2] {
                        let w = 2.0 * PI / n as f64;
                        let x: Vec<$t> = (0..n)
                            .map(|p| libm::cos(w * (m * p % n) as f64) as $t)
                            .collect();
                        let size = if m == 0 || m == n / 2 { n } else { n / 2 };
                        for (k, &v) in forward(&x).iter().enumerate() {
                            let want = if k == m { size as f64 } else { 0.0 };
                            assert!((v as f64 - want).abs() <= tol(n), "{n} {m} {k} {v}");
                        }
                    }
                }
            }

            #[test]
            fn matches_a_direct_dft_and_comes_back() {
                for bits in 0..=12 {
                    let n = 1usize << bits;
                    let x = random(n, 0x9E37_79B9_7F4A_7C15 + bits as u64);
                    let w = 2.0 * PI / n as f64;
                    let cos: Vec<f64> = (0..n).map(|k| libm::cos(w * k as f64)).collect();
                    let sin: Vec<f64> = (0..n).map(|k| libm::sin(w * k as f64)).collect();
                    let f = forward(&x);
                    for k in 0..n {
                        // f[k] = Re X[k] up to n/2, then f[n/2 + k] = -Im X[k].
                        let (tab, bin) = if k <= n / 2 {
                            (&cos, k)
                        } else {
                            (&sin, k - n / 2)
                        };
                        let want: f64 = (0..n).map(|p| x[p] as f64 * tab[bin * p % n]).sum();
                        assert!((f[k] as f64 - want).abs() <= tol(n), "{n} {k}");
                    }

                    let mut y = inverse(&f);
                    $rescale(&mut y);
                    for (a, b) in x.iter().zip(&y) {
                        assert!((*a as f64 - *b as f64).abs() <= tol(n), "{n}");
                    }

                    // The inverse alone, against the direct inverse sum.
                    let y = inverse(&x);
                    for p in 0..n {
                        let mut want = x[0] as f64;
                        if n > 1 {
                            want += x[n / 2] as f64 * if p % 2 == 0 { 1.0 } else { -1.0 };
                        }
                        for k in 1..n / 2 {
                            want += 2.0 * x[k] as f64 * cos[k * p % n];
                            want += 2.0 * x[n / 2 + k] as f64 * sin[k * p % n];
                        }
                        assert!((y[p] as f64 - want).abs() <= 2.0 * tol(n), "{n} {p}");
                    }
                }
            }

            #[test]
            fn a_larger_table_starts_with_the_smaller_one() {
                for bits in 0..=16 {
                    let n = 1usize << bits;
                    assert_eq!(table(n), table(2 * n)[..trig_len(n)]);
                }
            }

            #[test]
            fn longer_scratch_and_table_change_nothing() {
                for n in [1, 2, 4, 8, 16, 32, 64] {
                    let x = random(n, 5);
                    let trig = table(256);
                    let (mut f, mut scratch) = (vec![0.0; n], vec![7.0; n + 3]);
                    assert!($fwd(&x, &mut f, &mut scratch, &trig));
                    assert_eq!(f, forward(&x));
                    assert_eq!(scratch[n..], [7.0; 3]);
                    let mut y = vec![0.0; n];
                    assert!($inv(&f, &mut y, &mut scratch, &trig));
                    assert_eq!(y, inverse(&f));
                    assert_eq!(scratch[n..], [7.0; 3]);
                }
            }

            #[test]
            fn invalid_sizes_write_nothing() {
                // (n, length of the output, of scratch, of trig)
                let cases = [
                    (0, 0, 0, 0),
                    (3, 3, 3, 8),
                    (24, 24, 24, 64),
                    (32, 31, 32, 12),
                    (32, 33, 33, 12),
                    (32, 32, 31, 12),
                    (32, 32, 32, 11),
                    (2, 2, 1, 0),
                ];
                for (n, out, scratch, trig) in cases {
                    let input = vec![1.0; n];
                    let trig = vec![1.0; trig];
                    let (mut o, mut s) = (vec![7.0; out], vec![5.0; scratch]);
                    assert!(!$fwd(&input, &mut o, &mut s, &trig));
                    assert!(!$inv(&input, &mut o, &mut s, &trig));
                    assert!(o.iter().all(|&v| v == 7.0) && s.iter().all(|&v| v == 5.0));
                }
                for (n, len) in [(0, 9), (3, 9), (48, 64), (32, 11), (1 << 31, 9)] {
                    let mut trig = vec![7.0; len];
                    assert!(!$init(&mut trig, n));
                    assert!(trig.iter().all(|&v| v == 7.0));
                }
            }

            #[test]
            fn round_trips_are_accurate_at_every_size() {
                let limit = if $t::EPSILON as f64 > 1e-10 {
                    3e-7
                } else {
                    1e-15
                };
                for bits in 0..=20 {
                    let n = 1usize << bits;
                    let trig = table(n);
                    let (mut f, mut y) = (vec![0.0; n], vec![0.0; n]);
                    let mut scratch = vec![0.0; n];
                    for seed in 1..=3 {
                        let x = random(n, 0x9E37_79B9_7F4A_7C15 + 8 * bits as u64 + seed);
                        assert!($fwd(&x, &mut f, &mut scratch, &trig));
                        assert!($inv(&f, &mut y, &mut scratch, &trig));
                        $rescale(&mut y);
                        let square = |v: f64| v * v;
                        let error: f64 = (x.iter().zip(&y))
                            .map(|(a, b)| square(*a as f64 - *b as f64))
                            .sum();
                        let size: f64 = x.iter().map(|a| square(*a as f64)).sum();
                        assert!((error / size).sqrt() < limit, "{n}");
                    }
                }
            }

            #[test]
            fn negation_and_powers_of_two_pass_through() {
                for bits in 0..=10 {
                    let n = 1usize << bits;
                    let x = random(n, 11 + bits as u64);
                    for run in [forward, inverse] {
                        let f = run(&x);
                        for scale in [-1.0, 1024.0, 0.0625] {
                            let scaled: Vec<$t> = x.iter().map(|v| v * scale).collect();
                            let want: Vec<$t> = f.iter().map(|v| v * scale).collect();
                            // Equal as numbers: a zero may have either sign.
                            assert_eq!(run(&scaled), want);
                        }
                    }
                }
            }

            #[test]
            fn rescale_divides_by_the_length() {
                $rescale(&mut []);
                for n in [1usize, 2, 3, 4, 7, 64] {
                    let x = random(n, 3);
                    let mut y = x.clone();
                    $rescale(&mut y);
                    let m = (1.0 / n as f64) as $t;
                    assert!(x.iter().zip(&y).all(|(a, b)| a * m == *b));
                    if n.is_power_of_two() {
                        assert!(x.iter().zip(&y).all(|(a, b)| *a == b * n as $t));
                    }
                }
            }
        }
    };
}

fft_tests!(
    t64,
    f64,
    init_trig_f64,
    forward_f64,
    inverse_f64,
    rescale_f64
);
fft_tests!(
    t32,
    f32,
    init_trig_f32,
    forward_f32,
    inverse_f32,
    rescale_f32
);
