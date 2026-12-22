//! Tests of `stft` through its public functions, against closed forms and a direct DFT.

use conjure_dsp_lib::fft_real::{init_trig_f32, init_trig_f64, trig_len};
use conjure_dsp_lib::fir_design::{hann_periodic_f32, hann_periodic_f64};
use conjure_dsp_lib::stft::*;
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

    /// A whole number in `0..n`.
    fn below(&mut self, n: usize) -> usize {
        (self.next() * n as f64) as usize
    }
}

macro_rules! stft_tests {
    ($name:ident, $t:ident, $init:ident, $hann:ident,
     $reset:ident, $push:ident, $analyze:ident) => {
        mod $name {
            use super::*;

            /// Everything the caller owns, for frames of `n` samples.
            struct Stft {
                buffer: Vec<$t>,
                fill: usize,
                window: Vec<$t>,
                frame: Vec<$t>,
                spectrum: Vec<$t>,
                scratch: Vec<$t>,
                trig: Vec<$t>,
                mag: Vec<$t>,
            }

            impl Stft {
                fn new(n: usize) -> Self {
                    let mut trig = vec![0.0; trig_len(n)];
                    assert!($init(&mut trig, n));
                    let mut window = vec![9.0; n];
                    $hann(&mut window);
                    let (mut buffer, mut fill) = (vec![9.0; n], 5);
                    $reset(&mut buffer, &mut fill);
                    assert!(fill == 0 && buffer.iter().all(|&b| b == 0.0));
                    Stft {
                        buffer,
                        fill,
                        window,
                        frame: vec![9.0; n],
                        spectrum: vec![9.0; n],
                        scratch: vec![9.0; n],
                        trig,
                        mag: vec![9.0; n / 2 + 1],
                    }
                }

                fn analyze(&mut self) -> bool {
                    $analyze(
                        &mut self.buffer,
                        &mut self.fill,
                        &self.window,
                        &mut self.mag,
                        &mut self.frame,
                        &mut self.spectrum,
                        &mut self.scratch,
                        &self.trig,
                    )
                }

                /// The magnitudes of every frame that `input` completes.
                fn feed(&mut self, mut input: &[$t]) -> Vec<Vec<$t>> {
                    let mut frames = vec![];
                    while !input.is_empty() {
                        let took = $push(&mut self.buffer, &mut self.fill, input);
                        input = &input[took..];
                        if self.analyze() {
                            frames.push(self.mag.clone());
                        } else {
                            assert!(input.is_empty());
                        }
                    }
                    frames
                }
            }

            fn random(len: usize, seed: u64) -> Vec<$t> {
                let mut rng = Rng(seed);
                (0..len).map(|_| (2.0 * rng.next() - 1.0) as $t).collect()
            }

            /// The error the tests allow, for frames of size at most 1: `4·ε`.
            const TOL: f64 = 4.0 * $t::EPSILON as f64;

            /// Checks every bin of the two frames of `x`, `3n/2` samples at most `size` in size.
            fn check(x: &[$t], size: f64, want: impl Fn(usize) -> f64) {
                let n = x.len() / 3 * 2;
                let frames = Stft::new(n).feed(x);
                assert_eq!(frames.len(), 2);
                for mag in frames {
                    assert_eq!(mag.len(), n / 2 + 1);
                    for (k, &m) in mag.iter().enumerate() {
                        let error = (m as f64 - want(k)).abs();
                        assert!(error <= TOL * size, "{n} {k} {m} {error}");
                    }
                }
            }

            #[test]
            fn a_sine_reads_its_amplitude() {
                let mut rng = Rng(11);
                for bits in 3..=14 {
                    let n = 1usize << bits;
                    for a in [1.0, 0.25, 1e-3, 100.0] {
                        for _ in 0..4 {
                            let c = 2 + rng.below(n / 2 - 3);
                            let phi = 2.0 * PI * rng.next();
                            let x: Vec<$t> = (0..3 * n / 2)
                                .map(|i| {
                                    let turn = (c * i % n) as f64 / n as f64;
                                    (a * libm::cos(2.0 * PI * turn + phi)) as $t
                                })
                                .collect();
                            check(&x, a, |k| match k.abs_diff(c) {
                                0 => a,
                                1 => a / 2.0,
                                _ => 0.0,
                            });
                        }
                    }
                }
            }

            #[test]
            fn constant_and_highest_frequency() {
                for bits in 2..=14 {
                    let n = 1usize << bits;
                    for a in [1.0_f64, -0.3, 50.0] {
                        let x = vec![a as $t; 3 * n / 2];
                        check(&x, a.abs(), |k| if k <= 1 { a.abs() } else { 0.0 });
                        let x: Vec<$t> = (0..3 * n / 2)
                            .map(|i| if i % 2 == 0 { a as $t } else { -a as $t })
                            .collect();
                        check(&x, a.abs(), |k| if k + 1 >= n / 2 { a.abs() } else { 0.0 });
                    }
                }
            }

            #[test]
            fn frames_match_a_direct_dft() {
                for bits in 2..=9 {
                    let n = 1usize << bits;
                    let h = n / 2;
                    let x = random(4 * n + 1, 100 + bits as u64);
                    let frames = Stft::new(n).feed(&x);
                    assert_eq!(frames.len(), 7);
                    for (m, mag) in frames.iter().enumerate() {
                        for (k, &got) in mag.iter().enumerate() {
                            let (mut re, mut im) = (0.0, 0.0);
                            for i in 0..n {
                                let w = 0.5 - 0.5 * libm::cos(2.0 * PI * i as f64 / n as f64);
                                let angle = 2.0 * PI * (k * i % n) as f64 / n as f64;
                                re += w * x[m * h + i] as f64 * libm::cos(angle);
                                im -= w * x[m * h + i] as f64 * libm::sin(angle);
                            }
                            let scale = if k == 0 || k == h { 2.0 } else { 4.0 } / n as f64;
                            let want = scale * libm::sqrt(re * re + im * im);
                            assert!((got as f64 - want).abs() <= TOL, "{n} {m} {k}");
                        }
                    }
                }
            }

            #[test]
            fn an_impulse_appears_in_the_frames_that_cover_it() {
                for n in [4, 16, 64] {
                    let h = n / 2;
                    for t in 0..4 * n {
                        let mut x = vec![0.0; 5 * n];
                        x[t] = 1.0;
                        let frames = Stft::new(n).feed(&x);
                        assert_eq!(frames.len(), 9);
                        for (m, mag) in frames.iter().enumerate() {
                            // The window is 0 on the first sample of a frame.
                            let covers = m * h < t && t < m * h + n;
                            for (k, &got) in mag.iter().enumerate() {
                                let scale = if k == 0 || k == h { 2.0 } else { 4.0 } / n as f64;
                                let want = if covers {
                                    let i = (t - m * h) as f64;
                                    scale * (0.5 - 0.5 * libm::cos(2.0 * PI * i / n as f64))
                                } else {
                                    0.0
                                };
                                assert!((got as f64 - want).abs() <= TOL, "{n} {t} {m} {k}");
                                assert_eq!(got != 0.0, covers, "{n} {t} {m} {k}");
                            }
                        }
                    }
                }
            }

            #[test]
            fn any_split_gives_the_same_frames() {
                let mut rng = Rng(5);
                for n in [4, 32, 256] {
                    let x = random(20 * n + 1, n as u64);
                    let whole = Stft::new(n).feed(&x);
                    assert_eq!(whole.len(), 39);
                    assert!(whole.iter().flatten().all(|m| m.is_finite()));
                    for longest in [1, 7, n / 2, 3 * n] {
                        let mut stft = Stft::new(n);
                        let (mut frames, mut rest) = (vec![], &x[..]);
                        while !rest.is_empty() {
                            let len = rng.below(longest + 1).min(rest.len());
                            frames.extend(stft.feed(&rest[..len]));
                            rest = &rest[len..];
                        }
                        assert_eq!(frames, whole, "{n} {longest}");
                    }
                }
            }

            #[test]
            fn push_fills_the_buffer_and_no_more() {
                let mut buffer = [0.0; 8];
                let mut fill = 0;
                let x: [$t; 11] = core::array::from_fn(|i| i as $t + 1.0);
                assert_eq!($push(&mut buffer, &mut fill, &x[..3]), 3);
                assert_eq!(
                    (fill, buffer),
                    (3, [1.0, 2.0, 3.0, 0.0, 0.0, 0.0, 0.0, 0.0])
                );
                assert_eq!($push(&mut buffer, &mut fill, &[]), 0);
                assert_eq!($push(&mut buffer, &mut fill, &x[3..]), 5);
                assert_eq!(
                    (fill, buffer),
                    (8, [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0])
                );
                assert_eq!($push(&mut buffer, &mut fill, &x), 0);
                let mut fill = usize::MAX;
                assert_eq!($push(&mut buffer, &mut fill, &x), 0);
                assert_eq!(
                    (fill, buffer),
                    (8, [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0])
                );
                assert_eq!($push(&mut [], &mut fill, &x), 0);
                assert_eq!(fill, 0);
            }

            #[test]
            fn a_fill_above_the_length_counts_as_full() {
                let x = random(16, 3);
                let mut stft = Stft::new(16);
                let want = stft.feed(&x);
                let mut stft = Stft::new(16);
                stft.buffer.copy_from_slice(&x);
                stft.fill = usize::MAX;
                assert!(stft.analyze());
                assert_eq!(stft.mag, want[0]);
                assert_eq!(stft.fill, 8);
                assert_eq!(stft.buffer[..8], x[8..]);
            }

            #[test]
            fn a_wrong_size_shows_as_a_full_buffer_not_analyzed() {
                let x = random(40, 4);
                let mut stft = Stft::new(16);
                stft.mag.pop();
                assert_eq!($push(&mut stft.buffer, &mut stft.fill, &x), 16);
                assert!(!stft.analyze());
                assert_eq!(stft.fill, 16);
                assert_eq!($push(&mut stft.buffer, &mut stft.fill, &x[16..]), 0);
            }

            #[test]
            fn invalid_calls_change_nothing() {
                // Lengths of the buffer, window, magnitudes, frame, spectrum, scratch and table.
                let call = |fill: usize, len: [usize; 7]| {
                    let v = |i: usize| vec![i as $t + 1.0; len[i]];
                    let (mut b, w, mut m, mut fr) = (v(0), v(1), v(2), v(3));
                    let (mut sp, mut sc, t, mut f) = (v(4), v(5), v(6), fill);
                    let ok = $analyze(&mut b, &mut f, &w, &mut m, &mut fr, &mut sp, &mut sc, &t);
                    if !ok {
                        assert_eq!(f, fill);
                        assert_eq!((b, m, fr, sp, sc), (v(0), v(2), v(3), v(4), v(5)));
                    }
                    ok
                };
                for n in 0..=130usize {
                    let ok = call(n, [n, n, n / 2 + 1, n, n, n, trig_len(n)]);
                    assert_eq!(ok, n >= 4 && n.is_power_of_two(), "{n}");
                }
                let good = [32, 32, 17, 32, 32, 32, 12];
                assert!(call(32, good));
                assert!(call(32, [32, 32, 17, 32, 32, 40, 20]));
                for fill in 0..32 {
                    assert!(!call(fill, good), "{fill}");
                }
                for i in 1..7 {
                    let mut len = good;
                    len[i] -= 1;
                    assert!(!call(32, len), "{i} too short");
                    len[i] += 2;
                    // Only the scratch buffer and the table may be longer.
                    assert_eq!(call(32, len), i == 5 || i == 6, "{i} longer");
                }
            }
        }
    };
}

stft_tests!(
    double,
    f64,
    init_trig_f64,
    hann_periodic_f64,
    reset_f64,
    push_f64,
    analyze_f64
);
stft_tests!(
    single,
    f32,
    init_trig_f32,
    hann_periodic_f32,
    reset_f32,
    push_f32,
    analyze_f32
);
