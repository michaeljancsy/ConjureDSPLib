//! Tests of `convolution` through its public functions, against direct convolution.

use conjure_dsp_lib::{convolution::*, fft_real};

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

/// `Σ_m h[m]·x[n - m]`, over `0 <= m <= n`: the output of the filter at time `n`, from silence.
fn direct(h: &[f64], x: &[f64], n: usize) -> f64 {
    let mut y = 0.0;
    for m in 0..h.len().min(n + 1) {
        y += h[m] * x[n - m];
    }
    y
}

macro_rules! convolution_tests {
    ($name:ident, $t:ident, $init:ident, $set:ident, $reset:ident, $process:ident,
     $crossfade:ident, $tol:expr) => {
        mod $name {
            use super::*;

            fn random(rng: &mut Rng, n: usize) -> Vec<$t> {
                (0..n).map(|_| rng.next() as $t).collect()
            }

            fn wide(x: &[$t]) -> Vec<f64> {
                x.iter().map(|&v| f64::from(v)).collect()
            }

            /// The buffers of one stream, for blocks of `block` samples and `parts` partitions.
            struct Stream {
                block: usize,
                parts: usize,
                trig: Vec<$t>,
                input: Vec<$t>,
                fdl: Vec<$t>,
                slot: usize,
                work: [Vec<$t>; 5],
            }

            impl Stream {
                /// Every buffer starts full of ones, so that `reset` has something to clear.
                fn new(block: usize, parts: usize) -> Self {
                    let k = 2 * block;
                    let mut trig = vec![0.0; fft_real::trig_len(k)];
                    assert!(fft_real::$init(&mut trig, k));
                    let mut s = Stream {
                        block,
                        parts,
                        trig,
                        input: vec![1.0; k],
                        fdl: vec![1.0; parts * k],
                        slot: 5,
                        work: core::array::from_fn(|_| vec![1.0; k]),
                    };
                    $reset(&mut s.input, &mut s.fdl, &mut s.slot);
                    s
                }

                fn spectra(&mut self, h: &[$t]) -> Vec<$t> {
                    let mut spectra = vec![1.0; self.parts * 2 * self.block];
                    let [time, scratch, ..] = &mut self.work;
                    assert!($set(h, self.block, &mut spectra, time, scratch, &self.trig));
                    spectra
                }

                fn process(&mut self, audio: &mut [$t], spectra: &[$t]) -> bool {
                    let [acc, time, scratch, ..] = &mut self.work;
                    $process(
                        spectra, &mut self.input, &mut self.fdl, &mut self.slot, acc, time, scratch,
                        &self.trig, audio,
                    )
                }

                fn crossfade(&mut self, audio: &mut [$t], old: &[$t], new: &[$t]) -> bool {
                    let [acc, acc_new, time, time_new, scratch] = &mut self.work;
                    $crossfade(
                        old, new, &mut self.input, &mut self.fdl, &mut self.slot, acc, acc_new,
                        time, time_new, scratch, &self.trig, audio,
                    )
                }

                /// Filters all of `x`, a whole number of blocks.
                fn run(&mut self, x: &[$t], spectra: &[$t]) -> Vec<$t> {
                    let mut y = x.to_vec();
                    for audio in y.chunks_mut(self.block) {
                        assert!(self.process(audio, spectra));
                    }
                    y
                }
            }

            /// Against direct convolution in `f64`: random filters and input in `[-1, 1)`, the
            /// largest difference below `$tol·sqrt(N)` for a filter of `N` samples. Every
            /// output sample is compared.
            #[test]
            fn matches_direct_convolution() {
                let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
                for block in [1, 2, 8, 64, 256] {
                    for len in [1usize, block, block + 1, 5 * block + 3, 64 * block] {
                        let parts = len.div_ceil(block);
                        let h = random(&mut rng, len);
                        let x = random(&mut rng, (3 * parts + 2) * block);
                        let mut s = Stream::new(block, parts);
                        let spectra = s.spectra(&h);
                        let y = s.run(&x, &spectra);
                        let (h, x) = (wide(&h), wide(&x));
                        for n in 0..x.len() {
                            let d = (f64::from(y[n]) - direct(&h, &x, n)).abs();
                            assert!(
                                d < $tol * (len as f64).sqrt(),
                                "block {block}, filter {len}, sample {n}: {d:e}"
                            );
                        }
                    }
                }
            }

            /// An impulse at any sample gives the filter, starting at that same sample.
            #[test]
            fn an_impulse_gives_the_filter_with_no_delay() {
                let mut rng = Rng(7);
                for (block, len) in [(1, 5usize), (2, 7), (8, 30), (64, 200)] {
                    let parts = len.div_ceil(block) + 1; // one partition of zeros
                    let h = random(&mut rng, len);
                    for at in [0, 1, block - 1, block, 3 * block + block / 2] {
                        let mut x = vec![0.0; (parts + 6) * block];
                        x[at] = 1.0;
                        let mut s = Stream::new(block, parts);
                        let spectra = s.spectra(&h);
                        let y = s.run(&x, &spectra);
                        for n in 0..y.len() {
                            let want = if n >= at && n - at < len { h[n - at] } else { 0.0 };
                            assert!(f64::from(y[n] - want).abs() < $tol, "{block} {at} {n}");
                        }
                    }
                }
            }

            /// Any `slot` works as `slot mod P`.
            #[test]
            fn slot_is_used_modulo_the_partitions() {
                let mut rng = Rng(11);
                let (block, parts) = (8, 3);
                let h = random(&mut rng, 20);
                let x = random(&mut rng, 80);
                let mut a = Stream::new(block, parts);
                let mut b = Stream::new(block, parts);
                b.slot = usize::MAX - usize::MAX % parts;
                let spectra = a.spectra(&h);
                assert_eq!(a.run(&x, &spectra), b.run(&x, &spectra));
                assert_eq!(a.slot, b.slot);
                assert!(a.slot < parts);
            }

            /// The crossfade block is the stated formula on the two filters' own outputs, and the
            /// next blocks are the new filter's.
            #[test]
            fn crossfade_changes_the_filter() {
                let mut rng = Rng(13);
                for (block, parts) in [(1, 4), (2, 1), (8, 3), (64, 5)] {
                    let h_old = random(&mut rng, parts * block);
                    let h_new = random(&mut rng, parts * block - block / 2);
                    let x = random(&mut rng, 12 * block);
                    let mut s = Stream::new(block, parts);
                    let (old, new) = (s.spectra(&h_old), s.spectra(&h_new));
                    let y_old = Stream::new(block, parts).run(&x, &old);
                    let y_new = Stream::new(block, parts).run(&x, &new);
                    let at = 6 * block;
                    let mut y = s.run(&x[..at], &old);
                    let mut audio = x[at..at + block].to_vec();
                    assert!(s.crossfade(&mut audio, &old, &new));
                    y.extend(audio);
                    y.extend(s.run(&x[at + block..], &new));
                    for n in 0..y.len() {
                        let want = if n < at {
                            y_old[n]
                        } else if n < at + block {
                            let g = ((n - at + 1) as $t) / (block as $t);
                            if g == 1.0 { y_new[n] } else { (1.0 - g) * y_old[n] + g * y_new[n] }
                        } else {
                            y_new[n]
                        };
                        assert_eq!(y[n], want, "{block} {n}");
                    }
                    assert_eq!(y[at + block - 1], y_new[at + block - 1]);
                    let (h, x) = (wide(&h_new), wide(&x));
                    for n in at + block..y.len() {
                        let d = (f64::from(y[n]) - direct(&h, &x, n)).abs();
                        assert!(d < $tol * (h.len() as f64).sqrt());
                    }
                }
            }

            /// The crossfade block's last sample is the new filter's, even when the old one's is NaN.
            #[test]
            fn crossfade_ends_on_the_new_filter() {
                let mut rng = Rng(17);
                for (block, parts) in [(1, 1), (8, 3)] {
                    let x = random(&mut rng, block);
                    let mut s = Stream::new(block, parts);
                    let new = s.spectra(&random(&mut rng, parts * block));
                    let old = vec![$t::NAN; new.len()];
                    let y_new = Stream::new(block, parts).run(&x, &new);
                    let mut audio = x.clone();
                    assert!(s.crossfade(&mut audio, &old, &new));
                    assert!(audio[..block - 1].iter().all(|v| v.is_nan()));
                    assert_eq!(audio[block - 1], y_new[block - 1]);
                }
            }

            /// A wrong size gives `false` and changes nothing.
            #[test]
            fn wrong_sizes_change_nothing() {
                let (block, parts) = (16, 2);
                let k = 2 * block;
                // The lengths of h, spectra, time, scratch, trig, and a block length.
                let good = [parts * block, parts * k, k, k, fft_real::trig_len(k), block];
                let set = |n: [usize; 6]| {
                    let h = vec![1.0; n[0]];
                    let mut out = [n[1], n[2], n[3]].map(|n| vec![3.0; n]);
                    let [spectra, time, scratch] = &mut out;
                    let ok = $set(&h, n[5], spectra, time, scratch, &vec![0.0; n[4]]);
                    (ok, out.iter().flatten().all(|&v| v == 3.0))
                };
                assert!(set(good).0);
                for (i, n) in [
                    (0, good[0] + 1), (1, 0), (1, good[1] - 1), (1, good[1] + 1), (2, k - 1),
                    (2, k + 1), (3, k - 1), (4, good[4] - 1), (5, 0), (5, 15), (5, 17),
                    (5, 1 << 30), (5, usize::MAX),
                ] {
                    let mut bad = good;
                    bad[i] = n;
                    assert_eq!(set(bad), (false, true), "set_filter {i} {n}");
                }
                // audio, spectra, spectra_new, input, fdl, acc, acc_new, time, time_new, scratch,
                // trig.
                let p = parts * k;
                let good = [block, p, p, k, p, k, k, k, k, k, good[4]];
                let run = |n: [usize; 11], both: bool| {
                    let (old, new) = (vec![1.0; n[1]], vec![1.0; n[2]]);
                    let trig = vec![0.0; n[10]];
                    let mut out = [n[0], n[3], n[4], n[5], n[6], n[7], n[8], n[9]]
                        .map(|n| vec![3.0; n]);
                    let mut slot = 1;
                    let [audio, input, fdl, acc, acc_new, time, time_new, scratch] = &mut out;
                    let ok = if both {
                        $crossfade(
                            &old, &new, input, fdl, &mut slot, acc, acc_new, time, time_new,
                            scratch, &trig, audio,
                        )
                    } else {
                        $process(&old, input, fdl, &mut slot, acc, time, scratch, &trig, audio)
                    };
                    (ok, slot == 1 && out.iter().flatten().all(|&v| v == 3.0))
                };
                assert!(run(good, false).0 && run(good, true).0);
                for (i, n) in [
                    (0, 0), (0, 15), (0, 8), (0, 32), (1, p - 1), (1, p + k), (2, p - 1),
                    (2, p + k), (3, k - 1), (3, k + 1), (4, 0), (4, p - 1), (4, p + k),
                    (5, k - 1), (5, k + 1), (6, k - 1), (6, k + 1), (7, k - 1), (7, k + 1),
                    (8, k - 1), (8, k + 1), (9, k - 1), (10, good[10] - 1),
                ] {
                    let mut bad = good;
                    bad[i] = n;
                    assert_eq!(run(bad, true), (false, true), "crossfade {i} {n}");
                    if ![2, 6, 8].contains(&i) {
                        assert_eq!(run(bad, false), (false, true), "process {i} {n}");
                    }
                }
            }
        }
    };
}

convolution_tests!(
    f64_plain,
    f64,
    init_trig_f64,
    set_filter_f64,
    reset_f64,
    process_f64,
    process_crossfade_f64,
    2e-14
);
convolution_tests!(
    f32_plain,
    f32,
    init_trig_f32,
    set_filter_f32,
    reset_f32,
    process_f32,
    process_crossfade_f32,
    5e-7
);
#[cfg(feature = "std")]
convolution_tests!(
    f64_fma,
    f64,
    init_trig_f64,
    set_filter_f64,
    reset_f64,
    process_fma_f64,
    process_crossfade_fma_f64,
    2e-14
);
#[cfg(feature = "std")]
convolution_tests!(
    f32_fma,
    f32,
    init_trig_f32,
    set_filter_f32,
    reset_f32,
    process_fma_f32,
    process_crossfade_fma_f32,
    5e-7
);
