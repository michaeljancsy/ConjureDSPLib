//! Tests of two-stage `convolution` through its public functions, against direct convolution and
//! the uniform method.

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

/// The lengths [`two_stage_sizes`] gives.
#[test]
fn sizes() {
    let s = two_stage_sizes(128, 8, 96_000);
    let want = TwoStageSizes {
        spectra: 2048,
        buffer: 256,
        spectra_tail: 93 * 2048,
        buffer_tail: 2048,
        collect: 1024,
        trig: 1020,
    };
    assert_eq!(s, want);
    for (len, tail) in [(0, 1), (16, 1), (17, 1), (32, 1), (33, 2), (48, 2), (49, 3)] {
        assert_eq!(two_stage_sizes(4, 4, len).spectra_tail, tail * 32, "{len}");
    }
    let none = two_stage_sizes(0, 0, 0);
    assert_eq!(none.spectra, 0);
    for (block, ratio, len) in [
        (0, 2, 9),
        (3, 2, 9),
        (2, 3, 9),
        (8, 1, 9),
        (8, 0, 9),
        (2, 1 << 29, 9),
        (1 << 30, 2, 9),
        (usize::MAX, usize::MAX, 9),
        (1, 2, usize::MAX / 2 + 1),
    ] {
        assert_eq!(two_stage_sizes(block, ratio, len), none);
    }
    assert_eq!(two_stage_sizes(1 << 28, 2, 9).collect, 1 << 29);
    assert_ne!(two_stage_sizes(1, 2, usize::MAX / 2), none);
}

macro_rules! two_stage_tests {
    ($name:ident, $t:ident, $init:ident, $set:ident, $reset:ident, $process:ident,
     $set_uniform:ident, $process_uniform:ident, $tol:expr) => {
        mod $name {
            use super::*;

            fn random(rng: &mut Rng, n: usize) -> Vec<$t> {
                (0..n).map(|_| rng.next() as $t).collect()
            }

            fn wide(x: &[$t]) -> Vec<f64> {
                x.iter().map(|&v| f64::from(v)).collect()
            }

            /// A stream with its filter and buffers.
            struct Stream {
                block: usize,
                trig: Vec<$t>,
                filter: [Vec<$t>; 2],
                /// `input`, `fdl`, `collect`, `input_tail`, `fdl_tail`.
                state: [Vec<$t>; 5],
                slot: usize,
                slot_tail: usize,
                call: usize,
                /// `acc`, `time`, `acc_tail`, `time_tail`, `scratch`.
                work: [Vec<$t>; 5],
            }

            impl Stream {
                /// Every buffer starts full of ones, so that `reset` has something to clear.
                fn new(block: usize, ratio: usize, h: &[$t]) -> Self {
                    let n = two_stage_sizes(block, ratio, h.len());
                    let ones = |n: usize| vec![1.0; n];
                    let mut s = Stream {
                        block,
                        trig: ones(n.trig),
                        filter: [n.spectra, n.spectra_tail].map(ones),
                        state: [n.buffer, n.spectra, n.collect, n.buffer_tail, n.spectra_tail]
                            .map(ones),
                        slot: 5,
                        slot_tail: 6,
                        call: 7,
                        work: [n.buffer, n.buffer, n.buffer_tail, n.buffer_tail, n.buffer_tail]
                            .map(ones),
                    };
                    assert!(fft_real::$init(&mut s.trig, n.buffer_tail));
                    let [spectra, spectra_tail] = &mut s.filter;
                    let [_, time, _, time_tail, scratch] = &mut s.work;
                    assert!($set(
                        h, block, spectra, spectra_tail, time, time_tail, scratch, &s.trig,
                    ));
                    let [input, fdl, collect, input_tail, fdl_tail] = &mut s.state;
                    $reset(
                        input, fdl, &mut s.slot, collect, input_tail, fdl_tail, &mut s.slot_tail,
                        &mut s.call,
                    );
                    s
                }

                fn process(&mut self, audio: &mut [$t]) -> bool {
                    let [input, fdl, collect, input_tail, fdl_tail] = &mut self.state;
                    let [acc, time, acc_tail, time_tail, scratch] = &mut self.work;
                    $process(
                        audio, &self.filter[0], &self.filter[1], input, fdl, &mut self.slot,
                        collect, input_tail, fdl_tail, &mut self.slot_tail, &mut self.call, acc,
                        time, acc_tail, time_tail, scratch, &self.trig,
                    )
                }

                /// Filters all of `x`, a whole number of blocks.
                fn run(&mut self, x: &[$t]) -> Vec<$t> {
                    let mut y = x.to_vec();
                    for audio in y.chunks_mut(self.block) {
                        assert!(self.process(audio));
                    }
                    y
                }
            }

            /// The uniform method's output for the same filter.
            fn uniform(block: usize, h: &[$t], x: &[$t]) -> Vec<$t> {
                let k = 2 * block;
                let parts = h.len().div_ceil(block);
                let mut trig = vec![0.0; fft_real::trig_len(k)];
                assert!(fft_real::$init(&mut trig, k));
                let [mut acc, mut time, mut scratch, mut input] = [k; 4].map(|n| vec![0.0; n]);
                let [mut spectra, mut fdl] = [parts * k; 2].map(|n| vec![0.0; n]);
                let mut slot = 0;
                assert!($set_uniform(h, block, &mut spectra, &mut time, &mut scratch, &trig));
                let mut y = x.to_vec();
                for audio in y.chunks_mut(block) {
                    assert!($process_uniform(
                        audio, &spectra, &mut input, &mut fdl, &mut slot, &mut acc, &mut time,
                        &mut scratch, &trig,
                    ));
                }
                y
            }

            /// Against direct convolution in `f64` and against the uniform method: random filters
            /// and input in `[-1, 1)`, every difference below `$tol·sqrt(N)` for a filter of `N`
            /// samples.
            #[test]
            fn matches_direct_convolution_and_the_uniform_method() {
                let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
                for (block, ratio) in [(1, 2), (8, 8), (64, 8), (128, 4)] {
                    let long = block * ratio;
                    for len in [long + 1, 3 * long, 20 * long + 7usize] {
                        let tail = (len - long).div_ceil(long);
                        let h = random(&mut rng, len);
                        let x = random(&mut rng, (3 * tail * ratio + 1) * block);
                        let y = Stream::new(block, ratio, &h).run(&x);
                        let y_uniform = uniform(block, &h, &x);
                        let (h, x) = (wide(&h), wide(&x));
                        let tol = $tol * (len as f64).sqrt();
                        for n in 0..x.len() {
                            let d = (f64::from(y[n]) - direct(&h, &x, n)).abs();
                            assert!(d < tol, "block {block}, filter {len}, sample {n}: {d:e}");
                            let d = f64::from(y[n] - y_uniform[n]).abs();
                            assert!(d < tol, "block {block}, filter {len}, sample {n}: {d:e}");
                        }
                    }
                }
            }

            /// An impulse at any sample gives the filter, starting at that same sample.
            #[test]
            fn an_impulse_gives_the_filter_with_no_delay() {
                let mut rng = Rng(7);
                for (block, ratio, len) in [(1, 2, 7), (2, 4, 30), (8, 4, 100), (4, 2, 5)] {
                    let long = block * ratio;
                    let h = random(&mut rng, len);
                    for at in [0, 1, block - 1, block, long - 1, long, 2 * long + block] {
                        let mut x = vec![0.0; (len.div_ceil(long) + 5) * long];
                        x[at] = 1.0;
                        let y = Stream::new(block, ratio, &h).run(&x);
                        for n in 0..y.len() {
                            let want = if n >= at && n - at < len { h[n - at] } else { 0.0 };
                            assert!(f64::from(y[n] - want).abs() < $tol, "{block} {at} {n}");
                        }
                    }
                }
            }

            /// Any `call` works as `call mod R`, and any slot modulo its number of partitions.
            #[test]
            fn counters_are_used_modulo_their_range() {
                let mut rng = Rng(11);
                let h = random(&mut rng, 100);
                let x = random(&mut rng, 240);
                let mut a = Stream::new(4, 4, &h);
                let mut b = Stream::new(4, 4, &h);
                b.call = usize::MAX - 3;
                b.slot = usize::MAX - 3;
                b.slot_tail = 6 * 1000;
                assert_eq!(a.run(&x), b.run(&x));
                assert_eq!((a.call, a.slot, a.slot_tail), (b.call, b.slot, b.slot_tail));
                assert_eq!(a.call, 60 % 4);
            }

            /// A wrong size gives `false` and changes nothing.
            #[test]
            fn wrong_sizes_change_nothing() {
                let (block, ratio, tail) = (4, 4, 2);
                let (k, long) = (2 * block, ratio * block);
                let (kt, trig) = (2 * long, fft_real::trig_len(2 * long));
                // The lengths of h, spectra, spectra_tail, time, time_tail, scratch, trig, and a
                // block length.
                let good = [long + tail * long, ratio * k, tail * kt, k, kt, kt, trig, block];
                let set = |n: [usize; 8]| {
                    let h = vec![1.0; n[0]];
                    let mut out = [n[1], n[2], n[3], n[4], n[5]].map(|n| vec![3.0; n]);
                    let [spectra, spectra_tail, time, time_tail, scratch] = &mut out;
                    let table = vec![0.0; n[6]];
                    let ok = $set(
                        &h, n[7], spectra, spectra_tail, time, time_tail, scratch, &table,
                    );
                    (ok, out.iter().flatten().all(|&v| v == 3.0))
                };
                assert!(set(good).0);
                for (i, n) in [
                    (0, good[0] + 1), (1, 0), (1, k), (1, 3 * k), (1, good[1] + 1), (2, 0),
                    (2, kt - 1), (2, good[2] + 1), (3, k - 1), (3, k + 1), (4, kt - 1),
                    (4, kt + 1), (5, kt - 1), (6, trig - 1), (7, 0), (7, 3), (7, 5),
                    (7, 1 << 30), (7, usize::MAX),
                ] {
                    let mut bad = good;
                    bad[i] = n;
                    assert_eq!(set(bad), (false, true), "set_filter {i} {n}");
                }
                // A ratio of 1, with the other sizes right for it.
                let trig1 = fft_real::trig_len(k);
                assert_eq!(set([2 * block, k, k, k, k, k, trig1, block]), (false, true));
                // spectra, spectra_tail, trig, audio, input, fdl, collect, input_tail, fdl_tail,
                // acc, time, acc_tail, time_tail, scratch.
                let (p, pt) = (ratio * k, tail * kt);
                let good = [p, pt, trig, block, k, p, long, kt, pt, k, k, kt, kt, kt];
                let run = |n: [usize; 14]| {
                    let fixed = [n[0], n[1], n[2]].map(|n| vec![1.0; n]);
                    let mut out: [Vec<$t>; 11] = core::array::from_fn(|i| vec![3.0; n[i + 3]]);
                    let (mut slot, mut slot_tail, mut call) = (1, 1, 4);
                    let [audio, input, fdl, collect, input_tail, fdl_tail, acc, time, acc_tail,
                        time_tail, scratch] = &mut out;
                    let ok = $process(
                        audio, &fixed[0], &fixed[1], input, fdl, &mut slot, collect, input_tail,
                        fdl_tail, &mut slot_tail, &mut call, acc, time, acc_tail, time_tail,
                        scratch, &fixed[2],
                    );
                    let same = (slot, slot_tail, call) == (1, 1, 4);
                    (ok, same && out.iter().flatten().all(|&v| v == 3.0))
                };
                assert!(run(good).0);
                for i in 0..good.len() {
                    for n in [0, good[i] - 1, good[i] + 1] {
                        if n > good[i] && (i == 2 || i == 13) {
                            continue; // the table and `scratch` may be longer
                        }
                        let mut bad = good;
                        bad[i] = n;
                        assert_eq!(run(bad), (false, true), "process {i} {n}");
                    }
                }
                // Other numbers of partitions: 3 and 1 short ones, and unequal `fdl_tail`.
                for (parts, i) in [(3 * k, [0, 5]), (k, [0, 5]), (kt, [1, 1])] {
                    let mut bad = good;
                    bad[i[0]] = parts;
                    bad[i[1]] = parts;
                    assert_eq!(run(bad), (false, true));
                }
                // A ratio of 1, with the other sizes right for it.
                let one = [k, k, trig1, block, k, k, block, k, k, k, k, k, k, k];
                assert_eq!(run(one), (false, true));
            }
        }
    };
}

two_stage_tests!(
    f64_plain,
    f64,
    init_trig_f64,
    set_filter_two_stage_f64,
    reset_two_stage_f64,
    process_two_stage_f64,
    set_filter_f64,
    process_f64,
    2e-14
);
two_stage_tests!(
    f32_plain,
    f32,
    init_trig_f32,
    set_filter_two_stage_f32,
    reset_two_stage_f32,
    process_two_stage_f32,
    set_filter_f32,
    process_f32,
    1e-6
);
#[cfg(feature = "std")]
two_stage_tests!(
    f64_fma,
    f64,
    init_trig_f64,
    set_filter_two_stage_f64,
    reset_two_stage_f64,
    process_two_stage_fma_f64,
    set_filter_f64,
    process_fma_f64,
    2e-14
);
#[cfg(feature = "std")]
two_stage_tests!(
    f32_fma,
    f32,
    init_trig_f32,
    set_filter_two_stage_f32,
    reset_two_stage_f32,
    process_two_stage_fma_f32,
    set_filter_f32,
    process_fma_f32,
    1e-6
);
