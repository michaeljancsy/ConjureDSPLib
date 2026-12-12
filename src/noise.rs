//! Noise from a linear congruential generator: a long sequence of whole numbers that is the same
//! on every run, mapped to `[-1, 1)`.
//!
//! ```text
//! s ← (1103515245·s + 12345) mod 2^31
//! r = floor(s / 2^16)                     (bits 16 to 30 of s: 0 ≤ r ≤ 32767)
//! noise = (r - 16384) / 16384             (in [-1, 1), in steps of 1/16384)
//! ```
//!
//! The multiplier `1103515245`, the increment `12345` and the 15-bit output from the upper bits of
//! the state are those of the example `rand` in the C standard, ISO/IEC 9899:2011, §7.22.2.2,
//! paragraph 5: `next = next * 1103515245 + 12345; return (unsigned int)(next/65536) % 32768;`,
//! with `next` starting at 1.
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Noise/`), under the assumptions in `proofs/README.md`:
//!
//! - **What each function computes.** [`next_u15`] never panics; it sets the state to
//!   `s.wrapping_mul(1103515245).wrapping_add(12345) & 0x7fff_ffff`, which as whole numbers is
//!   `(1103515245·s + 12345) mod 2^31` for any `s`, and returns the new state divided by `2^16`,
//!   rounded down, a number from 0 to 32767 (`noise.next_u15_eq`, `noise.next_u15_lt`). So the
//!   state is below `2^31` after every step (`noise.lcgStep_lt`). [`next_f64`] returns
//!   `(r as f64 - 16384.0) / 16384.0` for that `r` (`noise.next_f64_eq`); every operation is
//!   exact, so its value is exactly `(r - 16384)/16384`, a whole multiple of `1/16384` with
//!   `-1 ≤ noise < 1` (`noise.next_f64_exact`, `noise.real_noise_f64`, `noise.noise_f64_range`).
//!   [`fill_f64`] sets `buf[i] = level * next_f64(state)` and [`add_f64`] sets
//!   `buf[i] = buf[i] + level * next_f64(state)`, for each `i` in order, each operation rounded in
//!   `f64`; they never panic, for any buffer, and an empty buffer leaves the state unchanged
//!   (`noise.fill_f64_spec`, `noise.add_f64_spec`). The `f32` functions are the same in `f32`,
//!   with the same exact noise values (the `_f32` theorems).
//! - **The same numbers as the C example.** For the same seed, each `r` is the number the C
//!   example returns, whether its `next` is kept modulo `2^32` or `2^64`: its result depends only
//!   on `next mod 2^31` (`noise.cRand_eq_lcg_32`, `noise.cRand_eq_lcg_64`, and
//!   `noise.cRand_eq_lcg` for any multiple of `2^31`). [`LcgState::default`] is seed 1, as in the
//!   C example; [`LcgState::new`] stores `seed mod 2^31` (`noise.LcgState.new_eq`).
//! - **Period.** From any state below `2^31`, the state comes back after exactly `2^31` steps and
//!   not before (`noise.lcgStep_period`, `noise.lcgStep_minimalPeriod`): the theorem of
//!   T. E. Hull and A. R. Dobell, "Random number generators", SIAM Review 4(3), 230–254, 1962,
//!   Theorem 1, proved here for these constants. At 48 kHz that is about 12.4 hours of noise
//!   (worked out outside Lean, not proved). Over any `2^31` values in a row, each `r` occurs
//!   exactly `2^16` times (`noise.sum_outputs`), so the mean of the noise over them is exactly
//!   `-1/32768` and its mean square exactly `178956971/536870912` (`noise.noise_mean`,
//!   `noise.noise_meanSquare`).
//! - **Low bits.** The low bits of the state repeat quickly: for `j ≤ 31`, the state modulo `2^j`
//!   after a step depends only on the state modulo `2^j` before it (`noise.lcgStep_mod_pow`), and
//!   for `j < 31`, bit `j` of the state (bit 0 the lowest) has period exactly `2^(j+1)`, flipping
//!   every `2^j` steps (`noise.bit_minimalPeriod`, `noise.bit_flip`); bit 0 simply alternates.
//!   Only bits 16 to 30 are used; bit `j` of those has period `2^(j+1)`, at least `2^17`
//!   (`noise.bit_minimalPeriod`).
//! - **A level of zero.** With `level` equal to `0.0` or `-0.0`, [`add_f64`] leaves every sample
//!   other than `-0.0` exactly as it was (`noise.add_f64_zero_level`): bit for bit, except that a
//!   NaN is only known to stay a NaN. A `-0.0` sample can become `+0.0` (follows from IEEE 754
//!   rounding, not proved).
//!
//! **Not for statistical work.** This generator is not suitable where statistical quality
//! matters. Beyond the facts above, nothing is proved or measured here about how random or how
//! white the output is, such as the independence of successive values or a flat spectrum.
//!
//! Nothing is checked at run time (a property of the code, not proved).
//!
//! Call these through the module, as `noise::fill_f32`.

/// The generator's state, a whole number. After a step it is below `2^31`
/// (`noise.next_u15_eq`, `noise.lcgStep_lt`); any value is accepted, and only `s mod 2^31`
/// affects later output (`noise.lcgStep_mod`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LcgState {
    /// The state `s`.
    pub s: u32,
}

impl LcgState {
    /// A state from a seed: stores `seed & 0x7fff_ffff`, which is `seed mod 2^31`
    /// (`noise.LcgState.new_eq`).
    #[inline]
    pub fn new(seed: u32) -> Self {
        LcgState {
            s: seed & 0x7fff_ffff,
        }
    }
}

impl Default for LcgState {
    /// Seed 1, as in the C standard's example.
    fn default() -> Self {
        LcgState { s: 1 }
    }
}

/// One step of the generator: sets the state to
/// `s.wrapping_mul(1103515245).wrapping_add(12345) & 0x7fff_ffff`, which is
/// `(1103515245·s + 12345) mod 2^31`, and returns the new state shifted right by 16 bits, a whole
/// number from 0 to 32767 (`noise.next_u15_eq`, `noise.next_u15_lt`). Shared by both precisions.
#[inline]
pub fn next_u15(state: &mut LcgState) -> u32 {
    let s = state.s.wrapping_mul(1103515245).wrapping_add(12345) & 0x7fff_ffff;
    state.s = s;
    s >> 16
}

/// One noise value, in `f64`: `(r as f64 - 16384.0) / 16384.0` with `r = next_u15(state)`
/// (`noise.next_f64_eq`). Each operation is exact, so the value is exactly `(r - 16384)/16384`
/// (`noise.next_f64_exact`).
#[inline]
pub fn next_f64(state: &mut LcgState) -> f64 {
    let r = next_u15(state);
    (r as f64 - 16384.0) / 16384.0
}

/// Fills `buf` with noise, in `f64`: for each `i` in order, `buf[i] = level * next_f64(state)`.
/// An empty block leaves `state` unchanged (`noise.fill_f64_spec`).
pub fn fill_f64(state: &mut LcgState, level: f64, buf: &mut [f64]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        let v = next_f64(state);
        buf[i] = level * v;
        i += 1;
    }
}

/// Adds noise to `buf`, in `f64`: for each `i` in order,
/// `buf[i] = buf[i] + level * next_f64(state)`.
/// An empty block leaves `state` unchanged (`noise.add_f64_spec`).
pub fn add_f64(state: &mut LcgState, level: f64, buf: &mut [f64]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        let v = next_f64(state);
        let y = buf[i] + level * v;
        buf[i] = y;
        i += 1;
    }
}

/// One noise value, in `f32`: `(r as f32 - 16384.0) / 16384.0` with `r = next_u15(state)`
/// (`noise.next_f32_eq`), exactly `(r - 16384)/16384` (`noise.next_f32_exact`).
#[inline]
pub fn next_f32(state: &mut LcgState) -> f32 {
    let r = next_u15(state);
    (r as f32 - 16384.0) / 16384.0
}

/// Fills `buf` with noise, in `f32`: the same as [`fill_f64`] with [`next_f32`]
/// (`noise.fill_f32_spec`).
pub fn fill_f32(state: &mut LcgState, level: f32, buf: &mut [f32]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        let v = next_f32(state);
        buf[i] = level * v;
        i += 1;
    }
}

/// Adds noise to `buf`, in `f32`: the same as [`add_f64`] with [`next_f32`]
/// (`noise.add_f32_spec`).
pub fn add_f32(state: &mut LcgState, level: f32, buf: &mut [f32]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        let v = next_f32(state);
        let y = buf[i] + level * v;
        buf[i] = y;
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The C standard's example, with `next` kept modulo `2^32` (as a 32-bit `unsigned long`)
    /// and computed in `u64` with `%`: returns the new `next` and the example's result.
    fn c_rand_32(next: u64) -> (u64, u64) {
        let next = (next * 1103515245 + 12345) % (1u64 << 32);
        (next, (next / 65536) % 32768)
    }

    /// The same with `next` kept modulo `2^64`, computed in `u128`.
    fn c_rand_64(next: u128) -> (u128, u128) {
        let next = (next * 1103515245 + 12345) % (1u128 << 64);
        (next, (next / 65536) % 32768)
    }

    /// A small deterministic generator (xorshift64) for seeds, the same on every run.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
    }

    #[test]
    fn first_output_from_seed_one() {
        // (1103515245 + 12345) mod 2^31 = 1103527590, and 1103527590 / 65536 = 16838 rounded
        // down (worked out by hand from the standard's example).
        let mut st = LcgState::default();
        assert_eq!(st, LcgState::new(1));
        assert_eq!(next_u15(&mut st), 16838);
        assert_eq!(st.s, 1103527590);
    }

    #[test]
    fn matches_the_c_example() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        for k in 0..20 {
            let seed = if k == 0 { 1 } else { rng.next() as u32 };
            let mut st = LcgState::new(seed);
            let mut n32 = seed as u64;
            let mut n64 = seed as u128;
            for _ in 0..10_000 {
                let r = next_u15(&mut st);
                let (a, ra) = c_rand_32(n32);
                let (b, rb) = c_rand_64(n64);
                n32 = a;
                n64 = b;
                assert_eq!(r as u64, ra);
                assert_eq!(r as u128, rb);
                assert!(st.s < 1 << 31);
            }
        }
    }

    #[test]
    fn any_state_value_is_reduced() {
        // A state at or above 2^31 gives the same step as that state mod 2^31.
        let mut a = LcgState { s: 0xFFFF_FFFF };
        let mut b = LcgState { s: 0x7FFF_FFFF };
        assert_eq!(next_u15(&mut a), next_u15(&mut b));
        assert_eq!(a, b);
        assert_eq!(LcgState::new(0xFFFF_FFFF).s, 0x7FFF_FFFF);
    }

    #[test]
    fn low_bits_have_short_periods() {
        // For j = 1..=20 the state mod 2^j has period exactly 2^j, by iteration.
        for j in 1..=20u32 {
            let m = (1u32 << j) - 1;
            let mut st = LcgState::new(12345);
            let start = st.s & m;
            let mut period = 0u64;
            for n in 1..=(1u64 << j) {
                next_u15(&mut st);
                if st.s & m == start {
                    period = n;
                    break;
                }
            }
            assert_eq!(period, 1u64 << j, "j = {j}");
        }
    }

    /// `k` steps of the generator at once: the map `s ↦ a·s + c (mod 2^31)` composed with itself
    /// `k` times, by repeated squaring of the pair `(a, c)`.
    fn jump(s: u64, mut k: u64) -> u64 {
        const M: u64 = (1 << 31) - 1;
        let (mut a, mut c) = (1103515245u64, 12345u64); // the map applied 2^i times
        let (mut ra, mut rc) = (1u64, 0u64); // the map applied so far
        while k > 0 {
            if k & 1 == 1 {
                // Apply (a, c) after (ra, rc).
                ra = (a * ra) & M;
                rc = (a * rc + c) & M;
            }
            // (a, c) after itself.
            c = (a * c + c) & M;
            a = (a * a) & M;
            k >>= 1;
        }
        (ra * s + rc) & M
    }

    #[test]
    fn jump_matches_stepping() {
        let mut st = LcgState::new(1);
        for k in 0..1000u64 {
            assert_eq!(jump(1, k), st.s as u64);
            next_u15(&mut st);
        }
    }

    #[test]
    fn full_period_by_jumping() {
        // 2^31 steps from seed 1 return to 1, and 2^30 steps do not; with the period dividing
        // 2^31 (a power of two), that makes it exactly 2^31.
        assert_eq!(jump(1, 1 << 31), 1);
        assert_ne!(jump(1, 1 << 30), 1);
    }

    #[test]
    #[ignore = "about 2^31 steps; run with cargo test --release -- --ignored"]
    fn full_period_mean_and_mean_square() {
        // Full period: 2^31 steps return to the seed and no earlier step does. In the same pass,
        // the mean and mean square of the noise over the period, from integer sums.
        let seed = 1u32;
        let mut st = LcgState::new(seed);
        let mut sum: i64 = 0; // sum of (r - 16384)
        let mut sum_sq: i128 = 0; // sum of (r - 16384)^2
        let mut n: u64 = 0;
        loop {
            let r = next_u15(&mut st) as i64 - 16384;
            sum += r;
            sum_sq += (r * r) as i128;
            n += 1;
            if st.s == seed {
                break;
            }
            assert!(n < 1 << 31);
        }
        assert_eq!(n, 1 << 31);
        // Mean of r - 16384 is sum / 2^31; noise is that over 16384.
        // mean = sum / (2^31 · 16384) = -1/32768.
        assert_eq!(sum * 32768, -(1i64 << 31) * 16384);
        // mean square = sum_sq / (2^31 · 16384^2) = 178956971/536870912.
        assert_eq!(
            sum_sq * 536_870_912,
            178_956_971 * (1i128 << 31) * 16384 * 16384
        );
    }

    #[test]
    fn noise_values_are_exact() {
        let mut st = LcgState::new(42);
        for _ in 0..100_000 {
            let mut s1 = st;
            let mut s2 = st;
            let r = next_u15(&mut st);
            let x = next_f64(&mut s1);
            let y = next_f32(&mut s2);
            assert_eq!(s1, st);
            assert_eq!(s2, st);
            assert!(r <= 32767);
            assert_eq!(x * 16384.0 + 16384.0, r as f64);
            assert_eq!(y as f64, x);
            assert!((-1.0..1.0).contains(&x));
        }
    }

    macro_rules! block_tests {
        ($name:ident, $t:ty, $next:ident, $fill:ident, $add:ident) => {
            mod $name {
                use super::*;

                #[test]
                fn empty_blocks() {
                    let mut st = LcgState::new(7);
                    let mut empty: [$t; 0] = [];
                    $fill(&mut st, 1.0, &mut empty);
                    $add(&mut st, 1.0, &mut empty);
                    assert_eq!(st, LcgState::new(7));
                }

                #[test]
                fn fill_and_add_match_next() {
                    let level: $t = 0.25;
                    let mut st = LcgState::new(99);
                    let mut buf = [0.5 as $t; 37];
                    $fill(&mut st, level, &mut buf);
                    let mut st2 = LcgState::new(99);
                    for x in buf {
                        assert_eq!(x.to_bits(), (level * $next(&mut st2)).to_bits());
                    }
                    assert_eq!(st, st2);

                    let orig: [$t; 37] = core::array::from_fn(|i| i as $t * 0.125 - 2.0);
                    let mut buf = orig;
                    $add(&mut st, level, &mut buf);
                    for i in 0..37 {
                        let v = $next(&mut st2);
                        assert_eq!(buf[i].to_bits(), (orig[i] + level * v).to_bits());
                    }
                    assert_eq!(st, st2);
                }

                #[test]
                fn zero_level_leaves_samples_unchanged() {
                    let orig: [$t; 8] = [
                        1.0,
                        -1.0,
                        1.0e-30,
                        -3.5,
                        <$t>::INFINITY,
                        <$t>::NEG_INFINITY,
                        0.0,
                        -0.0,
                    ];
                    let mut st = LcgState::new(5);
                    for level in [0.0 as $t, -0.0] {
                        let mut buf = orig;
                        $add(&mut st, level, &mut buf);
                        for i in 0..7 {
                            assert_eq!(buf[i].to_bits(), orig[i].to_bits());
                        }
                        // -0 plus a zero is a zero of either sign.
                        assert_eq!(buf[7], 0.0);
                        let mut nan = [<$t>::NAN];
                        $add(&mut st, level, &mut nan);
                        assert!(nan[0].is_nan());
                    }
                }
            }
        };
    }

    block_tests!(f64_tests, f64, next_f64, fill_f64, add_f64);
    block_tests!(f32_tests, f32, next_f32, fill_f32, add_f32);
}
