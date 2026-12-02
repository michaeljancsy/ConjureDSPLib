//! Mid/side: a left/right stereo pair as its mid signal (half the sum, what the two channels
//! share) and its side signal (half the difference, what differs between them), and back.
//!
//! ```text
//! encode:  mid  = (left + right)/2      decode:  left  = mid + side
//!          side = (left - right)/2               right = mid - side
//! ```
//!
//! The scaling is the half sum and half difference of A. D. Blumlein, "Improvements in and
//! relating to sound-transmission, sound-recording and sound-reproducing systems", British patent
//! GB 394,325, filed 14 December 1931, published 14 June 1933 (the circuit of its Fig. 5), with
//! which decoding needs no factor; the matrix is the one described by W. L. Dooley and
//! R. D. Streicher, "M-S Stereo: A Powerful Technique for Working in Stereo", J. Audio Eng. Soc.
//! 30(10), 707–718, 1982. In exact arithmetic the two matrices are inverse to each other
//! (`mid_side.decode_encode_real`, `mid_side.encode_decode_real`). The other common scaling,
//! `1/√2` on both sides, is not included: `1/√2` has no exact floating-point value (a standard
//! result, not proved in Lean).
//!
//! **What each function computes.** [`encode_f64`] computes `mid = (left + right) * 0.5` and
//! `side = (left - right) * 0.5`, in that order; [`decode_f64`] computes `left = mid + side` and
//! `right = mid - side`; each operation is rounded in `f64` (`mid_side.encode_f64_eq`,
//! `mid_side.decode_f64_eq`). Multiplying by `0.5` gives the same result as dividing by 2, bit for
//! bit, since both round the same real number `x/2` (worked out outside Lean, not proved). The
//! block functions [`encode_block_f64`] and [`decode_block_f64`] work in place on two slices,
//! over the first `min(a.len(), b.len())` samples, leaving the rest of the longer slice
//! unchanged; each sample pair becomes exactly what the per-sample function returns for it
//! (`mid_side.encode_block_f64_spec`, `mid_side.decode_block_f64_spec`). The `f32` functions are
//! the same in `f32` (the `_f32` theorems).
//!
//! Proved in Lean (`proofs/ConjureDSPLib/MidSide/`), under the assumptions in `proofs/README.md`,
//! with `L`, `R`, `M`, `S` the values of `left`, `right`, `mid`, `side`, `u = 2^-53` and
//! `η = 2^-1075` in `f64` (`u = 2^-24`, `η = 2^-150` in `f32`):
//!
//! - **Never panics**, for any arguments and any slice lengths, empty slices included
//!   (`mid_side.encode_f64_eq`, `mid_side.decode_f64_eq`, `mid_side.encode_block_f64_spec`,
//!   `mid_side.decode_block_f64_spec`).
//! - **Exact round trip when nothing is rounded.** When `left` and `right` are finite,
//!   `left + right` and `left - right` are computed with no rounding (finite, with values
//!   exactly `L + R` and `L - R`), and each of `L + R` and `L - R` is zero or at least `2^-1021`
//!   in size (`2^-125` in `f32`; then halving it does not underflow), decoding the encoded pair
//!   gives values exactly `L` and `R`: each channel is the input, bit for bit, when the input's
//!   value is not zero, and a zero when it is (`mid_side.decode_encode_f64_exact`), which can
//!   have the other sign (for example `left = -0.0`, `right = +0.0` comes back as
//!   `(+0.0, +0.0)`; follows from IEEE 754 rounding, not proved). Encoding a decoded pair gives
//!   values exactly `M` and `S`, in the same sense, when `mid` and `side` are finite,
//!   `mid + side` and `mid - side` are computed with no rounding, and `2·|M|` and `2·|S|` are at
//!   most the largest finite value (`mid_side.encode_decode_f64_exact`).
//! - **Fixed-point audio.** For finite `left` and `right` whose values are whole multiples of
//!   `2^-52` with `|L|, |R| <= 1` in `f64` (whole multiples of `2^-23` in `f32`, the values 24-bit
//!   audio takes when read as `sample / 2^23`, worked out outside Lean, not proved), those
//!   conditions hold, so the round trip is exact as above (`mid_side.decode_encode_f64_fixed`,
//!   `mid_side.decode_encode_f32_fixed`). The same for encoding a decoded pair, for `mid` and
//!   `side` on the same grid with `|M|, |S| <= 1` (`mid_side.encode_decode_f64_fixed`,
//!   `mid_side.encode_decode_f32_fixed`).
//! - **Not exact in general.** `left = 1`, `right = 2^-60` encodes to `mid = side = 0.5` and
//!   decodes to `left = 1`, `right = 0` (`mid_side.decode_encode_f64_not_exact`,
//!   `mid_side.decode_encode_f32_not_exact`). Likewise `mid = 1`, `side = 2^-60` decodes to
//!   `left = right = 1` and encodes back to `mid = 1`, `side = 0`
//!   (`mid_side.encode_decode_f64_not_exact`, `mid_side.encode_decode_f32_not_exact`).
//! - **Error of a round trip.** When `left` and `right` are finite with `|L| + |R| <= 2^1020`
//!   (`2^124` in `f32`), each channel of the decoded encoding is finite and within
//!   `4u·(|L| + |R|) + 5η` of the input (`mid_side.decode_encode_f64_error`). For encoding a
//!   decoded pair, the same with `M`, `S` in place of `L`, `R`
//!   (`mid_side.encode_decode_f64_error`).
//!
//! Outside those conditions: an overflow of the sum or difference gives infinities, a NaN in
//! gives NaN out, and an infinite input can give NaN (for example `encode(inf, 1)` then `decode`
//! gives `(inf, NaN)`) (follows from IEEE 754 rounding, not proved). Nothing is checked at run
//! time (a property of the code, not proved).
//!
//! Call these through the module, as `mid_side::encode_f32`.

/// Encodes one left/right pair, in `f64`: returns `(mid, side)` with
/// `mid = (left + right) * 0.5` and `side = (left - right) * 0.5`, computed in that order
/// (`mid_side.encode_f64_eq`).
#[inline]
pub fn encode_f64(left: f64, right: f64) -> (f64, f64) {
    let mid = (left + right) * 0.5;
    let side = (left - right) * 0.5;
    (mid, side)
}

/// Decodes one mid/side pair, in `f64`: returns `(left, right)` with `left = mid + side` and
/// `right = mid - side` (`mid_side.decode_f64_eq`).
#[inline]
pub fn decode_f64(mid: f64, side: f64) -> (f64, f64) {
    let left = mid + side;
    let right = mid - side;
    (left, right)
}

/// Encodes in place, in `f64`: for each `i < min(a.len(), b.len())`, with `a[i]` the left and
/// `b[i]` the right sample, sets `(a[i], b[i]) = encode_f64(a[i], b[i])`, so `a` holds mid and
/// `b` side. Samples past the shorter slice's length are left unchanged
/// (`mid_side.encode_block_f64_spec`).
pub fn encode_block_f64(a: &mut [f64], b: &mut [f64]) {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let (mid, side) = encode_f64(a[i], b[i]);
        a[i] = mid;
        b[i] = side;
        i += 1;
    }
}

/// Decodes in place, in `f64`: for each `i < min(a.len(), b.len())`, with `a[i]` the mid and
/// `b[i]` the side sample, sets `(a[i], b[i]) = decode_f64(a[i], b[i])`, so `a` holds left and
/// `b` right. Samples past the shorter slice's length are left unchanged
/// (`mid_side.decode_block_f64_spec`).
pub fn decode_block_f64(a: &mut [f64], b: &mut [f64]) {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let (left, right) = decode_f64(a[i], b[i]);
        a[i] = left;
        b[i] = right;
        i += 1;
    }
}

/// Encodes one left/right pair, in `f32`: returns `(mid, side)` with
/// `mid = (left + right) * 0.5` and `side = (left - right) * 0.5`, computed in that order
/// (`mid_side.encode_f32_eq`).
#[inline]
pub fn encode_f32(left: f32, right: f32) -> (f32, f32) {
    let mid = (left + right) * 0.5;
    let side = (left - right) * 0.5;
    (mid, side)
}

/// Decodes one mid/side pair, in `f32`: returns `(left, right)` with `left = mid + side` and
/// `right = mid - side` (`mid_side.decode_f32_eq`).
#[inline]
pub fn decode_f32(mid: f32, side: f32) -> (f32, f32) {
    let left = mid + side;
    let right = mid - side;
    (left, right)
}

/// Encodes in place, in `f32`: the same as [`encode_block_f64`] with [`encode_f32`]
/// (`mid_side.encode_block_f32_spec`).
pub fn encode_block_f32(a: &mut [f32], b: &mut [f32]) {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let (mid, side) = encode_f32(a[i], b[i]);
        a[i] = mid;
        b[i] = side;
        i += 1;
    }
}

/// Decodes in place, in `f32`: the same as [`decode_block_f64`] with [`decode_f32`]
/// (`mid_side.decode_block_f32_spec`).
pub fn decode_block_f32(a: &mut [f32], b: &mut [f32]) {
    let n = if a.len() < b.len() { a.len() } else { b.len() };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < n {
        let (left, right) = decode_f32(a[i], b[i]);
        a[i] = left;
        b[i] = right;
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A small deterministic generator (xorshift64), so the "random" inputs are the same on
    /// every run and need no dependency.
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

        /// A whole number `k` with `-2^bits <= k <= 2^bits`, close to uniform.
        fn int(&mut self, bits: u32) -> i64 {
            let span = (1u64 << (bits + 1)) + 1;
            (self.next() % span) as i64 - (1i64 << bits)
        }

        /// A finite `f64` of random sign, mantissa and exponent, with the exponent between
        /// `-e` and `e`.
        fn finite_f64(&mut self, e: i32) -> f64 {
            let m = (self.next() >> 11) as f64 / (1u64 << 53) as f64; // in [0, 1)
            let k = (self.next() % (2 * e as u64 + 1)) as i32 - e;
            let s = if self.next() & 1 == 0 { 1.0 } else { -1.0 };
            s * (0.5 + m) * pow2_f64(k)
        }
    }

    fn pow2_f64(k: i32) -> f64 {
        f64::from_bits(((1023 + k) as u64) << 52)
    }

    fn pow2_f32(k: i32) -> f32 {
        f32::from_bits(((127 + k) as u32) << 23)
    }

    /// The same tests for both precisions. `$frac` is the fixed-point grid's exponent (`-52`,
    /// `-23`), `$u` the unit roundoff's exponent (`-53`, `-24`) and `$eta5` the bound's `5η`, as
    /// an `f64`.
    macro_rules! mid_side_tests {
        ($name:ident, $t:ty, $bits:ty, $enc:ident, $dec:ident, $encb:ident, $decb:ident,
         $pow2:ident, $frac:expr, $u:expr, $eta5:expr) => {
            mod $name {
                use super::*;

                fn grid(rng: &mut Rng) -> $t {
                    // A whole multiple of 2^frac in [-1, 1].
                    rng.int((0 - $frac) as u32) as $t * $pow2($frac)
                }

                #[test]
                fn round_trip_is_exact_on_the_fixed_point_grid() {
                    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
                    let edges: [$t; 5] = [1.0, -1.0, 0.5, $pow2($frac), -$pow2($frac)];
                    for i in 0..200_000 {
                        let (l, r) = if i < 25 {
                            (edges[i % 5], edges[i / 5])
                        } else {
                            (grid(&mut rng), grid(&mut rng))
                        };
                        let (m, s) = $enc(l, r);
                        let (l2, r2) = $dec(m, s);
                        // Zeros may change sign; every other value comes back bit for bit.
                        assert!(
                            l2 == l && (l == 0.0 || l2.to_bits() == l.to_bits()),
                            "{l} {r}"
                        );
                        assert!(
                            r2 == r && (r == 0.0 || r2.to_bits() == r.to_bits()),
                            "{l} {r}"
                        );
                    }
                }

                #[test]
                fn encoding_a_decoded_pair_is_exact_on_the_fixed_point_grid() {
                    let mut rng = Rng(0x0123_4567_89AB_CDEF);
                    for _ in 0..200_000 {
                        let (m, s) = (grid(&mut rng), grid(&mut rng));
                        let (l, r) = $dec(m, s);
                        let (m2, s2) = $enc(l, r);
                        assert!(
                            m2 == m && (m == 0.0 || m2.to_bits() == m.to_bits()),
                            "{m} {s}"
                        );
                        assert!(
                            s2 == s && (s == 0.0 || s2.to_bits() == s.to_bits()),
                            "{m} {s}"
                        );
                    }
                }

                #[test]
                fn round_trip_is_not_exact_in_general() {
                    // 1 + 2^-60 and 1 - 2^-60 both round to 1.
                    let tiny = $pow2(-60);
                    let (m, s) = $enc(1.0, tiny);
                    assert_eq!((m, s), (0.5, 0.5));
                    let (l, r) = $dec(m, s);
                    assert_eq!(l, 1.0);
                    assert_eq!(r.to_bits(), (0.0 as $t).to_bits());

                    let (l, r) = $dec(1.0, tiny);
                    assert_eq!((l, r), (1.0, 1.0));
                    let (m, s) = $enc(l, r);
                    assert_eq!(m, 1.0);
                    assert_eq!(s.to_bits(), (0.0 as $t).to_bits());
                }

                #[test]
                fn identical_and_opposite_channels() {
                    let mut rng = Rng(7);
                    for _ in 0..10_000 {
                        let x = (rng.finite_f64(100)) as $t;
                        let (_, side) = $enc(x, x);
                        assert_eq!(side.to_bits(), (0.0 as $t).to_bits());
                        let (mid, _) = $enc(x, -x);
                        assert_eq!(mid.to_bits(), (0.0 as $t).to_bits());
                    }
                }

                #[test]
                fn a_zero_can_come_back_with_the_other_sign() {
                    // -0 + +0 = +0 and -0 - +0 = -0, so mid = +0, side = -0, and both decoded
                    // channels are +0 + -0 = +0 and +0 - -0 = +0.
                    let (m, s) = $enc(-0.0, 0.0);
                    let (l, r) = $dec(m, s);
                    assert_eq!(l.to_bits(), (0.0 as $t).to_bits());
                    assert_eq!(r.to_bits(), (0.0 as $t).to_bits());
                }

                #[test]
                fn halving_is_the_same_as_dividing_by_two() {
                    let mut rng = Rng(11);
                    for _ in 0..100_000 {
                        let x = <$t>::from_bits(rng.next() as $bits);
                        if x.is_nan() {
                            continue;
                        }
                        assert_eq!((x * 0.5).to_bits(), (x / 2.0).to_bits());
                    }
                }

                #[test]
                fn round_trip_error_is_within_the_proved_bound() {
                    // Measured, not proved: the bound is the one proved in Lean, checked here on
                    // random finite inputs. Errors are computed in f64, where they are exact for
                    // f32 inputs and accurate to far better than the margin for f64 ones.
                    let u = 2f64.powi($u);
                    let eta5: f64 = $eta5;
                    let mut rng = Rng(0xDEAD_BEEF_CAFE_F00D);
                    for _ in 0..200_000 {
                        let x = rng.finite_f64(60) as $t;
                        let y = rng.finite_f64(60) as $t;
                        let bound = 4.0 * u * ((x as f64).abs() + (y as f64).abs()) + eta5;

                        let (m, s) = $enc(x, y);
                        let (l, r) = $dec(m, s);
                        assert!(((l as f64) - (x as f64)).abs() <= bound, "{x} {y}");
                        assert!(((r as f64) - (y as f64)).abs() <= bound, "{x} {y}");

                        let (l, r) = $dec(x, y);
                        let (m, s) = $enc(l, r);
                        assert!(((m as f64) - (x as f64)).abs() <= bound, "{x} {y}");
                        assert!(((s as f64) - (y as f64)).abs() <= bound, "{x} {y}");
                    }
                }

                #[test]
                fn blocks_match_the_per_sample_functions() {
                    let mut rng = Rng(3);
                    let left: [$t; 9] = core::array::from_fn(|_| rng.finite_f64(10) as $t);
                    let right: [$t; 6] = core::array::from_fn(|_| rng.finite_f64(10) as $t);

                    let mut a = left;
                    let mut b = right;
                    $encb(&mut a, &mut b);
                    for i in 0..6 {
                        let (m, s) = $enc(left[i], right[i]);
                        assert_eq!((a[i].to_bits(), b[i].to_bits()), (m.to_bits(), s.to_bits()));
                    }
                    assert_eq!(a[6..], left[6..]);

                    // The other way round: `b` longer than `a`.
                    let mut a2 = right;
                    let mut b2 = left;
                    $decb(&mut a2, &mut b2);
                    for i in 0..6 {
                        let (l, r) = $dec(right[i], left[i]);
                        assert_eq!(
                            (a2[i].to_bits(), b2[i].to_bits()),
                            (l.to_bits(), r.to_bits())
                        );
                    }
                    assert_eq!(b2[6..], left[6..]);
                }

                #[test]
                fn mismatched_and_empty_slices_do_not_panic() {
                    let mut empty: [$t; 0] = [];
                    let mut empty2: [$t; 0] = [];
                    let mut some: [$t; 3] = [1.0, 2.0, 3.0];
                    $encb(&mut empty, &mut some);
                    $decb(&mut some, &mut empty);
                    assert_eq!(some, [1.0, 2.0, 3.0]);
                    $encb(&mut empty, &mut empty2);
                    $decb(&mut empty, &mut empty2);
                }
            }
        };
    }

    mid_side_tests!(
        f64_tests,
        f64,
        u64,
        encode_f64,
        decode_f64,
        encode_block_f64,
        decode_block_f64,
        pow2_f64,
        -52,
        -53,
        // 5·2^-1075 rounded up to a value f64 can hold.
        3.0 * f64::from_bits(1)
    );
    mid_side_tests!(
        f32_tests,
        f32,
        u32,
        encode_f32,
        decode_f32,
        encode_block_f32,
        decode_block_f32,
        pow2_f32,
        -23,
        -24,
        // 5·2^-150, held exactly in f64.
        5.0 * 2f64.powi(-150)
    );
}
