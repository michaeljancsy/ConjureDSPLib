//! Special functions: the modified Bessel function of the first kind of order zero, `I₀(x)`.
//!
//! **The series.** [`bessel_i0_f64`] sums the power series of eq. 10.25.2 with `ν = 0` in
//! F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions* (DLMF),
//! §10.25(ii), <https://dlmf.nist.gov/10.25>, release 1.2.8 of 2026-09-15; the same formula is
//! eq. 9.6.10 of M. Abramowitz and I. A. Stegun (eds.), *Handbook of Mathematical Functions*,
//! 1964:
//!
//! ```text
//! I₀(x) = Σ_{k≥0} t_k,   t_0 = 1,   t_k = t_{k-1}·q/k²,   q = x²/4
//! ```
//!
//! The code computes, each operation rounded in `f64`, in this order:
//! `q = 0.25 * (x * x)`, `t = 1.0`, `s = 1.0`, `k = 1`; then, while `k <= 500` and not
//! `t <= (0.5 * f64::EPSILON) * s` (tested before each term), `kf = k as f64`,
//! `t = (t * q) / (kf * kf)`, `s = s + t`, `k = k + 1`; and returns `s`
//! (`special.bessel_i0_f64_eq`). So it stops after adding the first term `t_m` with
//! `t_m <= 2^-53·s` (`2^-24` in `f32`), `s` the sum so far, or after `t_500`, and returns
//! `t_0 + … + t_m`. It uses no library functions. The `f32` function is the same in `f32` (the
//! `_f32` theorems).
//!
//! **Intended arguments:** `|x| <= 700` in `f64`, and `|x| <= 85` in `f32`. From about 705.8 in
//! `f64`, and 86.8 in `f32`, a product `t * q` overflows and the result is `+∞` (measured, not
//! proved), although `I₀(x)` itself is finite up to about 714 (`f64`) and 92 (`f32`) (worked out
//! outside Lean, not proved).
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Special/`), under the assumptions in
//! `proofs/README.md`, with `X` the value of `x`, `I₀` the sum of the series above as a real
//! number (`special.besselI0_real`, Mathlib's `tsum`) and `m` the index of the last term added
//! (`special.i0Last_f64`):
//!
//! - **Never panics**, for any `x`, NaN and infinities included, and adds at most 500 terms after
//!   `t_0` (`special.bessel_i0_f64_eq`).
//! - **Exact facts.** `bessel_i0_f64(0.0)` and `bessel_i0_f64(-0.0)` are exactly `1.0`
//!   (`special.bessel_i0_f64_zero`, `special.bessel_i0_f64_negZero`). The function is even, bit
//!   for bit, for every `x`: `bessel_i0_f64(-x)` is `bessel_i0_f64(x)`
//!   (`special.bessel_i0_f64_neg`; NaN bit patterns are not modeled, so for a NaN `x` this says
//!   only that both are NaN). For every `x`, a finite result is at least 1
//!   (`special.one_le_real_i0_f64`).
//! - **Accuracy.** For finite `x` with `|X| <= 700`, the result is finite, `m <= 499`, and it is
//!   within `B(m)·I₀(X)` of `I₀(X)`, with
//!   `B(m) = ((1 + u)^(5m) - 1) + (m/2)·2^-53·(1 + u)^(5m+1)/(1 - u)^(4m)` and
//!   `u = 2^-53 + 2^-75` (`special.i0_f64_error`). The first part bounds the rounding errors (each
//!   term `t_k` is the exact term within a factor `(1 ± u)^(4k)`, each partial sum within
//!   `(1 ± u)^(5k)`, for `k <= m` (`special.i0_f64_step`), and all terms are at least 0, so the
//!   errors do not cancel); the second bounds the terms left out after `t_m`. `B(m) <= 3.1e-13`
//!   for every `m <= 499` (`special.i0_f64_error_le`). The largest relative error seen is
//!   `3.0e-14`, at `x = 522.57`, over `x = (i as f64) * 0.01` for `i` from 0 to 70000, against
//!   `I₀` computed by mpmath with 200-bit precision (measured, not proved).
//! - In `f32`, for finite `x` with `|X| <= 85`: the result is finite, `m <= 79`, and it is within
//!   `B(m)·I₀(X)` of `I₀(X)`, with `2^-24` in place of `2^-53` and `u = 2^-24 + 2^-40`
//!   (`special.i0_f32_error`); `B(m) <= 2.7e-5` for every `m <= 79`
//!   (`special.i0_f32_error_le`). The largest relative error seen is `2.6e-6`, at `x = 67.05`,
//!   over `x = (i as f32) * 0.01` for `i` from 0 to 8500 (measured, not proved).
//!
//! That the series is the Bessel function of the DLMF's other definitions (the solution of
//! Bessel's modified differential equation, or the integral of eq. 10.32.1,
//! <https://dlmf.nist.gov/10.32>) is a standard result, not proved in Lean. Not proved: that the
//! result never decreases as `|x|` grows.
//!
//! Outside the intended range: an infinite `x` gives `+∞`, a finite `x` that makes a product or
//! the sum overflow gives `+∞`, and a NaN gives NaN after 500 terms (follows from IEEE 754
//! rounding, not proved; checked by the tests). Nothing is checked at run time (a property of
//! the code, not proved).
//!
//! Call these through the module, as `special::bessel_i0_f64`.

/// The modified Bessel function `I₀(x)` in `f64`, by its power series: returns
/// `t_0 + … + t_m` with `t_0 = 1` and `t_k = (t_{k-1} * q) / (kf * kf)`, `q = 0.25 * (x * x)`,
/// `kf = k as f64`, stopping after the first term `t_m <= (0.5 * f64::EPSILON) * s` (`s` the sum
/// so far) or after `t_500` (`special.bessel_i0_f64_eq`). Meant for `|x| <= 700`; see the module
/// documentation.
#[allow(clippy::neg_cmp_op_on_partial_ord)]
pub fn bessel_i0_f64(x: f64) -> f64 {
    let q = 0.25 * (x * x);
    let mut t = 1.0;
    let mut s = 1.0;
    let mut k: usize = 1;
    // An index loop rather than an iterator, so that Aeneas can translate it. The test is
    // written as `!(t <= …)`, not `t > …`, so that a NaN keeps the loop going to the cap.
    while k <= 500 && !(t <= (0.5 * f64::EPSILON) * s) {
        let kf = k as f64;
        t = (t * q) / (kf * kf);
        s += t;
        k += 1;
    }
    s
}

/// The modified Bessel function `I₀(x)` in `f32`, by its power series: the same as
/// [`bessel_i0_f64`] in `f32`, stopping after the first term `t_m <= (0.5 * f32::EPSILON) * s`
/// or after `t_500` (`special.bessel_i0_f32_eq`). Meant for `|x| <= 85`; see the module
/// documentation.
#[allow(clippy::neg_cmp_op_on_partial_ord)]
pub fn bessel_i0_f32(x: f32) -> f32 {
    let q = 0.25 * (x * x);
    let mut t = 1.0;
    let mut s = 1.0;
    let mut k: usize = 1;
    // An index loop rather than an iterator, so that Aeneas can translate it. The test is
    // written as `!(t <= …)`, not `t > …`, so that a NaN keeps the loop going to the cap.
    while k <= 500 && !(t <= (0.5 * f32::EPSILON) * s) {
        let kf = k as f32;
        t = (t * q) / (kf * kf);
        s += t;
        k += 1;
    }
    s
}

/// Gauss's arithmetic-geometric mean `M(a, b)` in `f64`: `0.0` if `a == 0.0` or `b == 0.0`;
/// otherwise swaps `a` and `b` if `b > a`, then repeats `an = 0.5 * (a + b)`,
/// `bn = sqrt(a * b)`, `a = an`, `b = bn` until `a - b <= f64::EPSILON * a` (tested before each
/// step) or 32 steps are done, and returns `a` (`special.agm_f64_eq`). Meant for `a` and `b`
/// above 0 and at most `2^511`, with `a·b` at least `2^-1021`; see the module documentation.
#[allow(clippy::neg_cmp_op_on_partial_ord)]
pub fn agm_f64(a: f64, b: f64) -> f64 {
    if a == 0.0 || b == 0.0 {
        return 0.0;
    }
    let (mut a, mut b) = if b > a { (b, a) } else { (a, b) };
    let mut i: usize = 0;
    // The test is written as `!(a - b <= …)`, not `a - b > …`, so that a NaN keeps the loop
    // going to the cap.
    while i < 32 && !(a - b <= f64::EPSILON * a) {
        let an = 0.5 * (a + b);
        let bn = libm::sqrt(a * b);
        a = an;
        b = bn;
        i += 1;
    }
    a
}

/// The arithmetic-geometric mean `M(a, b)` in `f32`: the same as [`agm_f64`] in `f32`, with
/// `f32::EPSILON` (`special.agm_f32_eq`). Meant for `a` and `b` above 0 and at most `2^63`, with
/// `a·b` at least `2^-125`; see the module documentation.
#[allow(clippy::neg_cmp_op_on_partial_ord)]
pub fn agm_f32(a: f32, b: f32) -> f32 {
    if a == 0.0 || b == 0.0 {
        return 0.0;
    }
    let (mut a, mut b) = if b > a { (b, a) } else { (a, b) };
    let mut i: usize = 0;
    // The test is written as `!(a - b <= …)`, not `a - b > …`, so that a NaN keeps the loop
    // going to the cap.
    while i < 32 && !(a - b <= f32::EPSILON * a) {
        let an = 0.5 * (a + b);
        let bn = libm::sqrtf(a * b);
        a = an;
        b = bn;
        i += 1;
    }
    a
}

/// The complete elliptic integral of the first kind `K`, from the complementary modulus
/// `k' = sqrt(1 - k²)`, in `f64`: `FRAC_PI_2 / agm_f64(1.0, kp)` (`special.ellipk_kp_f64_eq`).
/// Given a modulus `k` instead, it returns `K'(k) = K(k')`. Meant for `2^-1021 <= kp <= 1`;
/// `kp = 0.0` gives `+∞`. Use this rather than [`ellipk_f64`] when `k'` is known and small.
pub fn ellipk_kp_f64(kp: f64) -> f64 {
    core::f64::consts::FRAC_PI_2 / agm_f64(1.0, kp)
}

/// `K` from the complementary modulus `k'` in `f32`: `FRAC_PI_2 / agm_f32(1.0, kp)`
/// (`special.ellipk_kp_f32_eq`). Meant for `2^-125 <= kp <= 1`; `kp = 0.0` gives `+∞`.
pub fn ellipk_kp_f32(kp: f32) -> f32 {
    core::f32::consts::FRAC_PI_2 / agm_f32(1.0, kp)
}

/// The complete elliptic integral of the first kind `K(k)`, `k` the modulus, in `f64`:
/// `ellipk_kp_f64(sqrt((1.0 - k) * (1.0 + k)))` (`special.ellipk_f64_eq`). Meant for
/// `-1 < k < 1`; `k = ±1` gives `+∞`.
pub fn ellipk_f64(k: f64) -> f64 {
    ellipk_kp_f64(libm::sqrt((1.0 - k) * (1.0 + k)))
}

/// `K(k)`, `k` the modulus, in `f32`: `ellipk_kp_f32(sqrt((1.0 - k) * (1.0 + k)))`
/// (`special.ellipk_f32_eq`). Meant for `-1 < k < 1`; `k = ±1` gives `+∞`.
pub fn ellipk_f32(k: f32) -> f32 {
    ellipk_kp_f32(libm::sqrtf((1.0 - k) * (1.0 + k)))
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

        /// A uniform `f64` in `[-a, a)`.
        fn uniform(&mut self, a: f64) -> f64 {
            let m = (self.next() >> 11) as f64 / (1u64 << 53) as f64; // in [0, 1)
            a * (2.0 * m - 1.0)
        }
    }

    const PI: f64 = core::f64::consts::PI;

    /// DLMF eq. 10.32.1 (<https://dlmf.nist.gov/10.32>), `I₀(x) = (1/π)∫₀^π cosh(x·cos θ) dθ`,
    /// by the trapezoidal rule with `n` intervals. The integrand is smooth, even and
    /// `2π`-periodic, so the rule converges very fast.
    fn i0_integral(x: f64, n: usize) -> f64 {
        let h = PI / n as f64;
        let mut sum = 0.5 * (libm::cosh(x) + libm::cosh(-x));
        let mut j = 1;
        while j < n {
            sum += libm::cosh(x * libm::cos(j as f64 * h));
            j += 1;
        }
        sum * h / PI
    }

    #[test]
    fn zero_gives_exactly_one() {
        assert_eq!(bessel_i0_f64(0.0).to_bits(), 1.0f64.to_bits());
        assert_eq!(bessel_i0_f64(-0.0).to_bits(), 1.0f64.to_bits());
        assert_eq!(bessel_i0_f32(0.0).to_bits(), 1.0f32.to_bits());
        assert_eq!(bessel_i0_f32(-0.0).to_bits(), 1.0f32.to_bits());
    }

    #[test]
    fn even_bit_for_bit() {
        let mut rng = Rng(0x1234_5678_9abc_def1);
        for _ in 0..2_000 {
            let x = rng.uniform(720.0);
            assert_eq!(
                bessel_i0_f64(-x).to_bits(),
                bessel_i0_f64(x).to_bits(),
                "x = {x}"
            );
            let y = rng.uniform(100.0) as f32;
            assert_eq!(
                bessel_i0_f32(-y).to_bits(),
                bessel_i0_f32(y).to_bits(),
                "y = {y}"
            );
        }
    }

    #[test]
    fn at_least_one() {
        let mut rng = Rng(0x0fed_cba9_8765_4321);
        for _ in 0..2_000 {
            let x = rng.uniform(720.0);
            assert!(bessel_i0_f64(x) >= 1.0, "x = {x}");
            let y = rng.uniform(100.0) as f32;
            assert!(bessel_i0_f32(y) >= 1.0, "y = {y}");
        }
    }

    /// DLMF eq. 10.32.1, computed here by the trapezoidal rule.
    #[test]
    fn matches_the_integral_representation() {
        for x in [0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0] {
            let reference = i0_integral(x, 400);
            let got = bessel_i0_f64(x);
            let rel = ((got - reference) / reference).abs();
            assert!(
                rel <= 1e-14,
                "x = {x}: {got} against {reference}, relative {rel:e}"
            );
        }
    }

    /// DLMF eq. 10.40.1 with `ν = 0`: `I₀(x) ~ e^x/sqrt(2πx)·Σ_k (-1)^k·a_k(0)/x^k`, with
    /// `a_k(0) = (-1)^k·(1²·3²·…·(2k-1)²)/(k!·8^k)` from DLMF eq. 10.17.1, so every term of the
    /// sum is positive. Five terms (`k = 0` to 4). Since the omitted terms are all positive, the
    /// difference is a little more than the first omitted term (`k = 5`); the test allows twice
    /// it.
    #[test]
    fn matches_the_large_argument_expansion() {
        for x in [200.0, 400.0, 700.0] {
            let mut sum = 0.0;
            let mut term = 1.0; // (-1)^k·a_k(0)/x^k, starting at k = 0
            let mut k = 0;
            while k < 5 {
                sum += term;
                let odd = (2 * k + 1) as f64;
                term *= odd * odd / (8.0 * (k + 1) as f64 * x);
                k += 1;
            }
            let reference = libm::exp(x) / libm::sqrt(2.0 * PI * x) * sum;
            let got = bessel_i0_f64(x);
            let rel = ((got - reference) / reference).abs();
            assert!(
                rel <= 2.0 * term,
                "x = {x}: relative {rel:e}, first omitted term {term:e}"
            );
        }
    }

    /// The `f32` result is within 64 units in the last place of the `f64` result rounded to
    /// `f32`, for `|x| <= 85` (the proved bound allows far more).
    #[test]
    fn f32_matches_f64() {
        let mut rng = Rng(0x2468_ace0_1357_9bdf);
        let mut worst = 0.0f64;
        for i in 0..4_000 {
            let x = if i < 1_000 {
                i as f32 * 0.085
            } else {
                rng.uniform(85.0) as f32
            };
            let reference = bessel_i0_f64(x as f64) as f32;
            let got = bessel_i0_f32(x);
            let ulp = f32::from_bits(reference.to_bits() + 1) - reference;
            let ulps = ((got - reference) / ulp).abs() as f64;
            worst = worst.max(ulps);
            assert!(
                ulps <= 64.0,
                "x = {x}: {got} against {reference} ({ulps} ulps)"
            );
        }
        assert!(
            worst >= 1.0,
            "the comparison should see some rounding: {worst}"
        );
    }

    #[test]
    fn edge_cases() {
        assert_eq!(bessel_i0_f64(f64::INFINITY), f64::INFINITY);
        assert_eq!(bessel_i0_f64(f64::NEG_INFINITY), f64::INFINITY);
        assert!(bessel_i0_f64(f64::NAN).is_nan());
        assert_eq!(bessel_i0_f64(1e10), f64::INFINITY);
        assert_eq!(bessel_i0_f64(-f64::MAX), f64::INFINITY);
        assert_eq!(bessel_i0_f64(706.0), f64::INFINITY);
        assert!(bessel_i0_f64(700.0).is_finite());
        assert_eq!(bessel_i0_f64(f64::MIN_POSITIVE), 1.0);
        assert_eq!(bessel_i0_f64(5e-324), 1.0);
        assert_eq!(bessel_i0_f32(f32::INFINITY), f32::INFINITY);
        assert_eq!(bessel_i0_f32(f32::NEG_INFINITY), f32::INFINITY);
        assert!(bessel_i0_f32(f32::NAN).is_nan());
        assert_eq!(bessel_i0_f32(87.0), f32::INFINITY);
        assert!(bessel_i0_f32(85.0).is_finite());
        assert_eq!(bessel_i0_f32(1e-45), 1.0);
    }
}
