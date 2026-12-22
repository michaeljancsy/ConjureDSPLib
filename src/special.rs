//! Special functions: the modified Bessel function of the first kind of order zero, `I₀(x)`; the
//! complete elliptic integral of the first kind, `K(k)`, by the arithmetic-geometric mean; and the
//! Jacobi elliptic functions `sn`, `cn` and `dn`.
//!
//! # The Bessel function `I₀`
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
//! `t = t * (q / (kf * kf))`, `s = s + t`, `k = k + 1`; and returns `s`
//! (`special.bessel_i0_f64_eq`). So it stops after adding the first term `t_m` with
//! `t_m <= 2^-53·s` (`2^-24` in `f32`), `s` the sum so far, or after `t_500`, and returns
//! `t_0 + … + t_m`. It uses no library functions. The `f32` function is the same in `f32` (the
//! `_f32` theorems).
//!
//! **Intended arguments:** `|x| <= 713` in `f64`, and `|x| <= 91` in `f32`. `I₀(x)` itself passes
//! the largest finite number from about 713.987 (`f64`) and 91.901 (`f32`) (worked out outside
//! Lean, not proved).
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
//! - **Accuracy.** For finite `x` with `|X| <= 713`, the result is finite, `m <= 499`, and it is
//!   within `B(m)·I₀(X)` of `I₀(X)`, with
//!   `B(m) = ((1 + u)^(5m) - 1) + (m/2)·2^-53·(1 + u)^(5m+1)/(1 - u)^(4m)` and
//!   `u = 2^-53 + 2^-75` (`special.i0_f64_error`). The first part bounds the rounding errors (each
//!   term `t_k` is the exact term within a factor `(1 ± u)^(4k)`, each partial sum within
//!   `(1 ± u)^(5k)`, for `k <= m` (`special.i0_f64_step`), and all terms are at least 0, so the
//!   errors do not cancel); the second bounds the terms left out after `t_m`. `B(m) <= 3.1e-13`
//!   for every `m <= 499` (`special.i0_f64_error_le`). The largest relative error seen is
//!   `3.2e-14`, at `x = 513.09`, over `x = (i as f64) * 0.01` for `i` from 0 to 71300, against
//!   `I₀` computed by mpmath with 200-bit precision (measured, not proved).
//! - In `f32`, for finite `x` with `|X| <= 91`: the result is finite, `m <= 79`, and it is within
//!   `B(m)·I₀(X)` of `I₀(X)`, with `2^-24` in place of `2^-53` and `u = 2^-24 + 2^-40`
//!   (`special.i0_f32_error`); `B(m) <= 2.7e-5` for every `m <= 79`
//!   (`special.i0_f32_error_le`). The largest relative error seen is `3.0e-6`, at `x = 90.73`,
//!   over `x = (i as f32) * 0.01` for `i` from 0 to 9100 (measured, not proved).
//!
//! That the series is the Bessel function of the DLMF's other definitions (the solution of
//! Bessel's modified differential equation, or the integral of eq. 10.32.1,
//! <https://dlmf.nist.gov/10.32>) is a standard result, not proved in Lean. Not proved: that the
//! result never decreases as `|x|` grows.
//!
//! Outside the intended range: an infinite `x` gives `+∞`, a finite `x` that makes a term or
//! the sum overflow gives `+∞`, and a NaN gives NaN after 500 terms (follows from IEEE 754
//! rounding, not proved; checked by the tests). Nothing is checked at run time (a property of
//! the code, not proved).
//!
//! # The arithmetic-geometric mean and `K`
//!
//! For `a, b > 0`, the numbers `a_0 = a`, `g_0 = b`,
//!
//! ```text
//! a_{n+1} = (a_n + g_n)/2,   g_{n+1} = √(a_n·g_n)
//! ```
//!
//! converge to a common limit, Gauss's arithmetic-geometric mean `M(a, b)` (DLMF eq. 19.8.1,
//! <https://dlmf.nist.gov/19.8>; Abramowitz and Stegun, eq. 17.6.1). The complete elliptic
//! integral of the first kind with modulus `k`, `K(k) = ∫₀^{π/2} dθ/√(1 - k²·sin²θ)`, is
//! `K(k) = π/(2·M(1, k'))` with `k' = √(1 - k²)` the complementary modulus (DLMF eq. 19.8.5;
//! Abramowitz and Stegun, eq. 17.6.3; a standard result, not proved in Lean). [`ellipk_f64`]
//! takes `k` and [`ellipk_kp_f64`] takes `k'`: near `k = 1`, forming `k'` from a rounded `k` loses
//! accuracy (worked out outside Lean, not proved). `K'(k) = K(k')` is `ellipk_kp_f64(k)`.
//!
//! [`agm_f64`] returns `0.0` if an argument is a zero. Otherwise it swaps `a` and `b` if `b > a`
//! and then, with `i = 0`, while `i < 32` and not `a - b <= f64::EPSILON * a`, computes
//! `an = 0.5 * a + 0.5 * b`, `bn` the geometric mean of `a` and `b`, `a = an`, `b = bn`,
//! `i = i + 1`; it returns `a` (`special.agm_f64_eq`). The geometric mean is `sqrt(p)` with
//! `p = a * b`; when `p > 2^1000` it is `sqrt((a * 2^-600) * (b * 2^-600)) * 2^600`, and when
//! `p < 2^-1000` it is `sqrt((a * 2^600) * (b * 2^600)) * 2^-600`, so that no product overflows or
//! underflows (in `f32`, the limits are `2^120` and `2^-120` and the scales `2^90` and `2^-90`)
//! (`special.geometric_mean_f64_eq`). `sqrt` is `libm`'s. For `a = 1` and `b = 10^(-0.01·i)`, `i`
//! from 0 to 30000, the loop takes at most 13 steps, and in `f32`, `i` from 0 to 3700, at most 9
//! (measured, not proved).
//!
//! **Intended arguments:** for `agm`, `a` and `b` above 0 and at most `2^1023` (`2^127` in `f32`),
//! with `a·b` at least `2^-2041` (`2^-249`); for `ellipk_kp`, `0 < kp <= 1`; for `ellipk`,
//! `-1 < k < 1`.
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Special/`), under the assumptions in `proofs/README.md`,
//! with `u = 2^-53`, `n <= 32` the number of steps the loop takes (`special.agmSteps_f64`), and
//! `M` as a real number (`special.agm_real`, from Mathlib's `NNReal.agm`):
//!
//! - **Never panics**, for any argument, NaN and infinities included, if `libm`'s `sqrt` never
//!   does (`special.agm_f64_eq`, `special.ellipk_kp_f64_eq`, `special.ellipk_f64_eq`).
//! - **Exact facts.** `agm_f64(a, b)` is `agm_f64(b, a)`, bit for bit, for all `a` and `b`
//!   (`special.agm_f64_comm`; for a NaN result this says only that both are NaN), and
//!   `agm_f64(a, a)` is `a` for finite `a > 0` (`special.agm_f64_self`). `ellipk_kp_f64(1.0)` is
//!   exactly `FRAC_PI_2` (`special.ellipk_kp_f64_one`) and `ellipk_kp_f64(±0.0)` is `+∞`
//!   (`special.ellipk_kp_f64_zero`, `special.ellipk_kp_f64_negZero`). If `libm`'s `sqrt(1.0)` is
//!   `1.0`, `ellipk_f64(0.0)` is exactly `FRAC_PI_2` (`special.ellipk_f64_zero`); if its
//!   `sqrt(0.0)` is `0.0`, `ellipk_f64(±1.0)` is `+∞` (`special.ellipk_f64_one`,
//!   `special.ellipk_f64_neg_one`).
//! - **Accuracy**, if `libm`'s `sqrt` is correctly rounded on finite arguments of at least 0
//!   (a property of libm's code, not proved), the results are finite, and:
//!   - for finite `a` and `b` in the intended range, `agm_f64(a, b)` is within a relative error of
//!     `(1 + u)^(2n+6) - 1` of `M(a, b)` (`special.agm_f64_error`), at most `7.8e-15`
//!     (`special.agm_f64_error_le`);
//!   - for finite `kp` with `0 < kp <= 2^1023`, `ellipk_kp_f64(kp)` is within a relative
//!     error of `(1 + u)²/(1 - u)^(2n+6) - 1` of `π/(2·M(1, kp))` (`special.ellipk_kp_f64_error`),
//!     at most `8.0e-15` (`special.ellipk_kp_f64_error_le`);
//!   - for finite `k` with `|k| < 1`, `ellipk_f64(k)` is within a relative error of
//!     `(1 + u)²/(1 - u)^(2n+9) - 1` of `π/(2·M(1, √(1 - k²)))` (`special.ellipk_f64_error`), at
//!     most `8.4e-15` (`special.ellipk_f64_error_le`).
//!
//!   In `f32` the same holds with `u = 2^-24` and the ranges above (`0 < kp <= 2^127` for
//!   `ellipk_kp_f32`), and the bounds are at most `4.2e-6`, `4.3e-6` and `4.5e-6` (the `_f32`
//!   theorems).
//! - **Exact arithmetic**, for real `0 < b <= a`: `b <= g_n <= g_{n+1} <= a_{n+1} <= a_n <= a`
//!   (`special.agmSeq_real_bounds`), `a_{n+1} - g_{n+1} <= (a_n - g_n)²/(8b)`
//!   (`special.agmSeq_real_sub_le`), and both sequences converge to `M(a, b)`
//!   (`special.tendsto_agmSeq_real`).
//!
//! The largest relative errors seen, against `π/(2·M)` computed by mpmath with 200-bit precision
//! (measured, not proved): `ellipk_f64`, `4.2e-16` over `k = i/20000`, `i` from 0 to 19999;
//! `ellipk_kp_f64`, `6.3e-16` over `kp = 10^(-300·i/20000)`; `ellipk_f32`, `2.2e-7` over the same
//! `k`; `ellipk_kp_f32`, `3.0e-7` over `kp = 10^(-37·i/20000)`.
//!
//! Outside the intended ranges: a NaN argument (unless `agm`'s other argument is a zero), a
//! negative `kp` and `|k| > 1` give NaN (a property of the code, not proved; checked by the
//! tests).
//!
//! # The Jacobi elliptic functions
//!
//! [`jacobi_f64`] computes `sn(u, k)`, `cn(u, k)` and `dn(u, k)`, which generalize `sin u`, `cos u`
//! and 1 (their values at `k = 0`), by the descending Landen transformation. Its documentation
//! gives the method, the exact operations, the intended arguments and what is proved.
//!
//! Call these through the module, as `special::bessel_i0_f64`.

mod jacobi;
pub use jacobi::{jacobi_f32, jacobi_f64, SnCnDnF32, SnCnDnF64};

/// The modified Bessel function `I₀(x)` in `f64`, by its power series: returns
/// `t_0 + … + t_m` with `t_0 = 1` and `t_k = t_{k-1} * (q / (kf * kf))`, `q = 0.25 * (x * x)`,
/// `kf = k as f64`, stopping after the first term `t_m <= (0.5 * f64::EPSILON) * s` (`s` the sum
/// so far) or after `t_500` (`special.bessel_i0_f64_eq`). Meant for `|x| <= 713`; see the module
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
        t *= q / (kf * kf);
        s += t;
        k += 1;
    }
    s
}

/// The modified Bessel function `I₀(x)` in `f32`, by its power series: the same as
/// [`bessel_i0_f64`] in `f32`, stopping after the first term `t_m <= (0.5 * f32::EPSILON) * s`
/// or after `t_500` (`special.bessel_i0_f32_eq`). Meant for `|x| <= 91`; see the module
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
        t *= q / (kf * kf);
        s += t;
        k += 1;
    }
    s
}

/// `2^1000`, `2^-1000`, `2^600` and `2^-600`, exactly.
const PRODUCT_MAX_F64: f64 = 1.0715086071862673e301;
const PRODUCT_MIN_F64: f64 = 9.332636185032189e-302;
const SCALE_UP_F64: f64 = 4.149515568880993e180;
const SCALE_DOWN_F64: f64 = 2.409919865102884e-181;

/// `2^120`, `2^-120`, `2^90` and `2^-90`, exactly.
const PRODUCT_MAX_F32: f32 = 1.329228e36;
const PRODUCT_MIN_F32: f32 = 7.523164e-37;
const SCALE_UP_F32: f32 = 1.2379401e27;
const SCALE_DOWN_F32: f32 = 8.077936e-28;

/// The geometric mean `sqrt(a * b)` in `f64`. When the product is above `2^1000` or below
/// `2^-1000`, `a` and `b` are first scaled by `2^-600` or `2^600`, so that their product neither
/// overflows nor underflows, and the root is scaled back.
fn geometric_mean_f64(a: f64, b: f64) -> f64 {
    let p = a * b;
    if p > PRODUCT_MAX_F64 {
        libm::sqrt((a * SCALE_DOWN_F64) * (b * SCALE_DOWN_F64)) * SCALE_UP_F64
    } else if p < PRODUCT_MIN_F64 {
        libm::sqrt((a * SCALE_UP_F64) * (b * SCALE_UP_F64)) * SCALE_DOWN_F64
    } else {
        libm::sqrt(p)
    }
}

/// The geometric mean `sqrt(a * b)` in `f32`: the same as [`geometric_mean_f64`], with the limits
/// `2^120` and `2^-120` and the scales `2^-90` and `2^90`.
fn geometric_mean_f32(a: f32, b: f32) -> f32 {
    let p = a * b;
    if p > PRODUCT_MAX_F32 {
        libm::sqrtf((a * SCALE_DOWN_F32) * (b * SCALE_DOWN_F32)) * SCALE_UP_F32
    } else if p < PRODUCT_MIN_F32 {
        libm::sqrtf((a * SCALE_UP_F32) * (b * SCALE_UP_F32)) * SCALE_DOWN_F32
    } else {
        libm::sqrtf(p)
    }
}

/// Gauss's arithmetic-geometric mean `M(a, b)` in `f64`: `0.0` if `a == 0.0` or `b == 0.0`;
/// otherwise swaps `a` and `b` if `b > a`, then replaces `a` by `0.5 * a + 0.5 * b` and `b` by the
/// geometric mean of the two until `a - b <= f64::EPSILON * a` (tested before each step) or 32
/// steps are done, and returns `a` (`special.agm_f64_eq`). Meant for `a` and `b` above 0 and at
/// most `2^1023`, with `a·b` at least `2^-2041`; see the module documentation.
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
        let an = 0.5 * a + 0.5 * b;
        let bn = geometric_mean_f64(a, b);
        a = an;
        b = bn;
        i += 1;
    }
    a
}

/// The arithmetic-geometric mean `M(a, b)` in `f32`: the same as [`agm_f64`] in `f32`, with
/// `f32::EPSILON` (`special.agm_f32_eq`). Meant for `a` and `b` above 0 and at most `2^127`,
/// with `a·b` at least `2^-249`; see the module documentation.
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
        let an = 0.5 * a + 0.5 * b;
        let bn = geometric_mean_f32(a, b);
        a = an;
        b = bn;
        i += 1;
    }
    a
}

/// The complete elliptic integral of the first kind `K`, from the complementary modulus
/// `k' = sqrt(1 - k²)`, in `f64`: `FRAC_PI_2 / agm_f64(1.0, kp)` (`special.ellipk_kp_f64_eq`).
/// Given a modulus `k` instead, it returns `K'(k) = K(k')`. Meant for `0 < kp <= 1`;
/// `kp = 0.0` gives `+∞`. Use this rather than [`ellipk_f64`] when `k'` is known and small.
pub fn ellipk_kp_f64(kp: f64) -> f64 {
    core::f64::consts::FRAC_PI_2 / agm_f64(1.0, kp)
}

/// `K` from the complementary modulus `k'` in `f32`: `FRAC_PI_2 / agm_f32(1.0, kp)`
/// (`special.ellipk_kp_f32_eq`). Meant for `0 < kp <= 1`; `kp = 0.0` gives `+∞`.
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
    /// it, and `1e-14` for rounding.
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
                rel <= 2.0 * term + 1e-14,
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

    /// Up to where `I₀` itself overflows, against values computed by mpmath with 300-bit
    /// precision.
    #[test]
    fn bessel_near_the_largest_float() {
        for (x, want) in [
            (701.0, 4.1548980160954134e302),
            (706.0, 6.144533085261846e304),
            (710.0, 3.345334558619656e306),
            (713.0, 6.705128263670996e307),
            (713.9, 1.6481551866951379e308),
        ] {
            let got = bessel_i0_f64(x);
            assert!((got / want - 1.0).abs() <= 1e-13, "x = {x}: {got:e}");
        }
        for (x, want) in [
            (86.0f32, 9.629888e35f32),
            (87.0, 2.6025434e36),
            (90.0, 5.1392386e37),
            (91.0, 1.3892714e38),
            (91.9, 3.400242e38),
        ] {
            let got = bessel_i0_f32(x);
            assert!((got / want - 1.0).abs() <= 1e-5, "x = {x}: {got:e}");
        }
    }

    #[test]
    fn edge_cases() {
        assert_eq!(bessel_i0_f64(f64::INFINITY), f64::INFINITY);
        assert_eq!(bessel_i0_f64(f64::NEG_INFINITY), f64::INFINITY);
        assert!(bessel_i0_f64(f64::NAN).is_nan());
        assert_eq!(bessel_i0_f64(1e10), f64::INFINITY);
        assert_eq!(bessel_i0_f64(-f64::MAX), f64::INFINITY);
        assert_eq!(bessel_i0_f64(714.0), f64::INFINITY);
        assert_eq!(bessel_i0_f64(f64::MIN_POSITIVE), 1.0);
        assert_eq!(bessel_i0_f64(5e-324), 1.0);
        assert_eq!(bessel_i0_f32(f32::INFINITY), f32::INFINITY);
        assert_eq!(bessel_i0_f32(f32::NEG_INFINITY), f32::INFINITY);
        assert!(bessel_i0_f32(f32::NAN).is_nan());
        assert_eq!(bessel_i0_f32(92.0), f32::INFINITY);
        assert_eq!(bessel_i0_f32(1e-45), 1.0);
    }

    /// The distance between two finite `f64` values of the same sign, in units in the last place.
    fn ulps_f64(x: f64, y: f64) -> u64 {
        x.to_bits().abs_diff(y.to_bits())
    }

    fn ulps_f32(x: f32, y: f32) -> u32 {
        x.to_bits().abs_diff(y.to_bits())
    }

    /// The number of steps `agm_f64` takes: a copy of its loop that counts.
    fn agm_steps_f64(a: f64, b: f64) -> usize {
        let (mut a, mut b) = if b > a { (b, a) } else { (a, b) };
        let mut i = 0;
        while i < 32 && a - b > f64::EPSILON * a {
            (a, b) = (0.5 * a + 0.5 * b, geometric_mean_f64(a, b));
            i += 1;
        }
        i
    }

    /// The same for `agm_f32`.
    fn agm_steps_f32(a: f32, b: f32) -> usize {
        let (mut a, mut b) = if b > a { (b, a) } else { (a, b) };
        let mut i = 0;
        while i < 32 && a - b > f32::EPSILON * a {
            (a, b) = (0.5 * a + 0.5 * b, geometric_mean_f32(a, b));
            i += 1;
        }
        i
    }

    #[test]
    fn agm_is_symmetric() {
        let mut rng = Rng(0x1357_9bdf_2468_ace0);
        for _ in 0..2_000 {
            let a = libm::pow(2.0, rng.uniform(500.0));
            let b = libm::pow(2.0, rng.uniform(500.0));
            assert_eq!(agm_f64(a, b).to_bits(), agm_f64(b, a).to_bits());
            let a = libm::powf(2.0, rng.uniform(60.0) as f32);
            let b = libm::powf(2.0, rng.uniform(60.0) as f32);
            assert_eq!(agm_f32(a, b).to_bits(), agm_f32(b, a).to_bits());
        }
    }

    #[test]
    fn agm_of_equal_numbers() {
        let mut rng = Rng(0x0246_8ace_1357_9bdf);
        for _ in 0..2_000 {
            let a = libm::pow(2.0, rng.uniform(1000.0));
            assert_eq!(agm_f64(a, a).to_bits(), a.to_bits());
            let a = libm::powf(2.0, rng.uniform(120.0) as f32);
            assert_eq!(agm_f32(a, a).to_bits(), a.to_bits());
        }
        assert_eq!(agm_f64(5e-324, 5e-324), 5e-324);
        assert_eq!(agm_f64(f64::MAX, f64::MAX), f64::MAX);
    }

    /// Products `a·b` that overflow or underflow, against values computed by mpmath with 300-bit
    /// precision.
    #[test]
    fn agm_of_very_large_and_very_small_numbers() {
        for (a, b, want) in [
            (1e-200, 5e-201, 7.283955155234534e-201),
            (1e300, 1.0, 2.2694061941578214e297),
            (1e300, 1e299, 4.250407094932275e299),
            (3e-308, 2.5e-308, 2.7443034406309633e-308),
            (f64::MAX, f64::MAX / 3.0, 1.1167370324178477e308),
            (f64::MAX, f64::MIN_POSITIVE, 1.9892072050015473e305),
            (f64::MAX, 5e-324, 1.9399506456396042e305),
            (1.0, 5e-324, 0.0021061153075405178),
            (7e200, 3e150, 9.368871479089549e198),
            (2e-160, 3e-155, 3.5419019718562206e-156),
        ] {
            let got = agm_f64(a, b);
            assert!((got / want - 1.0).abs() <= 1e-15, "{a:e}, {b:e}: {got:e}");
        }
        for (a, b, want) in [
            (1e-30f32, 5e-31f32, 7.283955e-31f32),
            (1e30, 1.0, 2.229223e28),
            (1e37, 2e36, 5.2080164e36),
            (2e-38, 1.5e-38, 1.7410138e-38),
            (f32::MAX, 1e38, 2.0191017e38),
            (f32::MAX, f32::MIN_POSITIVE, 3.01227e36),
            (f32::MAX, 1e-45, 2.7639464e36),
            (1.0, 1e-45, 0.015007815),
            (3e20, 4e17, 5.885_799e19),
        ] {
            let got = agm_f32(a, b);
            assert!((got / want - 1.0).abs() <= 6e-7, "{a:e}, {b:e}: {got:e}");
        }
    }

    /// `M(c·a, c·b) = c·M(a, b)`, bit for bit when `c` is a power of two and nothing underflows
    /// or passes the largest number.
    #[test]
    fn agm_of_scaled_numbers() {
        let mut rng = Rng(0x7531_fdb9_eca8_6420);
        for _ in 0..4_000 {
            let a = libm::pow(2.0, rng.uniform(20.0));
            let b = libm::pow(2.0, rng.uniform(20.0));
            let e = rng.uniform(1_000.0) as i32;
            let (got, want) = (
                agm_f64(libm::scalbn(a, e), libm::scalbn(b, e)),
                libm::scalbn(agm_f64(a, b), e),
            );
            assert_eq!(got.to_bits(), want.to_bits(), "{a}, {b}, 2^{e}");
            let (a, b) = (a as f32, b as f32);
            let e = rng.uniform(104.0) as i32;
            let (got, want) = (
                agm_f32(libm::scalbnf(a, e), libm::scalbnf(b, e)),
                libm::scalbnf(agm_f32(a, b), e),
            );
            assert_eq!(got.to_bits(), want.to_bits(), "{a}, {b}, 2^{e}");
        }
    }

    #[test]
    fn agm_step_counts() {
        for i in 0..=30_000 {
            let b = libm::pow(10.0, -0.01 * i as f64);
            assert!(agm_steps_f64(1.0, b) <= 13, "b = {b:e}");
        }
        for i in 0..=3_700 {
            let b = libm::powf(10.0, -0.01 * i as f32);
            assert!(agm_steps_f32(1.0, b) <= 9, "b = {b:e}");
        }
        // The largest ratio there is.
        assert!(agm_steps_f64(f64::MAX, 5e-324) <= 14);
        assert!(agm_steps_f32(f32::MAX, 1e-45) <= 11);
        assert!(agm_steps_f64(1.0, libm::scalbn(1.0, -1021)) <= 13);
    }

    /// `K(0) = π/2` (DLMF eq. 19.6.1).
    #[test]
    fn ellipk_at_zero() {
        use core::f32::consts::FRAC_PI_2 as HALF_PI_F32;
        use core::f64::consts::FRAC_PI_2;
        assert_eq!(ellipk_f64(0.0).to_bits(), FRAC_PI_2.to_bits());
        assert_eq!(ellipk_f64(-0.0).to_bits(), FRAC_PI_2.to_bits());
        assert_eq!(ellipk_kp_f64(1.0).to_bits(), FRAC_PI_2.to_bits());
        assert_eq!(ellipk_f32(0.0).to_bits(), HALF_PI_F32.to_bits());
        assert_eq!(ellipk_f32(-0.0).to_bits(), HALF_PI_F32.to_bits());
        assert_eq!(ellipk_kp_f32(1.0).to_bits(), HALF_PI_F32.to_bits());
    }

    /// `K(1/√2) = √2·R_F(0, 1, 2)` (DLMF eqs. 19.25.1 and 19.20.2), with
    /// `R_F(0, 1, 2) = 1.31102 87771 46059 90523…`.
    #[test]
    fn ellipk_at_one_over_sqrt_two() {
        let want = core::f64::consts::SQRT_2 * 1.311_028_777_146_059_9;
        let k = core::f64::consts::FRAC_1_SQRT_2;
        assert!(ulps_f64(ellipk_f64(k), want) <= 2);
        assert!(ulps_f64(ellipk_kp_f64(k), want) <= 2);
        let k = core::f32::consts::FRAC_1_SQRT_2;
        assert!(ulps_f32(ellipk_f32(k), want as f32) <= 2);
        assert!(ulps_f32(ellipk_kp_f32(k), want as f32) <= 2);
    }

    /// The descending Landen transformation, DLMF eq. 19.8.12: `K(k) = (1 + k₁)·K(k₁)` with
    /// `k₁ = (1 - k')/(1 + k')`; the complementary modulus of `k₁` is `2·sqrt(k')/(1 + k')`.
    #[test]
    fn ellipk_landen_identity() {
        let check = |kp: f64| {
            let k1 = (1.0 - kp) / (1.0 + kp);
            let k1p = 2.0 * libm::sqrt(kp) / (1.0 + kp);
            let want = (1.0 + k1) * ellipk_kp_f64(k1p);
            let got = ellipk_kp_f64(kp);
            assert!(
                ulps_f64(got, want) <= 8,
                "k' = {kp:e}: {got} against {want}"
            );
        };
        for i in 0..10_000 {
            let k = i as f64 * 1e-4;
            check(libm::sqrt((1.0 - k) * (1.0 + k)));
        }
        for i in 0..=3_000 {
            check(libm::pow(10.0, -0.1 * i as f64));
        }
    }

    /// `K'(k)`, from `k` itself and from the modulus `k' = sqrt(1 - k²)`.
    #[test]
    fn ellipk_complement() {
        for i in 1..1_000 {
            let k = i as f64 * 1e-3;
            let kp = libm::sqrt((1.0 - k) * (1.0 + k));
            let (got, want) = (ellipk_kp_f64(k), ellipk_f64(kp));
            // Rounding `k'` changes the modulus `sqrt(1 - k'²)` by a relative `2^-53/k²` or so.
            let tol = 1e-15 * (1.0 + 0.1 / (k * k));
            assert!(
                (got / want - 1.0).abs() <= tol,
                "k = {k}: {got} against {want}"
            );
        }
    }

    /// `K - ln(4/k')` tends to 0 as `k'` does (DLMF eq. 19.12.1).
    #[test]
    fn ellipk_near_one() {
        for n in 4..=12 {
            let kp = libm::pow(10.0, -(n as f64));
            let l = libm::log(4.0 / kp);
            // The next term is `(k'²/4)·(ln(4/k') - 1)`.
            let next = 0.25 * kp * kp * (l - 1.0);
            let got = ellipk_kp_f64(kp) - l;
            assert!((got - next).abs() <= 2e-14, "k' = {kp:e}: {got:e}");
        }
    }

    /// `f32` against `f64`.
    #[test]
    fn ellipk_f32_matches_f64() {
        for i in 0..10_000 {
            let k = i as f32 * 1e-4;
            let want = ellipk_f64(k as f64) as f32;
            assert!(ulps_f32(ellipk_f32(k), want) <= 4, "k = {k}");
            let kp = libm::powf(10.0, -37e-4 * i as f32);
            let want = ellipk_kp_f64(kp as f64) as f32;
            assert!(ulps_f32(ellipk_kp_f32(kp), want) <= 4, "k' = {kp:e}");
        }
    }

    #[test]
    fn agm_and_ellipk_edge_cases() {
        for z in [0.0, -0.0] {
            assert_eq!(agm_f64(1.0, z).to_bits(), 0);
            assert_eq!(agm_f64(z, f64::NAN).to_bits(), 0);
            assert_eq!(ellipk_kp_f64(z), f64::INFINITY);
        }
        assert_eq!(ellipk_f64(1.0), f64::INFINITY);
        assert_eq!(ellipk_f64(-1.0), f64::INFINITY);
        for k in [1.5, -1.5, f64::NAN] {
            assert!(ellipk_f64(k).is_nan());
        }
        assert!(ellipk_kp_f64(-0.5).is_nan());
        assert!(ellipk_kp_f64(f64::NAN).is_nan());
        assert_eq!(agm_f64(f64::INFINITY, 1.0), f64::INFINITY);

        for z in [0.0, -0.0] {
            assert_eq!(agm_f32(1.0, z).to_bits(), 0);
            assert_eq!(ellipk_kp_f32(z), f32::INFINITY);
        }
        assert_eq!(ellipk_f32(1.0), f32::INFINITY);
        assert_eq!(ellipk_f32(-1.0), f32::INFINITY);
        for k in [1.5, -1.5, f32::NAN] {
            assert!(ellipk_f32(k).is_nan());
        }
        assert!(ellipk_kp_f32(-0.5).is_nan());
        assert!(ellipk_kp_f32(f32::NAN).is_nan());
    }
}
