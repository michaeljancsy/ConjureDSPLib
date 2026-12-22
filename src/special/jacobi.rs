//! The Jacobi elliptic functions `sn`, `cn` and `dn` by the descending arithmetic-geometric mean.
//! See [`jacobi_f64`].

/// The Jacobi elliptic functions of one argument and modulus, in `f64`, from [`jacobi_f64`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SnCnDnF64 {
    /// `sn(u, k)`.
    pub sn: f64,
    /// `cn(u, k)`.
    pub cn: f64,
    /// `dn(u, k)`.
    pub dn: f64,
}

/// The Jacobi elliptic functions of one argument and modulus, in `f32`, from [`jacobi_f32`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SnCnDnF32 {
    /// `sn(u, k)`.
    pub sn: f32,
    /// `cn(u, k)`.
    pub cn: f32,
    /// `dn(u, k)`.
    pub dn: f32,
}

/// The first loop of [`jacobi_f64`]: writes `a_0`, …, `a_N` and `c_0`, …, `c_N` to the start of
/// `a` and `c`, and returns `(2^N, N)`, `N <= 16`.
#[allow(clippy::neg_cmp_op_on_partial_ord)]
fn scale_f64(k: f64, kp: f64, a: &mut [f64; 17], c: &mut [f64; 17]) -> (f64, usize) {
    a[0] = 1.0;
    c[0] = k;
    // `a_n`, `c_n` and `b_n` of the current step.
    let mut an = 1.0;
    let mut cn = k;
    let mut b = kp;
    let mut two_n = 1.0;
    let mut n: usize = 0;
    // The test is written as `!(cn <= …)`, not `cn > …`, so that a NaN keeps the loop going to the
    // cap.
    while n < 16 && !(cn <= 0.5 * f64::EPSILON * an) {
        let next = 0.5 * (an + b);
        cn = 0.5 * (an - b);
        b = libm::sqrt(an * b);
        an = next;
        two_n *= 2.0;
        n += 1;
        a[n] = an;
        c[n] = cn;
    }
    (two_n, n)
}

/// The first loop of [`jacobi_f32`]: the same as [`scale_f64`] in `f32`.
#[allow(clippy::neg_cmp_op_on_partial_ord)]
fn scale_f32(k: f32, kp: f32, a: &mut [f32; 17], c: &mut [f32; 17]) -> (f32, usize) {
    a[0] = 1.0;
    c[0] = k;
    // `a_n`, `c_n` and `b_n` of the current step.
    let mut an = 1.0;
    let mut cn = k;
    let mut b = kp;
    let mut two_n = 1.0;
    let mut n: usize = 0;
    // The test is written as `!(cn <= …)`, not `cn > …`, so that a NaN keeps the loop going to the
    // cap.
    while n < 16 && !(cn <= 0.5 * f32::EPSILON * an) {
        let next = 0.5 * (an + b);
        cn = 0.5 * (an - b);
        b = libm::sqrtf(an * b);
        an = next;
        two_n *= 2.0;
        n += 1;
        a[n] = an;
        c[n] = cn;
    }
    (two_n, n)
}

/// The second loop of [`jacobi_f64`]: `φ_0` from `phi = φ_n`, for `n <= 16`.
fn amplitude_f64(phi: f64, n: usize, a: &[f64; 17], c: &[f64; 17]) -> f64 {
    let mut phi = phi;
    let mut n = n;
    while n > 0 {
        phi = 0.5 * (phi + libm::asin((c[n] / a[n]) * libm::sin(phi)));
        n -= 1;
    }
    phi
}

/// The second loop of [`jacobi_f32`]: the same as [`amplitude_f64`] in `f32`.
fn amplitude_f32(phi: f32, n: usize, a: &[f32; 17], c: &[f32; 17]) -> f32 {
    let mut phi = phi;
    let mut n = n;
    while n > 0 {
        phi = 0.5 * (phi + libm::asinf((c[n] / a[n]) * libm::sinf(phi)));
        n -= 1;
    }
    phi
}

/// The Jacobi elliptic functions `sn(u, k)`, `cn(u, k)` and `dn(u, k)` in `f64`, for real `u` and
/// modulus `k`, given also the complementary modulus `kp`, `k' = √(1 - k²)` (forming `k'` from a
/// rounded `k` near 1 loses accuracy; worked out outside Lean, not proved). At `k = 0` they are
/// `sin u`, `cos u` and 1; as functions of `u`, `sn` and `cn` have the period `4K(k)`, with `K`
/// from [`ellipk_kp_f64`](super::ellipk_kp_f64) (standard results, not proved in Lean).
///
/// **The method** is the descending arithmetic-geometric mean: *NIST Digital Library of
/// Mathematical Functions* (DLMF), §22.20(ii), <https://dlmf.nist.gov/22.20>, eqs. 22.20.1 and
/// 22.20.3 to 22.20.5; M. Abramowitz and I. A. Stegun (eds.), *Handbook of Mathematical
/// Functions*, 1964, §16.4. That it computes the Jacobi functions is a standard result, not proved
/// in Lean.
///
/// ```text
/// a_0 = 1,  b_0 = k',  c_0 = k
/// a_{n+1} = (a_n + b_n)/2,  b_{n+1} = √(a_n·b_n),  c_{n+1} = (a_n - b_n)/2
/// φ_N = 2^N·a_N·u
/// φ_{n-1} = (φ_n + asin((c_n/a_n)·sin φ_n))/2,   n = N, …, 1
/// sn = sin φ_0,  cn = cos φ_0,  dn = √(k'² + (k·cn)²)
/// ```
///
/// The code computes, each operation rounded in `f64`, in this order (`special.jacobi_f64_eq`):
///
/// 1. `an = 1.0`, `cn = k`, `b = kp`, `two_n = 1.0`, `n = 0`; while `n < 16` and not
///    `cn <= 0.5 * f64::EPSILON * an`: `(an, cn, b)` becomes
///    `(0.5 * (an + b), 0.5 * (an - b), sqrt(an * b))`, `two_n = two_n * 2.0`, `n = n + 1`, and
///    `an`, `cn` are kept as `a[n]`, `c[n]`;
/// 2. `phi = (two_n * a[n]) * u`; while `n > 0`:
///    `phi = 0.5 * (phi + asin((c[n] / a[n]) * sin(phi)))`, `n = n - 1`;
/// 3. `sn = sin(phi)`, `cn = cos(phi)`, `kc = k * cn`, `dn = sqrt(kp * kp + kc * kc)`.
///
/// `sqrt`, `sin`, `cos` and `asin` are `libm`'s. The number of steps `N` and the numbers `a_n`,
/// `c_n` depend only on `k` and `kp` (`special.jacobi_f64_eq`, with `special.jacobiSteps_f64`).
/// For `kp = 10^(-0.001·i)`, `i` from 0 to 300000, `N` is at most 14, and in `f32`, for
/// `kp = 10^(-0.0001·i)`, `i` from 0 to 370000, at most 10 (measured, not proved).
///
/// **Why `dn` comes from `cn`.** In exact arithmetic, `1 - k²·s² = k'² + (k·c)²` when
/// `s² + c² = 1` and `k² + k'² = 1` (`special.jacobi_dn_sq_real`), so the formula follows from
/// `k²·sn² + dn² = 1` (DLMF eq. 22.6.1; a standard result, not proved in Lean). It adds two
/// numbers that are at least 0, where `1 - k²·sn²` cancels: at `u = K(k)` with `kp = 1e-8` and
/// `k = 1.0` (`√(1 - k'²)` rounded), where `dn = k'`, that form gives 0 (measured, not proved).
///
/// **Intended arguments:** `0 <= k <= 1`, `0 < kp <= 1` with `kp = √(1 - k²)`, and `|u| <= 4K(k)`.
/// **`kp = 0.0` gives wrong values:** `jacobi_f64(1.0, 1.0, 0.0)` returns `sn = 0.8414…`, which is
/// `sin 1`, where `sn(1, 1) = tanh 1 = 0.7615…` (measured, not proved). For `k = 1` pass a tiny
/// `kp` instead, such as `1e-300` (`1e-30` in `f32`). Nothing is checked at run time: when
/// `k² + k'² = 1` does not hold, the results mean nothing (a property of the code, not proved).
///
/// Proved in Lean (`proofs/ConjureDSPLib/Special/`), under the assumptions in `proofs/README.md`:
///
/// - **Never panics**, for any arguments, NaN and infinities included, if `libm`'s functions never
///   do, and takes at most 16 steps (`special.jacobi_f64_eq`, `special.jacobiSteps_f64_le`).
/// - **Small `k`.** For `k <= 2^-53` (`2^-24` in `f32`), a negative `k` included, and any `kp`, no
///   step is taken and `sn` and `cn` are exactly `libm`'s `sin(u)` and `cos(u)`
///   (`special.jacobi_f64_of_le`; `special.jacobi_f64_zero` for `k = 0`). For `k = 0`, `kp = 1`,
///   `dn` is exactly 1, if `libm`'s `sqrt(1.0)` is `1.0` (a property of libm's code, not proved)
///   and its `cos(u)` is finite (`special.jacobi_f64_zero_one`).
/// - **Negating `u`.** If `libm`'s `sin` and `asin` are odd and give `+0.0` at `+0.0`, and its
///   `cos` is even (properties of libm's code, not proved), then `jacobi_f64(-u, k, kp)` has the
///   same `cn` and `dn` as `jacobi_f64(u, k, kp)`, bit for bit, and `sn` negated, unless both
///   values of `sn` are zeros (`special.jacobi_f64_neg`,
///   `special.jacobi_f64_neg_of_sn_ne_zero`; a NaN is only known to stay NaN). Two zeros can have
///   the same sign: for some `kp`, `sn` is `+0.0` at `u = 0.0` and at `u = -0.0` (measured, not
///   proved).
///
/// **Accuracy** (measured, not proved), against mpmath with 260-bit precision, for 14 values of
/// `kp` from `1e-20` to 1, `k = √(1 - kp²)` rounded, and `u = 4K·i/1200`, `|i| <= 1200`. The
/// largest absolute error of `sn` is `4.3e-14` (`3.0e-16` for `|u| <= K`). Those of `cn` and `dn`
/// are `2.4e-13` for `kp >= 1e-8` and `5.0e-9` over all of them. In `f32` they are `1.5e-5`
/// (`1.5e-7`) for `sn`, and for `cn` and `dn` `4.4e-6` for `kp >= 1e-4` and `1.9e-4` over all. Near
/// `u = K` with `k` close to 1, `cn` and `dn` are small and lose relative accuracy: the relative
/// error of `dn` reaches `2.2e-8` at `kp = 1e-8`, and at `kp = 1e-20` `dn` has no correct digits
/// there. For larger `|u|` the errors grow, since `φ_N` does (expected, not measured).
pub fn jacobi_f64(u: f64, k: f64, kp: f64) -> SnCnDnF64 {
    let mut a = [0.0; 17];
    let mut c = [0.0; 17];
    let (two_n, n) = scale_f64(k, kp, &mut a, &mut c);
    let phi = amplitude_f64((two_n * a[n]) * u, n, &a, &c);
    let sn = libm::sin(phi);
    let cn = libm::cos(phi);
    let kc = k * cn;
    let dn = libm::sqrt(kp * kp + kc * kc);
    SnCnDnF64 { sn, cn, dn }
}

/// The Jacobi elliptic functions `sn(u, k)`, `cn(u, k)` and `dn(u, k)` in `f32`: the same as
/// [`jacobi_f64`] in `f32`, with `f32::EPSILON` (`special.jacobi_f32_eq`, and the other `_f32`
/// theorems). Meant for `0 <= k <= 1`, `0 < kp <= 1` with `kp = √(1 - k²)`, and `|u| <= 4K(k)`;
/// `kp = 0.0` gives wrong values.
pub fn jacobi_f32(u: f32, k: f32, kp: f32) -> SnCnDnF32 {
    let mut a = [0.0; 17];
    let mut c = [0.0; 17];
    let (two_n, n) = scale_f32(k, kp, &mut a, &mut c);
    let phi = amplitude_f32((two_n * a[n]) * u, n, &a, &c);
    let sn = libm::sinf(phi);
    let cn = libm::cosf(phi);
    let kc = k * cn;
    let dn = libm::sqrtf(kp * kp + kc * kc);
    SnCnDnF32 { sn, cn, dn }
}

#[cfg(test)]
mod tests {
    use super::super::{ellipk_kp_f32, ellipk_kp_f64};
    use super::*;
    use core::f32::consts::FRAC_1_SQRT_2 as HALF_SQRT_F32;
    use core::f64::consts::FRAC_1_SQRT_2;

    /// `k` from `k'`.
    fn modulus(kp: f64) -> f64 {
        libm::sqrt((1.0 - kp) * (1.0 + kp))
    }

    /// `jacobi_f64` from `u` and `k'`.
    fn at(u: f64, kp: f64) -> SnCnDnF64 {
        jacobi_f64(u, modulus(kp), kp)
    }

    fn near(got: f64, want: f64, tol: f64, what: &str) {
        assert!(
            (got - want).abs() <= tol,
            "{what}: {got:e} against {want:e}"
        );
    }

    /// A small deterministic generator (xorshift64).
    struct Rng(u64);

    impl Rng {
        /// A uniform `f64` in `[0, 1)`.
        fn unit(&mut self) -> f64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            (x >> 11) as f64 / (1u64 << 53) as f64
        }
    }

    /// DLMF Table 22.5.1 (<https://dlmf.nist.gov/22.5>): `sn K = 1`, `cn K = 0`, `dn K = k'`.
    #[test]
    fn at_the_quarter_period() {
        for kp in [1e-8, 0.01, 0.3, FRAC_1_SQRT_2, 0.99, 1.0] {
            let r = at(ellipk_kp_f64(kp), kp);
            near(r.sn, 1.0, 2e-16, "sn");
            near(r.cn, 0.0, 1e-15, "cn");
            near(r.dn / kp, 1.0, 2e-13, "dn / k'");
        }
        for kp in [1e-3, 0.01, 0.3, HALF_SQRT_F32, 0.99, 1.0] {
            let k = libm::sqrtf((1.0 - kp) * (1.0 + kp));
            let r = jacobi_f32(ellipk_kp_f32(kp), k, kp);
            near(r.sn as f64, 1.0, 1.2e-7, "sn");
            near(r.cn as f64, 0.0, 5e-7, "cn");
            near((r.dn / kp) as f64, 1.0, 1e-4, "dn / k'");
        }
    }

    /// `sqrt(1 - k²·sn²)` cancels where the code's formula for `dn` does not.
    #[test]
    fn the_other_formula_for_dn_cancels() {
        let kp = 1e-8;
        let k = 1.0; // the `f64` nearest to `√(1 - 1e-16)`
        let r = jacobi_f64(ellipk_kp_f64(kp), k, kp);
        assert_eq!(1.0 - (k * k) * (r.sn * r.sn), 0.0);
        near(r.dn / kp, 1.0, 1e-13, "dn / k'");
    }

    /// DLMF Table 22.5.2: `sn(K/2) = 1/√(1 + k')`, `cn(K/2) = √(k'/(1 + k'))`, `dn(K/2) = √k'`.
    #[test]
    fn at_half_the_quarter_period() {
        for kp in [1e-8, 1e-4, 0.01, 0.3, FRAC_1_SQRT_2, 0.99, 1.0] {
            let r = at(0.5 * ellipk_kp_f64(kp), kp);
            near(r.sn, 1.0 / libm::sqrt(1.0 + kp), 1e-15, "sn");
            near(r.cn, libm::sqrt(kp / (1.0 + kp)), 1e-12, "cn");
            near(r.dn, libm::sqrt(kp), 1e-12, "dn");
        }
    }

    /// `k = 0` (Abramowitz and Stegun, eqs. 16.6.1 to 16.6.3), and a negative `k`.
    #[test]
    fn modulus_zero_is_sine_and_cosine() {
        let mut rng = Rng(0x1234_5678_9abc_def1);
        for _ in 0..2_000 {
            let u = 40.0 * rng.unit() - 20.0;
            let r = jacobi_f64(u, 0.0, 1.0);
            assert_eq!(r.sn.to_bits(), libm::sin(u).to_bits());
            assert_eq!(r.cn.to_bits(), libm::cos(u).to_bits());
            assert_eq!(r.dn, 1.0);
            let r = jacobi_f64(u, -0.5, 0.75);
            assert_eq!(r.sn.to_bits(), libm::sin(u).to_bits());
            assert_eq!(r.cn.to_bits(), libm::cos(u).to_bits());
            let u = u as f32;
            let r = jacobi_f32(u, 0.0, 1.0);
            assert_eq!(r.sn.to_bits(), libm::sinf(u).to_bits());
            assert_eq!(r.cn.to_bits(), libm::cosf(u).to_bits());
            assert_eq!(r.dn, 1.0);
        }
    }

    /// The limit `k → 1` (DLMF Table 22.5.4): `sn → tanh u`, `cn` and `dn → sech u`.
    #[test]
    fn near_modulus_one() {
        for kp in [1e-20, 1e-300] {
            for i in -500..=500 {
                let u = 0.01 * i as f64;
                let r = at(u, kp);
                near(r.sn, libm::tanh(u), 1e-15, "sn");
                near(r.cn, 1.0 / libm::cosh(u), 1e-13, "cn");
                near(r.dn, 1.0 / libm::cosh(u), 1e-13, "dn");
            }
        }
        for i in -500..=500 {
            let u = 0.01 * i as f32;
            let r = jacobi_f32(u, 1.0, 1e-30);
            near(r.sn as f64, libm::tanhf(u) as f64, 5e-7, "sn");
            near(r.cn as f64, 1.0 / libm::coshf(u) as f64, 1e-5, "cn");
            near(r.dn as f64, 1.0 / libm::coshf(u) as f64, 1e-5, "dn");
        }
        // With `k' = 0` itself the method does not converge.
        let r = jacobi_f64(1.0, 1.0, 0.0);
        near(r.sn, libm::sin(1.0), 1e-15, "sn");
        assert!((r.sn - libm::tanh(1.0)).abs() > 0.07);
    }

    /// `sn² + cn² = 1` and `k²·sn² + dn² = 1` (DLMF eq. 22.6.1), the shifts `sn(u + 2K) = -sn u`
    /// and `sn(u + K) = cn u/dn u` (DLMF Table 22.4.3), and the addition theorem for `sn` (DLMF
    /// eq. 22.8.1).
    #[test]
    fn identities() {
        let mut rng = Rng(0x0fed_cba9_8765_4321);
        for _ in 0..20_000 {
            let kp = 0.05 + 0.95 * rng.unit();
            let k = modulus(kp);
            let quarter = ellipk_kp_f64(kp);
            let u = quarter * (2.0 * rng.unit() - 1.0);
            let v = quarter * (2.0 * rng.unit() - 1.0);
            let (p, q) = (at(u, kp), at(v, kp));
            let tol = 2e-13;
            near(p.sn * p.sn + p.cn * p.cn, 1.0, tol, "sn² + cn²");
            near(k * k * p.sn * p.sn + p.dn * p.dn, 1.0, tol, "k²·sn² + dn²");
            near(at(u + 2.0 * quarter, kp).sn, -p.sn, tol, "sn(u + 2K)");
            near(at(u + quarter, kp).sn, p.cn / p.dn, tol, "sn(u + K)");
            let sum = (p.sn * q.cn * q.dn + q.sn * p.cn * p.dn)
                / (1.0 - k * k * p.sn * p.sn * q.sn * q.sn);
            near(at(u + v, kp).sn, sum, tol, "sn(u + v)");
        }
    }

    #[test]
    fn negating_the_argument() {
        let mut rng = Rng(0x2468_ace0_1357_9bdf);
        for _ in 0..20_000 {
            let kp = libm::pow(10.0, -20.0 * rng.unit());
            let u = 4.0 * ellipk_kp_f64(kp) * rng.unit();
            let (p, q) = (at(u, kp), at(-u, kp));
            assert_eq!((-p.sn).to_bits(), q.sn.to_bits(), "u = {u}, k' = {kp}");
            assert_eq!(p.cn.to_bits(), q.cn.to_bits());
            assert_eq!(p.dn.to_bits(), q.dn.to_bits());
            let (u, kp) = (u as f32, kp as f32);
            let k = libm::sqrtf((1.0 - kp) * (1.0 + kp));
            let (p, q) = (jacobi_f32(u, k, kp), jacobi_f32(-u, k, kp));
            assert_eq!((-p.sn).to_bits(), q.sn.to_bits(), "u = {u}, k' = {kp}");
            assert_eq!(p.cn.to_bits(), q.cn.to_bits());
            assert_eq!(p.dn.to_bits(), q.dn.to_bits());
        }
        // At `u = ±0`, `sn` is a zero, for some `k'` of the same sign for both.
        let mut same = 0;
        for i in 1..1_000 {
            let kp = i as f64 * 1e-3;
            let (p, q) = (at(0.0, kp), at(-0.0, kp));
            assert!(p.sn == 0.0 && q.sn == 0.0 && p.cn == 1.0 && q.cn == 1.0);
            same += (p.sn.to_bits() == q.sn.to_bits()) as u32;
        }
        assert!(same > 0);
    }

    #[test]
    fn step_counts() {
        let (mut a, mut c) = ([0.0; 17], [0.0; 17]);
        for i in 0..=30_000 {
            let kp = libm::pow(10.0, -0.01 * i as f64);
            let (two_n, n) = scale_f64(modulus(kp), kp, &mut a, &mut c);
            assert!(n <= 14, "k' = {kp:e}");
            assert_eq!(two_n, (1u32 << n) as f64);
        }
        let (mut a, mut c) = ([0.0; 17], [0.0; 17]);
        for i in 0..=3_700 {
            let kp = libm::powf(10.0, -0.01 * i as f32);
            let k = libm::sqrtf((1.0 - kp) * (1.0 + kp));
            assert!(scale_f32(k, kp, &mut a, &mut c).1 <= 10, "k' = {kp:e}");
        }
    }

    /// `f32` against `f64` on one real period.
    #[test]
    fn f32_matches_f64() {
        let mut rng = Rng(0x1357_9bdf_2468_ace0);
        for _ in 0..20_000 {
            let kp = (0.01 + 0.99 * rng.unit()) as f32;
            let k = libm::sqrtf((1.0 - kp) * (1.0 + kp));
            let u = (ellipk_kp_f64(kp as f64) * (8.0 * rng.unit() - 4.0)) as f32;
            let (p, q) = (jacobi_f32(u, k, kp), at(u as f64, kp as f64));
            near(p.sn as f64, q.sn, 5e-6, "sn");
            near(p.cn as f64, q.cn, 5e-6, "cn");
            near(p.dn as f64, q.dn, 5e-6, "dn");
        }
    }

    #[test]
    fn edge_cases_do_not_panic() {
        let values = [
            0.0,
            -0.0,
            0.5,
            -0.5,
            1.0,
            1.5,
            -1.5,
            1e-300,
            1e300,
            f64::MAX,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ];
        for u in values {
            for k in values {
                for kp in values {
                    let _ = jacobi_f64(u, k, kp);
                    let _ = jacobi_f32(u as f32, k as f32, kp as f32);
                }
            }
        }
        assert!(jacobi_f64(f64::NAN, 0.6, 0.8).sn.is_nan());
        assert!(jacobi_f64(1.0, f64::NAN, 0.8).dn.is_nan());
        assert!(jacobi_f64(1.0, 0.6, f64::NAN).sn.is_nan());
        assert!(jacobi_f64(f64::INFINITY, 0.6, 0.8).cn.is_nan());
    }
}
