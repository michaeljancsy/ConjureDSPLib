//! The Jacobi elliptic functions `sn`, `cn` and `dn` by the descending Landen transformation. See
//! [`jacobi_f64`].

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

/// The first loop of [`jacobi_f64`]: writes `a_0`, …, `a_N` to the start of `a` and `b_0`, …,
/// `b_(N-1)` to the start of `b`, and returns `N <= 16`.
#[allow(clippy::neg_cmp_op_on_partial_ord)]
fn scale_f64(k: f64, kp: f64, a: &mut [f64; 17], b: &mut [f64; 17]) -> usize {
    a[0] = 1.0;
    // `a_n`, `b_n` and `c`: first `k`, then `(a_(n-1) - b_(n-1))/2`.
    let mut an = 1.0;
    let mut bn = kp;
    let mut c = k;
    let mut n: usize = 0;
    // The test is written as `!(c <= …)`, not `c > …`, so that a NaN keeps the loop going to the
    // cap.
    while n < 16 && !(c <= 0.5 * f64::EPSILON * an) {
        b[n] = bn;
        let next = 0.5 * (an + bn);
        c = 0.5 * (an - bn);
        bn = libm::sqrt(an * bn);
        an = next;
        n += 1;
        a[n] = an;
    }
    n
}

/// One step of the second loop of [`jacobi_f64`]: the values at step `n` from those at step
/// `n + 1`, with `a = a_n`, `b = b_n` and `next = a_(n+1)`.
fn landen_f64(v: SnCnDnF64, a: f64, b: f64, next: f64) -> SnCnDnF64 {
    let s2 = v.sn * v.sn;
    let c2 = next * (v.cn * v.cn);
    let den = next + 0.5 * (a - b) * s2;
    SnCnDnF64 {
        sn: a * v.sn / den,
        cn: next * (v.cn * v.dn) / den,
        dn: (c2 + b * s2) / (c2 + a * s2),
    }
}

/// The second loop of [`jacobi_f64`]: the values at step 0 from `v`, those at step `n <= 16`.
fn descend_f64(v: SnCnDnF64, n: usize, a: &[f64; 17], b: &[f64; 17]) -> SnCnDnF64 {
    let mut v = v;
    let mut n = n;
    while n > 0 {
        v = landen_f64(v, a[n - 1], b[n - 1], a[n]);
        n -= 1;
    }
    v
}

/// The first loop of [`jacobi_f32`]: writes `a_0`, …, `a_N` to the start of `a` and `b_0`, …,
/// `b_(N-1)` to the start of `b`, and returns `N <= 16`.
#[allow(clippy::neg_cmp_op_on_partial_ord)]
fn scale_f32(k: f32, kp: f32, a: &mut [f32; 17], b: &mut [f32; 17]) -> usize {
    a[0] = 1.0;
    // `a_n`, `b_n` and `c`: first `k`, then `(a_(n-1) - b_(n-1))/2`.
    let mut an = 1.0;
    let mut bn = kp;
    let mut c = k;
    let mut n: usize = 0;
    // The test is written as `!(c <= …)`, not `c > …`, so that a NaN keeps the loop going to the
    // cap.
    while n < 16 && !(c <= 0.5 * f32::EPSILON * an) {
        b[n] = bn;
        let next = 0.5 * (an + bn);
        c = 0.5 * (an - bn);
        bn = libm::sqrtf(an * bn);
        an = next;
        n += 1;
        a[n] = an;
    }
    n
}

/// One step of the second loop of [`jacobi_f32`]: the values at step `n` from those at step
/// `n + 1`, with `a = a_n`, `b = b_n` and `next = a_(n+1)`.
fn landen_f32(v: SnCnDnF32, a: f32, b: f32, next: f32) -> SnCnDnF32 {
    let s2 = v.sn * v.sn;
    let c2 = next * (v.cn * v.cn);
    let den = next + 0.5 * (a - b) * s2;
    SnCnDnF32 {
        sn: a * v.sn / den,
        cn: next * (v.cn * v.dn) / den,
        dn: (c2 + b * s2) / (c2 + a * s2),
    }
}

/// The second loop of [`jacobi_f32`]: the values at step 0 from `v`, those at step `n <= 16`.
fn descend_f32(v: SnCnDnF32, n: usize, a: &[f32; 17], b: &[f32; 17]) -> SnCnDnF32 {
    let mut v = v;
    let mut n = n;
    while n > 0 {
        v = landen_f32(v, a[n - 1], b[n - 1], a[n]);
        n -= 1;
    }
    v
}

/// The Jacobi elliptic functions `sn(u, k)`, `cn(u, k)` and `dn(u, k)` in `f64`, for real `u` and
/// modulus `k`, given also the complementary modulus `kp`, `k' = √(1 - k²)` (forming `k'` from a
/// rounded `k` near 1 loses accuracy; worked out outside Lean, not proved). At `k = 0` they are
/// `sin u`, `cos u` and 1, and at `k = 1` they are `tanh u`, `1/cosh u` and `1/cosh u`; for
/// `k < 1`, as functions of `u`, `sn` and `cn` have the period `4K(k)`, with `K` from
/// [`ellipk_kp_f64`](super::ellipk_kp_f64) (each a standard result, not proved in Lean).
///
/// **The method**, for `k' > 0`, takes steps of the arithmetic-geometric mean, starts from the sine
/// and the cosine, and undoes the steps by the descending Landen transformation:
///
/// ```text
/// a_0 = 1,  b_0 = k',  a_{n+1} = (a_n + b_n)/2,  b_{n+1} = √(a_n·b_n)
/// s_N = sin(a_N·u),  c_N = cos(a_N·u),  d_N = 1
/// for n = N - 1, …, 0, with A = a_{n+1}:
///   s_n = a_n·s_{n+1} / (A + ((a_n - b_n)/2)·s_{n+1}²)
///   c_n = A·c_{n+1}·d_{n+1} / (A + ((a_n - b_n)/2)·s_{n+1}²)
///   d_n = (A·c_{n+1}² + b_n·s_{n+1}²) / (A·c_{n+1}² + a_n·s_{n+1}²)
/// sn = s_0,  cn = c_0,  dn = d_0
/// ```
///
/// With `k_1 = (a_n - b_n)/(a_n + b_n)`, `s² + c² = 1` and `d² = 1 - k_1²·s²` the step is *NIST
/// Digital Library of Mathematical Functions* (DLMF), §22.7(i), <https://dlmf.nist.gov/22.7>, eqs.
/// 22.7.1 to 22.7.4. It is also the recursion of R. Bulirsch, "Numerical calculation of elliptic
/// integrals and elliptic functions", *Numerische Mathematik* 7 (1965), 78-90,
/// <https://doi.org/10.1007/BF01397975>, which carries `c_n/s_n` in place of `s_n` and `c_n`. That
/// the values tend to the Jacobi functions as `N` grows is a standard result, not proved in Lean.
/// No step subtracts except in `a_n - b_n`, so `cn` and `dn` keep their accuracy for `k` near 1
/// (see the figures below).
///
/// When `kp == 0.0`, the code returns `sn = tanh(u)` and `cn = dn = 1.0 / cosh(u)`, whatever `k`
/// is. Otherwise it computes, each operation rounded in `f64`, in this order
/// (`special.jacobi_f64_eq`, both cases):
///
/// 1. `a[0] = 1.0`, `b[0] = kp`, `c = k`, `n = 0`; while `n < 16` and not
///    `c <= 0.5 * f64::EPSILON * a[n]`: `a[n + 1] = 0.5 * (a[n] + b[n])`,
///    `c = 0.5 * (a[n] - b[n])`, `b[n + 1] = sqrt(a[n] * b[n])`, `n = n + 1`;
/// 2. `phi = a[n] * u`, `sn = sin(phi)`, `cn = cos(phi)`, `dn = 1.0`;
/// 3. while `n > 0`: `s2 = sn * sn`, `c2 = a[n] * (cn * cn)`,
///    `den = a[n] + 0.5 * (a[n - 1] - b[n - 1]) * s2`, and from the old `sn`, `cn` and `dn` the new
///    `sn = a[n - 1] * sn / den`, `cn = a[n] * (cn * dn) / den` and
///    `dn = (c2 + b[n - 1] * s2) / (c2 + a[n - 1] * s2)`; `n = n - 1`.
///
/// `sqrt`, `sin`, `cos`, `tanh` and `cosh` are `libm`'s. `k` is used only to decide whether the
/// first step is needed; a NaN `k` takes it, like any `k > 2^-53`, so it does not make the results
/// NaN (a property of the code, not proved). The number of steps `N` and the numbers `a_n`, `b_n`
/// depend only on `k` and `kp` (`special.jacobi_f64_eq`, with `special.jacobiSteps_f64`). Over
/// `kp = 10^(-0.01·i)`, `i` from 0 to 30000, the largest `N` is 14, and in `f32`, `i` from 0 to
/// 3700, it is 10 (measured, not proved).
///
/// **Intended arguments:** `0 <= k <= 1`, `0 <= kp <= 1` with `kp = √(1 - k²)`, and `|u| <= 4K(k)`
/// (any `u` for `k = 1`). Nothing is checked at run time: when `k² + k'² = 1` does not hold, the
/// results mean nothing (a property of the code, not proved).
///
/// Proved in Lean (`proofs/ConjureDSPLib/Special/`), under the assumptions in `proofs/README.md`:
///
/// - **Never panics**, for any arguments, NaN and infinities included, if `libm`'s functions never
///   do, and takes at most 16 steps (`special.jacobi_f64_eq`, `special.jacobiSteps_f64_le`).
/// - **Small `k`.** For `k <= 2^-53` (`2^-24` in `f32`), a negative `k` included, and `kp` not 0,
///   no step is taken, `sn` and `cn` are exactly `libm`'s `sin(u)` and `cos(u)`, and `dn` is
///   exactly 1 (`special.jacobi_f64_of_le`; `special.jacobi_f64_zero` for `k = 0`).
/// - **Negating `u`.** If `libm`'s `sin` and `tanh` are odd and its `cos` and `cosh` are even
///   (properties of libm's code, not proved), then `jacobi_f64(-u, k, kp)` has the same `cn` and
///   `dn` as `jacobi_f64(u, k, kp)` and `sn` negated, bit for bit (`special.jacobi_f64_neg`; a NaN
///   is only known to stay NaN).
/// - **One step in exact arithmetic**, for real `0 < b_n <= a_n`. If `s² + c² = 1` and
///   `(A·d)² = a_n·b_n·s² + A²·c²` at step `n + 1`, then at step `n` `s² + c² = 1` and
///   `(a_n·d)² = b_n²·s² + a_n²·c²` (`special.landen_real_sq`); at step 0 that is
///   `dn² = 1 - k²·sn²`. If at step `n + 1` the two relations above hold there for every `u` and
///   the derivatives of `s`, `c` and `d` by `u` are `A·c·d`, `-A·s·d` and
///   `-(((a_n - b_n)/2)²/A)·s·c`, then at step `n` they are `a_n·c·d`, `-a_n·s·d` and
///   `-((a_n² - b_n²)/a_n)·s·c` (`special.landen_real_hasDerivAt`); at step 0 these are the
///   differential equations of `sn`, `cn` and `dn`, DLMF Table 22.13.1.
///
/// **Accuracy** (measured, not proved), against 700-bit arithmetic, for `kp = 10^(-0.2·j)`, `j`
/// from 0 to 100, `k = √(1 - kp²)` rounded, and `u = 4K·i/600`, `i` from 0 to 600: the absolute
/// error of `sn`, `cn` and `dn` is at most `1e-15` for `|u| <= K` and `6e-14` in all, and the
/// relative error of `dn` is at most `7e-14`. In `f32`, with `kp` rounded: at most `7e-7` for
/// `|u| <= K` and `3e-5` in all, and `4e-5` for the relative error of `dn`. For larger `|u|` the
/// errors grow, since the rounding error of `a_N·u` does (expected, not measured).
pub fn jacobi_f64(u: f64, k: f64, kp: f64) -> SnCnDnF64 {
    if kp == 0.0 {
        let sech = 1.0 / libm::cosh(u);
        return SnCnDnF64 {
            sn: libm::tanh(u),
            cn: sech,
            dn: sech,
        };
    }
    let mut a = [0.0; 17];
    let mut b = [0.0; 17];
    let n = scale_f64(k, kp, &mut a, &mut b);
    let phi = a[n] * u;
    let v = SnCnDnF64 {
        sn: libm::sin(phi),
        cn: libm::cos(phi),
        dn: 1.0,
    };
    descend_f64(v, n, &a, &b)
}

/// The Jacobi elliptic functions `sn(u, k)`, `cn(u, k)` and `dn(u, k)` in `f32`: the same as
/// [`jacobi_f64`] in `f32`, with `f32::EPSILON` (`special.jacobi_f32_eq`, and the other `_f32`
/// theorems). Meant for `0 <= k <= 1`, `0 <= kp <= 1` with `kp = √(1 - k²)`, and `|u| <= 4K(k)`.
pub fn jacobi_f32(u: f32, k: f32, kp: f32) -> SnCnDnF32 {
    if kp == 0.0 {
        let sech = 1.0 / libm::coshf(u);
        return SnCnDnF32 {
            sn: libm::tanhf(u),
            cn: sech,
            dn: sech,
        };
    }
    let mut a = [0.0; 17];
    let mut b = [0.0; 17];
    let n = scale_f32(k, kp, &mut a, &mut b);
    let phi = a[n] * u;
    let v = SnCnDnF32 {
        sn: libm::sinf(phi),
        cn: libm::cosf(phi),
        dn: 1.0,
    };
    descend_f32(v, n, &a, &b)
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

    /// `u` so small that its square underflows.
    #[test]
    fn tiny_arguments() {
        for kp in [1e-300, 1e-8, 0.3, 1.0] {
            for u in [1e-200, 1e-300] {
                let r = at(u, kp);
                near(r.sn / u, 1.0, 1e-15, "sn / u");
                assert_eq!((r.cn, r.dn), (1.0, 1.0));
            }
        }
        let r = jacobi_f32(1e-30, 1.0, 1e-20);
        near(r.sn as f64 / 1e-30, 1.0, 1e-6, "sn / u");
        assert_eq!((r.cn, r.dn), (1.0, 1.0));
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
                near(r.cn, 1.0 / libm::cosh(u), 2e-15, "cn");
                near(r.dn, 1.0 / libm::cosh(u), 2e-15, "dn");
            }
        }
        for i in -500..=500 {
            let u = 0.01 * i as f32;
            let r = jacobi_f32(u, 1.0, 1e-30);
            near(r.sn as f64, libm::tanhf(u) as f64, 5e-7, "sn");
            near(r.cn as f64, 1.0 / libm::coshf(u) as f64, 1e-6, "cn");
            near(r.dn as f64, 1.0 / libm::coshf(u) as f64, 1e-6, "dn");
        }
    }

    /// `k = 1`, `k' = ±0`: the closed form, up to `u` where `cosh` overflows.
    #[test]
    fn modulus_one_is_tanh_and_sech() {
        let r = jacobi_f64(1.0, 1.0, 0.0);
        near(r.sn, 0.761_594_155_955_764_9, 2e-16, "tanh 1");
        near(r.cn, 0.648_054_273_663_885_4, 2e-16, "sech 1");
        for kp in [0.0, -0.0] {
            for i in -4_000..=4_000 {
                let u = 0.25 * i as f64;
                let r = jacobi_f64(u, 1.0, kp);
                assert_eq!(r.sn.to_bits(), libm::tanh(u).to_bits());
                assert_eq!(r.cn, 1.0 / libm::cosh(u));
                assert_eq!(r.dn, r.cn);
                let u = u as f32;
                let r = jacobi_f32(u, 1.0, kp as f32);
                assert_eq!(r.sn.to_bits(), libm::tanhf(u).to_bits());
                assert_eq!(r.cn, 1.0 / libm::coshf(u));
                assert_eq!(r.dn, r.cn);
            }
        }
        for u in [1000.0, f64::MAX, f64::INFINITY] {
            for (u, sn) in [(u, 1.0), (-u, -1.0)] {
                let want = SnCnDnF64 {
                    sn,
                    cn: 0.0,
                    dn: 0.0,
                };
                assert_eq!(jacobi_f64(u, 1.0, 0.0), want);
                let r = jacobi_f32(u as f32, 1.0, 0.0);
                assert_eq!((r.sn as f64, r.cn, r.dn), (sn, 0.0, 0.0));
            }
        }
        assert!(jacobi_f64(f64::NAN, 1.0, 0.0).sn.is_nan());
    }

    /// `sn² + cn² = 1` and `k²·sn² + dn² = 1` (DLMF eq. 22.6.1), the shifts by
    /// `K` and `2K` (DLMF Table 22.4.3), and the addition theorem for `sn` (DLMF eq. 22.8.1).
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
            let half = at(u + 2.0 * quarter, kp);
            near(half.cn, -p.cn, tol, "cn(u + 2K)");
            near(half.dn, p.dn, tol, "dn(u + 2K)");
            let next = at(u + quarter, kp);
            near(next.sn, p.cn / p.dn, tol, "sn(u + K)");
            near(next.cn, -kp * p.sn / p.dn, tol, "cn(u + K)");
            near(next.dn, kp / p.dn, tol, "dn(u + K)");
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
        for i in 0..1_000 {
            let kp = i as f64 * 1e-3;
            for u in [0.0, -0.0] {
                let r = at(u, kp);
                assert_eq!((r.sn.to_bits(), r.cn, r.dn), (u.to_bits(), 1.0, 1.0));
            }
        }
    }

    #[test]
    fn step_counts() {
        let (mut a, mut b) = ([0.0; 17], [0.0; 17]);
        let mut most = 0;
        for i in 0..=30_000 {
            let kp = libm::pow(10.0, -0.01 * i as f64);
            let n = scale_f64(modulus(kp), kp, &mut a, &mut b);
            most = most.max(n);
        }
        assert_eq!(most, 14);
        let (mut a, mut b) = ([0.0; 17], [0.0; 17]);
        let mut most = 0;
        for i in 0..=3_700 {
            let kp = libm::powf(10.0, -0.01 * i as f32);
            let k = libm::sqrtf((1.0 - kp) * (1.0 + kp));
            most = most.max(scale_f32(k, kp, &mut a, &mut b));
        }
        assert_eq!(most, 10);
    }

    /// `k'`, `u` and `sn`, `cn`, `dn` for `k = √(1 - k'²)` on each line, computed with mpmath in at
    /// least 260-bit arithmetic for these exact `k'` and `u`: part of the grid of the accuracy
    /// figures in the documentation of `jacobi_f64`, with the points of the largest errors.
    const REFERENCE_F64: &str = "
1.0 0.6283185307179586 5.87785252292473137e-01 8.09016994374947451e-01 1.00000000000000000e+00
1.0 1.5707963267948966 1.00000000000000000e+00 6.12323399573676604e-17 1.00000000000000000e+00
1.0 2.9321531433504737 2.07911690817759315e-01 -9.78147600733805689e-01 1.00000000000000000e+00
1.0 4.293509959906051 -9.13545457642600978e-01 -4.06736643075800097e-01 1.00000000000000000e+00
1.0 6.283185307179586 -2.44929359829470641e-16 1.00000000000000000e+00 1.00000000000000000e+00
0.01 2.3966357362027986 9.83588176794705449e-01 1.80428097783208868e-01 1.80695996192002578e-01
0.01 5.991589340506996 1.00000000000000000e+00 1.72995204914108723e-18 1.00000000000000002e-02
0.01 11.184300102279726 6.63414770135294485e-01 -7.48251857843556745e-01 7.48281267092834379e-01
0.01 16.37701086405246 -9.99719253760870452e-01 -2.36941693209180571e-02 2.57168722523240280e-02
0.01 23.966357362027985 -6.91980819656434909e-16 1.00000000000000000e+00 1.00000000000000000e+00
0.0015848931924611126 31.020806174583466 -3.03473915766190372e-01 9.52839746468174598e-01 9.52839867860952205e-01
0.000630957344480193 34.4346318932534 -5.25304460262905670e-01 8.50914345882061940e-01 8.50914410433558976e-01
0.0003981071705534969 0.7372067202240344 6.27454568313853378e-01 7.78653173564505474e-01 7.78653213631845031e-01
0.00015848931924611126 4.730188293539095 9.99844263882366802e-01 1.76478888688745353e-02 1.76486003005689174e-02
0.0001 4.238653902835064 9.99583812519498016e-01 2.88479071855305726e-02 2.88480803635695858e-02
0.0001 10.59663475708766 1.00000000000000000e+00 2.66397392799115473e-20 1.00000000000000005e-04
0.0001 19.780384879896967 8.88105132519985019e-01 -4.59640374196675583e-01 4.59640382776543288e-01
0.0001 28.96413500270627 -9.99999646584181279e-01 -8.40732723607994013e-04 8.46659025509679804e-04
0.0001 42.38653902835064 -1.06558957119646189e-15 1.00000000000000000e+00 1.00000000000000000e+00
1e-06 6.080721967635086 9.99989543659391855e-01 4.57302655591897752e-03 4.57302666525347037e-03
1e-06 15.201804919087715 1.00000000000000000e+00 -1.42600863189207625e-22 9.99999999999999955e-07
1e-06 28.376702515630402 9.65880104185884991e-01 -2.58989622065950831e-01 2.58989622067751890e-01
1e-06 41.55160011217309 -9.99999999585287624e-01 -2.87997350308269243e-05 2.88170910718797251e-05
1e-06 60.80721967635086 5.70403452756830558e-16 1.00000000000000000e+00 1.00000000000000000e+00
6.30957344480193e-07 62.544872271153174 -1.04037660710546848e-01 9.94573358357178750e-01 9.94573358357180970e-01
1e-08 7.922790042028903 9.99999737347254114e-01 7.24779568460517639e-04 7.24779568529504013e-04
1e-08 9.507348050434683 9.99999988957881558e-01 1.48607660401546500e-04 1.48607660738002894e-04
1e-08 19.806975105072258 1.00000000000000000e+00 -1.46301683055722708e-23 1.00000000000000002e-08
1e-08 36.973020196134875 9.89885476728531888e-01 -1.41868752591707670e-01 1.41868752591708003e-01
1e-08 54.1390652871975 -9.99999999999516165e-01 -9.83651928780331752e-07 9.83702758455656133e-07
1e-08 69.72055236985435 -9.99999988957881558e-01 1.48607660401546825e-04 1.48607660738003247e-04
1e-08 79.22790042028903 5.85206732222890770e-15 1.00000000000000000e+00 1.00000000000000000e+00
1e-10 9.764858116424138 9.99999993402460485e-01 1.14869835120752690e-04 1.14869835120796221e-04
1e-10 24.412145291060348 1.00000000000000000e+00 -6.06436719582374433e-26 1.00000000000000004e-10
1e-10 45.56933787664598 9.97027184347189177e-01 -7.70505916441656252e-02 7.70505916441656252e-02
1e-10 66.72653046223162 -9.99999999999999445e-01 -3.35880692276463133e-08 3.35882180896986776e-08
1e-10 97.64858116424139 2.42574687832949769e-15 1.00000000000000000e+00 1.00000000000000000e+00
1e-12 11.606926190819376 9.99999999834277342e-01 1.82056420287522375e-05 1.82056420287522646e-05
1e-12 29.017315477048438 1.00000000000000000e+00 7.92255901468769505e-28 9.99999999999999980e-13
1e-12 54.16565555715709 9.99128451882591362e-01 -4.17413061450690945e-02 4.17413061450690945e-02
1e-12 79.31399563726573 -1.00000000000000000e+00 -1.14688336305679979e-09 1.14688379902084030e-09
1e-12 116.06926190819375 -3.16902360587507799e-15 1.00000000000000000e+00 1.00000000000000000e+00
1e-14 13.448994265214612 9.99999999995837219e-01 2.88539981180842200e-06 2.88539981180842200e-06
1e-14 33.62248566303653 1.00000000000000000e+00 2.11552882746375261e-29 9.99999999999999999e-15
1e-14 62.76197323766819 9.99744675855840592e-01 -2.25960858977866108e-02 2.25960858977866108e-02
1e-14 91.90146081229985 -1.00000000000000000e+00 -3.91608997621518401e-11 3.91609010389355597e-11
1e-14 134.4899426521461 -8.46211530985500933e-15 1.00000000000000000e+00 1.00000000000000000e+00
1e-16 15.291062339609848 9.99999999999895417e-01 4.57305051927302770e-07 4.57305051927302770e-07
1e-16 38.22765584902462 1.00000000000000000e+00 -7.52577339832380196e-33 9.99999999999999979e-17
1e-16 71.35829091817929 9.99925217882389084e-01 -1.22294171102625745e-02 1.22294171102625745e-02
1e-16 104.48892598733397 -1.00000000000000000e+00 -1.33716808174022785e-12 1.33716808547947358e-12
1e-16 152.9106233960985 3.01030935932952081e-16 1.00000000000000000e+00 1.00000000000000000e+00
3.981071705534953e-17 19.052362411294826 9.99999999999999889e-01 1.06339382286492744e-08 1.06339382286492744e-08
3.981071705534953e-17 20.09632747492742 1.00000000000000000e+00 3.74374161287621171e-09 3.74374161287621253e-09
3.981071705534953e-17 136.49843206996155 -1.00000000000000000e+00 3.74374161287618854e-09 3.74374161287618937e-09
3.981071705534953e-17 137.54239713359416 -9.99999999999999889e-01 1.06339382286493968e-08 1.06339382286493968e-08
2.5118864315095718e-18 167.36775604460829 -2.72360736476954746e-01 9.62195213678456618e-01 9.62195213678456618e-01
1e-18 17.133130414005084 9.99999999999997335e-01 7.24779663677695474e-08 7.24779663677695474e-08
1e-18 42.832826035012715 1.00000000000000000e+00 -2.37821045539052600e-33 1.00000000000000007e-18
1e-18 79.9546085986904 9.99978098396682391e-01 -6.61836286063227554e-03 6.61836286063227554e-03
1e-18 117.07639116236808 -1.00000000000000000e+00 -4.56582577346872673e-14 4.56582577456381902e-14
1e-18 171.33130414005086 9.51284182156210379e-15 1.00000000000000000e+00 1.00000000000000000e+00
1e-20 18.97519848840032 9.99999999999999889e-01 1.14869835499703698e-08 1.14869835499703698e-08
1e-20 47.4379962210008 1.00000000000000000e+00 2.64309797073418777e-35 9.99999999999999945e-21
1e-20 88.5509262792015 9.99993585749178737e-01 -3.58168403129158729e-03 3.58168403129158729e-03
1e-20 129.6638563374022 -1.00000000000000000e+00 -1.55902352546274186e-15 1.55902352549481320e-15
1e-20 189.7519848840032 -1.05723918829367519e-14 1.00000000000000000e+00 1.00000000000000000e+00
0.3981071705534972 0.8509070208666332 7.01318064204053157e-01 7.12848492192471130e-01 7.65575256478349279e-01
0.01 1.158373939164686 8.20520300408645367e-01 5.71617386559669266e-01 5.71676273754337851e-01
0.0003981071705534969 1.5972812271520747 9.21258305346103101e-01 3.88951327071686776e-01 3.88951499988603278e-01
6.309573444801929e-05 0.3685717253901481 3.52741784067092517e-01 9.35720702866600401e-01 9.35720703131290429e-01
2.511886431509572e-12 0.5619256287970165 5.09404772421773314e-01 8.60527034923320313e-01 8.60527034923320313e-01
6.309573444801917e-15 33.17412261012507 1.00000000000000000e+00 6.55743416077086020e-15 9.10003625422416456e-15
6.309573444801917e-15 33.40134262800264 1.00000000000000000e+00 4.64189172102093638e-15 7.83312682171252981e-15
6.309573444801917e-15 118.15440929633586 -9.99999999999999675e-01 2.55033951719827990e-08 2.55033951719835795e-08
6.309573444801917e-15 121.10826952874424 -9.99999999999880366e-01 4.89151285882016095e-07 4.89151285882016136e-07
6.309573444801917e-15 135.19591063715353 -8.13096700548832180e-01 5.82128641759364672e-01 5.82128641759364672e-01
6.309573444801917e-15 135.4231306550311 -7.20594289690546502e-01 6.93356956888280416e-01 6.93356956888280416e-01
6.309573444801917e-15 136.10479070866378 -2.23388744341112833e-01 9.74729433690037355e-01 9.74729433690037355e-01
1.5848931924611109e-16 151.06855532170326 1.38526624518289593e-15 1.00000000000000000e+00 1.00000000000000000e+00
";

    /// The same for `jacobi_f32`, with `k'` and `u` numbers of `f32`.
    const REFERENCE_F32: &str = "
1 0.628318548 5.8778526644e-01 8.0901698410e-01 1.0000000000e+00
1 1.57079637 1.0000000000e+00 -4.3711390002e-08 1.0000000000e+00
1 2.93215322 2.0791161101e-01 -9.7814761770e-01 1.0000000000e+00
1 4.29350996 -9.1354545775e-01 -4.0673664283e-01 1.0000000000e+00
1 6.28318548 1.7484556001e-07 1.0000000000e+00 1.0000000000e+00
0.00999999978 2.39663577 9.8358817792e-01 1.8042809164e-01 1.8069599005e-01
0.00999999978 5.99158955 1.0000000000e+00 -1.8334989092e-09 9.9999997765e-03
0.00999999978 11.1843004 6.6341461577e-01 -7.4825199470e-01 7.4828140393e-01
0.00999999978 16.3770103 -9.9971925342e-01 -2.3694183848e-02 2.5716885549e-02
0.00999999978 23.9663582 7.3339958007e-07 1.0000000000e+00 1.0000000000e+00
0.000251188641 1.29008007 8.5914751559e-01 5.1172800047e-01 5.1172804597e-01
9.99999975e-05 4.23865414 9.9958381271e-01 2.8847900443e-02 2.8848073621e-02
9.99999975e-05 5.79282713 9.9998140561e-01 6.0982316167e-03 6.0990514408e-03
9.99999975e-05 10.5966349 1.0000000000e+00 -8.2457342496e-12 9.9999997474e-05
9.99999975e-05 19.7803841 8.8810531563e-01 -4.5964002040e-01 4.5964002898e-01
9.99999975e-05 28.9641342 -9.9999964658e-01 -8.4073343235e-04 8.4665972899e-04
9.99999975e-05 41.3975182 -7.5694455538e-01 6.5347910455e-01 6.5347910893e-01
9.99999975e-05 42.1746063 -2.0881577183e-01 9.7795499561e-01 9.7795499583e-01
9.99999975e-05 42.3865395 3.2982937832e-07 1.0000000000e+00 1.0000000000e+00
9.99999997e-07 6.08072186 9.9998954366e-01 4.5730270702e-03 4.5730271796e-03
9.99999997e-07 15.2018051 1.0000000000e+00 -1.9313362079e-13 9.9999999748e-07
9.99999997e-07 28.3767033 9.6588005444e-01 -2.5898980759e-01 2.5898980759e-01
9.99999997e-07 41.5516014 -9.9999999959e-01 -2.8799697779e-05 2.8817053843e-05
9.99999997e-07 60.7058754 -1.0099875146e-01 9.9488655243e-01 9.9488655243e-01
9.99999997e-07 60.8072205 7.7253448512e-07 1.0000000000e+00 1.0000000000e+00
6.30957331e-08 1.43719256 8.9313115707e-01 4.4979632755e-01 4.4979632755e-01
2.51188634e-08 8.81343937 9.9999995576e-01 2.9744173154e-04 2.9744173260e-04
2.51188634e-08 46.5853195 -9.9999995576e-01 -2.9744234310e-04 2.9744234416e-04
9.99999994e-09 7.92279005 9.9999973735e-01 7.2477956232e-04 7.2477956239e-04
9.99999994e-09 19.8069744 1.0000000000e+00 7.0013898111e-15 9.9999999392e-09
9.99999994e-09 36.9730186 9.8988550817e-01 -1.4186853323e-01 1.4186853323e-01
9.99999994e-09 54.1390648 -1.0000000000e+00 -9.8365243099e-07 9.8370326064e-07
9.99999994e-09 79.2278976 -2.8005559414e-06 1.0000000000e+00 1.0000000000e+00
3.98107158e-10 1.22829831 8.4208502404e-01 5.3934479908e-01 5.3934479908e-01
1.00000001e-10 9.76485825 9.9999999340e-01 1.1486982025e-04 1.1486982025e-04
1.00000001e-10 24.4121456 1.0000000000e+00 -3.3691511235e-17 1.0000000134e-10
1.00000001e-10 45.5693398 9.9702717305e-01 -7.7050737778e-02 7.7050737778e-02
1.00000001e-10 66.726532 -1.0000000000e+00 -3.3588017270e-08 3.3588166133e-08
1.00000001e-10 97.6485825 1.3476604314e-06 1.0000000000e+00 1.0000000000e+00
9.99999996e-13 11.606926 9.9999999983e-01 1.8205646152e-05 1.8205646152e-05
9.99999996e-13 29.0173149 1.0000000000e+00 5.7015556748e-19 9.9999999600e-13
9.99999996e-13 54.165657 9.9912844931e-01 -4.1741367798e-02 4.1741367798e-02
9.99999996e-13 79.3139954 -1.0000000000e+00 -1.1468836887e-09 1.1468841247e-09
9.99999996e-13 116.06926 -2.2806222790e-06 1.0000000000e+00 1.0000000000e+00
9.99999982e-15 13.4489946 1.0000000000e+00 2.8853987404e-06 2.8853987404e-06
9.99999982e-15 33.6224861 1.0000000000e+00 -4.3391708521e-21 9.9999998245e-15
9.99999982e-15 62.7619743 9.9974467531e-01 -2.2596109888e-02 2.2596109888e-02
9.99999982e-15 91.9014587 -1.0000000000e+00 -3.9160982281e-11 3.9160983557e-11
9.99999982e-15 134.489944 1.7356683713e-06 1.0000000000e+00 1.0000000000e+00
6.30957331e-16 145.542358 7.2117290059e-06 9.9999999997e-01 9.9999999997e-01
1.58489314e-16 8.81233215 9.9999995567e-01 2.9777124665e-04 2.9777124665e-04
1.00000002e-16 15.2910624 1.0000000000e+00 4.5730504487e-07 4.5730504487e-07
1.00000002e-16 38.2276573 1.0000000000e+00 -1.4859530213e-22 1.0000000169e-16
1.00000002e-16 71.3582916 9.9992521777e-01 -1.2229426178e-02 1.2229426178e-02
1.00000002e-16 104.48893 -1.0000000000e+00 -1.3371630073e-12 1.3371630110e-12
1.00000002e-16 152.910629 5.9438119847e-06 9.9999999998e-01 9.9999999998e-01
1.00000005e-18 17.133131 1.0000000000e+00 7.2477921923e-08 7.2477921923e-08
1.00000005e-18 42.8328247 1.0000000000e+00 1.2821678178e-24 1.0000000458e-18
1.00000005e-18 79.9546051 9.9997809855e-01 -6.6183403288e-03 6.6183403288e-03
1.00000005e-18 117.076393 -1.0000000000e+00 -4.5658163829e-14 4.5658163840e-14
1.00000005e-18 171.331299 -5.1286710360e-06 9.9999999999e-01 9.9999999999e-01
9.99999968e-21 18.9751987 1.0000000000e+00 1.1486980594e-08 1.1486980594e-08
9.99999968e-21 47.4379959 1.0000000000e+00 3.4209074016e-27 9.9999996827e-21
9.99999968e-21 88.5509262 9.9999358575e-01 -3.5816835507e-03 3.5816835507e-03
9.99999968e-21 129.663849 -1.0000000000e+00 -1.5590352555e-15 1.5590352555e-15
9.99999968e-21 189.751984 -1.3683630041e-06 1.0000000000e+00 1.0000000000e+00
0.00999999978 1.11843002 8.0703255836e-01 5.9050694302e-01 5.9056208810e-01
6.30957366e-05 0.221143037 2.1760724289e-01 9.7603641727e-01 9.7603641737e-01
1.58489314e-07 0.227251634 2.2341878253e-01 9.7472254904e-01 9.7472254904e-01
1.58489314e-07 1.13625824 8.1315028828e-01 5.8205378503e-01 5.8205378503e-01
1.58489317e-14 32.4987297 1.0000000000e+00 1.1299410331e-14 1.9464462769e-14
6.30957341e-15 0.681660056 5.9259754620e-01 8.0549869537e-01 8.0549869537e-01
6.30957357e-17 154.752686 -5.8440025825e-06 9.9999999998e-01 9.9999999998e-01
2.51188644e-20 45.5866241 1.0000000000e+00 2.6889062546e-20 3.6796454097e-20
2.51188644e-20 162.499252 -1.0000000000e+00 1.1623010574e-10 1.1623010574e-10
2.51188644e-20 163.7397 -1.0000000000e+00 4.0182629549e-10 4.0182629549e-10
2.51188644e-20 184.827393 -8.4558563926e-01 5.3383979495e-01 5.3383979495e-01
2.51188644e-20 185.137512 -7.3075075055e-01 6.8264437343e-01 6.8264437343e-01
";

    /// Calls `check` with the numbers of each line of `table` (NaN for text that is not a number).
    fn for_each_row(table: &str, check: impl Fn([f64; 5], &str)) {
        let mut rows = 0;
        for line in table.lines().filter(|l| !l.is_empty()) {
            let mut v = [f64::NAN; 5];
            for (x, word) in v.iter_mut().zip(line.split(' ')) {
                *x = word.parse().unwrap_or(f64::NAN);
            }
            check(v, line);
            rows += 1;
        }
        assert!(rows >= 55);
    }

    /// The error bounds in the documentation of `jacobi_f64`.
    #[test]
    fn accuracy() {
        for_each_row(REFERENCE_F64, |[kp, u, sn, cn, dn], line| {
            let r = at(u, kp);
            let first = u <= 1.000_001 * ellipk_kp_f64(kp);
            let tol = if first { 1e-15 } else { 6e-14 };
            near(r.sn, sn, tol, line);
            near(r.cn, cn, tol, line);
            near(r.dn, dn, tol, line);
            near(r.dn / dn, 1.0, 7e-14, line);
        });
        for_each_row(REFERENCE_F32, |[kp, u, sn, cn, dn], line| {
            let (kp, u) = (kp as f32, u as f32);
            let r = jacobi_f32(u, libm::sqrtf((1.0 - kp) * (1.0 + kp)), kp);
            let first = u <= 1.000_01 * ellipk_kp_f32(kp);
            let tol = if first { 7e-7 } else { 3e-5 };
            near(r.sn as f64, sn, tol, line);
            near(r.cn as f64, cn, tol, line);
            near(r.dn as f64, dn, tol, line);
            near(r.dn as f64 / dn, 1.0, 4e-5, line);
        });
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
        assert!(jacobi_f64(1.0, 0.6, f64::NAN).sn.is_nan());
        assert!(jacobi_f64(f64::INFINITY, 0.6, 0.8).cn.is_nan());
    }
}
