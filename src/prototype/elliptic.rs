//! The elliptic (Cauer) low-pass prototype. See [`elliptic_f64`].

use super::{pole_count, ripple_factor_f32, ripple_factor_f64};
use crate::complex::{ComplexF32, ComplexF64};
use crate::special::{ellipk_kp_f32, ellipk_kp_f64, jacobi_f32, jacobi_f64, SnCnDnF32, SnCnDnF64};

/// What steps 1 and 2 of [`elliptic_f64`] compute.
struct DegreeF64 {
    /// The ripple factor `ε_p` of the pass band.
    ep: f64,
    /// `k₁ = ε_p/ε_s`.
    k1: f64,
    /// `k₁'`, the complementary modulus of `k₁`.
    k1p: f64,
    /// `K₁ = K(k₁)`.
    kk1: f64,
    /// The selectivity `k`.
    k: f64,
    /// `k'`, the complementary modulus of `k`.
    kp: f64,
    /// `K = K(k)`.
    kk: f64,
}

/// The sums `(S₂, S₃, S₄)` of the theta series at the nome `q`, at most 32 terms each, stopping
/// after the first at which `q^(m²)` is a zero (`prototype.theta_sums_f64_eq`).
fn theta_sums_f64(q: f64) -> (f64, f64, f64) {
    let q2 = q * q;
    let mut s2 = 1.0;
    let mut s3 = 0.0;
    let mut s4 = 0.0;
    let mut p2 = 1.0;
    let mut p3 = 1.0;
    let mut r2 = 1.0;
    let mut r3 = q;
    let mut m: usize = 1;
    while m <= 32 && p3 != 0.0 {
        r2 *= q2;
        p2 *= r2;
        p3 *= r3;
        r3 *= q2;
        s2 += p2;
        s3 += p3;
        if m % 2 == 1 {
            s4 -= p3;
        } else {
            s4 += p3;
        }
        m += 1;
    }
    (s2, s3, s4)
}

/// Steps 1 and 2 of [`elliptic_f64`]: the ripple factor, the moduli and the quarter periods
/// (`prototype.degree_f64_eq`).
fn degree_f64(n: usize, ripple_db: f64, stop_db: f64) -> DegreeF64 {
    let ep = ripple_factor_f64(ripple_db);
    let es = ripple_factor_f64(stop_db);
    let k1 = ep / es;
    let k1p = libm::sqrt((1.0 - k1) * (1.0 + k1));
    let kk1 = ellipk_kp_f64(k1p);
    let kk1p = ellipk_kp_f64(k1);
    let q = libm::exp(-(core::f64::consts::PI * (kk1p / ((n as f64) * kk1))));
    let (s2, s3, s4) = theta_sums_f64(q);
    let th3 = 1.0 + 2.0 * s3;
    let th4 = 1.0 + 2.0 * s4;
    let r = s2 / th3;
    let k = (4.0 * libm::sqrt(q)) * (r * r);
    let t = th4 / th3;
    let kp = t * t;
    let kk = core::f64::consts::FRAC_PI_2 * (th3 * th3);
    DegreeF64 {
        ep,
        k1,
        k1p,
        kk1,
        k,
        kp,
        kk,
    }
}

/// The elliptic integral of step 3 of [`elliptic_f64`], `F(arctan(1/ep), k1p)`, with `k1` the
/// complementary modulus of `k1p`, by at most 16 ascending Landen steps on the tangent `t` of the
/// angle (`prototype.landen_f64_eq`). An angle near `π/2` would lose accuracy.
#[allow(clippy::neg_cmp_op_on_partial_ord)]
fn landen_f64(ep: f64, k1: f64, k1p: f64) -> f64 {
    let mut t = 1.0 / ep;
    let mut f = 1.0;
    let mut m = k1p;
    let mut mp = k1;
    let mut j: usize = 0;
    // The test is written as `!(… <= …)`, not `… > …`, so that a NaN keeps the loop going to the
    // cap.
    while j < 16 && !((mp * t) * (mp * t) <= 0.5 * f64::EPSILON) {
        let r = mp * t;
        t = ((1.0 + m) * t) / (1.0 + libm::sqrt(1.0 + r * r));
        f *= 2.0 / (1.0 + m);
        let r = mp / (1.0 + m);
        mp = r * r;
        m = (2.0 * libm::sqrt(m)) / (1.0 + m);
        j += 1;
    }
    f * libm::asinh(t)
}

/// Step 5 of [`elliptic_f64`]: the pole and the zero of the pair at `x`, given the Jacobi
/// functions `o` of the offset (`prototype.elliptic_pair_f64_eq`).
fn elliptic_pair_f64(x: f64, k: f64, kp: f64, o: SnCnDnF64) -> (ComplexF64, f64) {
    let v = jacobi_f64(x, k, kp);
    let ks = k * v.sn;
    let b = ks * o.sn;
    let den = o.cn * o.cn + b * b;
    let re = -(((v.cn * v.dn) * (o.sn * o.cn)) / den);
    let im = (v.sn * o.dn) / den;
    (ComplexF64 { re, im }, 1.0 / ks)
}

/// The selectivity `k` of the elliptic low-pass that [`elliptic_f64`] designs from the same
/// arguments, in `f64`: its stop band starts at `1/k` rad/s. It is the same `k`, bit for bit, that
/// [`elliptic_f64`] uses (`prototype.elliptic_selectivity_f64_spec`,
/// `prototype.elliptic_f64_spec`). Returns `0.0` when `n` is 0. The limit in the documentation of
/// [`elliptic_f64`] applies.
pub fn elliptic_selectivity_f64(n: usize, ripple_db: f64, stop_db: f64) -> f64 {
    if n == 0 {
        return 0.0;
    }
    degree_f64(n, ripple_db, stop_db).k
}

/// Poles and zeros of the elliptic (Cauer) low-pass of order `n` with `ripple_db` decibels of
/// ripple in the pass band, which ends at 1 rad/s, and at least `stop_db` decibels of attenuation
/// in the stop band, which starts at `1/k` rad/s, `k` from [`elliptic_selectivity_f64`], in `f64`:
/// writes the poles to the first `n / 2 + n % 2` entries of `poles` and the zeros to the first
/// `n / 2` entries of `zeros`, and returns the gain. When `n` is 0 or either slice is shorter than
/// that, writes nothing and returns `0.0`. The [module documentation](super) gives the layout, the
/// exact operations (`prototype.elliptic_f64_spec`) and the intended arguments.
///
/// **Limit:** meant for designs with a nome `q` of at most 0.5 (see the module documentation).
/// `elliptic_selectivity_f64(..) <= 0.999994` keeps `q` within this limit: the stop band must start
/// at least about 6e-6 above the pass band (measured, not proved). A higher order, more ripple or
/// less attenuation raises `q`. Past 0.5 the response at the band edges gets less accurate, and
/// above about 0.7 it can be wrong altogether (measured, not proved). Nothing is checked at run
/// time (a property of the code, not proved).
pub fn elliptic_f64(
    n: usize,
    ripple_db: f64,
    stop_db: f64,
    poles: &mut [ComplexF64],
    zeros: &mut [f64],
) -> f64 {
    let pairs = n / 2;
    if n == 0 || poles.len() < pole_count(n) || zeros.len() < pairs {
        return 0.0;
    }
    let t = degree_f64(n, ripple_db, stop_db);
    let nf = n as f64;
    let y = landen_f64(t.ep, t.k1, t.k1p) * (t.kk / (nf * t.kk1));
    let o = jacobi_f64(y, t.kp, t.k);
    let odd = n % 2 == 1;
    let mut g = if odd {
        1.0
    } else {
        1.0 / libm::sqrt(1.0 + t.ep * t.ep)
    };
    let mut i = 0;
    while i < pairs {
        let x = (t.kk * ((n - (2 * i + 1)) as f64)) / nf;
        let (p, w) = elliptic_pair_f64(x, t.k, t.kp, o);
        poles[i] = p;
        zeros[i] = w;
        g *= (p.re * p.re + p.im * p.im) / (w * w);
        i += 1;
    }
    if odd {
        let re = -(o.sn / o.cn);
        poles[pairs] = ComplexF64 { re, im: 0.0 };
        g *= -re;
    }
    g
}

/// What steps 1 and 2 of [`elliptic_f32`] compute: the same as [`DegreeF64`] in `f32`.
struct DegreeF32 {
    ep: f32,
    k1: f32,
    k1p: f32,
    kk1: f32,
    k: f32,
    kp: f32,
    kk: f32,
}

/// The sums of the theta series: the same as [`theta_sums_f64`] in `f32`.
fn theta_sums_f32(q: f32) -> (f32, f32, f32) {
    let q2 = q * q;
    let mut s2 = 1.0;
    let mut s3 = 0.0;
    let mut s4 = 0.0;
    let mut p2 = 1.0;
    let mut p3 = 1.0;
    let mut r2 = 1.0;
    let mut r3 = q;
    let mut m: usize = 1;
    while m <= 32 && p3 != 0.0 {
        r2 *= q2;
        p2 *= r2;
        p3 *= r3;
        r3 *= q2;
        s2 += p2;
        s3 += p3;
        if m % 2 == 1 {
            s4 -= p3;
        } else {
            s4 += p3;
        }
        m += 1;
    }
    (s2, s3, s4)
}

/// Steps 1 and 2 of [`elliptic_f32`]: the same as [`degree_f64`] in `f32`.
fn degree_f32(n: usize, ripple_db: f32, stop_db: f32) -> DegreeF32 {
    let ep = ripple_factor_f32(ripple_db);
    let es = ripple_factor_f32(stop_db);
    let k1 = ep / es;
    let k1p = libm::sqrtf((1.0 - k1) * (1.0 + k1));
    let kk1 = ellipk_kp_f32(k1p);
    let kk1p = ellipk_kp_f32(k1);
    let q = libm::expf(-(core::f32::consts::PI * (kk1p / ((n as f32) * kk1))));
    let (s2, s3, s4) = theta_sums_f32(q);
    let th3 = 1.0 + 2.0 * s3;
    let th4 = 1.0 + 2.0 * s4;
    let r = s2 / th3;
    let k = (4.0 * libm::sqrtf(q)) * (r * r);
    let t = th4 / th3;
    let kp = t * t;
    let kk = core::f32::consts::FRAC_PI_2 * (th3 * th3);
    DegreeF32 {
        ep,
        k1,
        k1p,
        kk1,
        k,
        kp,
        kk,
    }
}

/// The elliptic integral of step 3 of [`elliptic_f32`]: the same as [`landen_f64`] in `f32`.
#[allow(clippy::neg_cmp_op_on_partial_ord)]
fn landen_f32(ep: f32, k1: f32, k1p: f32) -> f32 {
    let mut t = 1.0 / ep;
    let mut f = 1.0;
    let mut m = k1p;
    let mut mp = k1;
    let mut j: usize = 0;
    // The test is written as `!(… <= …)`, not `… > …`, so that a NaN keeps the loop going to the
    // cap.
    while j < 16 && !((mp * t) * (mp * t) <= 0.5 * f32::EPSILON) {
        let r = mp * t;
        t = ((1.0 + m) * t) / (1.0 + libm::sqrtf(1.0 + r * r));
        f *= 2.0 / (1.0 + m);
        let r = mp / (1.0 + m);
        mp = r * r;
        m = (2.0 * libm::sqrtf(m)) / (1.0 + m);
        j += 1;
    }
    f * libm::asinhf(t)
}

/// Step 5 of [`elliptic_f32`]: the same as [`elliptic_pair_f64`] in `f32`.
fn elliptic_pair_f32(x: f32, k: f32, kp: f32, o: SnCnDnF32) -> (ComplexF32, f32) {
    let v = jacobi_f32(x, k, kp);
    let ks = k * v.sn;
    let b = ks * o.sn;
    let den = o.cn * o.cn + b * b;
    let re = -(((v.cn * v.dn) * (o.sn * o.cn)) / den);
    let im = (v.sn * o.dn) / den;
    (ComplexF32 { re, im }, 1.0 / ks)
}

/// The selectivity `k` of the low-pass that [`elliptic_f32`] designs, in `f32`: the same as
/// [`elliptic_selectivity_f64`] in `f32` (`prototype.elliptic_selectivity_f32_spec`). The limit in
/// the documentation of [`elliptic_f32`] applies.
pub fn elliptic_selectivity_f32(n: usize, ripple_db: f32, stop_db: f32) -> f32 {
    if n == 0 {
        return 0.0;
    }
    degree_f32(n, ripple_db, stop_db).k
}

/// Poles and zeros of the elliptic low-pass of order `n`, in `f32`: the same as [`elliptic_f64`] in
/// `f32`, with the `f32` functions of `libm` and of [`special`](crate::special)
/// (`prototype.elliptic_f32_spec`).
///
/// **Limit:** meant for designs with a nome `q` of at most 0.2 (see the module documentation).
/// `elliptic_selectivity_f32(..) <= 0.982` keeps `q` within this limit: the stop band must start at
/// least about 1.8 % above the pass band (measured, not proved). Past 0.2 the response at the band
/// edges gets less accurate, and above about 0.45 it can be wrong altogether (measured, not
/// proved). Nothing is checked at run time (a property of the code, not proved).
pub fn elliptic_f32(
    n: usize,
    ripple_db: f32,
    stop_db: f32,
    poles: &mut [ComplexF32],
    zeros: &mut [f32],
) -> f32 {
    let pairs = n / 2;
    if n == 0 || poles.len() < pole_count(n) || zeros.len() < pairs {
        return 0.0;
    }
    let t = degree_f32(n, ripple_db, stop_db);
    let nf = n as f32;
    let y = landen_f32(t.ep, t.k1, t.k1p) * (t.kk / (nf * t.kk1));
    let o = jacobi_f32(y, t.kp, t.k);
    let odd = n % 2 == 1;
    let mut g = if odd {
        1.0
    } else {
        1.0 / libm::sqrtf(1.0 + t.ep * t.ep)
    };
    let mut i = 0;
    while i < pairs {
        let x = (t.kk * ((n - (2 * i + 1)) as f32)) / nf;
        let (p, w) = elliptic_pair_f32(x, t.k, t.kp, o);
        poles[i] = p;
        zeros[i] = w;
        g *= (p.re * p.re + p.im * p.im) / (w * w);
        i += 1;
    }
    if odd {
        let re = -(o.sn / o.cn);
        poles[pairs] = ComplexF32 { re, im: 0.0 };
        g *= -re;
    }
    g
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prototype::chebyshev1_f64;
    use crate::special::ellipk_f64;

    const MARK_F64: ComplexF64 = ComplexF64 { re: 7.0, im: -9.0 };
    const MARK_F32: ComplexF32 = ComplexF32 { re: 7.0, im: -9.0 };
    /// Order, ripple and attenuation.
    const CASES: [(usize, f64, f64); 7] = [
        (1, 1.0, 40.0),
        (2, 3.0, 20.0),
        (3, 0.1, 30.0),
        (4, 1.0, 40.0),
        (5, 0.5, 60.0),
        (8, 0.1, 100.0),
        (12, 0.01, 120.0),
    ];
    const RIPPLES: [f64; 6] = [0.001, 0.01, 0.1, 0.5, 1.0, 3.0];
    const STOPS: [f64; 8] = [20.0, 40.0, 60.0, 80.0, 100.0, 120.0, 150.0, 200.0];

    /// `10^(db/10) - 1`, the square of the ripple factor.
    fn eps_sq(db: f64) -> f64 {
        libm::expm1(db * core::f64::consts::LN_10 / 10.0)
    }

    fn assert_rel(got: f64, expected: f64, tol: f64, what: &str, case: (usize, f64, f64)) {
        assert!(
            (got / expected - 1.0).abs() <= tol,
            "{what} {case:?}: {got} is not within {tol} of {expected}"
        );
    }

    /// The nome of a design, as the module documentation tells callers to compute it.
    fn nome((n, ripple_db, stop_db): (usize, f64, f64)) -> f64 {
        let k1 = libm::sqrt(eps_sq(ripple_db) / eps_sq(stop_db));
        libm::exp(-core::f64::consts::PI * ellipk_kp_f64(k1) / ((n as f64) * ellipk_f64(k1)))
    }

    struct Design {
        n: usize,
        gain: f64,
        poles: [ComplexF64; 32],
        zeros: [f64; 32],
        k: f64,
    }

    fn design((n, ripple_db, stop_db): (usize, f64, f64)) -> Design {
        let mut poles = [MARK_F64; 32];
        let mut zeros = [7.0; 32];
        let gain = elliptic_f64(n, ripple_db, stop_db, &mut poles, &mut zeros);
        let k = elliptic_selectivity_f64(n, ripple_db, stop_db);
        Design {
            n,
            gain,
            poles,
            zeros,
            k,
        }
    }

    fn design_f32((n, ripple_db, stop_db): (usize, f64, f64)) -> Design {
        let mut p = [MARK_F32; 32];
        let mut z = [7.0; 32];
        let (r, s) = (ripple_db as f32, stop_db as f32);
        let gain = f64::from(elliptic_f32(n, r, s, &mut p, &mut z));
        Design {
            n,
            gain,
            poles: p.map(|p| ComplexF64 {
                re: f64::from(p.re),
                im: f64::from(p.im),
            }),
            zeros: z.map(f64::from),
            k: f64::from(elliptic_selectivity_f32(n, r, s)),
        }
    }

    impl Design {
        /// `|H(jw)|²` from the stored values.
        fn power(&self, w: f64) -> f64 {
            let mut h = self.gain * self.gain;
            for (p, z) in self.poles.iter().zip(&self.zeros).take(self.n / 2) {
                let num = (z - w) * (z + w);
                h *= num / (p.re * p.re + (w - p.im) * (w - p.im));
                h *= num / (p.re * p.re + (w + p.im) * (w + p.im));
            }
            if self.n % 2 == 1 {
                let r = self.poles[self.n / 2].re;
                h /= r * r + w * w;
            }
            h
        }

        /// The largest relative error of `|H|²` at the two band edges.
        fn edge_error(&self, ripple_db: f64, stop_db: f64) -> f64 {
            let pass = (self.power(1.0) * (1.0 + eps_sq(ripple_db)) - 1.0).abs();
            let stop = (self.power(1.0 / self.k) * (1.0 + eps_sq(stop_db)) - 1.0).abs();
            assert!(!pass.is_nan() && !stop.is_nan());
            pass.max(stop)
        }
    }

    #[test]
    fn values_at_the_edges_and_at_dc() {
        for case in CASES {
            let (n, r, s) = case;
            let d = design(case);
            let pass = 1.0 / (1.0 + eps_sq(r));
            assert_rel(d.power(1.0), pass, 1e-12, "pass-band edge", case);
            let stop = 1.0 / (1.0 + eps_sq(s));
            assert_rel(d.power(1.0 / d.k), stop, 1e-12, "stop-band edge", case);
            let dc = if n % 2 == 1 { 1.0 } else { pass };
            assert_rel(d.power(0.0), dc, 1e-14, "dc", case);
        }
    }

    /// Between its limits in both bands, 1 at the zeros of `R_n`, and 0 at the stored zeros.
    #[test]
    fn equal_ripple() {
        for case in CASES {
            let (n, r, s) = case;
            let d = design(case);
            let pass = 1.0 / (1.0 + eps_sq(r));
            let stop = 1.0 / (1.0 + eps_sq(s));
            for i in 0..=2000 {
                let w = f64::from(i) / 2000.0;
                let h = d.power(w);
                assert!(
                    h >= pass * (1.0 - 1e-12) && h <= 1.0 + 1e-12,
                    "{case:?} {w}"
                );
                if i > 0 {
                    let h = d.power(1.0 / (d.k * w));
                    assert!(h <= stop * (1.0 + 1e-12), "{case:?} {w} {h}");
                }
            }
            let t = degree_f64(n, r, s);
            for i in 0..n / 2 {
                let v = jacobi_f64(t.kk * ((2 * i + 1) as f64) / (n as f64), t.k, t.kp);
                assert_rel(d.power(v.cn / v.dn), 1.0, 1e-12, "peak", case);
                assert_eq!(d.power(d.zeros[i]), 0.0);
                assert!(d.zeros[i] > 1.0 / d.k);
            }
        }
    }

    /// The degree equation, with `K` from the arithmetic-geometric mean and not from the series.
    #[test]
    fn degree_equation() {
        for case in CASES {
            let t = degree_f64(case.0, case.1, case.2);
            let left = (case.0 as f64) * ellipk_kp_f64(t.k1p) * ellipk_kp_f64(t.k);
            let right = ellipk_kp_f64(t.k1) * ellipk_kp_f64(t.kp);
            assert_rel(left, right, 2e-15, "degree equation", case);
            assert_rel(t.kk, ellipk_kp_f64(t.kp), 1e-15, "K", case);
            assert_rel(t.k * t.k + t.kp * t.kp, 1.0, 2e-15, "k² + k'²", case);
        }
    }

    /// The poles are in the left half-plane, the pairs in the upper half and pair 0 nearest the
    /// axis; the zeros are in increasing order; and the gain is positive. For the designs of
    /// `accuracy_by_nome`.
    #[test]
    fn places_of_the_poles() {
        let check = |d: Design, case: (usize, f64, f64)| {
            for i in 0..pole_count(d.n) {
                let p = d.poles[i];
                assert!(
                    p.re < 0.0 && (i == 0 || p.re < d.poles[i - 1].re),
                    "{case:?}"
                );
                assert!(if i < d.n / 2 { p.im > 0.0 } else { p.im == 0.0 });
            }
            for i in 1..d.n / 2 {
                assert!(d.zeros[i] > d.zeros[i - 1], "{case:?}");
            }
            assert!(d.gain > 0.0, "{case:?}");
        };
        for n in 1..=32 {
            for r in RIPPLES {
                for s in STOPS {
                    let case = (n, r, s);
                    let q = nome(case);
                    if q <= 0.5 {
                        check(design(case), case);
                    }
                    if q <= 0.2 {
                        check(design_f32(case), case);
                    }
                }
            }
        }
    }

    /// A selectivity within the documented limit means a nome within it, for orders 1 to 32, 36
    /// ripples from 0.001 to 3 dB (ten per decade) and attenuations from 4 to 200 dB in steps of 2.
    #[test]
    fn selectivity_limits_the_nome() {
        for n in 1..=32 {
            for i in 0..=35 {
                let r = libm::pow(10.0, f64::from(i) / 10.0 - 3.0).min(3.0);
                for j in 2..=100 {
                    let s = 2.0 * f64::from(j);
                    let q = nome((n, r, s));
                    let k = elliptic_selectivity_f64(n, r, s);
                    assert!(k > 0.999994 || q <= 0.5, "{n} {r} {s}: {k} {q}");
                    let k = elliptic_selectivity_f32(n, r as f32, s as f32);
                    assert!(k > 0.982 || q <= 0.2, "f32 {n} {r} {s}: {k} {q}");
                }
            }
        }
    }

    /// Far above the limit on the nome the response at the edges can be wrong altogether.
    #[test]
    fn wrong_far_above_the_limit() {
        let case = (28, 3.0, 20.0);
        assert!(nome(case) > 0.7 && nome(case) < 0.8);
        assert!(design(case).edge_error(case.1, case.2) > 0.5);
        let case = (29, 0.1, 60.0);
        assert!(nome(case) > 0.45 && nome(case) < 0.55);
        assert!(design_f32(case).edge_error(case.1, case.2) > 0.5);
    }

    /// The error at the edges comes from the storage format: an `f64` design rounded to `f32` is
    /// about as far off as the `f32` design.
    #[test]
    fn rounding_a_design_costs_as_much() {
        let (mut computed, mut rounded) = (0.0f64, 0.0f64);
        for n in 1..=32 {
            for r in RIPPLES {
                for s in STOPS {
                    let case = (n, r, s);
                    if nome(case) <= 0.2 {
                        let round = |x: f64| f64::from(x as f32);
                        let d = design(case);
                        let d = Design {
                            n,
                            gain: round(d.gain),
                            poles: d.poles.map(|p| ComplexF64 {
                                re: round(p.re),
                                im: round(p.im),
                            }),
                            zeros: d.zeros.map(round),
                            k: round(d.k),
                        };
                        rounded = rounded.max(d.edge_error(r, s));
                        computed = computed.max(design_f32(case).edge_error(r, s));
                    }
                }
            }
        }
        assert!(computed <= 2.0 * rounded, "{computed} {rounded}");
    }

    #[test]
    fn order_1() {
        for (r, s) in [(0.01, 20.0), (1.0, 40.0), (3.0, 200.0)] {
            let mut p = [MARK_F64; 1];
            let g = elliptic_f64(1, r, s, &mut p, &mut []);
            let expected = -1.0 / libm::sqrt(eps_sq(r));
            assert_rel(p[0].re, expected, 4e-15, "pole", (1, r, s));
            assert_eq!((p[0].im, g), (0.0, -p[0].re));
        }
    }

    /// `F(arctan(1/ep), √(1 - k1²))` from mpmath in 300-bit arithmetic, for these exact `ep` and
    /// `k1`.
    #[test]
    fn landen_matches_reference_values() {
        for (ep, k1, expected) in [
            (0.04800628498837461, 0.004800628498837461, 3.727674087656445),
            (0.001, 1e-08, 7.600902709516989),
            (0.001, 0.0001, 7.598412050540931),
            (0.5, 0.3, 1.3839414459756054),
            (1.0, 1e-10, 0.881373587019543),
            (9.0, 0.9, 0.1107000692688785),
        ] {
            let k1p = libm::sqrt((1.0 - k1) * (1.0 + k1));
            let got = landen_f64(ep, k1, k1p);
            assert_rel(got, expected, 2e-15, "F", (1, ep, k1));
            let (ep, k1) = (ep as f32, k1 as f32);
            let k1p = libm::sqrtf((1.0 - k1) * (1.0 + k1));
            let got = f64::from(landen_f32(ep, k1, k1p));
            assert_rel(got, expected, 1e-6, "F in f32", (1, ep.into(), k1.into()));
        }
    }

    /// As the attenuation grows, the poles approach those of the Chebyshev type I filter.
    #[test]
    fn approaches_chebyshev_1() {
        for n in 1..=6 {
            for (stop_db, tol) in [(300.0, 1e-4), (3000.0, 1e-14)] {
                let d = design((n, 0.5, stop_db));
                let mut p = [MARK_F64; 3];
                chebyshev1_f64(n, 0.5, &mut p);
                for (p, q) in p.iter().zip(&d.poles).take(pole_count(n)) {
                    let diff = libm::hypot(p.re - q.re, p.im - q.im);
                    assert!(diff <= tol, "{n} {stop_db}: {diff}");
                }
            }
        }
    }

    /// The measured accuracy in the module documentation, by nome.
    #[test]
    fn accuracy_by_nome() {
        for n in 1..=32 {
            for r in RIPPLES {
                for s in STOPS {
                    let case = (n, r, s);
                    let q = nome(case);
                    if q <= 0.5 {
                        let e = design(case).edge_error(r, s);
                        let tol = if q <= 0.2 { 4e-12 } else { 2e-9 };
                        assert!(e <= tol, "{case:?} {q}: {e}");
                    }
                    if q <= 0.2 {
                        let e = design_f32(case).edge_error(r, s);
                        assert!(e <= 4e-3, "f32 {case:?} {q}: {e}");
                    }
                }
            }
        }
    }

    /// `kp` and `k`, the complementary moduli given to `jacobi`, stay above 0: `kp` for nomes up to
    /// 0.93 (0.86 in `f32`), and `k` down to the smallest that the levels allow.
    #[test]
    fn complementary_moduli_stay_above_zero() {
        let kp_f64 = |q: f64| {
            let (_, s3, s4) = theta_sums_f64(q);
            let t = (1.0 + 2.0 * s4) / (1.0 + 2.0 * s3);
            t * t
        };
        let kp_f32 = |q: f32| {
            let (_, s3, s4) = theta_sums_f32(q);
            let t = (1.0 + 2.0 * s4) / (1.0 + 2.0 * s3);
            t * t
        };
        for i in 0..=93_000 {
            assert!(kp_f64(f64::from(i) * 1e-5) > 0.0);
        }
        for i in 0..=86_000 {
            assert!(kp_f32(i as f32 * 1e-5) > 0.0);
        }
        // Beyond, they can be 0.
        assert_eq!(kp_f64(0.9370885), 0.0);
        for n in 1..=32 {
            for r in RIPPLES {
                for s in [3.5, 20.0, 200.0, 3082.0] {
                    if nome((n, r, s)) <= 0.93 {
                        let t = degree_f64(n, r, s);
                        assert!(t.kp > 0.0 && t.k > 0.0, "{n} {r} {s}");
                    }
                }
                for s in [3.5, 20.0, 200.0, 385.0] {
                    if nome((n, r, s)) <= 0.86 {
                        let t = degree_f32(n, r as f32, s as f32);
                        assert!(t.kp > 0.0 && t.k > 0.0, "f32 {n} {r} {s}");
                    }
                }
            }
        }
    }

    /// 32 terms of the theta series are enough up to a nome of 0.96.
    #[test]
    fn series_terms_at_the_limit() {
        let q = 0.96;
        let (mut s2, mut s3) = (1.0, 0.0);
        for m in 1..=100 {
            let m = f64::from(m);
            s2 += libm::pow(q, m * (m + 1.0));
            s3 += libm::pow(q, m * m);
        }
        let (t2, t3, _) = theta_sums_f64(q);
        assert_rel(t2, s2, 1e-14, "S₂", (0, 0.0, 0.0));
        assert_rel(t3, s3, 1e-14, "S₃", (0, 0.0, 0.0));
        let (t2, t3, _) = theta_sums_f32(q as f32);
        assert_rel(f64::from(t2), s2, 1e-5, "S₂ in f32", (0, 0.0, 0.0));
        assert_rel(f64::from(t3), s3, 1e-5, "S₃ in f32", (0, 0.0, 0.0));
    }

    #[test]
    fn f32_agrees_with_f64() {
        for case in CASES {
            let (d, e) = (design(case), design_f32(case));
            assert_rel(e.gain, d.gain, 2e-5, "gain", case);
            assert_rel(e.k, d.k, 1e-6, "k", case);
            for i in 0..pole_count(d.n) {
                let (p, q) = (d.poles[i], e.poles[i]);
                let diff = libm::hypot(p.re - q.re, p.im - q.im);
                assert!(diff <= 2e-6 * libm::hypot(p.re, p.im), "{case:?} {diff}");
            }
            for i in 0..d.n / 2 {
                assert_rel(e.zeros[i], d.zeros[i], 2e-6, "zero", case);
            }
        }
    }

    #[test]
    fn order_zero_and_short_slices_write_nothing() {
        for (n, np, nz) in [(0, 4, 4), (5, 2, 4), (4, 1, 4), (5, 4, 1), (4, 4, 1)] {
            let mut p = [MARK_F64; 4];
            let mut z = [7.0; 4];
            assert_eq!(elliptic_f64(n, 1.0, 40.0, &mut p[..np], &mut z[..nz]), 0.0);
            assert!(p.iter().all(|&p| p == MARK_F64) && z == [7.0; 4]);
            let mut p = [MARK_F32; 4];
            let mut z = [7.0; 4];
            assert_eq!(elliptic_f32(n, 1.0, 40.0, &mut p[..np], &mut z[..nz]), 0.0);
            assert!(p.iter().all(|&p| p == MARK_F32) && z == [7.0; 4]);
        }
        assert_eq!(elliptic_selectivity_f64(0, 1.0, 40.0), 0.0);
        assert_eq!(elliptic_selectivity_f32(0, 1.0, 40.0), 0.0);
        // Longer slices: the rest stays.
        for n in [4, 5] {
            let mut p = [MARK_F64; 5];
            let mut z = [7.0; 5];
            assert!(elliptic_f64(n, 1.0, 40.0, &mut p, &mut z) > 0.0);
            assert!(p[pole_count(n)..].iter().all(|&p| p == MARK_F64));
            assert!(z[n / 2..].iter().all(|&z| z == 7.0));
            assert!(p[..pole_count(n)].iter().all(|&p| p != MARK_F64));
            assert!(z[..n / 2].iter().all(|&z| z != 7.0));
        }
    }

    /// Outside the intended arguments nothing panics.
    #[test]
    fn odd_arguments() {
        let levels = [
            -1.0,
            0.0,
            1e-320,
            1.0,
            40.0,
            1e9,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ];
        for r in levels {
            for s in levels {
                for n in 1..=8 {
                    elliptic_f64(n, r, s, &mut [MARK_F64; 4], &mut [0.0; 4]);
                    elliptic_selectivity_f64(n, r, s);
                    let (r, s) = (r as f32, s as f32);
                    elliptic_f32(n, r, s, &mut [MARK_F32; 4], &mut [0.0; 4]);
                    elliptic_selectivity_f32(n, r, s);
                }
            }
        }
        elliptic_f64(usize::MAX, 1.0, 40.0, &mut [], &mut []);
        elliptic_selectivity_f64(usize::MAX, 1.0, 40.0);
    }
}
