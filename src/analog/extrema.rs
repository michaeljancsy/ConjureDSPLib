//! The frequencies of one analog section's magnitude peaks and dips, in closed form. See
//! [`extrema_f64`].

use super::{power_f32, power_f64, SectionF32, SectionF64};

/// One peak or dip of a section's magnitude, in `f64`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ExtremumF64 {
    /// Its frequency `ω`.
    pub w: f64,
    /// `|H(jω)|²` there, [`super::power_f64`] of the section at `w`.
    pub power: f64,
    /// `true` for a peak (local maximum of the magnitude), `false` for a dip (local minimum).
    pub is_peak: bool,
}

/// One peak or dip of a section's magnitude, in `f32`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ExtremumF32 {
    /// Its frequency `ω`.
    pub w: f32,
    /// `|H(jω)|²` there, [`super::power_f32`] of the section at `w`.
    pub power: f32,
    /// `true` for a peak (local maximum of the magnitude), `false` for a dip (local minimum).
    pub is_peak: bool,
}

/// The peaks and dips of a section's magnitude, in `f64`: `e[0]` up to `e[count - 1]`, sorted by
/// `u = ω²` as [`extrema_f64`] describes. Unused entries are all zero (`w = 0.0`, `power = 0.0`,
/// `is_peak = false`).
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ExtremaF64 {
    /// The number of peaks and dips found: 0, 1 or 2.
    pub count: usize,
    /// The peaks and dips, the first `count` entries used.
    pub e: [ExtremumF64; 2],
}

/// The peaks and dips of a section's magnitude, in `f32`: the same as [`ExtremaF64`].
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ExtremaF32 {
    /// The number of peaks and dips found: 0, 1 or 2.
    pub count: usize,
    /// The peaks and dips, the first `count` entries used.
    pub e: [ExtremumF32; 2],
}

/// The frequencies `ω > 0` where one section's magnitude `|H(jω)|` has a local maximum (a peak)
/// or a local minimum (a dip), in closed form, in `f64`, with `|H(jω)|²` at each.
///
/// **Method.** For the section `(n2·s² + n1·s + n0)/(d2·s² + d1·s + d0)` and `u = ω²`,
/// `|H(jω)|² = N(u)/D(u)` with
///
/// ```text
/// N(u) = N2·u² + N1·u + N0,   N2 = n2², N1 = n1² - 2·n2·n0, N0 = n0²
/// D(u) = D2·u² + D1·u + D0,   D2 = d2², D1 = d1² - 2·d2·d0, D0 = d0²
/// ```
///
/// (`analog.normSq_transfer_real_eq_poly`). The `u³` terms of `N'·D - N·D'` cancel, leaving
///
/// ```text
/// P(u) = p2·u² + p1·u + p0
/// p2 = N2·D1 - N1·D2,   p1 = 2·(N2·D0 - N0·D2),   p0 = N1·D0 - N0·D1
/// ```
///
/// (`analog.deriv_num_eq_statPoly`), and where `D(u) ≠ 0` the derivative of `N/D` is
/// `P(u)/D(u)²`, of the sign of `P(u)` (`analog.hasDerivAt_powerPoly`,
/// `analog.sign_deriv_powerPoly`). When `D(u) > 0` for every `u > 0`, a root `u > 0` of `P` with
/// `P'(u) = 2·p2·u + p1 < 0` is a strict local maximum of `|H(j√u)|²`, and one with `P'(u) > 0`
/// a strict local minimum (`analog.statPoly_root_strictLocalMax`,
/// `analog.statPoly_root_strictLocalMin`). At a double root (`P'(u) = 0`) the derivative does not
/// change sign, so it is not an extremum (worked out outside Lean, not proved). W. L. Hallauer
/// Jr., *Introduction to Linear Time-Invariant Dynamic Systems for Students of Engineering*,
/// LibreTexts, §10.2, eqs. 10.11–10.12, derives the low-pass case the same way.
///
/// **The low-pass check.** For `(0, 0, 1)/(1, 1/Q, 1)`, `P(u) = -2·(u - (1 - 1/(2Q²)))`
/// (`analog.lowPass_statPoly_eq`). For `Q > 0`, its root is positive exactly when `Q > 1/√2`
/// (`analog.lowPass_root_pos_iff`), and then it is a strict local maximum, with
/// `|H|² = Q²/(1 - 1/(4Q²))` there (`analog.lowPass_peak_strictLocalMax`,
/// `analog.lowPass_peak_power`). These are Hallauer's eqs. 10.11 and 10.12 (squared) with
/// `ζ = 1/(2Q)` and `ω_n = 1` (worked out outside Lean, not proved).
///
/// **What it computes**, each operation rounded in `f64`, in this order and grouping, with
/// `sqrt` libm's `sqrt`:
///
/// ```text
/// N2 = n2 * n2    N1 = n1 * n1 - 2.0 * (n2 * n0)    N0 = n0 * n0
/// D2 = d2 * d2    D1 = d1 * d1 - 2.0 * (d2 * d0)    D0 = d0 * d0
/// p2 = N2 * D1 - N1 * D2
/// p1 = 2.0 * (N2 * D0 - N0 * D2)
/// p0 = N1 * D0 - N0 * D1
/// if p2 == 0.0:
///     if p1 != 0.0: ua = -p0 / p1, a peak when p1 < 0.0
/// else:
///     disc = p1 * p1 - 4.0 * (p2 * p0)
///     if disc > 0.0:
///         r  = sqrt(disc)
///         q  = if p1 >= 0.0 { -0.5 * (p1 + r) } else { -0.5 * (p1 - r) }
///         ua = q / p2,  a peak when p1 >= 0.0
///         ub = p0 / q,  a peak when p1 < 0.0
/// ```
///
/// A root `u` is kept when `u > 0.0` and `u` is finite; a missing root is never kept. Kept roots
/// are sorted by `u` (`ub` first only when both are kept and `ub < ua`), and each becomes
/// `w = sqrt(u)` and `power = power_f64(s, w)` ([`super::power_f64`]). So nothing is reported
/// when `p2` and `p1` are zero, or when the computed `disc` is not above zero
/// (`analog.extrema_f64_spec`). An exact double root of `P` can still give a computed `disc`
/// above zero; then two nearly equal `w` are reported, one peak and one dip (worked out outside
/// Lean, not proved). For an all-pass, `P` is identically zero (`analog.allPass_statPoly_eq_zero`).
///
/// In exact arithmetic, with `p2 ≠ 0` and `disc > 0`, `q ≠ 0`, `q/p2` and `p0/q` are the roots of
/// `P`, `P'` is negative at `q/p2` exactly when `p1 >= 0`, and `P'(p0/q) = -P'(q/p2)`
/// (`analog.quadQ_real_ne_zero`, `analog.quadRoot1_real_isRoot`,
/// `analog.quadRoot2_real_isRoot`, `analog.statDeriv_quadRoot1_neg_iff`,
/// `analog.statDeriv_quadRoot2_eq_neg`); with `p2 = 0` and `p1 ≠ 0`, `-p0/p1` is the root and
/// `P' = p1` (`analog.linRoot_real_isRoot`). So the classification uses the sign of `p1` rather
/// than `P'` at the rounded roots, and two reported roots are always one peak and one dip. The
/// choice of `q` avoids cancellation in `p1 ± r` (W. H. Press et al., *Numerical Recipes in C*,
/// 2nd ed., 1992, §5.6, eqs. 5.6.4–5.6.5; a standard result, not proved in Lean).
///
/// **Accuracy.** When the section's zeros are lightly damped (`n1² ≪ 2·n2·n0`), most of the
/// damping term `n1²` is lost to rounding in `N1`, and the same for the poles in `D1`; `p2` and
/// `p0` can then cancel. `N1` itself cancels when `n1² ≈ 2·n2·n0`, and `disc` when the two roots
/// nearly coincide. Each can cost the computed `w` digits (worked out outside Lean, not proved).
/// The tests check, for 200 values of `Q` spaced evenly in log, from 0.75 to 100 for the
/// low-pass and from 0.1 to 100 for the Cookbook peaking EQ at ±12 dB, that `w` and `power` are
/// within `8·ε` of the closed forms in `f64`, and within `5·ε` of the `f64` results in `f32`,
/// relative, with `ε` the format's machine epsilon (measured, not proved).
///
/// **Range.** For a section placed at `ω₀` (`n1`, `d1` times `ω₀`, `n0`, `d0` times `ω₀²`), `disc`
/// scales as `ω₀⁸` (worked out outside Lean, not proved), so it overflows or reaches zero and the
/// extrema are lost: for the Cookbook peaking EQ with `Q` from 0.3 to 10 at 3 and ±12 dB, above
/// `ω₀` of about `2e4` to `2e5` rad/s in `f32` (`1e38` to `1e39` in `f64`) and below about `1e-6`
/// to `1e-5` (`1e-41` to `1e-40` in `f64`) (measured, not proved; one `f32` case is checked by the
/// tests). So call this on the prototype normalized to 1 rad/s and multiply each `w` by `ω₀`;
/// `power` is unchanged (worked out outside Lean, not proved). With a NaN or infinite coefficient,
/// `count = 0`: every coefficient enters `p2`, which is then not finite, and no root passes the
/// test above (a property of the code, not proved; checked by the tests). At a pole on the axis
/// (`d1 = 0`, `d2·d0 > 0`), `D` has a double root, so `P` vanishes there too and the pole's
/// frequency can be reported as a peak, with `power` very large or infinite (worked out outside
/// Lean, not proved; checked by the tests).
///
/// Proved in Lean (`proofs/ConjureDSPLib/Analog/Extrema*.lean`), under the assumptions in
/// `proofs/README.md`: **never panics, and computes exactly the operations above**, for any
/// section, with `sqrt` an unknown function (`analog.extrema_f64_spec`; `analog.extrema_f32_spec`
/// for [`extrema_f32`]); and the exact-arithmetic facts cited above.
///
/// Not proved: an error bound on the computed `w` and `power`, which inherit the conditioning of
/// the roots of `P`.
pub fn extrema_f64(s: &SectionF64) -> ExtremaF64 {
    let nn2 = s.n2 * s.n2;
    let nn1 = s.n1 * s.n1 - 2.0 * (s.n2 * s.n0);
    let nn0 = s.n0 * s.n0;
    let dd2 = s.d2 * s.d2;
    let dd1 = s.d1 * s.d1 - 2.0 * (s.d2 * s.d0);
    let dd0 = s.d0 * s.d0;
    let p2 = nn2 * dd1 - nn1 * dd2;
    let p1 = 2.0 * (nn2 * dd0 - nn0 * dd2);
    let p0 = nn1 * dd0 - nn0 * dd1;
    let roots = roots_f64(p2, p1, p0);
    let ua = roots.ua;
    let pa = roots.pa;
    let ub = roots.ub;
    let pb = roots.pb;
    let ka = keep_f64(ua);
    let kb = keep_f64(ub);
    let none = ExtremumF64 {
        w: 0.0,
        power: 0.0,
        is_peak: false,
    };
    if ka {
        if kb {
            if ub < ua {
                ExtremaF64 {
                    count: 2,
                    e: [extremum_f64(s, ub, pb), extremum_f64(s, ua, pa)],
                }
            } else {
                ExtremaF64 {
                    count: 2,
                    e: [extremum_f64(s, ua, pa), extremum_f64(s, ub, pb)],
                }
            }
        } else {
            ExtremaF64 {
                count: 1,
                e: [extremum_f64(s, ua, pa), none],
            }
        }
    } else if kb {
        ExtremaF64 {
            count: 1,
            e: [extremum_f64(s, ub, pb), none],
        }
    } else {
        ExtremaF64 {
            count: 0,
            e: [none, none],
        }
    }
}

/// The candidate roots of `P` and whether each is a peak, as in [`extrema_f64`]; `0.0` for a
/// missing root.
struct RootsF64 {
    ua: f64,
    pa: bool,
    ub: f64,
    pb: bool,
}

/// The candidate roots, as [`RootsF64`], in `f32`.
struct RootsF32 {
    ua: f32,
    pa: bool,
    ub: f32,
    pb: bool,
}

/// The candidate roots of `p2·u² + p1·u + p0` and whether each is a peak, as in
/// [`extrema_f64`]; `0.0` for a missing root.
fn roots_f64(p2: f64, p1: f64, p0: f64) -> RootsF64 {
    if p2 == 0.0 {
        if p1 != 0.0 {
            RootsF64 {
                ua: -p0 / p1,
                pa: p1 < 0.0,
                ub: 0.0,
                pb: false,
            }
        } else {
            RootsF64 {
                ua: 0.0,
                pa: false,
                ub: 0.0,
                pb: false,
            }
        }
    } else {
        let disc = p1 * p1 - 4.0 * (p2 * p0);
        if disc > 0.0 {
            let r = libm::sqrt(disc);
            let pos = p1 >= 0.0;
            let q = if pos {
                -0.5 * (p1 + r)
            } else {
                -0.5 * (p1 - r)
            };
            RootsF64 {
                ua: q / p2,
                pa: pos,
                ub: p0 / q,
                pb: !pos,
            }
        } else {
            RootsF64 {
                ua: 0.0,
                pa: false,
                ub: 0.0,
                pb: false,
            }
        }
    }
}

/// Whether a candidate root is kept: `u > 0.0` and finite.
fn keep_f64(u: f64) -> bool {
    u > 0.0 && u.is_finite()
}

/// The extremum at `u = ω²`: `w = sqrt(u)` and `power_f64(s, w)`.
fn extremum_f64(s: &SectionF64, u: f64, is_peak: bool) -> ExtremumF64 {
    let w = libm::sqrt(u);
    ExtremumF64 {
        w,
        power: power_f64(s, w),
        is_peak,
    }
}

/// The peaks and dips of one section's magnitude, in `f32`: the same as [`extrema_f64`], each
/// operation rounded in `f32`, with libm's `sqrtf` and [`super::power_f32`]
/// (`analog.extrema_f32_spec`).
pub fn extrema_f32(s: &SectionF32) -> ExtremaF32 {
    let nn2 = s.n2 * s.n2;
    let nn1 = s.n1 * s.n1 - 2.0 * (s.n2 * s.n0);
    let nn0 = s.n0 * s.n0;
    let dd2 = s.d2 * s.d2;
    let dd1 = s.d1 * s.d1 - 2.0 * (s.d2 * s.d0);
    let dd0 = s.d0 * s.d0;
    let p2 = nn2 * dd1 - nn1 * dd2;
    let p1 = 2.0 * (nn2 * dd0 - nn0 * dd2);
    let p0 = nn1 * dd0 - nn0 * dd1;
    let roots = roots_f32(p2, p1, p0);
    let ua = roots.ua;
    let pa = roots.pa;
    let ub = roots.ub;
    let pb = roots.pb;
    let ka = keep_f32(ua);
    let kb = keep_f32(ub);
    let none = ExtremumF32 {
        w: 0.0,
        power: 0.0,
        is_peak: false,
    };
    if ka {
        if kb {
            if ub < ua {
                ExtremaF32 {
                    count: 2,
                    e: [extremum_f32(s, ub, pb), extremum_f32(s, ua, pa)],
                }
            } else {
                ExtremaF32 {
                    count: 2,
                    e: [extremum_f32(s, ua, pa), extremum_f32(s, ub, pb)],
                }
            }
        } else {
            ExtremaF32 {
                count: 1,
                e: [extremum_f32(s, ua, pa), none],
            }
        }
    } else if kb {
        ExtremaF32 {
            count: 1,
            e: [extremum_f32(s, ub, pb), none],
        }
    } else {
        ExtremaF32 {
            count: 0,
            e: [none, none],
        }
    }
}

/// The candidate roots, as [`roots_f64`], in `f32`.
fn roots_f32(p2: f32, p1: f32, p0: f32) -> RootsF32 {
    if p2 == 0.0 {
        if p1 != 0.0 {
            RootsF32 {
                ua: -p0 / p1,
                pa: p1 < 0.0,
                ub: 0.0,
                pb: false,
            }
        } else {
            RootsF32 {
                ua: 0.0,
                pa: false,
                ub: 0.0,
                pb: false,
            }
        }
    } else {
        let disc = p1 * p1 - 4.0 * (p2 * p0);
        if disc > 0.0 {
            let r = libm::sqrtf(disc);
            let pos = p1 >= 0.0;
            let q = if pos {
                -0.5 * (p1 + r)
            } else {
                -0.5 * (p1 - r)
            };
            RootsF32 {
                ua: q / p2,
                pa: pos,
                ub: p0 / q,
                pb: !pos,
            }
        } else {
            RootsF32 {
                ua: 0.0,
                pa: false,
                ub: 0.0,
                pb: false,
            }
        }
    }
}

/// Whether a candidate root is kept, as [`keep_f64`], in `f32`.
fn keep_f32(u: f32) -> bool {
    u > 0.0 && u.is_finite()
}

/// The extremum at `u = ω²`, as [`extremum_f64`], in `f32`.
fn extremum_f32(s: &SectionF32, u: f32, is_peak: bool) -> ExtremumF32 {
    let w = libm::sqrtf(u);
    ExtremumF32 {
        w,
        power: power_f32(s, w),
        is_peak,
    }
}

#[cfg(test)]
mod tests {
    use super::super::cookbook;
    use super::*;

    #[allow(clippy::approx_constant)]
    const Q_0_7071: f64 = 0.7071;

    fn sec64(n: [f64; 3], d: [f64; 3]) -> SectionF64 {
        SectionF64 {
            n2: n[0],
            n1: n[1],
            n0: n[2],
            d2: d[0],
            d1: d[1],
            d0: d[2],
        }
    }

    fn to32(s: &SectionF64) -> SectionF32 {
        SectionF32 {
            n2: s.n2 as f32,
            n1: s.n1 as f32,
            n0: s.n0 as f32,
            d2: s.d2 as f32,
            d1: s.d1 as f32,
            d0: s.d0 as f32,
        }
    }

    /// `|x - y|` in units of `eps·|y|`.
    fn rel_f64(x: f64, y: f64) -> f64 {
        (x - y).abs() / (y.abs() * f64::EPSILON)
    }

    fn rel_f32(x: f32, y: f64) -> f64 {
        (x as f64 - y).abs() / (y.abs() * f32::EPSILON as f64)
    }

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

        /// Uniform in `[lo, hi)`.
        fn uniform(&mut self, lo: f64, hi: f64) -> f64 {
            let m = (self.next() >> 11) as f64 / (1u64 << 53) as f64;
            lo + (hi - lo) * m
        }
    }

    /// A section in `f32` as the same values in `f64`.
    fn to64(s: &SectionF32) -> SectionF64 {
        sec64(
            [s.n2 as f64, s.n1 as f64, s.n0 as f64],
            [s.d2 as f64, s.d1 as f64, s.d0 as f64],
        )
    }

    /// Checks `extrema_f32` against `extrema_f64` of the same values: one extremum, the same
    /// label, `w` and `power` within `5·ε` (`f32::EPSILON`), relative.
    fn check_f32_against_f64(s: &SectionF32) {
        let x32 = extrema_f32(s);
        let x = extrema_f64(&to64(s));
        assert_eq!(x32.count, 1, "{s:?}");
        assert_eq!(x.count, 1, "{s:?}");
        assert_eq!(x32.e[0].is_peak, x.e[0].is_peak);
        assert!(rel_f32(x32.e[0].w, x.e[0].w) <= 5.0, "{s:?}");
        assert!(rel_f32(x32.e[0].power, x.e[0].power) <= 5.0, "{s:?}");
    }

    /// About 200 values of `Q` spaced evenly in log from `lo` to `hi`.
    fn q_sweep(lo: f64, hi: f64, mut f: impl FnMut(f64)) {
        let ratio = libm::pow(hi / lo, 1.0 / 199.0);
        let mut k = 0;
        while k < 200 {
            f(lo * libm::pow(ratio, k as f64));
            k += 1;
        }
    }

    #[test]
    fn low_pass_peak_matches_hallauer() {
        // 0.7071 is just below 1/√2: no peak.
        for q in [0.6f64, Q_0_7071] {
            let s = sec64([0.0, 0.0, 1.0], [1.0, 1.0 / q, 1.0]);
            assert_eq!(extrema_f64(&s), ExtremaF64::default(), "{q}");
            assert_eq!(extrema_f32(&to32(&s)), ExtremaF32::default(), "{q}");
        }
        let check = |q: f64| {
            let s = sec64([0.0, 0.0, 1.0], [1.0, 1.0 / q, 1.0]);
            let x = extrema_f64(&s);
            // Hallauer eq. 10.11 and 10.12 with ζ = 1/(2Q), ω_n = 1.
            let zeta = 1.0 / (2.0 * q);
            let wr = libm::sqrt(1.0 - 2.0 * zeta * zeta);
            let peak = 1.0 / (2.0 * zeta * libm::sqrt(1.0 - zeta * zeta));
            assert_eq!(x.count, 1, "{q}");
            assert!(x.e[0].is_peak);
            assert!(rel_f64(x.e[0].w, wr) <= 8.0, "{q}");
            assert!(rel_f64(x.e[0].power, peak * peak) <= 8.0, "{q}");
            assert_eq!(x.e[1], ExtremumF64::default());
            // Also in the form Q²/(1 - 1/(4Q²)).
            assert!(rel_f64(x.e[0].power, q * q / (1.0 - 1.0 / (4.0 * q * q))) <= 8.0);
            let qf = q as f32;
            check_f32_against_f64(&SectionF32 {
                n2: 0.0,
                n1: 0.0,
                n0: 1.0,
                d2: 1.0,
                d1: 1.0 / qf,
                d0: 1.0,
            });
        };
        for q in [1.0, 2.0, 10.0] {
            check(q);
        }
        q_sweep(0.75, 100.0, check);
    }

    #[test]
    fn cookbook_peaking_extremum_at_one() {
        for gain_db in [12.0f64, -12.0] {
            q_sweep(0.1, 100.0, |q| {
                let s = cookbook::peaking_f64(q, gain_db);
                let a = libm::pow(10.0, gain_db / 40.0);
                let x = extrema_f64(&s);
                assert_eq!(x.count, 1, "{gain_db} {q}");
                assert_eq!(x.e[0].is_peak, gain_db > 0.0);
                assert!(rel_f64(x.e[0].w, 1.0) <= 8.0, "{gain_db} {q}");
                assert!(rel_f64(x.e[0].power, a * a * a * a) <= 8.0, "{gain_db} {q}");
                let s = cookbook::peaking_f32(q as f32, gain_db as f32);
                assert_eq!(extrema_f32(&s).e[0].is_peak, gain_db > 0.0);
                check_f32_against_f64(&s);
            });
        }
    }

    #[test]
    fn all_pass_and_constant_have_none() {
        for q in [0.5f64, Q_0_7071, 1.0, 10.0] {
            assert_eq!(extrema_f64(&cookbook::all_pass_f64(q)).count, 0);
            assert_eq!(extrema_f32(&cookbook::all_pass_f32(q as f32)).count, 0);
        }
        // H = 1, and a first-order low-pass (monotonic).
        assert_eq!(
            extrema_f64(&sec64([0.0, 0.0, 1.0], [0.0, 0.0, 1.0])).count,
            0
        );
        assert_eq!(
            extrema_f64(&sec64([0.0, 0.0, 1.0], [0.0, 1.0, 1.0])).count,
            0
        );
        assert_eq!(extrema_f64(&SectionF64::default()).count, 0);
        assert_eq!(extrema_f32(&SectionF32::default()).count, 0);
    }

    #[test]
    fn pole_on_the_axis_reported() {
        // 1/(s² + 4): a pole at ω = 2, where the computed power is +∞.
        let x = extrema_f64(&sec64([0.0, 0.0, 1.0], [1.0, 0.0, 4.0]));
        assert_eq!(x.count, 1);
        assert!(x.e[0].is_peak);
        assert_eq!(x.e[0].w, 2.0);
        assert_eq!(x.e[0].power, f64::INFINITY);
        let x = extrema_f32(&to32(&sec64([0.0, 0.0, 1.0], [1.0, 0.0, 4.0])));
        assert_eq!(x.count, 1);
        assert_eq!(x.e[0].power, f32::INFINITY);
    }

    #[test]
    fn overflow_in_f32_loses_the_extremum() {
        // A peaking EQ placed at 1e5 rad/s: `disc` overflows in f32 but not in f64.
        let w0 = 1e5f64;
        let p = cookbook::peaking_f64(2.0, 12.0);
        let s = sec64(
            [p.n2, p.n1 * w0, p.n0 * (w0 * w0)],
            [p.d2, p.d1 * w0, p.d0 * (w0 * w0)],
        );
        let x = extrema_f64(&s);
        assert_eq!(x.count, 1);
        assert!(rel_f64(x.e[0].w, w0) <= 8.0);
        assert_eq!(extrema_f32(&to32(&s)).count, 0);
        // The prototype, with `w` scaled afterwards, keeps it.
        let x = extrema_f32(&to32(&p));
        assert_eq!(x.count, 1);
        assert!(rel_f32(x.e[0].w * w0 as f32, w0) <= 8.0);
    }

    #[test]
    fn non_finite_coefficients_give_none() {
        let base = sec64([1.0, 0.3, 2.0], [1.0, 0.1, 1.0]);
        assert_eq!(extrema_f64(&base).count, 2);
        for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            for k in 0..6 {
                let mut c = [base.n2, base.n1, base.n0, base.d2, base.d1, base.d0];
                c[k] = bad;
                let s = sec64([c[0], c[1], c[2]], [c[3], c[4], c[5]]);
                assert_eq!(extrema_f64(&s), ExtremaF64::default(), "{bad} {k}");
                assert_eq!(extrema_f32(&to32(&s)), ExtremaF32::default(), "{bad} {k}");
                // Also from a section with a zero in every other place.
                let mut z = [0.0; 6];
                z[k] = bad;
                let s = sec64([z[0], z[1], z[2]], [z[3], z[4], z[5]]);
                assert_eq!(extrema_f64(&s), ExtremaF64::default(), "{bad} {k} zeros");
                assert_eq!(extrema_f32(&to32(&s)), ExtremaF32::default(), "{bad} {k}");
            }
        }
    }

    /// Every reported extremum is within one grid step of a local maximum (or minimum) of
    /// `power` on a dense log grid, and every local extremum of the grid is reported.
    fn check_against_grid(s: &SectionF64) {
        const STEPS: usize = 4000;
        let (lo, hi) = (1e-3f64, 1e3f64);
        let ratio = libm::pow(hi / lo, 1.0 / STEPS as f64);
        let mut w = [0.0f64; STEPS + 1];
        let mut p = [0.0f64; STEPS + 1];
        let mut i = 0;
        while i <= STEPS {
            w[i] = lo * libm::pow(ratio, i as f64);
            p[i] = power_f64(s, w[i]);
            i += 1;
        }
        let x = extrema_f64(s);
        // The grid's strict interior local extrema.
        let mut found = 0;
        let mut i = 1;
        while i < STEPS {
            let is_max = p[i] > p[i - 1] && p[i] > p[i + 1];
            let is_min = p[i] < p[i - 1] && p[i] < p[i + 1];
            if is_max || is_min {
                found += 1;
                let mut ok = false;
                let mut k = 0;
                while k < x.count {
                    let e = x.e[k];
                    if e.is_peak == is_max && e.w >= w[i - 1] && e.w <= w[i + 1] {
                        ok = true;
                    }
                    k += 1;
                }
                assert!(ok, "{s:?}: grid extremum at {} not reported: {x:?}", w[i]);
            }
            i += 1;
        }
        // Every reported extremum inside the grid is near one of the grid's.
        let mut k = 0;
        while k < x.count {
            let e = x.e[k];
            if e.w > w[1] && e.w < w[STEPS - 1] {
                let j = (libm::log(e.w / lo) / libm::log(ratio)) as usize;
                let mut ok = false;
                let mut i = j.saturating_sub(1).max(1);
                while i <= (j + 2).min(STEPS - 1) {
                    let is_max = p[i] >= p[i - 1] && p[i] >= p[i + 1];
                    let is_min = p[i] <= p[i - 1] && p[i] <= p[i + 1];
                    if (e.is_peak && is_max) || (!e.is_peak && is_min) {
                        ok = true;
                    }
                    i += 1;
                }
                assert!(ok, "{s:?}: reported {e:?} not a grid extremum");
            }
            k += 1;
        }
        assert!(found <= x.count, "{s:?}: {found} grid extrema, {x:?}");
        if x.count == 2 {
            assert!(x.e[0].w <= x.e[1].w);
            assert_ne!(x.e[0].is_peak, x.e[1].is_peak);
        }
    }

    #[test]
    fn matches_dense_search() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut n = 0;
        while n < 300 {
            // Stable denominators and zeros with moderate damping, around 0.03 to 30 rad/s.
            let wp = libm::pow(10.0, rng.uniform(-1.5, 1.5));
            let wz = libm::pow(10.0, rng.uniform(-1.5, 1.5));
            let qp = libm::pow(10.0, rng.uniform(-0.5, 1.0));
            let qz = libm::pow(10.0, rng.uniform(-0.5, 1.0));
            let g = rng.uniform(0.1, 10.0);
            let s = sec64([g, g * wz / qz, g * wz * wz], [1.0, wp / qp, wp * wp]);
            check_against_grid(&s);
            n += 1;
        }
        for gain_db in [-12.0, -3.0, 6.0, 12.0] {
            check_against_grid(&cookbook::peaking_f64(2.0, gain_db));
            check_against_grid(&cookbook::low_shelf_f64(0.9, gain_db));
            check_against_grid(&cookbook::high_shelf_f64(1.5, gain_db));
        }
        check_against_grid(&cookbook::notch_f64(1.0));
        check_against_grid(&cookbook::band_pass_skirt_f64(3.0));
    }
}
