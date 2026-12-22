//! The frequencies of one analog section's magnitude peaks and dips, in closed form. See
//! [`extrema_f64`].

use super::{power_f64, SectionF32, SectionF64};
use crate::complex::ZERO_EXPONENT;

/// One peak or dip of a section's magnitude, in `f64`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ExtremumF64 {
    /// Its frequency `ω`.
    pub w: f64,
    /// `|H(jω)|²` there.
    pub power: f64,
    /// `true` for a peak (local maximum of the magnitude), `false` for a dip (local minimum).
    pub is_peak: bool,
}

/// One peak or dip of a section's magnitude, in `f32`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ExtremumF32 {
    /// Its frequency `ω`.
    pub w: f32,
    /// `|H(jω)|²` there.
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
/// **What it computes**, each operation rounded in `f64`, with `sqrt`, `ilogb` and `scalbn` libm's:
///
/// 1. *Scaling.* The section at `2^k` times the frequency, with the numerator and the denominator
///    also scaled by powers of two, each coefficient by `scalbn`: `n2` by `2^(2k-m)`, `n1` by
///    `2^(k-m)`, `n0` by `2^-m`, and `d2`, `d1`, `d0` the same with `n` in place of `m`. With `e2`,
///    `e1` and `e0` the exponents (`ilogb`) of `d2`, `d1` and `d0`, `k` is `(e0 - e2)/2` rounded
///    down when `d2` and `d0` are not 0, else `e1 - e2` when `d2` and `d1` are not, else `e0 - e1`
///    when `d1` and `d0` are not; else the same of the numerator; else 0. `m` and `n` are the
///    largest exponents of `n2·2^(2k)`, `n1·2^k`, `n0` and of `d2·2^(2k)`, `d1·2^k`, `d0`
///    (`analog.normalize_f64_eq`).
/// 2. *The coefficients of `P`*, of the scaled section (`analog.stationary_f64_eq`):
///
///    ```text
///    c  = n0 * d2 - n2 * d0
///    p2 = (n2 * d1 - n1 * d2) * (n2 * d1 + n1 * d2) + 2.0 * ((n2 * d2) * c)
///    p1 = -2.0 * (c * (n2 * d0 + n0 * d2))
///    p0 = (n1 * d0 - n0 * d1) * (n1 * d0 + n0 * d1) + 2.0 * ((n0 * d0) * c)
///    ```
/// 3. *The roots:*
///
///    ```text
///    if p2 == 0.0:
///        if p1 != 0.0: ua = -p0 / p1, a peak when p1 < 0.0
///    else:
///        disc = p1 * p1 - 4.0 * (p2 * p0)
///        if disc > 0.0:
///            r  = sqrt(disc)
///            q  = if p1 >= 0.0 { -0.5 * (p1 + r) } else { -0.5 * (p1 - r) }
///            ua = q / p2,  a peak when p1 >= 0.0
///            ub = p0 / q,  a peak when p1 < 0.0
///    ```
///
///    A root `u` is kept when `u > 0.0` and `u` is finite; a missing root is never kept. Kept roots
///    are sorted by `u` (`ub` first only when both are kept and `ub < ua`).
/// 4. *Back to the section:* with `v = sqrt(u)`, `w = scalbn(v, k)` and `power` is
///    [`super::power_f64`] of the scaled section at `v`, times `2^(2(m-n))` by `scalbn`.
///
/// So nothing is reported when `p2` and `p1` are zero, or when the computed `disc` is not above
/// zero (`analog.extrema_f64_spec`). An exact double root of `P` can still give a computed `disc`
/// above zero; then two nearly equal `w` are reported, one peak and one dip (worked out outside
/// Lean, not proved). For the Cookbook all-pass `(1, -1/Q, 1)/(1, 1/Q, 1)`, `P` is identically zero
/// (`analog.allPass_statPoly_eq_zero`).
///
/// In exact arithmetic step 2 gives `p2`, `p1` and `p0` as defined above
/// (`analog.statCoefs_real_eq`), and scaling the frequency by `r`, the numerator by `a` and the
/// denominator by `b` turns `P(u)` into `(a·b·r)²·P(r²·u)` and, for `b ≠ 0`, `|H|²` at `v` into
/// `(a/b)²` times that at `r·v` (`analog.statPoly_scaled`, `analog.power_real_scaled`): step 4
/// undoes step 1.
///
/// In exact arithmetic, with `p2 ≠ 0` and `disc > 0`, `q ≠ 0`, `q/p2` and `p0/q` are the roots of
/// `P`, `P'` is negative at `q/p2` exactly when `p1 >= 0`, and `P'(p0/q) = -P'(q/p2)`
/// (`analog.extremaQ_real_ne_zero`, `analog.quadRoot1_real_isRoot`,
/// `analog.quadRoot2_real_isRoot`, `analog.statDeriv_quadRoot1_neg_iff`,
/// `analog.statDeriv_quadRoot2_eq_neg`); with `p2 = 0` and `p1 ≠ 0`, `-p0/p1` is the root and
/// `P' = p1` (`analog.linRoot_real_isRoot`). So the classification uses the sign of `p1` rather
/// than `P'` at the rounded roots, and two reported roots are always one peak and one dip. The
/// choice of `q` avoids cancellation in `p1 ± r` (W. H. Press et al., *Numerical Recipes in C*,
/// 2nd ed., 1992, §5.6, eqs. 5.6.4–5.6.5; a standard result, not proved in Lean).
///
/// **Accuracy.** `p2` and `p0` can cancel, and `disc` does when the two roots nearly coincide. Each
/// can cost the computed `w` digits (worked out outside Lean, not proved). The tests check, for 200
/// values of `Q` spaced evenly in log, from 0.75 to 100 for the low-pass and from 0.1 to 100 for
/// the Cookbook peaking EQ at ±12 dB, that `w` and `power` are within `8·ε` of the closed forms,
/// relative, with `ε = f64::EPSILON`; and within `16·ε` for peaking EQs of `Q` 0.7, 2 and 30 placed
/// at 200 frequencies from 20 Hz to 200 kHz (measured, not proved).
///
/// **Range.** The scaled coefficients are finite and at most 2 in size, wherever the section is
/// placed, and `p2`, `p1`, `p0` and `disc` are finite, for every section of finite coefficients
/// (`analog.scaledSection_f64_small`, `analog.extrema_f64_disc_finite`), taking as hypotheses that
/// `ilogb` gives the exponent of a finite nonzero number and that `scalbn` rounds to nearest
/// (`analog.IlogbBounds_f64`, `analog.ScalbnRounds_f64`). With a NaN or infinite coefficient,
/// `count = 0` (`analog.extrema_f64_of_not_finite`, `analog.extrema_f32_of_not_finite`). At a pole
/// on the axis (`d1 = 0`, `d2·d0 > 0`), `D` has a double root, so `P` vanishes there too and the
/// pole's frequency can be reported as a peak, with `power` very large or infinite (worked out
/// outside Lean, not proved; checked by the tests).
///
/// Proved in Lean (`proofs/ConjureDSPLib/Analog/Extrema*.lean`), under the assumptions in
/// `proofs/README.md`: **never panics, and computes exactly the operations above**, for any
/// section, with libm's functions unknown functions (`analog.extrema_f64_spec`;
/// `analog.extrema_f32_spec` for [`extrema_f32`]); and the exact-arithmetic facts cited above.
///
/// Not proved: an error bound on the computed `w` and `power`, which inherit the conditioning of
/// the roots of `P`.
pub fn extrema_f64(s: &SectionF64) -> ExtremaF64 {
    let none = ExtremumF64 {
        w: 0.0,
        power: 0.0,
        is_peak: false,
    };
    if !(is_finite3(s.n2, s.n1, s.n0) && is_finite3(s.d2, s.d1, s.d0)) {
        return ExtremaF64 {
            count: 0,
            e: [none, none],
        };
    }
    let z = normalize_f64(s);
    let c = stationary_f64(&z.s);
    let roots = roots_f64(c.p2, c.p1, c.p0);
    let ua = roots.ua;
    let pa = roots.pa;
    let ub = roots.ub;
    let pb = roots.pb;
    let ka = keep_f64(ua);
    let kb = keep_f64(ub);
    if ka {
        if kb {
            if ub < ua {
                ExtremaF64 {
                    count: 2,
                    e: [extremum_f64(&z, ub, pb), extremum_f64(&z, ua, pa)],
                }
            } else {
                ExtremaF64 {
                    count: 2,
                    e: [extremum_f64(&z, ua, pa), extremum_f64(&z, ub, pb)],
                }
            }
        } else {
            ExtremaF64 {
                count: 1,
                e: [extremum_f64(&z, ua, pa), none],
            }
        }
    } else if kb {
        ExtremaF64 {
            count: 1,
            e: [extremum_f64(&z, ub, pb), none],
        }
    } else {
        ExtremaF64 {
            count: 0,
            e: [none, none],
        }
    }
}

/// Whether three numbers are all finite.
fn is_finite3(x: f64, y: f64, z: f64) -> bool {
    x.is_finite() && y.is_finite() && z.is_finite()
}

/// The exponent of `x`, libm's `ilogb`, or [`ZERO_EXPONENT`] for a zero.
fn exponent(x: f64) -> i32 {
    if x == 0.0 {
        ZERO_EXPONENT
    } else {
        libm::ilogb(x)
    }
}

/// The larger of two exponents.
fn larger(m: i32, n: i32) -> i32 {
    if m >= n {
        m
    } else {
        n
    }
}

/// Step 1 of [`extrema_f64`]: the exponent `k` of a frequency at which two terms of a quadratic
/// with coefficients of exponents `e2`, `e1`, `e0` have about the same size, or `other` when fewer
/// than two are nonzero.
fn balance(e2: i32, e1: i32, e0: i32, other: i32) -> i32 {
    let (z2, z1, z0) = (
        e2 == ZERO_EXPONENT,
        e1 == ZERO_EXPONENT,
        e0 == ZERO_EXPONENT,
    );
    if !z2 && !z0 {
        e0.wrapping_sub(e2) >> 1
    } else if !z2 && !z1 {
        e1.wrapping_sub(e2)
    } else if !z1 && !z0 {
        e0.wrapping_sub(e1)
    } else {
        other
    }
}

/// A section scaled by [`normalize_f64`].
struct NormalizedF64 {
    /// The scaled section: `s` at `2^k` times the frequency, with the numerator scaled too, by
    /// `2^-g` relative to the denominator.
    s: SectionF64,
    /// The exponent of the frequency.
    k: i32,
    /// The exponent of the gain.
    g: i32,
}

/// Step 1 of [`extrema_f64`]: scales the frequency, the numerator and the denominator by powers of
/// two (`analog.normalize_f64_eq`).
fn normalize_f64(s: &SectionF64) -> NormalizedF64 {
    let (a2, a1, a0) = (exponent(s.n2), exponent(s.n1), exponent(s.n0));
    let (b2, b1, b0) = (exponent(s.d2), exponent(s.d1), exponent(s.d0));
    let k = balance(b2, b1, b0, balance(a2, a1, a0, 0));
    let k2 = k.wrapping_add(k);
    let m = larger(larger(a2.wrapping_add(k2), a1.wrapping_add(k)), a0);
    let n = larger(larger(b2.wrapping_add(k2), b1.wrapping_add(k)), b0);
    NormalizedF64 {
        s: SectionF64 {
            n2: libm::scalbn(s.n2, k2.wrapping_sub(m)),
            n1: libm::scalbn(s.n1, k.wrapping_sub(m)),
            n0: libm::scalbn(s.n0, 0i32.wrapping_sub(m)),
            d2: libm::scalbn(s.d2, k2.wrapping_sub(n)),
            d1: libm::scalbn(s.d1, k.wrapping_sub(n)),
            d0: libm::scalbn(s.d0, 0i32.wrapping_sub(n)),
        },
        k,
        g: m.wrapping_sub(n),
    }
}

/// The coefficients of `P`, as in [`extrema_f64`].
struct StationaryF64 {
    p2: f64,
    p1: f64,
    p0: f64,
}

/// Step 2 of [`extrema_f64`]: the coefficients of `P` (`analog.stationary_f64_eq`).
fn stationary_f64(s: &SectionF64) -> StationaryF64 {
    let x = s.n2 * s.d0;
    let y = s.n0 * s.d2;
    let c = y - x;
    let a = s.n2 * s.d1;
    let b = s.n1 * s.d2;
    let e = s.n1 * s.d0;
    let f = s.n0 * s.d1;
    StationaryF64 {
        p2: (a - b) * (a + b) + 2.0 * ((s.n2 * s.d2) * c),
        p1: -2.0 * (c * (x + y)),
        p0: (e - f) * (e + f) + 2.0 * ((s.n0 * s.d0) * c),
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

/// Step 4 of [`extrema_f64`]: the extremum at `u` of the scaled section, back at the section's own
/// frequency and gain.
fn extremum_f64(z: &NormalizedF64, u: f64, is_peak: bool) -> ExtremumF64 {
    let v = libm::sqrt(u);
    ExtremumF64 {
        w: libm::scalbn(v, z.k),
        power: libm::scalbn(power_f64(&z.s, v), z.g.wrapping_add(z.g)),
        is_peak,
    }
}

/// The peaks and dips of one section's magnitude, in `f32`: the coefficients converted to `f64`
/// (exactly, `castToFloat_real`), [`extrema_f64`], and each `w` and `power` rounded to `f32`
/// (to nearest for values within `f32`'s range, `castToFloat32_real`; `analog.extrema_f32_spec`).
pub fn extrema_f32(s: &SectionF32) -> ExtremaF32 {
    let x = extrema_f64(&SectionF64 {
        n2: s.n2 as f64,
        n1: s.n1 as f64,
        n0: s.n0 as f64,
        d2: s.d2 as f64,
        d1: s.d1 as f64,
        d0: s.d0 as f64,
    });
    ExtremaF32 {
        count: x.count,
        e: [round_f32(x.e[0]), round_f32(x.e[1])],
    }
}

/// An extremum with `w` and `power` rounded to `f32`.
fn round_f32(e: ExtremumF64) -> ExtremumF32 {
    ExtremumF32 {
        w: e.w as f32,
        power: e.power as f32,
        is_peak: e.is_peak,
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

    /// The Cookbook peaking EQ placed at `w0` rad/s.
    fn peaking_at(q: f64, gain_db: f64, w0: f64) -> SectionF64 {
        let p = cookbook::peaking_f64(q, gain_db);
        sec64(
            [p.n2, p.n1 * w0, p.n0 * w0 * w0],
            [p.d2, p.d1 * w0, p.d0 * w0 * w0],
        )
    }

    /// The extremum of a peaking EQ stays at its frequency and gain wherever it is placed: 200
    /// frequencies spaced evenly in log from 20 Hz to 200 kHz, in both precisions.
    #[test]
    fn peaking_extremum_at_any_frequency() {
        for (q, gain_db) in [(2.0, 12.0), (0.7, -9.0), (30.0, 6.0)] {
            let power = libm::pow(10.0, gain_db / 10.0);
            for i in 0..200 {
                let f = 20.0 * libm::pow(1e4, f64::from(i) / 199.0);
                let w0 = 2.0 * core::f64::consts::PI * f;
                let s = peaking_at(q, gain_db, w0);
                let x = extrema_f64(&s);
                assert_eq!(x.count, 1, "{q} {f}");
                assert_eq!(x.e[0].is_peak, gain_db > 0.0);
                assert!(rel_f64(x.e[0].w, w0) <= 16.0, "{q} {f}");
                assert!(rel_f64(x.e[0].power, power) <= 16.0, "{q} {f}");
                check_f32_against_f64(&to32(&s));
            }
        }
    }

    /// Placed at 1e-60 and 1e60 rad/s, where the squares and products of the coefficients would
    /// underflow or overflow in `f64`.
    #[test]
    fn extreme_frequencies() {
        for w0 in [1e-60, 1e60] {
            let x = extrema_f64(&peaking_at(2.0, 12.0, w0));
            assert_eq!(x.count, 1);
            assert!(x.e[0].is_peak && rel_f64(x.e[0].w, w0) <= 16.0);
            assert!(rel_f64(x.e[0].power, libm::pow(10.0, 1.2)) <= 16.0);
        }
    }

    /// Very narrow peaks: `Q` = 1e4 in `f32`, and 1e9 in `f64`, where `d1²` is below the rounding
    /// error of `d2·d0`.
    #[test]
    fn very_narrow_peaks() {
        let x = extrema_f64(&peaking_at(1e9, 12.0, 6300.7));
        assert_eq!(x.count, 1);
        assert!(x.e[0].is_peak && rel_f64(x.e[0].w, 6300.7) <= 16.0);
        let x = extrema_f32(&cookbook::peaking_f32(1e4, 12.0));
        assert_eq!(x.count, 1);
        assert!(x.e[0].is_peak && rel_f32(x.e[0].w, 1.0) <= 8.0);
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
