//! Butterworth shelving filters of any order, after M. Holters, U. Zölzer, "Parametric
//! Higher-Order Shelving Filters", *Proc. 14th European Signal Processing Conference (EUSIPCO
//! 2006)*, Florence, 4–8 September 2006, §2. See [`butterworth_low_shelf_f64`].

use super::{SectionF32, SectionF64};

/// How many sections [`butterworth_low_shelf_f64`] and [`butterworth_low_shelf_f32`] write for this
/// order: `order / 2 + order % 2` (`analog.shelf_sections_needed_spec`).
pub fn shelf_sections_needed(order: usize) -> usize {
    order / 2 + order % 2
}

/// Sections of a normalized Butterworth low shelf, in `f64`: gain `g = 10^(gain_db/20)` well below
/// the corner `ω = 1` and 1 well above it, with a steeper transition for a higher `order`. Writes
/// the sections to the start of `out` and returns their number, [`shelf_sections_needed`]`(order)`;
/// writes nothing when `out` is shorter than that.
///
/// **The filter** (M. Holters, U. Zölzer, "Parametric Higher-Order Shelving Filters", *Proc. 14th
/// European Signal Processing Conference (EUSIPCO 2006)*, Florence, 4–8 September 2006, eqs. 3 to 5
/// and §2.1; the original high-order design is S. J. Orfanidis, "High-Order Digital Parametric
/// Equalizer Design", *Journal of the Audio Engineering Society* 53(11), 2005, pp. 1026–1046). With
/// `M = order`, `v = g^(1/M)` and `c_m = sin((2m - 1)·π/(2M))`:
///
/// ```text
/// H(s) = Π_{m = 1..M/2} (s² + 2·c_m·v·s + v²)/(s² + 2·c_m·s + 1)
///        times (s + v)/(s + 1) if M is odd
/// |H(jω)|² = (ω^(2M) + g²)/(ω^(2M) + 1)
/// ```
///
/// (`M/2` rounded down). In exact arithmetic, for `M >= 1`: `H(0) = g`, `H(s) → 1` as `|s| → ∞`,
/// and `|H(jω)|²` is the formula above, so `|H(j)|² = (g² + 1)/2` at the corner
/// (`analog.shelfSections_real_dc`, `analog.shelfSections_real_tendsto`,
/// `analog.shelfSections_real_power`, `analog.shelfSections_real_power_corner`). The steepest
/// slope, at `ω^(2M) = g`, is `20·log10(2)·M·|g - 1|/(g + 1)` dB per octave in size: about `6.02·M`
/// for a large boost or cut (worked out outside Lean, not proved; checked by the tests). The gain
/// is split evenly: `v²` at DC in each second-order section and `v` in the first-order one
/// (`analog.shelfSection_real_dc`). A cut is not the mirror image of the boost of the same size:
/// with `H_g` the shelf of gain `g`, `1/H_g(s) = H_(1/g)(s/v)`, so the corner that mirrors it is
/// `v`, not 1 (worked out outside Lean, not proved; checked by the tests).
///
/// **Placing it.** The transforms of this module make the usual filters from these sections (in
/// exact arithmetic, from the transforms' substitutions; worked out outside Lean, not proved;
/// checked by the tests):
///
/// - low shelf with corner `ω_c`: [`super::lp_to_lp_f64`] with `w0 = ω_c`. Gain `g` below, 1 above;
/// - high shelf with corner `ω_c`: [`super::lp_to_hp_f64`] with `w0 = ω_c`. Gain `g` above, 1
///   below: `|H(jω)|² = ((ω_c/ω)^(2M) + g²)/((ω_c/ω)^(2M) + 1)`;
/// - band shelf (a peaking filter of order `2M`) centered on `ω₀` with quality factor `Q`:
///   [`super::lp_to_bp_f64`] with `w0 = ω₀`, `q = Q`. Gain `g` at `ω₀`, 1 far away, and
///   `|H|² = (g² + 1)/2` at the band edges `ω₁ < ω₂`, where `ω₂ - ω₁ = ω₀/Q` and `ω₁·ω₂ = ω₀²`.
///
/// ```
/// use conjure_dsp_lib::analog::{self, SectionF64};
///
/// // +6 dB, order 5: three sections.
/// let mut proto = [SectionF64::default(); 3];
/// assert_eq!(analog::butterworth_low_shelf_f64(5, 6.0, &mut proto), 3);
/// let w0 = 2.0 * core::f64::consts::PI * 1_000.0; // 1 kHz
///
/// let mut low = [SectionF64::default(); 3];
/// analog::lp_to_lp_f64(&proto, w0, &mut low);
/// let mut high = [SectionF64::default(); 3];
/// analog::lp_to_hp_f64(&proto, w0, &mut high);
/// // A band shelf has two sections for each second-order one: five here.
/// let mut band = [SectionF64::default(); 5];
/// assert_eq!(analog::lp_to_bp_f64(&proto, w0, 2.0, &mut band), 5);
/// ```
///
/// This is Holters and Zölzer's design only: gain 1 outside the shelf, and the corner where
/// `|H|² = (g² + 1)/2`. Orfanidis's other reference and band-edge gains, and the Chebyshev and
/// elliptic versions, are not provided. The order-2 shelf is not the Cookbook's
/// ([`super::cookbook::low_shelf_f64`]), which has `|H(j)|² = 10^(gain_db/20)`
/// (`analog.cookbook.lowShelf_real_normSq_at_j`, with `a² = 10^(gain_db/20)`).
///
/// **What it computes**, each operation rounded in `f64`, with `pow` and `sin` libm's:
///
/// ```text
/// n = order as f64
/// v = pow(10.0, gain_db / (20.0 * n))
/// section i < order / 2 (m = i + 1):
///   d1_i = 2.0 * sin((2i + 1) as f64 * PI / (2.0 * n))
///   n2 = 1.0, n1 = d1_i * v, n0 = v * v, d2 = 1.0, d1 = d1_i, d0 = 1.0
/// when order is odd, section order / 2:
///   n2 = 0.0, n1 = 1.0, n0 = v, d2 = 0.0, d1 = 1.0, d0 = 1.0
/// ```
///
/// (`analog.butterworth_low_shelf_f64_spec`). The conversions `as f64` are exact up to `2^53`
/// (`gain.real_castNat_f64`). Intended range: `1 <= order <= 64` and `|gain_db| <= 6000` (`700` in
/// `f32`), which keeps every coefficient finite (worked out outside Lean, not proved). An order
/// above 64 is numerically pointless: at 64 the steepest slope is already about 385 dB per octave
/// for a large gain, while a higher order moves the poles of the first section ever closer to the
/// imaginary axis (worked out outside Lean, not proved). Nothing is checked at run time;
/// `order = 0` returns 0 and writes nothing (`analog.butterworth_low_shelf_f64_spec`).
///
/// Proved in Lean (`proofs/ConjureDSPLib/Analog/Shelf*.lean`), under the assumptions in
/// `proofs/README.md`; each `_f64` theorem named here has an `_f32` version:
///
/// - **Never panics, and computes exactly the operations above**, for any arguments, with `pow` and
///   `sin` unknown functions; `out` is unchanged when it is too short, and past the sections
///   written (`analog.butterworth_low_shelf_f64_spec`).
/// - **Flat at 0 dB.** When `pow(10.0, gain_db / (20.0 * n))` returns exactly `1.0` (libm's does
///   for `gain_db = 0`: a property of the code, not proved; checked by the tests), every section's
///   `n2`, `n1` and `n0` equal its `d2`, `d1` and `d0` as Lean floats (bit for bit, except that the
///   model has a single NaN) (`analog.butterworth_low_shelf_f64_flat`).
/// - **The exact filter**, on real numbers, with `v = g^(1/M)` for `g > 0`, and `M >= 1`: the gains
///   and the magnitude above, and every section is stable: `c_m > 0`, and every root of its
///   denominator has a negative real part (`analog.shelfSin_real_pos`,
///   `analog.shelfSection_real_stable`). `10^(gain_db/(20·M))` is `g^(1/M)` for
///   `g = 10^(gain_db/20)` (`analog.shelfV_real_eq`).
///
/// Not proved: an error bound for the computed coefficients, which depends on the accuracy of
/// libm's `pow` and `sin`.
pub fn butterworth_low_shelf_f64(order: usize, gain_db: f64, out: &mut [SectionF64]) -> usize {
    let count = shelf_sections_needed(order);
    if out.len() < count {
        return count;
    }
    let n = order as f64;
    let v = libm::pow(10.0, gain_db / (20.0 * n));
    let half = order / 2;
    let mut i = 0;
    while i < half {
        let d1 = 2.0 * libm::sin((2 * i + 1) as f64 * core::f64::consts::PI / (2.0 * n));
        out[i] = SectionF64 {
            n2: 1.0,
            n1: d1 * v,
            n0: v * v,
            d2: 1.0,
            d1,
            d0: 1.0,
        };
        i += 1;
    }
    if half < count {
        out[half] = SectionF64 {
            n2: 0.0,
            n1: 1.0,
            n0: v,
            d2: 0.0,
            d1: 1.0,
            d0: 1.0,
        };
    }
    count
}

/// Sections of a normalized Butterworth low shelf, in `f32`: the same as
/// [`butterworth_low_shelf_f64`], with libm's `powf` and `sinf` and `as f32`
/// (`analog.butterworth_low_shelf_f32_spec`). `as f32` is exact up to `2^24`
/// (`gain.real_castNat_f32`).
pub fn butterworth_low_shelf_f32(order: usize, gain_db: f32, out: &mut [SectionF32]) -> usize {
    let count = shelf_sections_needed(order);
    if out.len() < count {
        return count;
    }
    let n = order as f32;
    let v = libm::powf(10.0, gain_db / (20.0 * n));
    let half = order / 2;
    let mut i = 0;
    while i < half {
        let d1 = 2.0 * libm::sinf((2 * i + 1) as f32 * core::f32::consts::PI / (2.0 * n));
        out[i] = SectionF32 {
            n2: 1.0,
            n1: d1 * v,
            n0: v * v,
            d2: 1.0,
            d1,
            d0: 1.0,
        };
        i += 1;
    }
    if half < count {
        out[half] = SectionF32 {
            n2: 0.0,
            n1: 1.0,
            n0: v,
            d2: 0.0,
            d1: 1.0,
            d0: 1.0,
        };
    }
    count
}

#[cfg(test)]
mod tests {
    use super::super::{
        cascade_power_f32, cascade_power_f64, lp_to_bp_f64, lp_to_hp_f64, lp_to_lp_f64,
    };
    use super::*;

    const GAINS: [f64; 4] = [-24.0, -6.0, 6.0, 24.0];

    fn gain(gain_db: f64) -> f64 {
        libm::pow(10.0, gain_db / 20.0)
    }

    /// `(ω^(2M) + g²)/(ω^(2M) + 1)`.
    fn power(order: usize, gain_db: f64, w: f64) -> f64 {
        let x = libm::pow(w, 2.0 * order as f64);
        let g = gain(gain_db);
        (x + g * g) / (x + 1.0)
    }

    fn rel(a: f64, b: f64) -> f64 {
        (a / b - 1.0).abs()
    }

    /// `|H(jω)|²` against `want` at frequencies from `w0/100` to `100·w0`.
    fn check(s: &[SectionF64], w0: f64, tol: f64, want: impl Fn(f64) -> f64) {
        let mut w = w0 / 100.0;
        while w < 100.0 * w0 {
            let (got, want) = (cascade_power_f64(s, w), want(w));
            assert!(rel(got, want) < tol, "{w}: {got} {want}");
            w *= 1.07;
        }
    }

    #[test]
    fn counts_and_short_output() {
        for (order, want) in [(0, 0), (1, 1), (2, 1), (3, 2), (8, 4), (9, 5)] {
            assert_eq!(shelf_sections_needed(order), want);
        }
        assert_eq!(shelf_sections_needed(usize::MAX), usize::MAX / 2 + 1);
        let fill = SectionF64 {
            n2: 7.0,
            ..Default::default()
        };
        let mut out = [fill; 4];
        assert_eq!(butterworth_low_shelf_f64(0, 6.0, &mut out), 0);
        assert_eq!(butterworth_low_shelf_f64(9, 6.0, &mut out), 5);
        assert_eq!(
            butterworth_low_shelf_f64(usize::MAX, 6.0, &mut out),
            usize::MAX / 2 + 1
        );
        assert_eq!(out, [fill; 4]);
        assert_eq!(butterworth_low_shelf_f64(5, 6.0, &mut out), 3);
        assert_eq!(out[3], fill);
        assert!(out[..3].iter().all(|s| *s != fill));
        let fill = SectionF32 {
            n2: 7.0,
            ..Default::default()
        };
        let mut out = [fill; 2];
        assert_eq!(butterworth_low_shelf_f32(0, 6.0, &mut out), 0);
        assert_eq!(butterworth_low_shelf_f32(5, 6.0, &mut out), 3);
        assert_eq!(out, [fill; 2]);
        assert_eq!(butterworth_low_shelf_f32(2, 6.0, &mut out), 1);
        assert_eq!(out[1], fill);
    }

    #[test]
    fn low_shelf_matches_the_closed_form() {
        for order in 1..=8 {
            for db in GAINS {
                let mut out = [SectionF64::default(); 4];
                let m = butterworth_low_shelf_f64(order, db, &mut out);
                let g = gain(db);
                check(&out[..m], 1.0, 1e-13, |w| power(order, db, w));
                assert!(rel(cascade_power_f64(&out[..m], 1.0), (g * g + 1.0) / 2.0) < 1e-13);
                let dc: f64 = out[..m].iter().map(|s| s.n0 / s.d0).product();
                assert!(rel(dc, g) < 1e-14, "{order} {db}");
                // Placed at a corner ω_c.
                let wc = 6283.0;
                let mut low = [SectionF64::default(); 4];
                lp_to_lp_f64(&out[..m], wc, &mut low);
                check(&low[..m], wc, 1e-12, |w| power(order, db, w / wc));
            }
        }
    }

    #[test]
    fn orders_one_and_two_are_the_papers() {
        for db in GAINS {
            let g = gain(db);
            let mut out = [SectionF64::default(); 1];
            // Holters and Zölzer, eq. 1: (s + g)/(s + 1).
            assert_eq!(butterworth_low_shelf_f64(1, db, &mut out), 1);
            let s = out[0];
            assert_eq!((s.n2, s.n1, s.n0), (0.0, 1.0, g));
            assert_eq!((s.d2, s.d1, s.d0), (0.0, 1.0, 1.0));
            // Eq. 2: (s² + √2·√g·s + g)/(s² + √2·s + 1).
            assert_eq!(butterworth_low_shelf_f64(2, db, &mut out), 1);
            let s = out[0];
            let sqrt2 = core::f64::consts::SQRT_2;
            assert_eq!((s.n2, s.d2, s.d0), (1.0, 1.0, 1.0));
            assert!(rel(s.d1, sqrt2) < 1e-15);
            assert!(rel(s.n1, sqrt2 * libm::sqrt(g)) < 1e-15);
            assert!(rel(s.n0, g) < 1e-15);
        }
    }

    #[test]
    fn mirror_of_a_boost_has_its_corner_at_v() {
        for order in 1..=8 {
            for db in GAINS {
                let v = libm::pow(gain(db), 1.0 / order as f64);
                let mut out = [SectionF64::default(); 4];
                let mut mirror = [SectionF64::default(); 4];
                let m = butterworth_low_shelf_f64(order, db, &mut out);
                assert_eq!(butterworth_low_shelf_f64(order, -db, &mut mirror), m);
                check(&out[..m], 1.0, 1e-12, |w| {
                    1.0 / cascade_power_f64(&mirror[..m], w / v)
                });
            }
        }
    }

    #[test]
    fn high_shelf_matches_the_closed_form() {
        let wc = 3.7;
        for order in 1..=8 {
            for db in GAINS {
                let mut proto = [SectionF64::default(); 4];
                let mut out = [SectionF64::default(); 4];
                let m = butterworth_low_shelf_f64(order, db, &mut proto);
                assert_eq!(lp_to_hp_f64(&proto[..m], wc, &mut out), m);
                check(&out[..m], wc, 1e-12, |w| power(order, db, wc / w));
            }
        }
    }

    /// The steepest slope of the level in dB per octave, by differences over 1/100 octave.
    fn steepest(s: &[SectionF64], lo: f64, hi: f64) -> f64 {
        let step = libm::pow(2.0, 0.01);
        let db = |w| 10.0 * libm::log10(cascade_power_f64(s, w));
        let (mut worst, mut w) = (0.0f64, lo);
        while w < hi {
            let slope = (db(w * step) - db(w)).abs() / 0.01;
            assert!(slope.is_finite(), "{w}: {slope}");
            worst = worst.max(slope);
            w *= step;
        }
        worst
    }

    #[test]
    fn band_shelf_center_edges_and_slope() {
        for (w0, q) in [(1.0, 1.0), (3.0, 0.5), (6283.0, 4.0)] {
            // Band edges: ω₂ - ω₁ = ω₀/Q and ω₁·ω₂ = ω₀².
            let h = 1.0 / (2.0 * q);
            let w2 = w0 * (libm::sqrt(1.0 + h * h) + h);
            let w1 = w0 * w0 / w2;
            for db in GAINS {
                let g = gain(db);
                let mut last = 0.0;
                for order in 1..=8 {
                    let mut proto = [SectionF64::default(); 4];
                    let mut out = [SectionF64::default(); 8];
                    let m = butterworth_low_shelf_f64(order, db, &mut proto);
                    let m = lp_to_bp_f64(&proto[..m], w0, q, &mut out);
                    assert_eq!(m, order);
                    let s = &out[..m];
                    assert!(rel(cascade_power_f64(s, w0), g * g) < 1e-12);
                    assert!(rel(cascade_power_f64(s, w1), (g * g + 1.0) / 2.0) < 1e-12);
                    assert!(rel(cascade_power_f64(s, w2), (g * g + 1.0) / 2.0) < 1e-12);
                    assert!(rel(cascade_power_f64(s, w0 * 1e9), 1.0) < 1e-12);
                    assert!(rel(cascade_power_f64(s, w0 * 1e-9), 1.0) < 1e-12);
                    // For the boosts, a higher order gives a steeper transition. (A deep cut of low
                    // order is a narrow notch, already steep near its center.)
                    let slope = steepest(s, w0 / 30.0, w0 * 30.0);
                    assert!(db < 0.0 || slope > last, "{order} {db}: {slope} {last}");
                    last = slope;
                }
            }
        }
    }

    #[test]
    fn steepest_slope_of_the_low_shelf() {
        for order in 1..=8 {
            for db in [-60.0, -6.0, 6.0, 60.0] {
                let g = gain(db);
                let mut out = [SectionF64::default(); 4];
                let m = butterworth_low_shelf_f64(order, db, &mut out);
                let want = 20.0 * libm::log10(2.0) * order as f64 * (g - 1.0).abs() / (g + 1.0);
                let got = steepest(&out[..m], 1e-4, 1e4);
                assert!(rel(got, want) < 1e-3, "{order} {db}: {got} {want}");
            }
        }
    }

    #[test]
    fn flat_at_zero_db() {
        for order in 1..=64 {
            for db in [0.0, -0.0] {
                let mut out = [SectionF64::default(); 32];
                let m = butterworth_low_shelf_f64(order, db, &mut out);
                for s in &out[..m] {
                    assert_eq!((s.n2, s.n1, s.n0), (s.d2, s.d1, s.d0));
                }
                let mut out = [SectionF32::default(); 32];
                let m = butterworth_low_shelf_f32(order, db as f32, &mut out);
                for s in &out[..m] {
                    assert_eq!((s.n2, s.n1, s.n0), (s.d2, s.d1, s.d0));
                }
            }
        }
    }

    #[test]
    fn finite_over_the_intended_range() {
        for order in 1..=64 {
            for sign in [1.0, -1.0] {
                let mut out = [SectionF64::default(); 32];
                let m = butterworth_low_shelf_f64(order, sign * 6000.0, &mut out);
                for s in &out[..m] {
                    assert!(s.n1.is_finite() && s.n0.is_finite() && s.n0 > 0.0 && s.d1 > 0.0);
                }
                let mut out = [SectionF32::default(); 32];
                let m = butterworth_low_shelf_f32(order, sign as f32 * 700.0, &mut out);
                for s in &out[..m] {
                    assert!(s.n1.is_finite() && s.n0.is_finite() && s.n0 > 0.0 && s.d1 > 0.0);
                }
            }
        }
    }

    #[test]
    fn f32_matches_the_closed_form() {
        for order in 1..=8 {
            for db in GAINS {
                let mut out = [SectionF32::default(); 4];
                let m = butterworth_low_shelf_f32(order, db as f32, &mut out);
                let mut w = 0.01f32;
                while w < 100.0 {
                    let got = cascade_power_f32(&out[..m], w) as f64;
                    assert!(
                        rel(got, power(order, db, w as f64)) < 1e-5,
                        "{order} {db} {w}"
                    );
                    w *= 1.07;
                }
            }
        }
    }
}
