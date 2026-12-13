//! Constant-slope (fractional-order) filters from interleaved real poles and zeros, after
//! J. O. Smith, H. F. Smith, "Closed Form Fractional Integration and Differentiation via Real
//! Exponentially Spaced Pole-Zero Pairs", arXiv:1606.06154 [cs.CE], 7 June 2016, §IV
//! (placement) and §V eq. (7) (slope). See [`fractional_slope_f64`].

use super::{SectionF32, SectionF64};

/// Sections of a constant-slope filter, in `f64`: an analog filter whose magnitude approximately
/// follows a straight line of slope `alpha` in nepers per neper (about `6.02·alpha` dB per octave,
/// `20·log10(2) ≈ 6.02`) across a band, from `n_pairs` real poles spaced evenly in log frequency
/// with a real zero between each pole and the next. Writes the sections to the start of `out` and
/// returns their number, `n_pairs / 2 + n_pairs % 2`; writes nothing when `out` is shorter than
/// that.
///
/// **Placement** (J. O. Smith, H. F. Smith, "Closed Form Fractional Integration and
/// Differentiation via Real Exponentially Spaced Pole-Zero Pairs", arXiv:1606.06154 [cs.CE],
/// 7 June 2016, §IV; their first pole is `p_1`, here `p_0`). With `ω_first = w_first`:
///
/// ```text
/// poles   p_k = -ω_first · r^k,     k = 0 .. n_pairs-1
/// zeros   z_k = p_k · r^(-alpha)
/// H(s)    = Π_k r^alpha · (s - z_k)/(s - p_k)
/// ```
///
/// Their sign convention: a negative `alpha` falls with frequency, a positive one rises, and
/// `alpha = 0` is flat; `alpha = -1/2`, about -3 dB per octave, turns white noise into pink
/// noise (a standard result, not proved in Lean).
/// In exact arithmetic, with `w_first > 0` and `r > 1`, the poles and zeros interleave as
/// `|p_k| < |z_k| < |p_(k+1)|` for `-1 < alpha < 0`, and as `|p_k| < |z_(k+1)| < |p_(k+1)|` for
/// `0 < alpha < 1` (`analog.slope_real_interleave_falling`,
/// `analog.slope_real_interleave_rising`). In exact arithmetic, for `w_first > 0` and `r > 0`,
/// each factor `r^alpha·(s - z_k)/(s - p_k)` has gain 1 at `s = 0`, so the filter has gain 1 at
/// DC (`analog.slopeSections_real_dc`); its gain at high frequency is `r^(alpha·n_pairs)`
/// (worked out outside Lean, not proved; checked by the tests). The caller can rescale.
/// Changing `alpha` moves only the zeros: the denominators do not involve it
/// (`analog.fractional_slope_f64_spec`).
///
/// **Choosing `n_pairs`.** Inside the array, away from its ends, the slope ripples around
/// `alpha`; near each end it departs from it, so extend the array `K` pairs beyond the band
/// `[ω_lo, ω_hi]` (the paper uses `K = 3`): `ω_first = ω_lo·r^(-K)` and
/// `n_pairs = ceil(ln(ω_hi/ω_lo)/ln r) + 1 + 2K`. For 20 Hz to 20 kHz in radians per second with
/// `r = 2` and `K = 3`, that is `ω_first = 2π·20/8` and `n_pairs = 17` (worked out outside Lean,
/// not proved). With `alpha` in `{-0.5, -0.2, 0.3}` the slope across the band then stays within
/// `0.006` of `alpha` (in `f64`, every 1% in frequency; measured, not proved), almost all of it
/// from the ends of the array: with the ends `2^12` beyond the band (`K = 12`), what is left is
/// the ripple, within `1.3e-5` of `alpha` with `r = 2`, and within `3e-8` with `r = √2`
/// (`K = 24`) (measured, not proved). `K` counts pairs, so a finer spacing needs a larger `K` to
/// keep the ends as far away.
///
/// **What it computes**, each operation rounded in `f64`, with `pow` libm's `pow`:
///
/// ```text
/// t   = pow(r, -alpha)                    // r^(-alpha)
/// c   = 1.0 / (t * t)                     // r^(2·alpha)
/// g   = 1.0 / t                           // r^alpha
/// P_k = w_first * pow(r, k as f64)        // |p_k|
/// Z_k = P_k * t                           // |z_k|
/// section i < n_pairs / 2, pairs k = 2i and k + 1 = 2i + 1:
///   n2 = c, n1 = c * (Z_k + Z_(k+1)), n0 = c * (Z_k * Z_(k+1)),
///   d2 = 1.0, d1 = P_k + P_(k+1), d0 = P_k * P_(k+1)
/// when n_pairs is odd, section n_pairs / 2, pair k = n_pairs - 1:
///   n2 = 0.0, n1 = g, n0 = g * Z_k, d2 = 0.0, d1 = 1.0, d0 = P_k
/// ```
///
/// (`analog.fractional_slope_f64_spec`). `k as f64` is exact for `k <= 2^53`
/// (`gain.real_castNat_f64`). Intended range: `-1 < alpha < 1`, `w_first > 0`, `r > 1`,
/// `n_pairs >= 1`, and `w_first²·r^(2·n_pairs + 1)` well below the largest finite value, which
/// keeps every coefficient finite, products such as `P_k * P_(k+1)` and `Z_k * Z_(k+1)` included
/// (worked out outside Lean, not proved). With `|alpha| > 1` each zero passes the neighbouring
/// pole (at `|alpha| = 1` it lands on it), so the poles and zeros no longer interleave as above
/// (worked out outside Lean, not proved). Nothing is checked at run time; `n_pairs = 0` returns
/// 0 and writes nothing (`analog.fractional_slope_f64_spec`).
///
/// Proved in Lean (`proofs/ConjureDSPLib/Analog/Slope*.lean`), under the assumptions in
/// `proofs/README.md`; each `_f64` theorem named here has an `_f32` version:
///
/// - **Never panics, and computes exactly the operations above**, for any arguments, with `pow`
///   an unknown function; `out` is unchanged when it is too short
///   (`analog.fractional_slope_f64_spec`).
/// - **Flat when `alpha = 0`.** When `pow(r, -alpha)` returns exactly `1.0` (libm's `pow(x, ±0)`
///   returns 1: a property of the code, not proved; checked by the tests), every section's `n2`,
///   `n1` and `n0` equal its `d2`, `d1` and `d0` as Lean floats (bit for bit, except that the model
///   has a single NaN), for every `w_first`, `r` and `n_pairs` (`analog.fractional_slope_f64_flat`,
///   which uses `complex.mul_one_f64`: `x * 1.0 = x` for every `x`).
/// - **Positive pole and zero frequencies.** When the computed `P_k` is finite and the exact
///   product of the values of `w_first` and `pow(r, k as f64)` is at least `2^-1074` (the
///   smallest subnormal number), the value of `P_k` is positive; the same for `Z_k`, from the
///   values of `P_k` and `t` (`analog.poleAt_f64_pos`, `analog.zeroAt_f64_pos`; `2^-149` in
///   `f32`).
/// - **The exact filter**, on real numbers, for `w_first > 0` and `r > 0`: gain exactly 1 at
///   `ω = 0`; each section's numerator and denominator factor as `c·(s + Z_k)(s + Z_(k+1))` and
///   `(s + P_k)(s + P_(k+1))` (or `g·(s + Z_k)` and `s + P_k`), so the poles and zeros are real
///   and negative, and every pole has a negative real part (the section is stable)
///   (`analog.slopeSections_real_dc`, `analog.pairSection_real_factor`,
///   `analog.singleSection_real_factor`, `analog.poleAt_real_pos`, `analog.zeroAt_real_pos`,
///   `analog.slopeSection_real_stable`).
///
/// Not proved: how close the slope is to `alpha` (measured above), and that
/// [`fractional_slope_slope_f64`] is the derivative of `ln|H(jω)|` with respect to `ln ω`
/// (Smith and Smith, 2016, §V eq. (7); a standard result, not proved in Lean).
pub fn fractional_slope_f64(
    alpha: f64,
    w_first: f64,
    r: f64,
    n_pairs: usize,
    out: &mut [SectionF64],
) -> usize {
    let half = n_pairs / 2;
    let count = half + n_pairs % 2;
    if out.len() < count {
        return count;
    }
    let t = libm::pow(r, -alpha);
    let c = 1.0 / (t * t);
    let g = 1.0 / t;
    let mut i = 0;
    while i < half {
        let k = 2 * i;
        let pa = w_first * libm::pow(r, k as f64);
        let pb = w_first * libm::pow(r, (k + 1) as f64);
        let za = pa * t;
        let zb = pb * t;
        out[i] = SectionF64 {
            n2: c,
            n1: c * (za + zb),
            n0: c * (za * zb),
            d2: 1.0,
            d1: pa + pb,
            d0: pa * pb,
        };
        i += 1;
    }
    if half < count {
        let p = w_first * libm::pow(r, (n_pairs - 1) as f64);
        let z = p * t;
        out[half] = SectionF64 {
            n2: 0.0,
            n1: g,
            n0: g * z,
            d2: 0.0,
            d1: 1.0,
            d0: p,
        };
    }
    count
}

/// The slope of `ln|H(jω)|` against `ln ω` of the filter of [`fractional_slope_f64`] with the
/// same arguments, at one frequency `w`, in `f64`, from Smith and Smith (2016, §V eq. (7)):
/// `Σ_k ω²/(ω² + Z_k²) - ω²/(ω² + P_k²)`. Each operation rounded in `f64`, with `t`, `P_k` and
/// `Z_k` as in [`fractional_slope_f64`]: `w2 = w * w`, then, starting from `s = 0.0`, for
/// `k = 0 .. n_pairs-1` in order, `s = s + (w2 / (w2 + Z_k * Z_k) - w2 / (w2 + P_k * P_k))`
/// (`analog.fractional_slope_slope_f64_eq`). Returns `0.0` for `n_pairs = 0`.
///
/// That this sum is the derivative of `ln|H(j·e^x)|` with respect to `x` at `x = ln ω` is
/// §V eq. (7) of the paper (a standard result, not proved in Lean); the tests check it against
/// central differences of [`super::cascade_power_f64`].
pub fn fractional_slope_slope_f64(alpha: f64, w_first: f64, r: f64, n_pairs: usize, w: f64) -> f64 {
    let t = libm::pow(r, -alpha);
    let w2 = w * w;
    let mut s = 0.0;
    let mut k = 0;
    while k < n_pairs {
        let p = w_first * libm::pow(r, k as f64);
        let z = p * t;
        s += w2 / (w2 + z * z) - w2 / (w2 + p * p);
        k += 1;
    }
    s
}

/// Sections of a constant-slope filter, in `f32`: the same as [`fractional_slope_f64`], with
/// libm's `powf` and `k as f32` (`analog.fractional_slope_f32_spec`). `k as f32` is exact for
/// `k <= 2^24` (`gain.real_castNat_f32`).
pub fn fractional_slope_f32(
    alpha: f32,
    w_first: f32,
    r: f32,
    n_pairs: usize,
    out: &mut [SectionF32],
) -> usize {
    let half = n_pairs / 2;
    let count = half + n_pairs % 2;
    if out.len() < count {
        return count;
    }
    let t = libm::powf(r, -alpha);
    let c = 1.0 / (t * t);
    let g = 1.0 / t;
    let mut i = 0;
    while i < half {
        let k = 2 * i;
        let pa = w_first * libm::powf(r, k as f32);
        let pb = w_first * libm::powf(r, (k + 1) as f32);
        let za = pa * t;
        let zb = pb * t;
        out[i] = SectionF32 {
            n2: c,
            n1: c * (za + zb),
            n0: c * (za * zb),
            d2: 1.0,
            d1: pa + pb,
            d0: pa * pb,
        };
        i += 1;
    }
    if half < count {
        let p = w_first * libm::powf(r, (n_pairs - 1) as f32);
        let z = p * t;
        out[half] = SectionF32 {
            n2: 0.0,
            n1: g,
            n0: g * z,
            d2: 0.0,
            d1: 1.0,
            d0: p,
        };
    }
    count
}

/// The slope from eq. (7), in `f32`: the same as [`fractional_slope_slope_f64`], with libm's
/// `powf` (`analog.fractional_slope_slope_f32_eq`).
pub fn fractional_slope_slope_f32(alpha: f32, w_first: f32, r: f32, n_pairs: usize, w: f32) -> f32 {
    let t = libm::powf(r, -alpha);
    let w2 = w * w;
    let mut s = 0.0;
    let mut k = 0;
    while k < n_pairs {
        let p = w_first * libm::powf(r, k as f32);
        let z = p * t;
        s += w2 / (w2 + z * z) - w2 / (w2 + p * p);
        k += 1;
    }
    s
}

#[cfg(test)]
mod tests {
    use super::super::{cascade_power_f32, cascade_power_f64, power_f64};
    use super::*;

    const TWO_PI: f64 = 2.0 * core::f64::consts::PI;

    /// `n_pairs` for a band `[lo, hi]`, spacing `r` and `k` extra pairs at each end.
    fn pairs_for(lo: f64, hi: f64, r: f64, k: usize) -> usize {
        libm::ceil(libm::log(hi / lo) / libm::log(r)) as usize + 1 + 2 * k
    }

    /// The slope of `ln|H|` against `ln ω` by central differences of `ln(power)/2`.
    fn measured_slope(s: &[SectionF64], w: f64) -> f64 {
        let h: f64 = 1e-4;
        let up = libm::log(cascade_power_f64(s, w * libm::exp(h))) / 2.0;
        let down = libm::log(cascade_power_f64(s, w * libm::exp(-h))) / 2.0;
        (up - down) / (2.0 * h)
    }

    /// The worst distance of the slope from `alpha` across 20 Hz to 20 kHz, checking eq. 7
    /// against the sections on the way.
    fn worst_slope_error(alpha: f64, r: f64, k: usize) -> f64 {
        let (lo, hi) = (TWO_PI * 20.0, TWO_PI * 20_000.0);
        let n = pairs_for(lo, hi, r, k);
        let w_first = lo * libm::pow(r, -(k as f64));
        let mut out = [SectionF64::default(); 128];
        let m = fractional_slope_f64(alpha, w_first, r, n, &mut out);
        let s = &out[..m];
        let mut worst = 0.0f64;
        let mut w = lo;
        while w <= hi {
            let eq7 = fractional_slope_slope_f64(alpha, w_first, r, n, w);
            let meas = measured_slope(s, w);
            assert!((eq7 - meas).abs() < 1e-6, "{alpha} {r} {w}: {eq7} {meas}");
            worst = worst.max((eq7 - alpha).abs());
            w *= 1.01;
        }
        worst
    }

    #[test]
    fn counts_and_short_output() {
        let mut out = [SectionF64::default(); 4];
        assert_eq!(fractional_slope_f64(-0.5, 1.0, 2.0, 0, &mut out), 0);
        assert_eq!(fractional_slope_f64(-0.5, 1.0, 2.0, 7, &mut out), 4);
        assert_eq!(fractional_slope_f64(-0.5, 1.0, 2.0, 8, &mut out), 4);
        let before = out;
        assert_eq!(fractional_slope_f64(-0.5, 1.0, 2.0, 9, &mut out), 5);
        assert_eq!(out, before);
        let mut empty: [SectionF64; 0] = [];
        assert_eq!(fractional_slope_f64(-0.5, 1.0, 2.0, 1, &mut empty), 1);
        assert_eq!(
            fractional_slope_f64(-0.5, 1.0, 2.0, usize::MAX, &mut empty),
            usize::MAX / 2 + 1
        );
        assert_eq!(fractional_slope_slope_f64(-0.5, 1.0, 2.0, 0, 3.0), 0.0);

        let mut out = [SectionF32::default(); 2];
        assert_eq!(fractional_slope_f32(-0.5, 1.0, 2.0, 3, &mut out), 2);
        assert_eq!(fractional_slope_f32(-0.5, 1.0, 2.0, 5, &mut out), 3);
        assert_eq!(fractional_slope_slope_f32(-0.5, 1.0, 2.0, 0, 3.0), 0.0);
    }

    #[test]
    fn flat_when_alpha_is_zero() {
        assert_eq!(libm::pow(1.7, -0.0), 1.0);
        assert_eq!(libm::powf(1.7, -0.0), 1.0);
        for n in 1..12 {
            let mut out = [SectionF64::default(); 6];
            let m = fractional_slope_f64(0.0, 7.5, 1.7, n, &mut out);
            for s in &out[..m] {
                assert_eq!((s.n2, s.n1, s.n0), (s.d2, s.d1, s.d0));
            }
            let mut w = 1e-3;
            while w < 1e6 {
                assert_eq!(cascade_power_f64(&out[..m], w), 1.0);
                w *= 1.3;
            }
            let mut out = [SectionF32::default(); 6];
            let m = fractional_slope_f32(0.0, 7.5, 1.7, n, &mut out);
            for s in &out[..m] {
                assert_eq!((s.n2, s.n1, s.n0), (s.d2, s.d1, s.d0));
            }
            assert_eq!(cascade_power_f32(&out[..m], 3.0), 1.0);
        }
    }

    #[test]
    fn slope_follows_alpha_across_the_audio_band() {
        let sqrt2 = core::f64::consts::SQRT_2;
        for alpha in [-0.5, -0.2, 0.3] {
            // The paper's K = 3: the error comes mostly from the ends of the array.
            let paper = worst_slope_error(alpha, 2.0, 3);
            assert!(paper < 0.006, "{alpha}: {paper}");
            // Ends 2^12 beyond the band, leaving the ripple: halving the spacing reduces it.
            let coarse = worst_slope_error(alpha, 2.0, 12);
            let fine = worst_slope_error(alpha, sqrt2, 24);
            assert!(coarse < 1.3e-5, "{alpha}: {coarse}");
            assert!(fine < 3e-8, "{alpha}: {fine}");
            assert!(fine < coarse, "{alpha}: {fine} {coarse}");
        }
    }

    #[test]
    fn papers_figure_2_example() {
        // alpha = -1/2, r = 2, five pairs from ω = 1: zeros at √2·2^k.
        let mut out = [SectionF64::default(); 3];
        assert_eq!(fractional_slope_f64(-0.5, 1.0, 2.0, 5, &mut out), 3);
        let sqrt2 = core::f64::consts::SQRT_2;
        for (i, s) in out[..2].iter().enumerate() {
            let (pa, pb) = ((1u32 << (2 * i)) as f64, (1u32 << (2 * i + 1)) as f64);
            assert_eq!((s.d1, s.d0), (pa + pb, pa * pb));
            // Zeros: the roots of n2·s² + n1·s + n0, at -√2·pa and -√2·pb.
            let (za, zb) = (sqrt2 * pa, sqrt2 * pb);
            assert!((s.n1 / s.n2 - (za + zb)).abs() <= 1e-14 * (za + zb));
            assert!((s.n0 / s.n2 - za * zb).abs() <= 1e-14 * za * zb);
        }
        let last = out[2];
        assert_eq!((last.d1, last.d0), (1.0, 16.0));
        assert!((last.n0 / last.n1 - sqrt2 * 16.0).abs() <= 1e-13);
        // Less than 2 dB below the DC gain at ω = 1.
        let db = 10.0 * libm::log10(cascade_power_f64(&out, 1.0));
        assert!(-2.0 < db && db < 0.0, "{db}");
    }

    #[test]
    fn gain_at_dc_and_high_frequency() {
        for (alpha, r, n) in [
            (-0.5, 2.0, 5),
            (0.3, 1.5, 8),
            (-0.9, 3.0, 4),
            (0.7, 1.2, 11),
        ] {
            let mut out = [SectionF64::default(); 6];
            let m = fractional_slope_f64(alpha, 0.37, r, n, &mut out);
            let s = &out[..m];
            assert!((cascade_power_f64(s, 0.0) - 1.0).abs() < 1e-14, "{alpha}");
            for x in s {
                assert!((power_f64(x, 0.0) - 1.0).abs() < 1e-14);
            }
            let high: f64 = libm::pow(r, alpha * n as f64);
            let p = cascade_power_f64(s, 1e12);
            assert!(
                (libm::sqrt(p) / high - 1.0).abs() < 1e-6,
                "{alpha} {p} {high}"
            );
        }
    }

    #[test]
    fn f32_matches_f64() {
        let mut out64 = [SectionF64::default(); 9];
        let mut out32 = [SectionF32::default(); 9];
        let n = pairs_for(TWO_PI * 20.0, TWO_PI * 20_000.0, 2.0, 3);
        let w_first = TWO_PI * 20.0 / 8.0;
        let m = fractional_slope_f64(-0.5, w_first, 2.0, n, &mut out64);
        assert_eq!(
            fractional_slope_f32(-0.5, w_first as f32, 2.0, n, &mut out32),
            m
        );
        let mut w = TWO_PI * 20.0;
        while w < TWO_PI * 20_000.0 {
            let p64 = cascade_power_f64(&out64[..m], w);
            let p32 = cascade_power_f32(&out32[..m], w as f32) as f64;
            assert!((p32 / p64 - 1.0).abs() < 1e-4, "{w}");
            let s64 = fractional_slope_slope_f64(-0.5, w_first, 2.0, n, w);
            let s32 = fractional_slope_slope_f32(-0.5, w_first as f32, 2.0, n, w as f32) as f64;
            assert!((s32 - s64).abs() < 1e-4, "{w}");
            w *= 1.1;
        }
    }
}
