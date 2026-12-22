//! The edge frequencies of a band from its center frequency and `Q`, its bandwidth in octaves,
//! and back. See [`band_edges_f64`].

use core::f32::consts::LN_2 as LN_2_F32;
use core::f64::consts::LN_2 as LN_2_F64;

/// The lower and upper edge frequencies `(w1, w2)` of a band with center `w0` and quality factor
/// `q`, in `f64`. Frequencies are in any one unit, such as hertz or radians per second.
///
/// **Definition.** The edges `ω₁ < ω₂` are the pair with geometric mean `ω₀` and difference
/// `ω₀/Q` ("Prototype filter", Wikipedia, section "Lowpass to bandpass"):
///
/// ```text
/// ω₁·ω₂ = ω₀²,   ω₂ - ω₁ = ω₀/Q,   so   ω₁ = ω₀/k,  ω₂ = ω₀·k,  k = √(1 + 1/(4Q²)) + 1/(2Q)
/// ```
///
/// The bandwidth in octaves is `BW = log2(ω₂/ω₁) = (2/ln 2)·asinh(1/(2Q))`, the relation
/// `1/Q = 2·sinh((ln 2/2)·BW)` that R. Bristow-Johnson's *Audio EQ Cookbook* (ed. R. Toy, W3C
/// Working Group Note, 8 June 2021) gives for its analog prototypes.
///
/// **What the edges are, for analog sections.** For the band-pass transform
/// ([`super::lp_to_bp_f64`]), they are the frequencies where the band-pass has the prototype's
/// response at `-1` and `+1` rad/s (A. Antoniou, *Digital Signal Processing: Signals, Systems,
/// and Filters*, McGraw-Hill, 2005, §10.8). For the sections of [`super::cookbook`], with
/// `ω₀ = 1`: the power `|H|²` of the band-passes is half its value at the center, that of the
/// notch is 1/2, and that of the peaking EQ is `A²`, half in decibels of the `A⁴` at the center
/// (the Cookbook measures a peaking EQ's bandwidth between these half-gain points).
///
/// **Analog only.** A bilinear transform moves the edges (a standard result, not proved in Lean).
/// The Cookbook's digital formula for `Q` from `BW` has a further factor `ω₀/sin(ω₀)` for this,
/// which is not used here.
///
/// **What each function computes**, each operation rounded in `f64`, in this order and grouping,
/// with `LN_2` the constant `core::f64::consts::LN_2` and `sqrt`, `asinh`, `sinh` libm's:
///
/// ```text
/// band_edges_f64(w0, q):     h = 1.0 / (2.0 * q)
///                            k = sqrt(1.0 + h * h) + h
///                            (w0 / k, w0 * k)
/// q_from_edges_f64(w1, w2):  w0 = sqrt(w1) * sqrt(w2)
///                            (w0, w0 / (w2 - w1))
/// octaves_from_q_f64(q):     (2.0 / LN_2) * asinh(1.0 / (2.0 * q))
/// q_from_octaves_f64(bw):    1.0 / (2.0 * sinh((LN_2 / 2.0) * bw))
/// ```
///
/// `w1` is `w0 / k` because `√(1 + h²) - h` loses digits for small `q`, and the center is
/// `sqrt(w1) * sqrt(w2)` because the product `w1 * w2` can overflow or underflow (follows from
/// IEEE 754 rounding, not proved; the tests check a case of the loss and of the overflow).
///
/// **Range.** Meant for finite `w0 > 0`, `q > 0`, `0 < w1 < w2` and `bw > 0`; nothing is checked,
/// and outside these ranges, or on overflow, results can be infinite or NaN. The following follows
/// from IEEE 754 rounding, not proved; checked by the tests. For finite `w0 > 0`, `w1` and `w2`:
///
/// - `band_edges_f64` gives `(0, +∞)` for `q = 0.0`, and also for a positive `q` so small that
///   `h * h` overflows (below about `3.7e-155`, or `2.7e-20` in `f32`); it gives `(w0, w0)` for
///   `q` from `2^52` up (`2^23` in `f32`).
/// - `q_from_edges_f64` gives `q = +∞` for `w1 = w2` (finite and positive), a negative `q` for
///   `w1 > w2 > 0`, and NaN in both for a negative edge.
/// - `octaves_from_q_f64(0.0)` and `q_from_octaves_f64(0.0)` are `+∞`; `q_from_octaves_f64` gives
///   0 for `bw` above about 2048 (256 in `f32`), where the `sinh` or its double overflows. These
///   depend on libm's `asinh` and `sinh` too.
/// - A NaN argument gives NaN in every result.
///
/// **Accuracy (measured, not proved).** In the tests, over `w0` from 0.01 to `1e5` and `q` from
/// `1e-3` to `1e3`, with `ε = 2^-52`: `w1 * w2` is within `4·ε` of `w0²`, relative; `w2 - w1` is
/// within `4·ε·w2` of `w0/q`; `q_from_octaves_f64(octaves_from_q_f64(q))` is within `16·ε` of `q`,
/// relative; and `q_from_edges_f64` of the edges gives `w0` within `4·ε` and `q` within
/// `4·ε·(1 + q)`, relative. The last grows with `q` because the edges of a narrow band nearly
/// coincide, so rounding them changes their difference more (worked out outside Lean, not proved).
/// Each `f32` function is within `4·2^-23`, relative, of the `f64` one for the same arguments, with
/// `bw` and the edges those computed from these `w0` and `q` (so `bw` from about 0.0014 to 20); for
/// wider bands the error of `q_from_octaves_f32` grows with `bw`.
///
/// Proved in Lean (`proofs/ConjureDSPLib/Analog/Band*.lean`), under the assumptions in
/// `proofs/README.md`; each `_f64` theorem named here has an `_f32` version:
///
/// - **Never panics, and computes exactly the operations above**, for any arguments, with `sqrt`,
///   `asinh` and `sinh` unknown functions (`analog.band_edges_f64_eq`,
///   `analog.q_from_edges_f64_eq`, `analog.octaves_from_q_f64_eq`,
///   `analog.q_from_octaves_f64_eq`).
/// - **Order of the computed edges.** For finite `w0 > 0` and `q > 0`, when `2.0 * q`,
///   `1.0 + h * h` and `w0 * k` are finite, and if libm's `sqrt` returns a finite value of at
///   least 1 for every finite argument of at least 1: `k >= 1` and `w1 <= w0 <= w2`, with `w1`
///   finite and at least 0 (`analog.band_edges_f64_order`).
/// - **Error of the computed edges.** Under the same conditions on the arguments, if libm's `sqrt`
///   is correctly rounded: `k` is within `5u·K` of its exact value `K`, and each edge `w` within
///   `7u·W + η` of the exact edge `W` of the stored `w0` and `q`, with `u = 2^-53` and
///   `η = 2^-1075` (`u = 2^-24`, `η = 2^-150` in `f32`) (`analog.band_edges_f64_error`).
/// - **Exact arithmetic**, on real numbers. For `ω₀ > 0` and `Q > 0`: `ω₁ < ω₀ < ω₂`,
///   `ω₁·ω₂ = ω₀²` and `ω₂ - ω₁ = ω₀/Q` (`analog.bandEdges_real_lt`, `analog.bandEdges_real_mul`,
///   `analog.bandEdges_real_sub`); `k = e^(asinh(1/(2Q)))` (`analog.bandRatio_real_eq_exp`);
///   `log2(ω₂/ω₁) = (2/ln 2)·asinh(1/(2Q))` (`analog.bandEdges_real_octaves`); the Cookbook's
///   relation (`analog.octavesFromQ_real_cookbook`); and `Q` is recovered from its bandwidth in
///   octaves (`analog.qFromOctaves_octavesFromQ_real`), and `ω₀` and `Q` from their edges
///   (`analog.qFromEdges_bandEdges_real`). For `BW ≠ 0`, `BW` is recovered from its `Q`
///   (`analog.octavesFromQ_qFromOctaves_real`). For `0 < ω₁ < ω₂`, the edges are recovered from
///   their center and `Q` (`analog.bandEdges_qFromEdges_real`).
/// - **The edges of the analog sections**, in exact arithmetic, for `ω₀ > 0` and `Q > 0`: the
///   statements above about the band-pass transform, where the prototype's denominator at `±j` is
///   nonzero and, for a second-order section, with `d2 ≠ 0` and exact roots
///   (`analog.bpFirst_real_at_edges`, `analog.bpSecond_real_at_edges`), and about the Cookbook's
///   sections, for `A > 0` (`analog.cookbook.bandPassPeak_real_at_edges`,
///   `analog.cookbook.bandPassSkirt_real_at_edges`, `analog.cookbook.notch_real_at_edges`,
///   `analog.cookbook.peaking_real_at_edges`, `analog.cookbook.peaking_real_db_at_edges`).
///
/// Not proved: that libm's `sqrt` meets those hypotheses, and an error bound for the other three
/// functions.
pub fn band_edges_f64(w0: f64, q: f64) -> (f64, f64) {
    let h = 1.0 / (2.0 * q);
    let k = libm::sqrt(1.0 + h * h) + h;
    (w0 / k, w0 * k)
}

/// The center frequency and quality factor `(w0, q)` of the band with edges `w1` and `w2`, in
/// `f64`: `w0 = sqrt(w1) * sqrt(w2)` and `q = w0 / (w2 - w1)`, with libm's `sqrt`
/// (`analog.q_from_edges_f64_eq`). See [`band_edges_f64`].
pub fn q_from_edges_f64(w1: f64, w2: f64) -> (f64, f64) {
    let w0 = libm::sqrt(w1) * libm::sqrt(w2);
    (w0, w0 / (w2 - w1))
}

/// The bandwidth in octaves of a band with quality factor `q`, in `f64`:
/// `(2.0 / LN_2) * asinh(1.0 / (2.0 * q))`, with libm's `asinh`
/// (`analog.octaves_from_q_f64_eq`). See [`band_edges_f64`].
pub fn octaves_from_q_f64(q: f64) -> f64 {
    (2.0 / LN_2_F64) * libm::asinh(1.0 / (2.0 * q))
}

/// The quality factor of a band `bw` octaves wide, in `f64`:
/// `1.0 / (2.0 * sinh((LN_2 / 2.0) * bw))`, with libm's `sinh`
/// (`analog.q_from_octaves_f64_eq`). See [`band_edges_f64`].
pub fn q_from_octaves_f64(bw: f64) -> f64 {
    1.0 / (2.0 * libm::sinh((LN_2_F64 / 2.0) * bw))
}

/// The edge frequencies of a band, in `f32`: the same as [`band_edges_f64`], each operation
/// rounded in `f32`, with libm's `sqrtf` (`analog.band_edges_f32_eq`).
pub fn band_edges_f32(w0: f32, q: f32) -> (f32, f32) {
    let h = 1.0 / (2.0 * q);
    let k = libm::sqrtf(1.0 + h * h) + h;
    (w0 / k, w0 * k)
}

/// The center frequency and quality factor of a band from its edges, in `f32`: the same as
/// [`q_from_edges_f64`], with libm's `sqrtf` (`analog.q_from_edges_f32_eq`).
pub fn q_from_edges_f32(w1: f32, w2: f32) -> (f32, f32) {
    let w0 = libm::sqrtf(w1) * libm::sqrtf(w2);
    (w0, w0 / (w2 - w1))
}

/// The bandwidth in octaves from the quality factor, in `f32`: the same as
/// [`octaves_from_q_f64`], with libm's `asinhf` and `core::f32::consts::LN_2`
/// (`analog.octaves_from_q_f32_eq`).
pub fn octaves_from_q_f32(q: f32) -> f32 {
    (2.0 / LN_2_F32) * libm::asinhf(1.0 / (2.0 * q))
}

/// The quality factor from the bandwidth in octaves, in `f32`: the same as
/// [`q_from_octaves_f64`], with libm's `sinhf` and `core::f32::consts::LN_2`
/// (`analog.q_from_octaves_f32_eq`).
pub fn q_from_octaves_f32(bw: f32) -> f32 {
    1.0 / (2.0 * libm::sinhf((LN_2_F32 / 2.0) * bw))
}

#[cfg(test)]
mod tests {
    use super::super::{cookbook, lp_to_bp_f32, lp_to_bp_f64, power_f32, power_f64};
    use super::super::{SectionF32, SectionF64};
    use super::*;

    const EPS: f64 = f64::EPSILON;
    const EPS32: f64 = f32::EPSILON as f64;

    /// Checks that `x` is within `tol` of `y`; fails for a NaN.
    #[track_caller]
    fn close(x: f64, y: f64, tol: f64) {
        assert!((x - y).abs() <= tol, "{x} vs {y}, off by {}", (x - y).abs());
    }

    /// A small deterministic generator (xorshift64), so the "random" inputs are the same on
    /// every run and need no dependency.
    struct Rng(u64);

    impl Rng {
        /// `10^x` with `x` uniform in `[lo, hi)`.
        fn log_uniform(&mut self, lo: f64, hi: f64) -> f64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            let m = (x >> 11) as f64 / (1u64 << 53) as f64;
            libm::pow(10.0, lo + (hi - lo) * m)
        }
    }

    /// Calls `f(w0, q)` for 20,000 pairs, `w0` from 0.01 to 1e5 and `q` from 1e-3 to 1e3.
    fn sweep(mut f: impl FnMut(f64, f64)) {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        for _ in 0..20_000 {
            let w0 = rng.log_uniform(-2.0, 5.0);
            let q = rng.log_uniform(-3.0, 3.0);
            f(w0, q);
        }
    }

    #[test]
    fn known_values() {
        let sqrt2 = core::f64::consts::SQRT_2;
        // One octave: Q = 1/(2·sinh(ln 2/2)) = 1/(2^(1/2) - 2^(-1/2)) = √2.
        let want = 1.0 / (sqrt2 - 1.0 / sqrt2);
        close(want, sqrt2, 4.0 * EPS);
        close(q_from_octaves_f64(1.0), want, 4.0 * EPS);
        close(q_from_octaves_f32(1.0) as f64, sqrt2, 4.0 * EPS32);
        close(octaves_from_q_f64(sqrt2), 1.0, 4.0 * EPS);
        // Q = 1/√2: asinh(x) = ln(x + √(1 + x²)) at x = 1/√2.
        let x = 1.0 / sqrt2;
        let want = 2.0 * libm::log2(x + libm::sqrt(1.5));
        close(want, 1.9, 1e-4);
        close(octaves_from_q_f64(x), want, 8.0 * EPS);
        close(octaves_from_q_f32(x as f32) as f64, want, 4.0 * EPS32);
        // Q = 2/3: h = 3/4, √(1 + h²) = 5/4, k = 2; so two octaves, edges ω₀/2 and 2·ω₀.
        let (w1, w2) = band_edges_f64(1000.0, 2.0 / 3.0);
        close(w1, 500.0, 500.0 * 4.0 * EPS);
        close(w2, 2000.0, 2000.0 * 4.0 * EPS);
        close(octaves_from_q_f64(2.0 / 3.0), 2.0, 8.0 * EPS);
        let (w0, q) = q_from_edges_f64(500.0, 2000.0);
        close(w0, 1000.0, 1000.0 * 4.0 * EPS);
        close(q, 2.0 / 3.0, 4.0 * EPS);
    }

    #[test]
    fn edges_meet_their_definition() {
        sweep(|w0, q| {
            let (w1, w2) = band_edges_f64(w0, q);
            assert!(0.0 < w1 && w1 < w0 && w0 < w2);
            close(w1 * w2, w0 * w0, w0 * w0 * 4.0 * EPS);
            close(w2 - w1, w0 / q, w2 * 4.0 * EPS);
            let bw = octaves_from_q_f64(q);
            close(libm::log2(w2 / w1), bw, (1.0 + bw) * 8.0 * EPS);
        });
    }

    #[test]
    fn round_trips() {
        sweep(|w0, q| {
            close(q_from_octaves_f64(octaves_from_q_f64(q)), q, q * 16.0 * EPS);
            let (w1, w2) = band_edges_f64(w0, q);
            let (c, d) = q_from_edges_f64(w1, w2);
            close(c, w0, w0 * 4.0 * EPS);
            close(d, q, q * (1.0 + q) * 4.0 * EPS);
        });
    }

    #[test]
    fn f32_is_close_to_f64() {
        sweep(|w0, q| {
            let (w0, q) = (w0 as f32, q as f32);
            let (w1, w2) = band_edges_f32(w0, q);
            let (x1, x2) = band_edges_f64(w0 as f64, q as f64);
            close(w1 as f64, x1, x1 * 4.0 * EPS32);
            close(w2 as f64, x2, x2 * 4.0 * EPS32);
            let bw = octaves_from_q_f32(q);
            let want = octaves_from_q_f64(q as f64);
            close(bw as f64, want, want * 4.0 * EPS32);
            let want = q_from_octaves_f64(bw as f64);
            close(q_from_octaves_f32(bw) as f64, want, want * 4.0 * EPS32);
            let (c, d) = q_from_edges_f32(w1, w2);
            let (y0, yq) = q_from_edges_f64(w1 as f64, w2 as f64);
            close(c as f64, y0, y0 * 4.0 * EPS32);
            close(d as f64, yq, yq * 4.0 * EPS32);
        });
    }

    #[test]
    fn small_and_large_q() {
        // Small q: √(1 + h²) - h loses digits, w0/k does not. In closed form, with x = 2q,
        // ω₁/ω₀ = 1/k = x/(1 + √(1 + x²)).
        let (w0, q) = (3.0, 1e-3);
        let x = 2.0 * q;
        let want = w0 * (x / (1.0 + libm::sqrt(1.0 + x * x)));
        let (w1, w2) = band_edges_f64(w0, q);
        close(w1, want, want * 8.0 * EPS);
        close(w2, w0 * w0 / want, w2 * 8.0 * EPS);
        let h = 1.0 / (2.0 * q);
        let naive = w0 * (libm::sqrt(1.0 + h * h) - h);
        assert!((naive - want).abs() > 1e3 * EPS * want, "{naive} {want}");
        // Large q: 1/k = √(1 + h²) - h, here without loss.
        let q = 1e3;
        let h = 1.0 / (2.0 * q);
        let (w1, w2) = band_edges_f64(w0, q);
        close(w1, w0 * (libm::sqrt(1.0 + h * h) - h), w0 * 8.0 * EPS);
        close(w2, w0 * (libm::sqrt(1.0 + h * h) + h), w0 * 8.0 * EPS);
    }

    #[test]
    fn band_pass_has_half_its_peak_power_at_the_edges() {
        let proto = [SectionF64 {
            n0: 1.0,
            d1: 1.0,
            d0: 1.0,
            ..Default::default()
        }];
        let proto32 = [SectionF32 {
            n0: 1.0,
            d1: 1.0,
            d0: 1.0,
            ..Default::default()
        }];
        for w0 in [0.37, 1.0, 6283.0] {
            for q in [0.3, 0.75, 1.0, 4.0, 20.0] {
                let mut bp = [SectionF64::default(); 1];
                assert_eq!(lp_to_bp_f64(&proto, w0, q, &mut bp), 1);
                close(power_f64(&bp[0], w0), 1.0, 8.0 * EPS);
                let (w1, w2) = band_edges_f64(w0, q);
                // Rounding an edge by a relative ε moves the power by up to about q·ε.
                close(power_f64(&bp[0], w1), 0.5, (1.0 + q) * 8.0 * EPS);
                close(power_f64(&bp[0], w2), 0.5, (1.0 + q) * 8.0 * EPS);
                let (w0, q) = (w0 as f32, q as f32);
                let mut bp = [SectionF32::default(); 1];
                assert_eq!(lp_to_bp_f32(&proto32, w0, q, &mut bp), 1);
                let (w1, w2) = band_edges_f32(w0, q);
                let tol = (1.0 + q as f64) * 8.0 * EPS32;
                close(power_f32(&bp[0], w1) as f64, 0.5, tol);
                close(power_f32(&bp[0], w2) as f64, 0.5, tol);
            }
        }
    }

    #[test]
    fn cookbook_sections_at_the_edges() {
        for q in [0.3, 0.75, 1.0, 4.0, 20.0] {
            let tol = (1.0 + q) * 16.0 * EPS;
            let (w1, w2) = band_edges_f64(1.0, q);
            for w in [w1, w2] {
                close(power_f64(&cookbook::band_pass_peak_f64(q), w), 0.5, tol);
                let skirt = power_f64(&cookbook::band_pass_skirt_f64(q), w);
                close(skirt, q * q / 2.0, q * q * tol);
                close(power_f64(&cookbook::notch_f64(q), w), 0.5, tol);
                for gain_db in [-12.0, 6.0] {
                    let a2 = libm::pow(10.0, gain_db / 20.0);
                    let p = power_f64(&cookbook::peaking_f64(q, gain_db), w);
                    close(p, a2, 4.0 * a2.max(1.0) * tol);
                }
            }
        }
    }

    #[test]
    fn outside_the_intended_ranges() {
        let inf = f64::INFINITY;
        assert_eq!(band_edges_f64(2.0, 0.0), (0.0, inf));
        assert_eq!(band_edges_f64(2.0, 3.6e-155), (0.0, inf));
        assert!(band_edges_f64(2.0, 3.8e-155).1.is_finite());
        assert_eq!(band_edges_f32(2.0, 2.6e-20), (0.0, f32::INFINITY));
        assert!(band_edges_f32(2.0, 2.8e-20).1.is_finite());
        assert_eq!(band_edges_f64(3.0, (1u64 << 52) as f64), (3.0, 3.0));
        assert_eq!(band_edges_f64(3.0, inf), (3.0, 3.0));
        assert_eq!(band_edges_f32(3.0, (1u32 << 23) as f32), (3.0, 3.0));
        assert_eq!(q_from_edges_f64(4.0, 4.0), (4.0, inf));
        assert!(q_from_edges_f64(4.0, 1.0).1 < 0.0);
        let (w0, q) = q_from_edges_f64(-1.0, 4.0);
        assert!(w0.is_nan() && q.is_nan());
        assert_eq!(octaves_from_q_f64(0.0), inf);
        assert_eq!(q_from_octaves_f64(0.0), inf);
        assert!(q_from_octaves_f64(2040.0) > 0.0);
        assert_eq!(q_from_octaves_f64(2050.0), 0.0);
        assert!(q_from_octaves_f32(254.0) > 0.0);
        assert_eq!(q_from_octaves_f32(260.0), 0.0);
        // The product of these edges overflows; the center does not.
        let (w0, q) = q_from_edges_f64(1e200, 4e200);
        close(w0, 2e200, 2e200 * 4.0 * EPS);
        close(q, 2.0 / 3.0, 4.0 * EPS);
        let nan = f64::NAN;
        for (a, b) in [
            band_edges_f64(nan, 1.0),
            band_edges_f64(1.0, nan),
            q_from_edges_f64(nan, 1.0),
            q_from_edges_f64(1.0, nan),
            (octaves_from_q_f64(nan), q_from_octaves_f64(nan)),
        ] {
            assert!(a.is_nan() && b.is_nan());
        }
        for (a, b) in [
            band_edges_f32(f32::NAN, 1.0),
            band_edges_f32(1.0, f32::NAN),
            q_from_edges_f32(f32::NAN, 1.0),
            q_from_edges_f32(1.0, f32::NAN),
            (octaves_from_q_f32(f32::NAN), q_from_octaves_f32(f32::NAN)),
        ] {
            assert!(a.is_nan() && b.is_nan());
        }
    }
}
