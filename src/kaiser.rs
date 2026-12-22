//! Low-pass finite impulse response (FIR) filters by the Kaiser window method: from a cutoff, the
//! width of the transition band and a stop-band attenuation, the window's shape, the filter's
//! length and its taps.
//!
//! The filter is `y[n] = Σ_{i=0}^{M} h[i]·x[n-i]`, `M` its order: it has `M + 1` taps. With `wp`
//! the end of the pass band and `ws` the start of the stop band, in radians per sample
//! (`2π·f/sample_rate`), the cutoff is `wc = (wp + ws)/2` and the transition width `dw = ws - wp`.
//! For an attenuation of `A` dB:
//!
//! ```text
//! β = 0.1102·(A - 8.7)                         for A > 50        (beta_f64)
//! β = 0.5842·(A - 21)^0.4 + 0.07886·(A - 21)   for 21 ≤ A ≤ 50
//! β = 0                                        for A < 21
//! M = (A - 8)/(2.285·dw), rounded up                             (order_f64)
//! w[i] = I₀(β·sqrt(1 - ((i - α)/α)²))/I₀(β),   α = M/2           (window_f64)
//! h[i] = w[i]·sin(wc·(i - α))/(π·(i - α)),     w[i]·wc/π at i = α (low_pass_f64)
//! ```
//!
//! `I₀` is the modified Bessel function [`bessel_i0_f64`]. [`order_f64`] returns the **order**
//! `M`; the slice to fill has length `M + 1`. For a filter that follows any target magnitude, see
//! [`fir_design`](crate::fir_design).
//!
//! ```
//! use conjure_dsp_lib::kaiser;
//!
//! // 60 dB down from 0.6π, flat up to 0.4π.
//! let pi = core::f64::consts::PI;
//! let (atten_db, cutoff, transition) = (60.0, 0.5 * pi, 0.2 * pi);
//! let order = kaiser::order_f64(atten_db, transition);
//! assert_eq!(order, 37);
//!
//! let mut taps = [0.0; 64];
//! let kernel = &mut taps[..order + 1];
//! kaiser::low_pass_f64(cutoff, kaiser::beta_f64(atten_db), kernel);
//! let dc: f64 = kernel.iter().sum(); // the gain at frequency 0
//! assert!((dc - 1.0).abs() < 1e-3);
//! ```
//!
//! # How close the filter comes
//!
//! Kaiser's formulas for `β` and `M` are empirical estimates: that the filter reaches the
//! attenuation `A` is a standard result, not proved in Lean, and holds only approximately. The same
//! ripple, `10^(-A/20)`, is meant for both bands. For `A` = 40, 60, 80 and 100, `wc` = 0.5, 1,
//! `π/2`, 2 and 2.6, and `dw` = 0.1 and 0.2, the ripple in both bands was at worst 1.1 dB above
//! that target; for `dw = 0.8`, where the filters have 19 to 52 taps, at worst 5.5 dB above
//! (measured, not proved). Where it matters, measure the filter's response; if it falls short,
//! design again with a larger `A`, computing both `β` and `M` from it.
//!
//! [`window_f32`] and [`low_pass_f32`] compute in `f64` and round each finished value once to
//! `f32`. For `A` = 130 (535 taps) and 160 (667 taps), `dw = 0.1` and `wc = 1`, the ripple was
//! 2.6 and 4.0 dB above the target with the `f64` taps, and 2.8 and 13.4 dB with the `f32` ones
//! (measured, not proved): that deep, use [`low_pass_f64`].
//!
//! On real numbers, `β ≥ 0` for every `A` (`kaiser.shape_real_nonneg`). It is continuous at `A =
//! 21` (`kaiser.shape_real_continuousAt_21`) but not at `A = 50`
//! (`kaiser.shape_real_not_continuousAt_50`), where the formula for `A > 50` starts between 0.017
//! and 0.019 above the other (`kaiser.shape_real_step_50`).
//!
//! # What is proved of the code
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Kaiser/`), under the assumptions in `proofs/README.md`,
//! libm's `pow`, `sqrt` and `sin` modeled as unknown functions; each `_f64` theorem has an `_f32`
//! counterpart, except those about the argument of `sqrt`, which `f32` shares with `f64`:
//!
//! - **The functions never fail**, for any arguments, and compute exactly the operations their
//!   documentation gives, each rounded, in that grouping (`kaiser.beta_f64_eq`,
//!   `kaiser.order_f64_eq`, `kaiser.window_f64_eq`, `kaiser.low_pass_f64_eq`).
//! - **The order** is the computed `q = (A - 8)/(2.285·dw)` rounded up exactly, for every finite
//!   `q` (`kaiser.order_f64_ceil`).
//! - **Symmetry.** For a length `L` up to `2^53`, entries `i` and `L - 1 - i` of the window, and of
//!   the filter, are the same float (`kaiser.window_f64_symm`, `kaiser.low_pass_f64_symm`; NaN bit
//!   patterns are not modeled). In exact arithmetic, the response of symmetric taps at `ω` radians
//!   per sample is `e^(-jωM/2)` times a real number (`j` the imaginary unit), a delay of `M/2`
//!   samples (`kaiser.symm_response_real`).
//! - **The argument of `sqrt`** is between 0 and 1 (`kaiser.sqrtArg_f64_mem`), exactly 0 at both
//!   ends (`kaiser.sqrtArg_f64_first`, `kaiser.sqrtArg_f64_last`) and exactly 1 at the center of an
//!   odd length (`kaiser.sqrtArg_f64_center`), for lengths from 2 to `2^53`.
//! - **The center tap** of an odd length up to `2^53` is exactly `(wc / PI) * w`, `w` the window's
//!   center entry (`kaiser.low_pass_f64_center`; in `f32`, the product computed in `f64` and then
//!   rounded). That entry is exactly 1 if libm's `sqrt` returns
//!   1 for 1 and the computed `I₀(β)` is finite (`kaiser.windowEntry_f64_center`). An even length
//!   has no center tap.
//!
//! Not proved: any bound on the rounding error of the window or the taps.
//!
//! # Ranges
//!
//! Meant for `0 < wc < π`, `0 < dw < π`, a finite `A ≥ 0`, and lengths up to `2^53`. `I₀(β)`
//! overflows for `β` above about 713.9, `A` above about 6480 dB (measured, not proved), and the
//! window is then not usable. Nothing is checked at run time; outside these ranges the results may
//! be infinite or NaN.
//!
//! # Sources
//!
//! J. F. Kaiser, "Nonrecursive digital filter design using the I0-sinh window function", *Proc.
//! 1974 IEEE International Symposium on Circuits and Systems*, 20–23, 1974 (the formulas for `β`
//! and `M`), as given in the lecture 9 notes of MIT OpenCourseWare 6.341, *Discrete-Time Signal
//! Processing*, Fall 2005, and in J. O. Smith III, *Spectral Audio Signal Processing*, W3K
//! Publishing, 2011, "Kaiser Window" and "Under the Hood of kaiserord"
//! (<https://ccrma.stanford.edu/~jos/sasp/>); the ideal low-pass is from the same book, "The Window
//! Method for FIR Filter Design".
//!
//! Call these through the module, as `kaiser::low_pass_f32`.

use crate::special::bessel_i0_f64;
use core::f64::consts::PI as PI_F64;

/// Kaiser's shape parameter `β` for a stop-band attenuation of `atten_db` dB, in `f64`:
/// `0.1102 * (atten_db - 8.7)` when `atten_db > 50.0`;
/// `0.5842 * libm::pow(d, 0.4) + 0.07886 * d` with `d = atten_db - 21.0` when
/// `21.0 <= atten_db <= 50.0`; and `0.0` otherwise, a NaN included (`kaiser.beta_f64_eq`). An
/// estimate; see the [module documentation](self).
pub fn beta_f64(atten_db: f64) -> f64 {
    if atten_db > 50.0 {
        0.1102 * (atten_db - 8.7)
    } else if atten_db >= 21.0 {
        let d = atten_db - 21.0;
        0.5842 * libm::pow(d, 0.4) + 0.07886 * d
    } else {
        0.0
    }
}

/// Kaiser's estimate of the filter order `M` for a stop-band attenuation of `atten_db` dB and a
/// transition band `transition` radians per sample wide, in `f64`. The filter then has `M + 1`
/// taps.
///
/// Computes `q = (atten_db - 8.0) / (2.285 * transition)`, `m = q as usize` (rounded toward zero;
/// 0 for a NaN or a negative `q`; at most `usize::MAX`), and returns `m + 1` if
/// `m < usize::MAX && (m as f64) < q`, else `m` (`kaiser.order_f64_eq`). For every finite `q` that
/// is `q` rounded up to a whole number, at least 0 and at most `usize::MAX`
/// (`kaiser.order_f64_ceil`). A `transition` of `0.0` gives `usize::MAX` when `atten_db > 8.0`, and
/// adding 1 to that overflows.
pub fn order_f64(atten_db: f64, transition: f64) -> usize {
    let q = (atten_db - 8.0) / (2.285 * transition);
    let m = q as usize;
    if m < usize::MAX && (m as f64) < q {
        m + 1
    } else {
        m
    }
}

/// Fills `window` with the Kaiser window of shape `beta` and length `window.len()`, in `f64`.
///
/// With `m = window.len() - 1` and `alpha = (m as f64) * 0.5`, entry `i` is
/// `bessel_i0_f64(beta * libm::sqrt(t)) / bessel_i0_f64(beta)`, where `t = 1.0 - r * r` and
/// `r = ((i as f64) - alpha) / alpha`; for a length of 1 the entry is `1.0`
/// (`kaiser.window_f64_eq`). An empty `window` is left alone.
pub fn window_f64(beta: f64, window: &mut [f64]) {
    let n = window.len();
    if n == 0 {
        return;
    }
    let alpha = ((n - 1) as f64) * 0.5;
    let i0_beta = bessel_i0_f64(beta);
    let mut i = 0;
    while i < n {
        window[i] = window_at_f64((i as f64) - alpha, alpha, beta, i0_beta);
        i += 1;
    }
}

/// Fills `kernel` with the taps of a linear-phase low-pass filter, in `f64`: the ideal low-pass of
/// cutoff `cutoff` radians per sample times the Kaiser window of shape `beta` and length
/// `kernel.len()`.
///
/// With `m = kernel.len() - 1` and `alpha = (m as f64) * 0.5`, tap `i` is `s * w`: `w` is entry `i`
/// of [`window_f64`]'s window, and, with `d = ((i as f64) - alpha).abs()`, `s` is `cutoff / PI` if
/// `d == 0.0` and `libm::sin(cutoff * d) / (PI * d)` otherwise (`kaiser.low_pass_f64_eq`). An
/// empty `kernel` is left alone.
///
/// The taps are not scaled to sum to 1: the gain at frequency 0 is only close to 1.
pub fn low_pass_f64(cutoff: f64, beta: f64, kernel: &mut [f64]) {
    let n = kernel.len();
    if n == 0 {
        return;
    }
    let alpha = ((n - 1) as f64) * 0.5;
    let i0_beta = bessel_i0_f64(beta);
    let mut i = 0;
    while i < n {
        let x = (i as f64) - alpha;
        kernel[i] = ideal_at_f64(x, cutoff) * window_at_f64(x, alpha, beta, i0_beta);
        i += 1;
    }
}

/// The Kaiser window `x` samples from its center, `alpha` being half its order and `i0_beta`
/// `I₀(beta)`.
fn window_at_f64(x: f64, alpha: f64, beta: f64, i0_beta: f64) -> f64 {
    if alpha == 0.0 {
        return 1.0;
    }
    let r = x / alpha;
    let t = 1.0 - r * r;
    bessel_i0_f64(beta * libm::sqrt(t)) / i0_beta
}

/// The ideal low-pass impulse response `x` samples from its center, computed from `|x|` so that it
/// is the same on both sides.
fn ideal_at_f64(x: f64, cutoff: f64) -> f64 {
    let d = x.abs();
    if d == 0.0 {
        cutoff / PI_F64
    } else {
        libm::sin(cutoff * d) / (PI_F64 * d)
    }
}

/// Kaiser's shape parameter `β` for a stop-band attenuation of `atten_db` dB, in `f32`:
/// `0.1102 * (atten_db - 8.7)` when `atten_db > 50.0`;
/// `0.5842 * libm::powf(d, 0.4) + 0.07886 * d` with `d = atten_db - 21.0` when
/// `21.0 <= atten_db <= 50.0`; and `0.0` otherwise, a NaN included (`kaiser.beta_f32_eq`). An
/// estimate; see the [module documentation](self).
pub fn beta_f32(atten_db: f32) -> f32 {
    if atten_db > 50.0 {
        0.1102 * (atten_db - 8.7)
    } else if atten_db >= 21.0 {
        let d = atten_db - 21.0;
        0.5842 * libm::powf(d, 0.4) + 0.07886 * d
    } else {
        0.0
    }
}

/// Kaiser's estimate of the filter order `M` for a stop-band attenuation of `atten_db` dB and a
/// transition band `transition` radians per sample wide, in `f32`. The filter then has `M + 1`
/// taps.
///
/// Computes `q = (atten_db - 8.0) / (2.285 * transition)`, `m = q as usize` (rounded toward zero;
/// 0 for a NaN or a negative `q`; at most `usize::MAX`), and returns `m + 1` if
/// `m < usize::MAX && (m as f32) < q`, else `m` (`kaiser.order_f32_eq`). For every finite `q` that
/// is `q` rounded up to a whole number, at least 0 and at most `usize::MAX`
/// (`kaiser.order_f32_ceil`). A `transition` of `0.0` gives `usize::MAX` when `atten_db > 8.0`, and
/// adding 1 to that overflows.
pub fn order_f32(atten_db: f32, transition: f32) -> usize {
    let q = (atten_db - 8.0) / (2.285 * transition);
    let m = q as usize;
    if m < usize::MAX && (m as f32) < q {
        m + 1
    } else {
        m
    }
}

/// Fills `window` with the Kaiser window of shape `beta` and length `window.len()`, in `f32`:
/// each entry is that of [`window_f64`] for the same length and `beta as f64`, computed in `f64`
/// and then rounded to `f32` (`kaiser.window_f32_eq`). An empty `window` is left alone.
pub fn window_f32(beta: f32, window: &mut [f32]) {
    let n = window.len();
    if n == 0 {
        return;
    }
    let beta = beta as f64;
    let alpha = ((n - 1) as f64) * 0.5;
    let i0_beta = bessel_i0_f64(beta);
    let mut i = 0;
    while i < n {
        window[i] = window_at_f64((i as f64) - alpha, alpha, beta, i0_beta) as f32;
        i += 1;
    }
}

/// Fills `kernel` with the taps of a linear-phase low-pass filter, in `f32`: each tap is that of
/// [`low_pass_f64`] for the same length, `cutoff as f64` and `beta as f64`, computed in `f64` and
/// then rounded to `f32` (`kaiser.low_pass_f32_eq`). An empty `kernel` is left alone.
///
/// The taps are not scaled to sum to 1: the gain at frequency 0 is only close to 1.
pub fn low_pass_f32(cutoff: f32, beta: f32, kernel: &mut [f32]) {
    let n = kernel.len();
    if n == 0 {
        return;
    }
    let (cutoff, beta) = (cutoff as f64, beta as f64);
    let alpha = ((n - 1) as f64) * 0.5;
    let i0_beta = bessel_i0_f64(beta);
    let mut i = 0;
    while i < n {
        let x = (i as f64) - alpha;
        kernel[i] = (ideal_at_f64(x, cutoff) * window_at_f64(x, alpha, beta, i0_beta)) as f32;
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::f32::consts::PI as PI_F32;

    const MAX: usize = 1024;

    fn window64(n: usize, beta: f64) -> [f64; MAX] {
        let mut w = [0.0; MAX];
        window_f64(beta, &mut w[..n]);
        w
    }

    fn window32(n: usize, beta: f32) -> [f32; MAX] {
        let mut w = [0.0; MAX];
        window_f32(beta, &mut w[..n]);
        w
    }

    fn low_pass64(n: usize, cutoff: f64, beta: f64) -> [f64; MAX] {
        let mut h = [0.0; MAX];
        low_pass_f64(cutoff, beta, &mut h[..n]);
        h
    }

    fn low_pass32(n: usize, cutoff: f32, beta: f32) -> [f32; MAX] {
        let mut h = [0.0; MAX];
        low_pass_f32(cutoff, beta, &mut h[..n]);
        h
    }

    /// The specification of A. V. Oppenheim, R. W. Schafer and J. R. Buck, *Discrete-Time Signal
    /// Processing*, 2nd ed., 1999, §7.3: pass band to 0.4π, stop band from 0.6π, ripple 0.001, so
    /// 60 dB. The expected values follow from the formulas: 0.1102·51.3 and ⌈52/(2.285·0.2π)⌉ =
    /// ⌈36.22⌉.
    #[test]
    fn oppenheim_schafer_buck_low_pass() {
        assert!((beta_f64(60.0) - 5.65326).abs() < 1e-12);
        assert_eq!(order_f64(60.0, 0.6 * PI_F64 - 0.4 * PI_F64), 37);
        assert!((beta_f32(60.0) - 5.65326).abs() < 1e-6);
        assert_eq!(order_f32(60.0, 0.6 * PI_F32 - 0.4 * PI_F32), 37);
    }

    #[test]
    fn beta_matches_the_closed_forms() {
        // x^0.4 as the fifth root of x².
        let mid = |a: f64| {
            let d = a - 21.0;
            0.5842 * libm::exp(libm::log(d * d) / 5.0) + 0.07886 * d
        };
        let high = |a: f64| 0.1102 * (a - 8.7);
        for (a, expected) in [
            (20.0, 0.0),
            (21.0, 0.0),
            (30.0, mid(30.0)),
            (50.0, mid(50.0)),
            (50.0001, high(50.0001)),
            (90.0, high(90.0)),
        ] {
            assert!((beta_f64(a) - expected).abs() <= 1e-14, "A = {a}");
            assert!(
                (beta_f32(a as f32) as f64 - expected).abs() <= 1e-6,
                "A = {a}"
            );
        }
        let step = beta_f64(50.0 + 1e-12) - beta_f64(50.0);
        assert!(step > 0.017 && step < 0.019, "{step}");
        assert_eq!(beta_f64(f64::NAN), 0.0);
        assert_eq!(beta_f32(f32::NAN), 0.0);
    }

    #[test]
    fn order_rounds_up() {
        let dw = 0.1;
        for k in 1..300 {
            let near = 8.0 + 2.285 * dw * k as f64;
            for a in [
                near.next_down(),
                near,
                near.next_up(),
                near - 0.01,
                near + 0.01,
            ] {
                let q = (a - 8.0) / (2.285 * dw);
                assert_eq!(order_f64(a, dw), libm::ceil(q) as usize, "q = {q}");
            }
            assert_eq!(order_f64(near - 0.01, dw), k);
            assert_eq!(order_f64(near + 0.01, dw), k + 1);
            let (near, dw) = (near as f32, dw as f32);
            for a in [
                near.next_down(),
                near,
                near.next_up(),
                near - 0.01,
                near + 0.01,
            ] {
                let q = (a - 8.0) / (2.285 * dw);
                assert_eq!(order_f32(a, dw), libm::ceilf(q) as usize, "q = {q}");
            }
        }
    }

    #[test]
    fn order_edge_cases() {
        assert_eq!(order_f64(8.0, 0.1), 0);
        assert_eq!(order_f64(7.0, 0.1), 0);
        assert_eq!(order_f64(60.0, -0.1), 0);
        assert_eq!(order_f64(f64::NAN, 0.1), 0);
        assert_eq!(order_f64(60.0, f64::NAN), 0);
        assert_eq!(order_f64(8.0, 0.0), 0); // 0/0
        assert_eq!(order_f64(f64::NEG_INFINITY, 0.1), 0);
        assert_eq!(order_f64(60.0, 0.0), usize::MAX);
        assert_eq!(order_f64(60.0, 1e-300), usize::MAX);
        assert_eq!(order_f64(8.0 + 1e-9, 1.0), 1);
        assert_eq!(order_f32(8.0, 0.1), 0);
        assert_eq!(order_f32(7.0, 0.1), 0);
        assert_eq!(order_f32(f32::NAN, 0.1), 0);
        assert_eq!(order_f32(60.0, 0.0), usize::MAX);
        assert_eq!(order_f32(60.0, 1e-30), usize::MAX);
    }

    #[test]
    fn window_and_taps_are_symmetric() {
        for n in [1, 2, 3, 4, 5, 8, 37, 38, 255, 256, 1001, 1024] {
            for beta in [0.0, 0.5, 5.65326, 12.0] {
                let w = window64(n, beta);
                let v = window32(n, beta as f32);
                let h = low_pass64(n, 1.1, beta);
                let g = low_pass32(n, 1.1, beta as f32);
                for i in 0..n {
                    let j = n - 1 - i;
                    assert_eq!(w[i].to_bits(), w[j].to_bits());
                    assert_eq!(v[i].to_bits(), v[j].to_bits());
                    assert_eq!(h[i].to_bits(), h[j].to_bits());
                    assert_eq!(g[i].to_bits(), g[j].to_bits());
                }
            }
        }
    }

    #[test]
    fn window_center_ends_and_shape() {
        for beta in [0.0, 1.0, 5.65326, 12.0] {
            for n in [2, 3, 38, 101] {
                let w = window64(n, beta);
                let v = window32(n, beta as f32);
                assert_eq!(w[0], 1.0 / bessel_i0_f64(beta));
                assert_eq!(v[0], (1.0 / bessel_i0_f64(beta as f32 as f64)) as f32);
                if n % 2 == 1 {
                    assert_eq!(w[n / 2], 1.0);
                    assert_eq!(v[n / 2], 1.0);
                }
                for i in 0..n {
                    // Smith, "Kaiser Window": n = i - M/2, divided by M/2.
                    let x = (2.0 * i as f64) / (n as f64 - 1.0) - 1.0;
                    let t = f64::max(0.0, (1.0 - x) * (1.0 + x));
                    let expected = bessel_i0_f64(beta * libm::sqrt(t)) / bessel_i0_f64(beta);
                    assert!((w[i] - expected).abs() <= 1e-14);
                    assert!((v[i] as f64 - expected).abs() <= 2e-6);
                }
            }
        }
    }

    #[test]
    fn short_lengths() {
        window_f64(5.0, &mut []);
        window_f32(5.0, &mut []);
        low_pass_f64(1.0, 5.0, &mut []);
        low_pass_f32(1.0, 5.0, &mut []);
        assert_eq!(window64(1, 5.0)[..2], [1.0, 0.0]);
        assert_eq!(window32(1, 5.0)[..2], [1.0, 0.0]);
        assert_eq!(low_pass64(1, 1.0, 5.0)[0], 1.0 / PI_F64);
        assert_eq!(low_pass32(1, 1.0, 5.0)[0], 1.0 / PI_F32);
    }

    #[test]
    fn taps_match_the_closed_form() {
        for n in [2, 5, 38, 101] {
            for wc in [0.3, 0.5 * PI_F64, 2.6] {
                let h = low_pass64(n, wc, 5.65326);
                let g = low_pass32(n, wc as f32, 5.65326);
                let w = window64(n, 5.65326);
                for i in 0..n {
                    let k = 2.0 * i as f64 - (n as f64 - 1.0); // twice the distance to the center
                    let s = if k == 0.0 {
                        wc / PI_F64
                    } else {
                        2.0 * libm::sin(0.5 * wc * k) / (PI_F64 * k)
                    };
                    assert!((h[i] - s * w[i]).abs() <= 1e-14, "n = {n}, i = {i}");
                    assert!((g[i] as f64 - s * w[i]).abs() <= 1e-6, "n = {n}, i = {i}");
                }
            }
        }
    }

    /// `β = 0` gives the rectangular window, so the taps are the ideal response cut off after
    /// `M/2` samples on each side. The sum of what is left out is at most about
    /// `2/(π·M·sin(wc/2))`.
    #[test]
    fn unwindowed_gain_at_dc_approaches_one() {
        for wc in [0.3, 1.0, 2.5] {
            for n in [101, 400, 1001] {
                let h = low_pass64(n, wc, 0.0);
                let dc: f64 = h[..n].iter().sum();
                let tol = 2.0 / (PI_F64 * (n - 1) as f64 * libm::sin(0.5 * wc));
                assert!((dc - 1.0).abs() <= tol, "wc = {wc}, n = {n}: {dc}");
            }
        }
    }

    /// How many dB the filter `h` falls short of `atten_db`, in the worse of the two bands. The
    /// response is a direct sum, at `8·n` frequencies and the two band edges.
    fn shortfall(h: &[f64], wc: f64, dw: f64, atten_db: f64) -> f64 {
        let n = h.len();
        let (wp, ws) = (wc - 0.5 * dw, wc + 0.5 * dw);
        let mut worst = 0.0f64;
        for k in 0..=8 * n + 2 {
            let w = match k {
                0 => wp,
                1 => ws,
                _ => PI_F64 * (k - 2) as f64 / (8 * n) as f64,
            };
            if w > wp && w < ws {
                continue;
            }
            let mut gain = 0.0; // the taps are symmetric, so the response is real up to a delay
            for (i, x) in h.iter().enumerate() {
                gain += x * libm::cos(w * (i as f64 - 0.5 * (n - 1) as f64));
            }
            assert!(gain.is_finite());
            let ideal = if w <= wp { 1.0 } else { 0.0 };
            worst = worst.max((gain - ideal).abs());
        }
        atten_db + 20.0 * libm::log10(worst)
    }

    /// The largest shortfall over attenuations of 40 to 100 dB and cutoffs of 0.5 to 2.6, for
    /// `f64` and `f32` taps.
    fn worst_shortfall(dw: f64) -> f64 {
        let mut worst = f64::NEG_INFINITY;
        for atten_db in [40.0, 60.0, 80.0, 100.0] {
            for wc in [0.5, 1.0, 0.5 * PI_F64, 2.0, 2.6] {
                let n = order_f64(atten_db, dw) + 1;
                let h = low_pass64(n, wc, beta_f64(atten_db));
                worst = worst.max(shortfall(&h[..n], wc, dw, atten_db));

                let n = order_f32(atten_db as f32, dw as f32) + 1;
                let g = low_pass32(n, wc as f32, beta_f32(atten_db as f32));
                let g = g.map(|x| x as f64);
                worst = worst.max(shortfall(&g[..n], wc, dw, atten_db));
            }
        }
        worst
    }

    /// Kaiser's formulas are estimates, so some filters miss the target by a little.
    #[test]
    fn response_is_near_the_target() {
        for dw in [0.1, 0.2] {
            let short = worst_shortfall(dw);
            assert!(short <= 1.1, "dw = {dw}: {short} dB");
        }
    }

    /// Short filters (19 to 52 taps) can miss it by more.
    #[test]
    fn response_of_short_filters() {
        let short = worst_shortfall(0.8);
        assert!(short <= 5.5, "{short} dB");
    }

    /// The module documentation's figures: rounding the taps to `f32` limits the attenuation, but
    /// only far down.
    #[test]
    fn attenuation_of_f32_taps() {
        let (dw, wc) = (0.1, 1.0);
        for (atten_db, n, want64, want32) in [(130.0, 535, 2.6, 2.8), (160.0, 667, 4.0, 13.4)] {
            assert_eq!(order_f64(atten_db, dw) + 1, n);
            assert_eq!(order_f32(atten_db as f32, dw as f32) + 1, n);
            let h = low_pass64(n, wc, beta_f64(atten_db));
            let g = low_pass32(n, wc as f32, beta_f32(atten_db as f32)).map(|x| x as f64);
            let short64 = shortfall(&h[..n], wc, dw, atten_db);
            let short32 = shortfall(&g[..n], wc, dw, atten_db);
            assert!((short64 - want64).abs() <= 0.1, "f64: {short64} dB");
            assert!((short32 - want32).abs() <= 0.1, "f32: {short32} dB");
        }
    }

    #[test]
    fn f32_taps_are_near_the_f64_taps() {
        for n in [38, 201, 1000] {
            for wc in [0.2, 1.5, 3.0] {
                let h = low_pass64(n, wc, 5.65326);
                let g = low_pass32(n, wc as f32, 5.65326);
                for i in 0..n {
                    assert!((g[i] as f64 - h[i]).abs() <= 1e-6, "{} {}", g[i], h[i]);
                }
            }
        }
    }

    /// The `f32` window and taps are the `f64` ones for the same arguments, rounded once.
    #[test]
    fn f32_results_are_rounded_f64_results() {
        for n in [1, 2, 38, 201, 1000] {
            for beta in [0.0f32, 1.3, 5.65326, 13.4] {
                let (w, v) = (window64(n, beta as f64), window32(n, beta));
                for wc in [0.2f32, 1.5, 3.0] {
                    let h = low_pass64(n, wc as f64, beta as f64);
                    let g = low_pass32(n, wc, beta);
                    for i in 0..n {
                        assert_eq!(v[i].to_bits(), (w[i] as f32).to_bits());
                        assert_eq!(g[i].to_bits(), (h[i] as f32).to_bits());
                    }
                }
            }
        }
    }

    #[test]
    fn bessel_overflow() {
        assert!(window64(3, 713.9)[1] == 1.0 && !(window64(3, 714.0)[1] == 1.0));
        assert!(window32(3, 713.9)[1] == 1.0 && !(window32(3, 714.0)[1] == 1.0));
        assert!(beta_f64(6480.0) < 713.9 && beta_f64(6490.0) > 714.0);
        assert!(beta_f32(6480.0) < 713.9 && beta_f32(6490.0) > 714.0);
    }
}
