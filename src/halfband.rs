// This file is a port of the coefficient designer and of the portable (FPU) resamplers of HIIR 1.50
// by Laurent de Soras (https://ldesoras.fr/prod.html#src_hiir), distributed under the following
// license.
//
//             DO WHAT THE FUCK YOU WANT TO PUBLIC LICENSE
//                     Version 2, December 2004
//
//  Copyright (C) 2004 Sam Hocevar <sam@hocevar.net>
//
//  Everyone is permitted to copy and distribute verbatim or modified
//  copies of this license document, and changing it is allowed as long
//  as the name is changed.
//
//             DO WHAT THE FUCK YOU WANT TO PUBLIC LICENSE
//    TERMS AND CONDITIONS FOR COPYING, DISTRIBUTION AND MODIFICATION
//
//   0. You just DO WHAT THE FUCK YOU WANT TO.
//

//! Half-band low-pass filter for doubling or halving the sample rate, as two chains of
//! first-order all-pass cells that run at the lower rate.
//!
//! ```text
//! A0(z) = Π_{k even} (a_k + z⁻²)/(1 + a_k·z⁻²)
//! A1(z) = z⁻¹·Π_{k odd} (a_k + z⁻²)/(1 + a_k·z⁻²)
//! H(z)  = ½·(A0(z) + A1(z))      (low-pass; ½·(A0(z) - A1(z)) is the high-pass)
//! ```
//!
//! `z` is the frequency variable at the higher rate `fs`, and `a_0, a_1, …` are the coefficients:
//! even indices belong to the first path, odd ones to the second.
//!
//! This is a port of the coefficient designer (`PolyphaseIir2Designer`) and the portable resamplers
//! (`StageProcTpl`, `Upsampler2xTpl`, `Downsampler2xTpl`, the `Fpu` versions) of HIIR 1.50 by
//! Laurent de Soras (<https://ldesoras.fr/prod.html#src_hiir>), under the Do What The Fuck You
//! Want To Public License, Version 2. HIIR cites R. A. Valenzuela and A. G. Constantinides,
//! "Digital signal processing schemes for efficient interpolation and decimation", *IEE Proceedings
//! G*, vol. 130, no. 6, pp. 225–235, December 1983, <https://doi.org/10.1049/ip-g-1.1983.0044>.
//!
//! ```
//! use conjure_dsp_lib::halfband;
//!
//! let mut coeffs = [0.0; 8];
//! halfband::design_for_count_f64(0.04, &mut coeffs); // about 99 dB of stop-band attenuation
//!
//! // One pair of state arrays per filter and per channel; zero is silence.
//! let (mut up_x1, mut up_y1) = ([0.0; 8], [0.0; 8]);
//! let (mut down_x1, mut down_y1) = ([0.0; 8], [0.0; 8]);
//!
//! let mut block = [0.5; 32];
//! let mut twice = [0.0; 64];
//! halfband::upsample_f64(&coeffs, &mut up_x1, &mut up_y1, &block, &mut twice);
//! for x in twice.iter_mut() {
//!     *x = *x / (1.0 + x.abs()); // the stage to run at twice the rate
//! }
//! halfband::downsample_f64(&coeffs, &mut down_x1, &mut down_y1, &twice, &mut block);
//! ```
//!
//! # Processing
//!
//! Cell `i` keeps its previous input `x1[i]` and output `y1[i]`, and turns `s` into
//! `t = (s - y1[i]) * coeffs[i] + x1[i]`; then `x1[i] = s`, `y1[i] = t`. This is the filter of
//! [`allpass1`](crate::allpass1) at the lower rate. The cells run in index order, the even ones on
//! the first path `p0` and the odd ones on the second, `p1`:
//!
//! - upsampling `u`: both paths start from `u`; the two outputs are `p0`, then `p1`;
//! - downsampling the pair `(u0, u1)`: `p0` starts from `u1` and `p1` from `u0`; the output is
//!   `0.5 * (p0 + p1)`;
//! - splitting the pair: `low = (p0 + p1) * 0.5`, the downsampled signal, and `high = p0 - low`,
//!   the upper half-band, whose spectrum comes out reversed: `fs/2` lands on 0 (a standard result,
//!   not proved in Lean).
//!
//! The number of cells is the length of the shortest of `coeffs`, `x1` and `y1`; entries past it
//! are neither read nor written. The caller owns the state arrays, one pair per filter and channel.
//! The code computes exactly this and never fails, for any arguments and any slice lengths
//! (`halfband.upsample_f64_spec`, `halfband.downsample_f64_spec`,
//! `halfband.downsample_split_f64_spec` and the `_step` ones), under the assumptions in
//! `proofs/README.md`.
//!
//! **Constant input.** When every cell's `x1` and `y1` equal the same finite `v`, every coefficient
//! is finite and `v` is not `-0.0`, an input of `v` leaves the state unchanged and gives exactly
//! `v`: the upsampler gives `(v, v)` (`halfband.upsample_step_f64_const`), and the downsampler `v`
//! when `v + v` does not overflow (`halfband.downsample_step_f64_const`). With `v = +0.0`: silence
//! in gives silence out.
//!
//! **In exact arithmetic**, for real coefficients and from a zero state:
//!
//! - the upsampler's output is `2·H` applied to the input with a zero put after each sample
//!   (`halfband.upsample_real_polyphase`), and the downsampler's is `H` applied to the input, of
//!   which the samples of odd index (from 0) are kept (`halfband.downsample_real_polyphase`; the
//!   high band likewise, `halfband.downsample_split_real_polyphase`);
//! - upsampling and then downsampling with the same coefficients is an all-pass filter at the lower
//!   rate, the product of every cell, and the high band is then 0 (`halfband.round_trip_real`);
//! - where no denominator is zero, `|A0| = |A1| = 1` on the unit circle, so the squared magnitudes
//!   of the low-pass and the high-pass add up to 1 (`halfband.power_complementary_real`);
//! - `H = 1` at 0 and `H = 0` at `fs/2` when no coefficient is -1, and `|H|² = ½` at `fs/4` when
//!   none is 1 (`halfband.transfer_real_dc`, `transfer_real_nyquist`,
//!   `normSq_transfer_real_quarter`);
//! - for `|a_k| < 1` every pole is inside the unit circle (`halfband.pole_real_norm_lt_one`).
//!
//! **Error bound.** From a zero state, for coefficients below 1 in size with a little room for
//! rounding and inputs of limited size, each output is within a stated distance of exact arithmetic
//! on the stored coefficients and inputs, for a block of any length
//! (`halfband.upsample_f64_block_error`, `halfband.downsample_f64_block_error`; the conditions and
//! the bound are in `proofs/README.md`). Each cell can amplify the error of its input by up to
//! `1 + 2·|a|`, so the bound is loose for long chains.
//!
//! **Phase.** The delay varies with frequency. To double the rate with the same delay at every
//! frequency (linear phase), use [`interp2`](crate::interp2) with a symmetric filter.
//!
//! With the `std` feature, the `_fma_` versions compute each cell as
//! `t = coeffs[i].mul_add(s - y1[i], x1[i])`, one fused multiply-add
//! (`halfband.upsample_fma_f64_spec` and the others). No error bound is stated for them.
//!
//! # Design
//!
//! The designer is `f64` only; for `f32` processing, round its coefficients with `as f32`. The
//! *transition* `tb` is the width of the transition band as a fraction of `fs`, centered on `fs/4`,
//! and the attenuation is in dB; they are meant for `0 < tb < 1/2` and an attenuation above 0.
//! Outside those ranges results may be infinite or NaN. Nothing is checked at run time.
//!
//! ```text
//! k = tan((1 - 2·tb)·π/4)²,   s = (1 - k²)^(1/4),   e = ½·(1 - s)/(1 + s)
//! q = e·(1 + e⁴·(2 + e⁴·(15 + 150·e⁴)))
//!
//! num = q^(1/4)·Σ_{j≥0} (-1)^j·q^(j(j+1))·sin((2j+1)·c·π/n)       c = i + 1,  n = 2·count + 1
//! den = ½ + Σ_{j≥1} (-1)^j·q^(j²)·cos(2j·c·π/n)
//! w = num/den,   x = √((1 - w²·k)·(1 - w²/k))/(1 + w²),   a_i = (1 - x)/(1 + x)
//! ```
//!
//! `q` is the nome of the modulus `k`, by the series of eqs. 19.5.6 and 19.5.7 of F. W. J. Olver et
//! al. (eds.), *NIST Digital Library of Mathematical Functions* (DLMF),
//! <https://dlmf.nist.gov/19.5>, cut off after its fourth term; `num` and `den` are half the theta
//! functions `θ1` and `θ4` of eqs. 20.2.1 and 20.2.4 at `c·π/n`, <https://dlmf.nist.gov/20.2>
//! (worked out outside Lean, not proved). Each series stops after the first term of size at most
//! `1e-100`, or after 64 terms, where HIIR has no cap. For `0 < tb < 1/2`, `q` stays below 0.62, so
//! the cap is never reached (worked out outside Lean, not proved).
//!
//! The designer computes exactly the operations written in its functions' documentation and never
//! fails, given that libm's functions never panic (`halfband.design_f64_spec` and the others). That
//! the coefficients give the stated attenuation and transition, and that they lie in `[0, 1)`, is
//! measured, not proved. For `tb` of 0.01, 0.0343747, 0.1 and 0.3 and up to 8 coefficients, the
//! stop band, from `fs·(1/4 + tb/2)` to `fs/2`, stays below `-attenuation_f64(count, tb)` dB within
//! `1e-3` dB plus `2e-14` in magnitude, at 2000 frequencies (measured, not proved).
//!
//! # Limits of the design
//!
//! With a narrow transition and many coefficients the filter falls short of the designed
//! attenuation, [`attenuation_f64`]. The cause is that the series for `q` is cut off after its
//! fourth term, as in HIIR: 24 coefficients at `tb = 0.001` reach 98.98 dB, and the same design
//! with an accurate `q` reaches the designed 140.87 dB (measured, not proved). With 1 to 40
//! coefficients the highest attenuation reached is the one below, so more coefficients do not help;
//! a wider transition does (measured, not proved):
//!
//! | `tb` | lowest designed attenuation missed by more than 0.1 dB | highest attenuation reached |
//! |---|---|---|
//! | 0.0001 | 28.0 dB | 54.0 dB |
//! | 0.001 | 68.9 dB | 99.6 dB |
//! | 0.003 | 103.8 dB | 134.8 dB |
//! | 0.01 | 157.6 dB | 192.2 dB |
//!
//! So [`coeff_count_f64`] and [`design_f64`] can return a count that does not reach the attenuation
//! asked for: for 100 dB at `tb = 0.001` they return 18 coefficients, which reach 97.0 dB
//! (measured, not proved).
//!
//! In `f32`, rounding the coefficients also limits the attenuation: 8 coefficients at `tb = 0.01`
//! reach 69.1 dB of the designed 69.2, 12 at 0.0343747 reach 133.2 of 142.4, and 24 at 0.01 reach
//! 123.7 of 210.7 (the response computed in `f64` from the rounded coefficients; measured, not
//! proved).
//!
//! Call these through the module, as `halfband::upsample_f32`.

use core::f64::consts::PI;

/// The most terms of each series that [`design_f64`] sums.
const MAX_TERMS: usize = 64;

/// The modulus and the nome `(k, q)` of a transition width: with
/// `t = libm::tan((1.0 - transition * 2.0) * PI / 4.0)`, `k = t * t`,
/// `s = libm::pow(1.0 - k * k, 0.25)`, `e = 0.5 * (1.0 - s) / (1.0 + s)`, `e2 = e * e` and
/// `e4 = e2 * e2`, `q = e * (1.0 + e4 * (2.0 + e4 * (15.0 + 150.0 * e4)))`
/// (`halfband.transition_params_f64_eq`).
fn transition_params_f64(transition: f64) -> (f64, f64) {
    let t = libm::tan((1.0 - transition * 2.0) * PI / 4.0);
    let k = t * t;
    let s = libm::pow(1.0 - k * k, 0.25);
    let e = 0.5 * (1.0 - s) / (1.0 + s);
    let e2 = e * e;
    let e4 = e2 * e2;
    let q = e * (1.0 + e4 * (2.0 + e4 * (15.0 + 150.0 * e4)));
    (k, q)
}

/// The coefficient count for an attenuation, from the nome `q`; see [`coeff_count_f64`].
fn count_from_nome_f64(attenuation_db: f64, q: f64) -> usize {
    let p = libm::pow(10.0, -attenuation_db / 10.0);
    let r = p / (1.0 - p);
    let order = libm::ceil(libm::log(r * r / 16.0) / libm::log(q)) as usize;
    // The order is made odd (one more if it is even), at least 3, and is `2 * count + 1`.
    let count = order / 2;
    if count == 0 {
        1
    } else {
        count
    }
}

/// `x` to the power `n` by repeated squaring: from `z = 1.0`, while `n > 0`, `z = z * x` if `n` is
/// odd, then `n = n / 2` and `x = x * x`; returns `z`.
fn powi_f64(x: f64, n: usize) -> f64 {
    let mut x = x;
    let mut n = n;
    let mut z = 1.0;
    while n > 0 {
        if n % 2 == 1 {
            z *= x;
        }
        n /= 2;
        x *= x;
    }
    z
}

/// The sine series of the numerator, `Σ_{j≥0} (-1)^j·q^(j(j+1))·sin((2j+1)·c·π/n)`: term `j` is
/// `powi_f64(q, j * (j + 1)) * (libm::sin((2 * j + 1) as f64 * c * PI / n) * sign)`.
fn series_num_f64(q: f64, n: f64, c: f64) -> f64 {
    let mut sum = 0.0;
    let mut sign = 1.0;
    let mut j = 0;
    let mut more = true;
    while more && j < MAX_TERMS {
        let angle = (2 * j + 1) as f64 * c * PI / n;
        let term = powi_f64(q, j * (j + 1)) * (libm::sin(angle) * sign);
        sum += term;
        sign = -sign;
        j += 1;
        more = term.abs() > 1e-100;
    }
    sum
}

/// The cosine series of the denominator, `Σ_{j≥1} (-1)^j·q^(j²)·cos(2j·c·π/n)`: term `j` is
/// `powi_f64(q, j * j) * (libm::cos((2 * j) as f64 * c * PI / n) * sign)`.
fn series_den_f64(q: f64, n: f64, c: f64) -> f64 {
    let mut sum = 0.0;
    let mut sign = -1.0;
    let mut j = 1;
    let mut more = true;
    while more && j <= MAX_TERMS {
        let angle = (2 * j) as f64 * c * PI / n;
        let term = powi_f64(q, j * j) * (libm::cos(angle) * sign);
        sum += term;
        sign = -sign;
        j += 1;
        more = term.abs() > 1e-100;
    }
    sum
}

/// Coefficient `index` of a filter of order `n`: with `c = (index + 1) as f64`,
/// `num = series_num_f64(q, n, c) * libm::pow(q, 0.25)`, `den = series_den_f64(q, n, c) + 0.5`,
/// `w = num / den`, `w2 = w * w` and
/// `x = libm::sqrt((1.0 - w2 * k) * (1.0 - w2 / k)) / (1.0 + w2)`, returns `(1.0 - x) / (1.0 + x)`.
fn coeff_f64(index: usize, k: f64, q: f64, n: f64) -> f64 {
    let c = (index + 1) as f64;
    let num = series_num_f64(q, n, c) * libm::pow(q, 0.25);
    let den = series_den_f64(q, n, c) + 0.5;
    let w = num / den;
    let w2 = w * w;
    let x = libm::sqrt((1.0 - w2 * k) * (1.0 - w2 / k)) / (1.0 + w2);
    (1.0 - x) / (1.0 + x)
}

/// The number of coefficients designed for a stop-band attenuation of at least `attenuation_db`
/// with a transition band of width `transition` (a fraction of the higher sample rate); at least 1.
///
/// With `q` the nome of the [module documentation](self#design), `p = libm::pow(10.0,
/// -attenuation_db / 10.0)` and `r = p / (1.0 - p)`, the order is `libm::ceil(libm::log(r * r /
/// 16.0) / libm::log(q)) as usize` (Rust's conversion: a negative number or a NaN gives 0, and one
/// too large `usize::MAX`), and the count is that order divided by 2, rounded down, or 1 if that is
/// 0 (`halfband.coeff_count_f64_eq`). For an attenuation so small that HIIR's count comes out
/// negative, this returns 1. With a narrow transition the filter can fall short of the attenuation:
/// see [Limits of the design](self#limits-of-the-design).
pub fn coeff_count_f64(attenuation_db: f64, transition: f64) -> usize {
    let (_, q) = transition_params_f64(transition);
    count_from_nome_f64(attenuation_db, q)
}

/// The designed stop-band attenuation in dB of a filter of `coeff_count` coefficients with a
/// transition band of width `transition` (a fraction of the higher sample rate).
///
/// With `q` the nome of the [module documentation](self#design), `n = 2.0 * (coeff_count as f64) +
/// 1.0` and `r = 4.0 * libm::exp(n * 0.5 * libm::log(q))`, returns `-10.0 * libm::log10(r / (1.0 +
/// r))` (`halfband.attenuation_f64_eq`). With a narrow transition and many coefficients the filter
/// does not reach it: see [Limits of the design](self#limits-of-the-design).
pub fn attenuation_f64(coeff_count: usize, transition: f64) -> f64 {
    let (_, q) = transition_params_f64(transition);
    let n = 2.0 * coeff_count as f64 + 1.0;
    let r = 4.0 * libm::exp(n * 0.5 * libm::log(q));
    -10.0 * libm::log10(r / (1.0 + r))
}

/// Fills the first `filled` entries of `coeffs` with those of a filter of `count` coefficients.
fn fill_f64(coeffs: &mut [f64], filled: usize, count: usize, k: f64, q: f64) {
    let n = 2.0 * count as f64 + 1.0;
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < filled {
        coeffs[i] = coeff_f64(i, k, q, n);
        i += 1;
    }
}

/// Designs a filter for a stop-band attenuation of `attenuation_db` and a transition band of width
/// `transition` (a fraction of the higher sample rate): returns the number of coefficients it
/// needs, `count = coeff_count_f64(attenuation_db, transition)`, and writes the first `min(count,
/// coeffs.len())` of them, leaving the rest of `coeffs` unchanged (`halfband.design_f64_spec`).
/// When the result is more than `coeffs.len()`, the coefficients written are not a complete filter.
/// With a narrow transition the filter can fall short of the attenuation: see [Limits of the
/// design](self#limits-of-the-design).
///
/// Coefficient `i` is computed as the [module documentation](self#design) says, with the order of a
/// filter of `count` coefficients, `n = 2.0 * (count as f64) + 1.0`. Each product and quotient
/// there is taken from left to right, the angles as `((2 * j + 1) as f64) * c * PI / n` and `((2 *
/// j) as f64) * c * PI / n`, and the powers of `q` by repeated squaring (`halfband.coeff_f64_eq`).
pub fn design_f64(attenuation_db: f64, transition: f64, coeffs: &mut [f64]) -> usize {
    let (k, q) = transition_params_f64(transition);
    let count = count_from_nome_f64(attenuation_db, q);
    let filled = if count < coeffs.len() {
        count
    } else {
        coeffs.len()
    };
    fill_f64(coeffs, filled, count, k, q);
    count
}

/// Designs a filter of `coeffs.len()` coefficients with a transition band of width `transition` (a
/// fraction of the higher sample rate), and fills `coeffs` with them
/// (`halfband.design_for_count_f64_spec`). Its designed attenuation is
/// `attenuation_f64(coeffs.len(), transition)`. The coefficients are computed as in [`design_f64`],
/// and the filter can fall short of that attenuation in the same way: see [Limits of the
/// design](self#limits-of-the-design).
pub fn design_for_count_f64(transition: f64, coeffs: &mut [f64]) {
    let (k, q) = transition_params_f64(transition);
    let count = coeffs.len();
    fill_f64(coeffs, count, count, k, q);
}

/// The group delay of one cell, `(a + z⁻²)/(1 + a·z⁻²)`, in samples at the higher rate, at the
/// frequency `f_fs` as a fraction of that rate:
/// `2.0 * (1.0 - a * a) / (a * a + 2.0 * a * libm::cos(2.0 * w) + 1.0)` with `w = 2.0 * PI * f_fs`
/// (`halfband.cell_group_delay_f64_eq`). That this is the group delay is a standard result, not
/// proved in Lean.
///
/// In the pass band, where the two paths are nearly equal, the group delay of the whole filter `H`
/// is close to the sum over the cells of even index (measured, not proved: for the 8 coefficients
/// of `transition` 0.0343747, within 0.02 samples at `f_fs = 0.01`). [`upsample_f64`] has that
/// delay; [`downsample_f64`] has one sample at the higher rate less, since it keeps the samples of
/// odd index.
pub fn cell_group_delay_f64(a: f64, f_fs: f64) -> f64 {
    let w = 2.0 * PI * f_fs;
    let a2 = a * a;
    2.0 * (1.0 - a2) / (a2 + 2.0 * a * libm::cos(2.0 * w) + 1.0)
}

/// The number of cells: the smallest of the three lengths.
#[inline]
fn cell_count(coeffs: usize, x1: usize, y1: usize) -> usize {
    let n = if coeffs < x1 { coeffs } else { x1 };
    if n < y1 {
        n
    } else {
        y1
    }
}

/// One cell in `f64`: `(s - y1) * a + x1`, in that order.
#[inline]
fn cell_f64(a: f64, x1: f64, y1: f64, s: f64) -> f64 {
    (s - y1) * a + x1
}

/// Runs cell `i` once on `s`, in `f64`: returns `t = cell_f64(coeffs[i], x1[i], y1[i], s)`, and
/// sets `x1[i] = s` and `y1[i] = t`.
#[inline]
fn step_cell_f64(coeffs: &[f64], x1: &mut [f64], y1: &mut [f64], i: usize, s: f64) -> f64 {
    let t = cell_f64(coeffs[i], x1[i], y1[i], s);
    x1[i] = s;
    y1[i] = t;
    t
}

/// Runs every cell once, in index order, in `f64`: the even ones in turn on `p0`, the odd ones on
/// `p1`. Returns the two results.
#[inline]
fn run_cells_f64(coeffs: &[f64], x1: &mut [f64], y1: &mut [f64], p0: f64, p1: f64) -> (f64, f64) {
    let n = cell_count(coeffs.len(), x1.len(), y1.len());
    let pairs = n / 2;
    let mut p0 = p0;
    let mut p1 = p1;
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < pairs {
        p0 = step_cell_f64(coeffs, x1, y1, 2 * i, p0);
        p1 = step_cell_f64(coeffs, x1, y1, 2 * i + 1, p1);
        i += 1;
    }
    if n % 2 == 1 {
        p0 = step_cell_f64(coeffs, x1, y1, n - 1, p0);
    }
    (p0, p1)
}

/// Upsamples one sample, in `f64`: returns the two output samples `(p0, p1)`, in that order, both
/// paths starting from `u` (`halfband.upsample_step_f64_spec`). See the
/// [module documentation](self#processing) for the cells and the state.
///
/// With two or more finite coefficients, a NaN or infinite input leaves NaN in the state, from the
/// next sample at the latest, until it is reset (follows from IEEE 754 rounding, not proved).
#[inline]
pub fn upsample_step_f64(coeffs: &[f64], x1: &mut [f64], y1: &mut [f64], u: f64) -> (f64, f64) {
    run_cells_f64(coeffs, x1, y1, u, u)
}

/// Downsamples one pair of samples, `u0` then `u1`, in `f64`: returns `0.5 * (p0 + p1)`, with `p0`
/// started from `u1` and `p1` from `u0` (`halfband.downsample_step_f64_spec`). See the
/// [module documentation](self#processing) for the cells and the state.
///
/// With two or more finite coefficients, a NaN or infinite input leaves NaN in the state, from the
/// next sample at the latest, until it is reset (follows from IEEE 754 rounding, not proved).
#[inline]
pub fn downsample_step_f64(
    coeffs: &[f64],
    x1: &mut [f64],
    y1: &mut [f64],
    u0: f64,
    u1: f64,
) -> f64 {
    let (p0, p1) = run_cells_f64(coeffs, x1, y1, u1, u0);
    0.5 * (p0 + p1)
}

/// Splits one pair of samples, `u0` then `u1`, into its two half-bands, in `f64`: returns `(low,
/// high)` with `low = (p0 + p1) * 0.5` and `high = p0 - low`, with `p0` started from `u1` and `p1`
/// from `u0` (`halfband.downsample_split_step_f64_spec`). `low` is the result of
/// [`downsample_step_f64`] (`halfband.half_mul_comm_f64`). See the [module
/// documentation](self#processing) for the cells and the state.
///
/// With two or more finite coefficients, a NaN or infinite input leaves NaN in the state, from the
/// next sample at the latest, until it is reset (follows from IEEE 754 rounding, not proved).
#[inline]
pub fn downsample_split_step_f64(
    coeffs: &[f64],
    x1: &mut [f64],
    y1: &mut [f64],
    u0: f64,
    u1: f64,
) -> (f64, f64) {
    let (p0, p1) = run_cells_f64(coeffs, x1, y1, u1, u0);
    let low = (p0 + p1) * 0.5;
    let high = p0 - low;
    (low, high)
}

/// Doubles the sample rate of a block, in `f64`: for each `i < min(input.len(), output.len() / 2)`,
/// writes the two samples of [`upsample_step_f64`] for `input[i]` to `output[2 * i]` and
/// `output[2 * i + 1]`, and leaves the rest of `output` unchanged (`halfband.upsample_f64_spec`).
/// The state carries over from block to block.
///
/// With two or more finite coefficients, a NaN or infinite input leaves NaN in the state, from the
/// next sample at the latest, until it is reset (follows from IEEE 754 rounding, not proved).
pub fn upsample_f64(
    coeffs: &[f64],
    x1: &mut [f64],
    y1: &mut [f64],
    input: &[f64],
    output: &mut [f64],
) {
    let half = output.len() / 2;
    let n = if input.len() < half {
        input.len()
    } else {
        half
    };
    let mut i = 0;
    while i < n {
        let (a, b) = upsample_step_f64(coeffs, x1, y1, input[i]);
        output[2 * i] = a;
        output[2 * i + 1] = b;
        i += 1;
    }
}

/// Halves the sample rate of a block, in `f64`: for each `i < min(input.len() / 2, output.len())`,
/// sets `output[i]` to [`downsample_step_f64`] of the pair `input[2 * i]`, `input[2 * i + 1]`, and
/// leaves the rest of `output` unchanged (`halfband.downsample_f64_spec`). An odd last input sample
/// is not read. The state carries over from block to block.
///
/// With two or more finite coefficients, a NaN or infinite input leaves NaN in the state, from the
/// next sample at the latest, until it is reset (follows from IEEE 754 rounding, not proved).
pub fn downsample_f64(
    coeffs: &[f64],
    x1: &mut [f64],
    y1: &mut [f64],
    input: &[f64],
    output: &mut [f64],
) {
    let half = input.len() / 2;
    let n = if half < output.len() {
        half
    } else {
        output.len()
    };
    let mut i = 0;
    while i < n {
        output[i] = downsample_step_f64(coeffs, x1, y1, input[2 * i], input[2 * i + 1]);
        i += 1;
    }
}

/// Splits a block into its two half-bands at half the sample rate, in `f64`: for each `i <
/// min(input.len() / 2, low.len(), high.len())`, sets `(low[i], high[i])` to
/// [`downsample_split_step_f64`] of the pair `input[2 * i]`, `input[2 * i + 1]`, and leaves the
/// rest of `low` and `high` unchanged (`halfband.downsample_split_f64_spec`). An odd last input
/// sample is not read. The state carries over from block to block.
///
/// With two or more finite coefficients, a NaN or infinite input leaves NaN in the state, from the
/// next sample at the latest, until it is reset (follows from IEEE 754 rounding, not proved).
pub fn downsample_split_f64(
    coeffs: &[f64],
    x1: &mut [f64],
    y1: &mut [f64],
    input: &[f64],
    low: &mut [f64],
    high: &mut [f64],
) {
    let n = cell_count(input.len() / 2, low.len(), high.len());
    let mut i = 0;
    while i < n {
        let (l, h) = downsample_split_step_f64(coeffs, x1, y1, input[2 * i], input[2 * i + 1]);
        low[i] = l;
        high[i] = h;
        i += 1;
    }
}

/// One cell in `f32`: `(s - y1) * a + x1`, in that order.
#[inline]
fn cell_f32(a: f32, x1: f32, y1: f32, s: f32) -> f32 {
    (s - y1) * a + x1
}

/// Runs cell `i` once on `s`, in `f32`: returns `t = cell_f32(coeffs[i], x1[i], y1[i], s)`, and
/// sets `x1[i] = s` and `y1[i] = t`.
#[inline]
fn step_cell_f32(coeffs: &[f32], x1: &mut [f32], y1: &mut [f32], i: usize, s: f32) -> f32 {
    let t = cell_f32(coeffs[i], x1[i], y1[i], s);
    x1[i] = s;
    y1[i] = t;
    t
}

/// Runs every cell once, in index order, in `f32`: the even ones in turn on `p0`, the odd ones on
/// `p1`. Returns the two results.
#[inline]
fn run_cells_f32(coeffs: &[f32], x1: &mut [f32], y1: &mut [f32], p0: f32, p1: f32) -> (f32, f32) {
    let n = cell_count(coeffs.len(), x1.len(), y1.len());
    let pairs = n / 2;
    let mut p0 = p0;
    let mut p1 = p1;
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < pairs {
        p0 = step_cell_f32(coeffs, x1, y1, 2 * i, p0);
        p1 = step_cell_f32(coeffs, x1, y1, 2 * i + 1, p1);
        i += 1;
    }
    if n % 2 == 1 {
        p0 = step_cell_f32(coeffs, x1, y1, n - 1, p0);
    }
    (p0, p1)
}

/// Upsamples one sample, in `f32`: returns the two output samples `(p0, p1)`, in that order, both
/// paths starting from `u` (`halfband.upsample_step_f32_spec`). See the
/// [module documentation](self#processing) for the cells and the state.
///
/// With two or more finite coefficients, a NaN or infinite input leaves NaN in the state, from the
/// next sample at the latest, until it is reset (follows from IEEE 754 rounding, not proved).
#[inline]
pub fn upsample_step_f32(coeffs: &[f32], x1: &mut [f32], y1: &mut [f32], u: f32) -> (f32, f32) {
    run_cells_f32(coeffs, x1, y1, u, u)
}

/// Downsamples one pair of samples, `u0` then `u1`, in `f32`: returns `0.5 * (p0 + p1)`, with `p0`
/// started from `u1` and `p1` from `u0` (`halfband.downsample_step_f32_spec`). See the
/// [module documentation](self#processing) for the cells and the state.
///
/// With two or more finite coefficients, a NaN or infinite input leaves NaN in the state, from the
/// next sample at the latest, until it is reset (follows from IEEE 754 rounding, not proved).
#[inline]
pub fn downsample_step_f32(
    coeffs: &[f32],
    x1: &mut [f32],
    y1: &mut [f32],
    u0: f32,
    u1: f32,
) -> f32 {
    let (p0, p1) = run_cells_f32(coeffs, x1, y1, u1, u0);
    0.5 * (p0 + p1)
}

/// Splits one pair of samples, `u0` then `u1`, into its two half-bands, in `f32`: returns `(low,
/// high)` with `low = (p0 + p1) * 0.5` and `high = p0 - low`, with `p0` started from `u1` and `p1`
/// from `u0` (`halfband.downsample_split_step_f32_spec`). `low` is the result of
/// [`downsample_step_f32`] (`halfband.half_mul_comm_f32`). See the [module
/// documentation](self#processing) for the cells and the state.
///
/// With two or more finite coefficients, a NaN or infinite input leaves NaN in the state, from the
/// next sample at the latest, until it is reset (follows from IEEE 754 rounding, not proved).
#[inline]
pub fn downsample_split_step_f32(
    coeffs: &[f32],
    x1: &mut [f32],
    y1: &mut [f32],
    u0: f32,
    u1: f32,
) -> (f32, f32) {
    let (p0, p1) = run_cells_f32(coeffs, x1, y1, u1, u0);
    let low = (p0 + p1) * 0.5;
    let high = p0 - low;
    (low, high)
}

/// Doubles the sample rate of a block, in `f32`: for each `i < min(input.len(), output.len() / 2)`,
/// writes the two samples of [`upsample_step_f32`] for `input[i]` to `output[2 * i]` and
/// `output[2 * i + 1]`, and leaves the rest of `output` unchanged (`halfband.upsample_f32_spec`).
/// The state carries over from block to block.
///
/// With two or more finite coefficients, a NaN or infinite input leaves NaN in the state, from the
/// next sample at the latest, until it is reset (follows from IEEE 754 rounding, not proved).
pub fn upsample_f32(
    coeffs: &[f32],
    x1: &mut [f32],
    y1: &mut [f32],
    input: &[f32],
    output: &mut [f32],
) {
    let half = output.len() / 2;
    let n = if input.len() < half {
        input.len()
    } else {
        half
    };
    let mut i = 0;
    while i < n {
        let (a, b) = upsample_step_f32(coeffs, x1, y1, input[i]);
        output[2 * i] = a;
        output[2 * i + 1] = b;
        i += 1;
    }
}

/// Halves the sample rate of a block, in `f32`: for each `i < min(input.len() / 2, output.len())`,
/// sets `output[i]` to [`downsample_step_f32`] of the pair `input[2 * i]`, `input[2 * i + 1]`, and
/// leaves the rest of `output` unchanged (`halfband.downsample_f32_spec`). An odd last input sample
/// is not read. The state carries over from block to block.
///
/// With two or more finite coefficients, a NaN or infinite input leaves NaN in the state, from the
/// next sample at the latest, until it is reset (follows from IEEE 754 rounding, not proved).
pub fn downsample_f32(
    coeffs: &[f32],
    x1: &mut [f32],
    y1: &mut [f32],
    input: &[f32],
    output: &mut [f32],
) {
    let half = input.len() / 2;
    let n = if half < output.len() {
        half
    } else {
        output.len()
    };
    let mut i = 0;
    while i < n {
        output[i] = downsample_step_f32(coeffs, x1, y1, input[2 * i], input[2 * i + 1]);
        i += 1;
    }
}

/// Splits a block into its two half-bands at half the sample rate, in `f32`: for each `i <
/// min(input.len() / 2, low.len(), high.len())`, sets `(low[i], high[i])` to
/// [`downsample_split_step_f32`] of the pair `input[2 * i]`, `input[2 * i + 1]`, and leaves the
/// rest of `low` and `high` unchanged (`halfband.downsample_split_f32_spec`). An odd last input
/// sample is not read. The state carries over from block to block.
///
/// With two or more finite coefficients, a NaN or infinite input leaves NaN in the state, from the
/// next sample at the latest, until it is reset (follows from IEEE 754 rounding, not proved).
pub fn downsample_split_f32(
    coeffs: &[f32],
    x1: &mut [f32],
    y1: &mut [f32],
    input: &[f32],
    low: &mut [f32],
    high: &mut [f32],
) {
    let n = cell_count(input.len() / 2, low.len(), high.len());
    let mut i = 0;
    while i < n {
        let (l, h) = downsample_split_step_f32(coeffs, x1, y1, input[2 * i], input[2 * i + 1]);
        low[i] = l;
        high[i] = h;
        i += 1;
    }
}

/// One cell in `f64`, with one fused multiply-add: `a.mul_add(s - y1, x1)`, which is
/// `(s - y1) * a + x1` with the multiply and add rounded once.
#[cfg(feature = "std")]
#[inline]
fn cell_fma_f64(a: f64, x1: f64, y1: f64, s: f64) -> f64 {
    a.mul_add(s - y1, x1)
}

/// Runs cell `i` once on `s`, in `f64`: returns `t = cell_fma_f64(coeffs[i], x1[i], y1[i], s)`, and
/// sets `x1[i] = s` and `y1[i] = t`.
#[cfg(feature = "std")]
#[inline]
fn step_cell_fma_f64(coeffs: &[f64], x1: &mut [f64], y1: &mut [f64], i: usize, s: f64) -> f64 {
    let t = cell_fma_f64(coeffs[i], x1[i], y1[i], s);
    x1[i] = s;
    y1[i] = t;
    t
}

/// Runs every cell once, in index order, in `f64`: the even ones in turn on `p0`, the odd ones on
/// `p1`. Returns the two results.
#[cfg(feature = "std")]
#[inline]
fn run_cells_fma_f64(
    coeffs: &[f64],
    x1: &mut [f64],
    y1: &mut [f64],
    p0: f64,
    p1: f64,
) -> (f64, f64) {
    let n = cell_count(coeffs.len(), x1.len(), y1.len());
    let pairs = n / 2;
    let mut p0 = p0;
    let mut p1 = p1;
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < pairs {
        p0 = step_cell_fma_f64(coeffs, x1, y1, 2 * i, p0);
        p1 = step_cell_fma_f64(coeffs, x1, y1, 2 * i + 1, p1);
        i += 1;
    }
    if n % 2 == 1 {
        p0 = step_cell_fma_f64(coeffs, x1, y1, n - 1, p0);
    }
    (p0, p1)
}

/// [`upsample_step_f64`] with each cell computed as `coeffs[i].mul_add(s - y1[i], x1[i])`, one
/// fused multiply-add (`halfband.upsample_step_fma_f64_spec`). Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn upsample_step_fma_f64(coeffs: &[f64], x1: &mut [f64], y1: &mut [f64], u: f64) -> (f64, f64) {
    run_cells_fma_f64(coeffs, x1, y1, u, u)
}

/// [`downsample_step_f64`] with each cell computed as `coeffs[i].mul_add(s - y1[i], x1[i])`, one
/// fused multiply-add (`halfband.downsample_step_fma_f64_spec`). Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn downsample_step_fma_f64(
    coeffs: &[f64],
    x1: &mut [f64],
    y1: &mut [f64],
    u0: f64,
    u1: f64,
) -> f64 {
    let (p0, p1) = run_cells_fma_f64(coeffs, x1, y1, u1, u0);
    0.5 * (p0 + p1)
}

/// [`downsample_split_step_f64`] with each cell computed as `coeffs[i].mul_add(s - y1[i], x1[i])`,
/// one fused multiply-add (`halfband.downsample_split_step_fma_f64_spec`). Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn downsample_split_step_fma_f64(
    coeffs: &[f64],
    x1: &mut [f64],
    y1: &mut [f64],
    u0: f64,
    u1: f64,
) -> (f64, f64) {
    let (p0, p1) = run_cells_fma_f64(coeffs, x1, y1, u1, u0);
    let low = (p0 + p1) * 0.5;
    let high = p0 - low;
    (low, high)
}

/// [`upsample_f64`] with [`upsample_step_fma_f64`] for each sample
/// (`halfband.upsample_fma_f64_spec`). Needs the `std` feature.
#[cfg(feature = "std")]
pub fn upsample_fma_f64(
    coeffs: &[f64],
    x1: &mut [f64],
    y1: &mut [f64],
    input: &[f64],
    output: &mut [f64],
) {
    let half = output.len() / 2;
    let n = if input.len() < half {
        input.len()
    } else {
        half
    };
    let mut i = 0;
    while i < n {
        let (a, b) = upsample_step_fma_f64(coeffs, x1, y1, input[i]);
        output[2 * i] = a;
        output[2 * i + 1] = b;
        i += 1;
    }
}

/// [`downsample_f64`] with [`downsample_step_fma_f64`] for each pair
/// (`halfband.downsample_fma_f64_spec`). Needs the `std` feature.
#[cfg(feature = "std")]
pub fn downsample_fma_f64(
    coeffs: &[f64],
    x1: &mut [f64],
    y1: &mut [f64],
    input: &[f64],
    output: &mut [f64],
) {
    let half = input.len() / 2;
    let n = if half < output.len() {
        half
    } else {
        output.len()
    };
    let mut i = 0;
    while i < n {
        output[i] = downsample_step_fma_f64(coeffs, x1, y1, input[2 * i], input[2 * i + 1]);
        i += 1;
    }
}

/// [`downsample_split_f64`] with [`downsample_split_step_fma_f64`] for each pair
/// (`halfband.downsample_split_fma_f64_spec`). Needs the `std` feature.
#[cfg(feature = "std")]
pub fn downsample_split_fma_f64(
    coeffs: &[f64],
    x1: &mut [f64],
    y1: &mut [f64],
    input: &[f64],
    low: &mut [f64],
    high: &mut [f64],
) {
    let n = cell_count(input.len() / 2, low.len(), high.len());
    let mut i = 0;
    while i < n {
        let (l, h) = downsample_split_step_fma_f64(coeffs, x1, y1, input[2 * i], input[2 * i + 1]);
        low[i] = l;
        high[i] = h;
        i += 1;
    }
}

/// One cell in `f32`, with one fused multiply-add: `a.mul_add(s - y1, x1)`, which is
/// `(s - y1) * a + x1` with the multiply and add rounded once.
#[cfg(feature = "std")]
#[inline]
fn cell_fma_f32(a: f32, x1: f32, y1: f32, s: f32) -> f32 {
    a.mul_add(s - y1, x1)
}

/// Runs cell `i` once on `s`, in `f32`: returns `t = cell_fma_f32(coeffs[i], x1[i], y1[i], s)`, and
/// sets `x1[i] = s` and `y1[i] = t`.
#[cfg(feature = "std")]
#[inline]
fn step_cell_fma_f32(coeffs: &[f32], x1: &mut [f32], y1: &mut [f32], i: usize, s: f32) -> f32 {
    let t = cell_fma_f32(coeffs[i], x1[i], y1[i], s);
    x1[i] = s;
    y1[i] = t;
    t
}

/// Runs every cell once, in index order, in `f32`: the even ones in turn on `p0`, the odd ones on
/// `p1`. Returns the two results.
#[cfg(feature = "std")]
#[inline]
fn run_cells_fma_f32(
    coeffs: &[f32],
    x1: &mut [f32],
    y1: &mut [f32],
    p0: f32,
    p1: f32,
) -> (f32, f32) {
    let n = cell_count(coeffs.len(), x1.len(), y1.len());
    let pairs = n / 2;
    let mut p0 = p0;
    let mut p1 = p1;
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < pairs {
        p0 = step_cell_fma_f32(coeffs, x1, y1, 2 * i, p0);
        p1 = step_cell_fma_f32(coeffs, x1, y1, 2 * i + 1, p1);
        i += 1;
    }
    if n % 2 == 1 {
        p0 = step_cell_fma_f32(coeffs, x1, y1, n - 1, p0);
    }
    (p0, p1)
}

/// [`upsample_step_f32`] with each cell computed as `coeffs[i].mul_add(s - y1[i], x1[i])`, one
/// fused multiply-add (`halfband.upsample_step_fma_f32_spec`). Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn upsample_step_fma_f32(coeffs: &[f32], x1: &mut [f32], y1: &mut [f32], u: f32) -> (f32, f32) {
    run_cells_fma_f32(coeffs, x1, y1, u, u)
}

/// [`downsample_step_f32`] with each cell computed as `coeffs[i].mul_add(s - y1[i], x1[i])`, one
/// fused multiply-add (`halfband.downsample_step_fma_f32_spec`). Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn downsample_step_fma_f32(
    coeffs: &[f32],
    x1: &mut [f32],
    y1: &mut [f32],
    u0: f32,
    u1: f32,
) -> f32 {
    let (p0, p1) = run_cells_fma_f32(coeffs, x1, y1, u1, u0);
    0.5 * (p0 + p1)
}

/// [`downsample_split_step_f32`] with each cell computed as `coeffs[i].mul_add(s - y1[i], x1[i])`,
/// one fused multiply-add (`halfband.downsample_split_step_fma_f32_spec`). Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn downsample_split_step_fma_f32(
    coeffs: &[f32],
    x1: &mut [f32],
    y1: &mut [f32],
    u0: f32,
    u1: f32,
) -> (f32, f32) {
    let (p0, p1) = run_cells_fma_f32(coeffs, x1, y1, u1, u0);
    let low = (p0 + p1) * 0.5;
    let high = p0 - low;
    (low, high)
}

/// [`upsample_f32`] with [`upsample_step_fma_f32`] for each sample
/// (`halfband.upsample_fma_f32_spec`). Needs the `std` feature.
#[cfg(feature = "std")]
pub fn upsample_fma_f32(
    coeffs: &[f32],
    x1: &mut [f32],
    y1: &mut [f32],
    input: &[f32],
    output: &mut [f32],
) {
    let half = output.len() / 2;
    let n = if input.len() < half {
        input.len()
    } else {
        half
    };
    let mut i = 0;
    while i < n {
        let (a, b) = upsample_step_fma_f32(coeffs, x1, y1, input[i]);
        output[2 * i] = a;
        output[2 * i + 1] = b;
        i += 1;
    }
}

/// [`downsample_f32`] with [`downsample_step_fma_f32`] for each pair
/// (`halfband.downsample_fma_f32_spec`). Needs the `std` feature.
#[cfg(feature = "std")]
pub fn downsample_fma_f32(
    coeffs: &[f32],
    x1: &mut [f32],
    y1: &mut [f32],
    input: &[f32],
    output: &mut [f32],
) {
    let half = input.len() / 2;
    let n = if half < output.len() {
        half
    } else {
        output.len()
    };
    let mut i = 0;
    while i < n {
        output[i] = downsample_step_fma_f32(coeffs, x1, y1, input[2 * i], input[2 * i + 1]);
        i += 1;
    }
}

/// [`downsample_split_f32`] with [`downsample_split_step_fma_f32`] for each pair
/// (`halfband.downsample_split_fma_f32_spec`). Needs the `std` feature.
#[cfg(feature = "std")]
pub fn downsample_split_fma_f32(
    coeffs: &[f32],
    x1: &mut [f32],
    y1: &mut [f32],
    input: &[f32],
    low: &mut [f32],
    high: &mut [f32],
) {
    let n = cell_count(input.len() / 2, low.len(), high.len());
    let mut i = 0;
    while i < n {
        let (l, h) = downsample_split_step_fma_f32(coeffs, x1, y1, input[2 * i], input[2 * i + 1]);
        low[i] = l;
        high[i] = h;
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::clip::cubic_f64;
    use crate::special::agm_f64;

    /// A small deterministic generator (xorshift64), so the "random" inputs are the same on every
    /// run and need no dependency.
    struct Rng(u64);

    impl Rng {
        /// A uniform `f64` in `[-1, 1)`.
        fn uniform(&mut self) -> f64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            2.0 * ((x >> 11) as f64 / (1u64 << 53) as f64) - 1.0
        }
    }

    /// A design of up to 24 coefficients.
    fn design(count: usize, tb: f64) -> [f64; 24] {
        let mut c = [0.0; 24];
        design_for_count_f64(tb, &mut c[..count]);
        for a in &c[..count] {
            assert!((0.0..1.0).contains(a), "count {count}, tb {tb}: {a}");
        }
        c
    }

    /// `(a + z⁻²)/(1 + a·z⁻²)` at `z = e^(jw)`, as `(re, im)`.
    fn cell_response(a: f64, w: f64) -> (f64, f64) {
        let (c, s) = (libm::cos(2.0 * w), -libm::sin(2.0 * w));
        let (nr, ni, dr, di) = (a + c, s, 1.0 + a * c, a * s);
        let d = dr * dr + di * di;
        ((nr * dr + ni * di) / d, (ni * dr - nr * di) / d)
    }

    fn mul(x: (f64, f64), y: (f64, f64)) -> (f64, f64) {
        (x.0 * y.0 - x.1 * y.1, x.0 * y.1 + x.1 * y.0)
    }

    /// `|H|²` and the high band's `|½·(A0 - A1)|²` at the frequency `f` (a fraction of the higher
    /// rate), from the coefficients.
    fn powers(coeffs: &[f64], f: f64) -> (f64, f64) {
        let w = 2.0 * PI * f;
        let mut path = [(1.0, 0.0), (libm::cos(w), -libm::sin(w))];
        for (k, a) in coeffs.iter().enumerate() {
            path[k % 2] = mul(path[k % 2], cell_response(*a, w));
        }
        let [p, q] = path;
        let sum = (0.5 * (p.0 + q.0), 0.5 * (p.1 + q.1));
        let diff = (0.5 * (p.0 - q.0), 0.5 * (p.1 - q.1));
        let (low, high) = (
            sum.0 * sum.0 + sum.1 * sum.1,
            diff.0 * diff.0 + diff.1 * diff.1,
        );
        assert!(low.is_finite() && high.is_finite());
        (low, high)
    }

    const LEN: usize = 4096;

    /// The impulse responses at the higher rate of the low-pass and the high-pass, measured from
    /// the split downsampler: it keeps the output samples of odd index, so an impulse at index 0
    /// gives the odd samples of the response and one at index 1 the even samples.
    fn impulse_responses(coeffs: &[f64]) -> ([f64; LEN], [f64; LEN]) {
        let (mut low, mut high) = ([0.0; LEN], [0.0; LEN]);
        for at in 0..2 {
            let mut input = [0.0; LEN];
            input[at] = 1.0;
            let (mut l, mut h) = ([0.0; LEN / 2], [0.0; LEN / 2]);
            let (mut x1, mut y1) = ([0.0; 24], [0.0; 24]);
            downsample_split_f64(coeffs, &mut x1, &mut y1, &input, &mut l, &mut h);
            for m in 0..LEN / 2 {
                low[2 * m + 1 - at] = l[m];
                high[2 * m + 1 - at] = h[m];
            }
        }
        (low, high)
    }

    /// `|X|²` at `f` and the real part of `Σ n·x[n]·e^(-jwn)/X`, the group delay in samples.
    fn spectrum(x: &[f64], f: f64) -> (f64, f64) {
        let (mut re, mut im, mut dre, mut dim) = (0.0, 0.0, 0.0, 0.0);
        for (n, v) in x.iter().enumerate() {
            let a = -2.0 * PI * libm::fmod(f * n as f64, 1.0);
            let (c, s) = (v * libm::cos(a), v * libm::sin(a));
            re += c;
            im += s;
            dre += n as f64 * c;
            dim += n as f64 * s;
        }
        let p = re * re + im * im;
        assert!(p.is_finite());
        (p, (dre * re + dim * im) / p)
    }

    fn close(got: f64, want: f64, rel: f64) {
        assert!(
            (got - want).abs() <= rel * want.abs(),
            "{got} against {want}"
        );
    }

    /// Values computed by HIIR 1.50 itself, compiled with Apple clang.
    #[test]
    #[allow(clippy::excessive_precision)] // as HIIR prints them
    fn matches_hiir() {
        let designs: [(f64, f64, &[f64]); 6] = [
            (
                0.01,
                69.152266711426392,
                &[
                    0.077115079832416028,
                    0.26596852652109415,
                    0.4820706250610467,
                    0.66510415326349503,
                    0.79682047133157907,
                    0.88410150855061531,
                    0.94125142777404669,
                    0.98200541418860754,
                ],
            ),
            (
                0.1,
                137.65672585088384,
                &[
                    0.023096747350551301,
                    0.089078664601641697,
                    0.18927268258064123,
                    0.31272888647447905,
                    0.44967854745198732,
                    0.59416228837358143,
                    0.74554200955727068,
                    0.90947723731019237,
                ],
            ),
            (
                0.0343747,
                23.673272010499144,
                &[0.38728837724776272, 0.8435214583368128],
            ),
            (0.3, 41.298490513764065, &[0.36953020968349626]),
            (0.45, 78.282025858683838, &[0.33540119820463971]),
            (
                0.001,
                9.4865118594279441,
                &[0.79505374327158473, 0.98770209972258161],
            ),
        ];
        for (tb, attenuation, want) in designs {
            close(attenuation_f64(want.len(), tb), attenuation, 1e-13);
            let got = design(want.len(), tb);
            for (g, w) in got.iter().zip(want) {
                close(*g, *w, 1e-13);
            }
        }
        // HIIR's count is -1 for 0.5 dB with a transition of 0.001; here it is 1.
        let counts = [
            (0.01, [1, 1, 1, 3, 7, 12, 17]),
            (0.0343747, [1, 1, 1, 2, 6, 9, 12]),
            (0.1, [1, 1, 1, 2, 4, 6, 9]),
            (0.001, [1, 1, 1, 4, 11, 17, 24]),
            (0.3, [1, 1, 1, 1, 2, 3, 5]),
            (0.45, [1, 1, 1, 1, 1, 2, 3]),
        ];
        for (tb, want) in counts {
            let a = [0.5, 1.0, 3.0, 20.0, 60.0, 96.0, 140.0];
            assert_eq!(a.map(|a| coeff_count_f64(a, tb)), want, "tb = {tb}");
        }
        close(cell_group_delay_f64(0.3, 0.1), 1.4269918845059752, 1e-14);
    }

    /// The first "2×, 94 dB" list of HIIR 1.50's `oversampling.txt`, whose transition is printed
    /// to 6 digits.
    #[test]
    #[allow(clippy::excessive_precision)] // as HIIR prints them
    fn matches_the_published_list() {
        let want = [
            0.044076093956155402,
            0.16209555156378622,
            0.32057678606990592,
            0.48526821501990786,
            0.63402005787429128,
            0.75902855561016014,
            0.86299283427175177,
            0.9547836337311687,
        ];
        let got = design(8, 0.0343747);
        for (g, w) in got.iter().zip(want) {
            assert!((g - w).abs() < 1e-6, "{g} against {w}");
        }
        assert!((attenuation_f64(8, 0.0343747) - 94.8751).abs() < 1e-3);
    }

    #[test]
    #[allow(clippy::excessive_precision)] // as HIIR prints them
    fn upsampler_and_downsampler_match_hiir() {
        // HIIR 1.50's `Upsampler2xF64Fpu` and `Downsampler2xF64Fpu` with 5 coefficients and a
        // transition of 0.05, on 1, 0.25, 0.5, 0.75, 1, 1.25; the downsampler runs on the
        // upsampler's output.
        let want = [
            [
                0.039238038358722346,
                0.20827086876686909,
                0.0081721403376788376,
            ],
            [
                0.54210549984275547,
                0.85549534332677979,
                0.14442970742829331,
            ],
            [
                0.83707693488939983,
                0.44631660954251295,
                0.61542656238088811,
            ],
            [0.1147753869446535, 0.28250500300541082, 0.76085482064214949],
            [0.79926157466190362, 1.0897187678804068, 0.21973858650932479],
            [
                0.96542544372907435,
                0.86045658189312679,
                0.74546743881685329,
            ],
        ];
        let c = &design(5, 0.05)[..5];
        let (mut ux, mut uy, mut dx, mut dy) = ([0.0; 5], [0.0; 5], [0.0; 5], [0.0; 5]);
        for (i, w) in want.iter().enumerate() {
            let u = if i == 0 { 1.0 } else { 0.25 * i as f64 };
            let (a, b) = upsample_step_f64(c, &mut ux, &mut uy, u);
            let low = downsample_step_f64(c, &mut dx, &mut dy, a, b);
            for (g, w) in [a, b, low].iter().zip(w) {
                assert!((g - w).abs() <= 1e-13, "{g} against {w}");
            }
        }
    }

    #[test]
    fn stop_band_and_pass_band() {
        for tb in [0.01, 0.0343747, 0.1, 0.3] {
            for count in 1..=8 {
                let c = design(count, tb);
                let c = &c[..count];
                let db = attenuation_f64(count, tb);
                let limit = libm::pow(10.0, -(db - 1e-3) / 20.0) + 2e-14;
                // The filter is power complementary, so this bounds the pass band's droop.
                let droop = limit * limit + 1e-13;
                let edge = 0.25 + 0.5 * tb;
                for i in 0..2000 {
                    let f = edge + (0.5 - edge) * i as f64 / 1999.0;
                    let (low, _) = powers(c, f);
                    assert!(
                        libm::sqrt(low) <= limit,
                        "count {count}, tb {tb}: {low:e} at {f}"
                    );
                    let (low, _) = powers(c, 0.5 - f);
                    assert!(
                        (low - 1.0).abs() <= droop,
                        "count {count}, tb {tb}: {low} at {}",
                        0.5 - f
                    );
                }
                // At the edge of the stop band the attenuation is about the designed one.
                if db < 200.0 {
                    let (low, _) = powers(c, edge);
                    let measured = -10.0 * libm::log10(low);
                    assert!((measured - db).abs() < 0.01 * db, "{measured} against {db}");
                }
            }
        }
    }

    /// The attenuation in dB that coefficients reach: the least over 1001 frequencies of the stop
    /// band, from `1/4 + tb/2` to 1/2, closer together near its edge.
    fn reached(coeffs: &[f64], tb: f64) -> f64 {
        let edge = 0.25 + 0.5 * tb;
        let mut least = f64::INFINITY;
        for i in 0..=1000 {
            let t = i as f64 / 1000.0;
            let (low, _) = powers(coeffs, edge + (0.5 - edge) * t * t * t);
            least = least.min(-10.0 * libm::log10(low));
        }
        assert!(least.is_finite());
        least
    }

    /// The shortfall comes from the cut nome series: the same design with the nome from
    /// `exp(-π·K(k')/K(k))` reaches the designed attenuation.
    #[test]
    fn many_coefficients_fall_short_for_a_narrow_transition() {
        let (count, tb) = (24, 0.001);
        let (k, cut) = transition_params_f64(tb);
        let kp = libm::sqrt((1.0 - k) * (1.0 + k));
        let exact = libm::exp(-PI * agm_f64(1.0, kp) / agm_f64(1.0, k));
        for (q, want) in [(cut, 98.98), (exact, 140.87)] {
            let mut c = [0.0; 24];
            fill_f64(&mut c, count, count, k, q);
            let got = reached(&c, tb);
            assert!((got - want).abs() < 0.01, "{got} against {want}");
        }
        let designed = attenuation_f64(count, tb);
        assert!((designed - 140.87).abs() < 0.01, "{designed}");
        assert_eq!(coeff_count_f64(100.0, tb), 18);
        let got = reached(&design(18, tb)[..18], tb);
        assert!((got - 97.0).abs() < 0.05, "{got}");
    }

    /// The table of the module documentation: the lowest designed attenuation that is missed by
    /// more than 0.1 dB, and the highest one reached, with 1 to 40 coefficients.
    #[test]
    fn limits_of_narrow_transitions() {
        for (tb, short_from, best) in [
            (0.0001, 28.0, 54.0),
            (0.001, 68.9, 99.6),
            (0.003, 103.8, 134.8),
            (0.01, 157.6, 192.2),
        ] {
            let (mut first, mut most) = (f64::INFINITY, 0.0);
            for count in 1..=40 {
                let mut c = [0.0; 40];
                design_for_count_f64(tb, &mut c[..count]);
                let (designed, got) = (attenuation_f64(count, tb), reached(&c[..count], tb));
                if designed - got > 0.1 {
                    first = f64::min(first, designed);
                }
                most = f64::max(most, got);
            }
            assert!((first - short_from).abs() < 0.05, "{tb}: {first}");
            assert!((most - best).abs() < 0.05, "{tb}: {most}");
        }
    }

    #[test]
    fn coefficients_rounded_to_f32_reach_less() {
        for (count, tb, designed, want) in [
            (8, 0.01, 69.2, 69.1),
            (12, 0.0343747, 142.4, 133.2),
            (24, 0.01, 210.7, 123.7),
        ] {
            let mut c = design(count, tb);
            for a in &mut c {
                *a = (*a as f32) as f64;
            }
            let (d, got) = (attenuation_f64(count, tb), reached(&c[..count], tb));
            assert!((d - designed).abs() < 0.05, "{count}, {tb}: {d}");
            assert!((got - want).abs() < 0.05, "{count}, {tb}: {got}");
        }
    }

    #[test]
    fn nan_and_infinite_inputs_leave_nan_in_the_state() {
        for count in [2, 8] {
            let c = design(count, 0.0343747);
            let c = &c[..count];
            for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
                let (mut x1, mut y1) = ([0.0; 8], [0.0; 8]);
                upsample_step_f64(c, &mut x1, &mut y1, bad);
                for _ in 0..1000 {
                    let (a, b) = upsample_step_f64(c, &mut x1, &mut y1, 0.0);
                    assert!(a.is_nan() && b.is_nan());
                }
                for (u0, u1) in [(bad, 0.0), (0.0, bad)] {
                    let (mut x1, mut y1) = ([0.0; 8], [0.0; 8]);
                    downsample_step_f64(c, &mut x1, &mut y1, u0, u1);
                    for _ in 0..1000 {
                        assert!(downsample_step_f64(c, &mut x1, &mut y1, 0.0, 0.0).is_nan());
                    }
                }
            }
        }
    }

    #[test]
    fn measured_responses_match_the_coefficients() {
        for (count, tb) in [
            (1, 0.1),
            (2, 0.0343747),
            (5, 0.05),
            (8, 0.0343747),
            (12, 0.05),
        ] {
            let c = design(count, tb);
            let c = &c[..count];
            let (low, high) = impulse_responses(c);
            let edge = 0.25 + 0.5 * tb;
            let limit = libm::pow(10.0, -attenuation_f64(count, tb) / 20.0);
            for i in 0..=100 {
                let f = 0.005 * i as f64;
                let (pl, ph) = powers(c, f);
                let (ml, delay) = spectrum(&low, f);
                let (mh, _) = spectrum(&high, f);
                assert!(delay.is_finite());
                assert!(
                    (libm::sqrt(ml) - libm::sqrt(pl)).abs() < 1e-12,
                    "low at {f}"
                );
                assert!(
                    (libm::sqrt(mh) - libm::sqrt(ph)).abs() < 1e-12,
                    "high at {f}"
                );
                assert!((ml + mh - 1.0).abs() < 1e-12, "power at {f}");
                if f >= edge {
                    assert!(libm::sqrt(ml) <= limit * 1.001 + 1e-12, "{ml:e} at {f}");
                }
            }
            let (half, _) = spectrum(&low, 0.25);
            assert!((half - 0.5).abs() < 1e-12, "{half} at a quarter");
        }
    }

    #[test]
    fn count_gives_the_attenuation() {
        for tb in [0.001, 0.01, 0.05, 0.1, 0.2, 0.3, 0.45] {
            for i in 1..=60 {
                let db = 3.0 * i as f64 + 0.1;
                let count = coeff_count_f64(db, tb);
                assert!(attenuation_f64(count, tb) >= db, "{db} dB, tb {tb}");
                if count > 1 {
                    assert!(attenuation_f64(count - 1, tb) < db, "{db} dB, tb {tb}");
                }
            }
        }
    }

    #[test]
    fn design_fills_what_fits() {
        let mut full = [7.0; 10];
        let count = design_f64(60.0, 0.05, &mut full);
        assert_eq!(count, coeff_count_f64(60.0, 0.05));
        assert_eq!(count, 5);
        assert_eq!(full[..count], design(count, 0.05)[..count]);
        assert_eq!(full[count..], [7.0; 5]);
        let mut short = [7.0; 3];
        assert_eq!(design_f64(60.0, 0.05, &mut short), count);
        assert_eq!(short, full[..3]);
        assert_eq!(design_f64(60.0, 0.05, &mut []), count);
        design_for_count_f64(0.05, &mut []);
    }

    #[test]
    fn capped_series_match_uncapped_ones() {
        /// HIIR's loop, without a cap (it fails the test after 100000 terms).
        fn hiir(first: usize, term: &dyn Fn(usize) -> f64) -> (f64, usize) {
            let (mut sum, mut j) = (0.0, first);
            loop {
                let t = term(j);
                sum += t;
                j += 1;
                assert!(j < 100_000);
                if t.abs() <= 1e-100 {
                    return (sum, j - first);
                }
            }
        }
        for i in 1..=999 {
            let tb = i as f64 * 0.0005;
            let (_, q) = transition_params_f64(tb);
            assert!(q > 0.0 && q < 0.62, "q = {q} at {tb}");
            for (n, c) in [(3.0, 1.0), (17.0, 1.0), (17.0, 8.0), (65.0, 20.0)] {
                let sign = |j: usize| if j % 2 == 1 { -1.0 } else { 1.0 };
                let (num, a) = hiir(0, &|j| {
                    let angle = (2 * j + 1) as f64 * c * PI / n;
                    powi_f64(q, j * (j + 1)) * (libm::sin(angle) * sign(j))
                });
                let (den, b) = hiir(1, &|j| {
                    let angle = (2 * j) as f64 * c * PI / n;
                    powi_f64(q, j * j) * (libm::cos(angle) * sign(j))
                });
                assert!(a < MAX_TERMS && b < MAX_TERMS);
                assert_eq!(series_num_f64(q, n, c).to_bits(), num.to_bits());
                assert_eq!(series_den_f64(q, n, c).to_bits(), den.to_bits());
            }
        }
    }

    #[test]
    fn powers_by_squaring() {
        for n in 0..=20 {
            assert_eq!(powi_f64(3.0, n), libm::pow(3.0, n as f64));
        }
        assert_eq!(powi_f64(f64::NAN, 0), 1.0);
    }

    #[test]
    fn design_ends_for_every_argument() {
        let odd = [
            0.0,
            -0.0,
            0.5,
            0.25,
            1.0,
            -1.0,
            1e-320,
            1e300,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ];
        let mut c = [0.0; 4];
        for a in odd {
            for tb in odd {
                assert!(coeff_count_f64(a, tb) >= 1);
                assert!(design_f64(a, tb, &mut c) >= 1);
                design_for_count_f64(tb, &mut c);
                let _ = cell_group_delay_f64(a, tb);
            }
            let _ = attenuation_f64(usize::MAX, a);
            let _ = attenuation_f64(0, a);
        }
        assert_eq!(coeff_count_f64(f64::NAN, 0.1), 1);
        assert_eq!(coeff_count_f64(f64::INFINITY, 0.1), usize::MAX / 2);
        // The loops end at the cap for a nome of 1 or more.
        assert!(
            series_num_f64(2.0, 3.0, 1.0).is_infinite() || series_num_f64(1.0, 3.0, 1.0) > -1e9
        );
    }

    #[test]
    fn group_delay() {
        for (count, tb) in [(8, 0.0343747), (5, 0.05)] {
            let c = design(count, tb);
            let c = &c[..count];
            let (low, _) = impulse_responses(c);
            // The upsampler's impulse response, at the higher rate.
            let mut input = [0.0; LEN / 2];
            input[0] = 1.0;
            let mut up = [0.0; LEN];
            let (mut x1, mut y1) = ([0.0; 8], [0.0; 8]);
            upsample_f64(c, &mut x1, &mut y1, &input, &mut up);
            for f in [0.001, 0.01, 0.05] {
                let mut path0 = 0.0;
                let mut path1 = 1.0;
                for (k, a) in c.iter().enumerate() {
                    let d = cell_group_delay_f64(*a, f);
                    if k % 2 == 0 {
                        path0 += d;
                    } else {
                        path1 += d;
                    }
                }
                let (_, h) = spectrum(&low, f);
                let (_, u) = spectrum(&up, f);
                // The delay of H is close to the mean of the two paths' in the pass band.
                assert!((h - 0.5 * (path0 + path1)).abs() < 1e-3, "{h} at {f}");
                assert!((h - path0).abs() < 0.02, "{h} against {path0} at {f}");
                assert!((u - h).abs() < 1e-9, "{u} against {h} at {f}");
            }
        }
    }

    #[test]
    fn round_trip_delays_a_sine() {
        const N: usize = 2048;
        let c = design(8, 0.0343747);
        let c = &c[..8];
        let f = 0.01; // cycles per sample at the lower rate, 0.005 at the higher
        let mut x = [0.0; N];
        for (n, v) in x.iter_mut().enumerate() {
            *v = libm::sin(2.0 * PI * f * n as f64);
        }
        let (mut up, mut y) = ([0.0; 2 * N], [0.0; N]);
        let (mut a, mut b) = ([0.0; 8], [0.0; 8]);
        upsample_f64(c, &mut a, &mut b, &x, &mut up);
        let (mut a, mut b) = ([0.0; 8], [0.0; 8]);
        downsample_f64(c, &mut a, &mut b, &up, &mut y);
        // The whole trip is the product of every cell, at the lower rate. The delay is that of the
        // two paths, `Σ (all cells)`, in samples at the higher rate.
        let mut delay = 0.0;
        for a in c {
            delay += cell_group_delay_f64(*a, 0.5 * f);
        }
        for (n, v) in y.iter().enumerate().skip(N / 2) {
            let want = libm::sin(2.0 * PI * f * (n as f64 - 0.5 * delay));
            assert!((v - want).abs() < 1e-3, "{v} against {want} at {n}");
        }
    }

    /// The power, in dB relative to the harmonics below `fs/2`, of everything else in the clipped
    /// sine: `sin(2π·bin·n/N)` with a gain of 10 through `clip::cubic_f64`, at the sample rate or
    /// at twice the rate between the half-band filters. The signal has period `N`, so once the
    /// filters have settled the other bins hold only aliased components and filter residue.
    fn alias_db(bin: usize, oversampled: bool) -> f64 {
        const N: usize = 256;
        let coeffs = design(8, 0.0343747);
        let coeffs = &coeffs[..8];
        let (mut ux, mut uy, mut dx, mut dy) = ([0.0; 8], [0.0; 8], [0.0; 8], [0.0; 8]);
        let mut last = [0.0; N];
        for n in 0..8 * N {
            let x = 10.0 * libm::sin(2.0 * PI * ((bin * n) % N) as f64 / N as f64);
            last[n % N] = if oversampled {
                let (a, b) = upsample_step_f64(coeffs, &mut ux, &mut uy, x);
                let (a, b) = (cubic_f64(a), cubic_f64(b));
                downsample_step_f64(coeffs, &mut dx, &mut dy, a, b)
            } else {
                cubic_f64(x)
            };
        }
        let (mut harmonics, mut rest) = (0.0, 0.0);
        for k in 0..=N / 2 {
            let power = spectrum(&last, k as f64 / N as f64).0;
            if k > 0 && k % bin == 0 {
                harmonics += power;
            } else {
                rest += power;
            }
        }
        10.0 * libm::log10(rest / harmonics)
    }

    /// Measured, not proved: aliased power in dB at the sample rate, then at twice the rate.
    #[test]
    fn clipping_at_twice_the_rate_aliases_less() {
        for (bin, at_once, at_twice) in [
            (5, -32.48, -59.42),
            (11, -19.68, -42.42),
            (23, -13.76, -23.32),
            (37, -11.09, -18.33),
        ] {
            let (once, twice) = (alias_db(bin, false), alias_db(bin, true));
            assert!((once - at_once).abs() < 0.01, "{bin}: {once}");
            assert!((twice - at_twice).abs() < 0.01, "{bin}: {twice}");
        }
    }

    /// The same tests for both precisions. `$eps` is a tolerance for signals of size about 1.
    macro_rules! halfband_tests {
        ($name:ident, $t:ty, $up_step:ident, $down_step:ident, $split_step:ident, $up:ident,
         $down:ident, $split:ident, $eps:expr) => {
            mod $name {
                use super::*;

                fn coeffs(count: usize) -> [$t; 24] {
                    design(count, 0.05).map(|a| a as $t)
                }

                /// `H`, or the high-pass, in `f64` at the higher rate, straight from the
                /// definition: each cell with a delay of two samples, and one more sample of delay
                /// on the second path.
                fn reference(coeffs: &[$t], x: &[f64], y: &mut [f64], sign: f64) {
                    let mut hist = [[0.0f64; 4]; 24];
                    let mut last = 0.0;
                    for (n, v) in x.iter().enumerate() {
                        let mut path = [*v, last];
                        last = *v;
                        for (k, a) in coeffs.iter().enumerate() {
                            let [s1, s2, t1, t2] = hist[k];
                            let s = path[k % 2];
                            let t = *a as f64 * (s - t2) + s2;
                            hist[k] = [s, s1, t, t1];
                            path[k % 2] = t;
                        }
                        y[n] = 0.5 * (path[0] + sign * path[1]);
                    }
                }

                #[test]
                fn matches_the_definition() {
                    const N: usize = 300;
                    let mut rng = Rng(0x1234_5678_9abc_def1);
                    for count in 0..=7 {
                        let c = coeffs(count);
                        let c = &c[..count];
                        let mut x = [0.0 as $t; 2 * N];
                        x.fill_with(|| rng.uniform() as $t);

                        // Up: 2·H on the input with a zero after each sample.
                        let (mut stuffed, mut want) = ([0.0; 2 * N], [0.0; 2 * N]);
                        for i in 0..N {
                            stuffed[2 * i] = 2.0 * x[i] as f64;
                        }
                        reference(c, &stuffed, &mut want, 1.0);
                        let mut got = [0.0 as $t; 2 * N];
                        let (mut x1, mut y1) = ([0.0; 7], [0.0; 7]);
                        $up(c, &mut x1, &mut y1, &x[..N], &mut got);
                        for i in 0..2 * N {
                            assert!((got[i] as f64 - want[i]).abs() < $eps, "up {count} {i}");
                        }

                        // Down: H, then the samples of odd index.
                        let mut full = [0.0; 2 * N];
                        for i in 0..2 * N {
                            full[i] = x[i] as f64;
                        }
                        let mut high = [0.0; 2 * N];
                        reference(c, &full, &mut want, 1.0);
                        reference(c, &full, &mut high, -1.0);
                        let (mut l, mut h, mut d) = ([0.0; N], [0.0; N], [0.0; N]);
                        let (mut x1, mut y1) = ([0.0; 7], [0.0; 7]);
                        $split(c, &mut x1, &mut y1, &x, &mut l, &mut h);
                        let (mut x1, mut y1) = ([0.0; 7], [0.0; 7]);
                        $down(c, &mut x1, &mut y1, &x, &mut d);
                        for i in 0..N {
                            assert!((l[i] as f64 - want[2 * i + 1]).abs() < $eps);
                            assert!((h[i] as f64 - high[2 * i + 1]).abs() < $eps);
                            assert_eq!(l[i].to_bits(), d[i].to_bits());
                        }
                    }
                }

                #[test]
                fn one_cell_by_hand() {
                    // Exact in binary: (s - y1) * a + x1.
                    let (mut x1, mut y1) = ([0.5], [0.25]);
                    let got = $up_step(&[0.5], &mut x1, &mut y1, 1.0);
                    assert_eq!(got, (0.875, 1.0));
                    assert_eq!((x1, y1), ([1.0], [0.875]));
                    // Two cells: index 0 on the second sample of the pair, index 1 on the first.
                    let (mut x1, mut y1) = ([0.0; 2], [0.0; 2]);
                    let got = $down_step(&[0.5, 0.25], &mut x1, &mut y1, 4.0, 8.0);
                    assert_eq!(got, 2.5);
                    assert_eq!((x1, y1), ([8.0, 4.0], [4.0, 1.0]));
                    let (mut x1, mut y1) = ([0.0; 2], [0.0; 2]);
                    let got = $split_step(&[0.5, 0.25], &mut x1, &mut y1, 4.0, 8.0);
                    assert_eq!(got, (2.5, 1.5));
                }

                #[test]
                fn constant_input_is_exact() {
                    let c = coeffs(7);
                    let c = &c[..7];
                    for v in [0.0, 0.1, -0.7, 1e-30, -3.0e37, <$t>::MIN_POSITIVE / 8.0] {
                        let v = v as $t;
                        let (mut x1, mut y1) = ([v; 7], [v; 7]);
                        for _ in 0..3 {
                            let (a, b) = $up_step(c, &mut x1, &mut y1, v);
                            assert_eq!((a.to_bits(), b.to_bits()), (v.to_bits(), v.to_bits()));
                            let d = $down_step(c, &mut x1, &mut y1, v, v);
                            assert_eq!(d.to_bits(), v.to_bits());
                            let (l, h) = $split_step(c, &mut x1, &mut y1, v, v);
                            assert_eq!((l.to_bits(), h.to_bits()), (v.to_bits(), 0));
                            for s in x1.iter().chain(&y1) {
                                assert_eq!(s.to_bits(), v.to_bits());
                            }
                        }
                    }
                    // Not for -0.0, which comes out as +0.0 when a coefficient is positive.
                    let (mut x1, mut y1) = ([-0.0], [-0.0]);
                    let (a, _) = $up_step(&[0.5], &mut x1, &mut y1, -0.0);
                    assert_eq!(a.to_bits(), 0);
                }

                #[test]
                fn blocks_split_anywhere() {
                    let c = coeffs(5);
                    let c = &c[..5];
                    let mut rng = Rng(0x0fed_cba9_8765_4321);
                    let mut x = [0.0 as $t; 64];
                    x.fill_with(|| rng.uniform() as $t);
                    let (mut whole, mut parts) = ([0.0; 128], [0.0; 128]);
                    let (mut x1, mut y1) = ([0.0; 5], [0.0; 5]);
                    $up(c, &mut x1, &mut y1, &x, &mut whole);
                    let (mut x2, mut y2) = ([0.0; 5], [0.0; 5]);
                    $up(c, &mut x2, &mut y2, &x[..13], &mut parts[..26]);
                    $up(c, &mut x2, &mut y2, &x[13..], &mut parts[26..]);
                    assert_eq!(whole, parts);
                    assert_eq!((x1, y1), (x2, y2));
                    let (mut whole, mut parts) = ([0.0; 32], [0.0; 32]);
                    $down(c, &mut x1, &mut y1, &x, &mut whole);
                    $down(c, &mut x2, &mut y2, &x[..26], &mut parts[..13]);
                    $down(c, &mut x2, &mut y2, &x[26..], &mut parts[13..]);
                    assert_eq!(whole, parts);
                    assert_eq!((x1, y1), (x2, y2));
                }

                #[test]
                fn mismatched_lengths() {
                    let c = coeffs(5);
                    let x: [$t; 9] = [1.0, 2.0, -1.0, 0.5, 0.25, 3.0, -2.0, 1.5, 9.0];
                    for nc in 0..=5 {
                        for nx in 0..=5 {
                            for ny in 0..=5 {
                                let n = nc.min(nx).min(ny);
                                let (mut x1, mut y1) = ([7.0; 5], [7.0; 5]);
                                let (mut x2, mut y2) = ([7.0; 5], [7.0; 5]);
                                let got = $up_step(&c[..nc], &mut x1[..nx], &mut y1[..ny], 1.0);
                                let want = $up_step(&c[..n], &mut x2[..n], &mut y2[..n], 1.0);
                                assert_eq!(got, want);
                                assert_eq!((x1, y1), (x2, y2));
                                assert_eq!(x1[n..], [7.0; 5][n..]);
                                assert_eq!(y1[n..], [7.0; 5][n..]);
                            }
                        }
                    }
                    // Without cells both paths pass the input through.
                    assert_eq!($up_step(&[], &mut [], &mut [], 0.3), (0.3, 0.3));
                    for ni in 0..=9 {
                        for no in 0..=9 {
                            let (mut x1, mut y1) = ([0.0; 5], [0.0; 5]);
                            let mut out = [7.0; 9];
                            $up(&c, &mut x1, &mut y1, &x[..ni], &mut out[..no]);
                            let n = 2 * ni.min(no / 2);
                            assert_eq!(out[n..], [7.0; 9][n..]);
                            assert!(out[..n].iter().all(|v| *v != 7.0));
                            let mut out = [7.0; 9];
                            $down(&c, &mut x1, &mut y1, &x[..ni], &mut out[..no]);
                            let n = (ni / 2).min(no);
                            assert_eq!(out[n..], [7.0; 9][n..]);
                            assert!(out[..n].iter().all(|v| *v != 7.0));
                            let (mut low, mut high) = ([7.0; 9], [7.0; 9]);
                            let h = &mut high[..no.div_ceil(2)];
                            $split(&c, &mut x1, &mut y1, &x[..ni], &mut low[..no], h);
                            let n = n.min(no.div_ceil(2));
                            assert_eq!(low[n..], [7.0; 9][n..]);
                            assert_eq!(high[n..], [7.0; 9][n..]);
                            assert!(low[..n].iter().all(|v| *v != 7.0));
                            assert!(high[..n].iter().all(|v| *v != 7.0));
                        }
                    }
                }
            }
        };
    }

    halfband_tests!(
        f64_tests,
        f64,
        upsample_step_f64,
        downsample_step_f64,
        downsample_split_step_f64,
        upsample_f64,
        downsample_f64,
        downsample_split_f64,
        1e-13
    );
    halfband_tests!(
        f32_tests,
        f32,
        upsample_step_f32,
        downsample_step_f32,
        downsample_split_step_f32,
        upsample_f32,
        downsample_f32,
        downsample_split_f32,
        1e-5
    );
    #[cfg(feature = "std")]
    halfband_tests!(
        fma_f64_tests,
        f64,
        upsample_step_fma_f64,
        downsample_step_fma_f64,
        downsample_split_step_fma_f64,
        upsample_fma_f64,
        downsample_fma_f64,
        downsample_split_fma_f64,
        1e-13
    );
    #[cfg(feature = "std")]
    halfband_tests!(
        fma_f32_tests,
        f32,
        upsample_step_fma_f32,
        downsample_step_fma_f32,
        downsample_split_step_fma_f32,
        upsample_fma_f32,
        downsample_fma_f32,
        downsample_split_fma_f32,
        1e-5
    );

    /// The fused cell rounds once: here the unfused product is rounded and the result differs.
    #[cfg(feature = "std")]
    #[test]
    fn fused_cell_rounds_once() {
        let a = 1.0 + f64::EPSILON;
        let s = 1.0 - f64::EPSILON;
        let (mut x1, mut y1) = ([-1.0], [0.0]);
        let (fused, _) = upsample_step_fma_f64(&[a], &mut x1, &mut y1, s);
        assert_eq!(fused, a.mul_add(s, -1.0));
        assert_eq!(fused, -f64::EPSILON * f64::EPSILON);
        let (mut x1, mut y1) = ([-1.0], [0.0]);
        assert_eq!(upsample_step_f64(&[a], &mut x1, &mut y1, s).0, 0.0);
        let a = 1.0 + f32::EPSILON;
        let s = 1.0 - f32::EPSILON;
        let (mut x1, mut y1) = ([-1.0], [0.0]);
        let (fused, _) = upsample_step_fma_f32(&[a], &mut x1, &mut y1, s);
        assert_eq!(fused, -f32::EPSILON * f32::EPSILON);
    }
}
