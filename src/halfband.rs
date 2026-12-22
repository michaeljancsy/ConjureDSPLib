// This file is a port of the coefficient designer and of the portable (FPU) resamplers of HIIR 1.50
// by Laurent de Soras (https://ldesoras.fr/prod.html#src_hiir), distributed under the following
// license. The designer's formulas for the nome, the count, the attenuation and the coefficients
// have been replaced.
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
//! The designer designs the same filters by different formulas: HIIR computes the nome from a
//! series cut off after four terms and the coefficients from theta series, and this module both
//! from the arithmetic-geometric mean. So its coefficients differ from HIIR's,
//! most for narrow transitions.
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
//! Outside those ranges the results are meaningless. Nothing is checked at run time.
//!
//! ```text
//! a_0 = 1,  b_0 = sin(π·tb),   a_{j+1} = (a_j + b_j)/2,  b_{j+1} = √(a_j·b_j),   up to a_N ≈ b_N
//! t_N = a_N·cot(c·π/n),        t_{j-1} = t_j·√((t_j² + b_j²)/(t_j² + a_j²))
//! coeffs[c - 1] = 1/(t_0 + √(1 + t_0²))²,     c = 1, …, count,   n = 2·count + 1
//!
//! log_q = -2π·M(1, sin(π·tb))/M(1, cos(π·tb))
//! attenuation = 10·log10(1 + 1/kd),           kd = modulus(n·log_q)
//! ```
//!
//! `M` is the arithmetic-geometric mean ([`agm_f64`]), `q` is the nome of the filter, and
//! `modulus(L)` is the modulus `k` whose nome is `e^L`, `L = -π·M(1, √(1 - k²))/M(1, k)`. The code
//! doubles `L` until it is at most -40, where `k` is `4·e^(L/2)` up to rounding, and undoes each
//! doubling by `k ← 2·√k/(1 + k)`. [`coeff_count_f64`] solves `attenuation = 10·log10(1 + 1/kd)`
//! for `n` and rounds it up to an odd number. When `kd` is far below the rounding of 1, both use
//! `log(kd) = log(4) + n·log_q/2` and `attenuation = -10·log10(kd)`, so that no number becomes too
//! small for an `f64`.
//!
//! **Where the formulas come from.** `t_0` is `cn/sn` at `2K·c/n`, for the modulus `cos(π·tb)` with
//! `K` its quarter period, by the descending Landen transformation (F. W. J. Olver et al. (eds.),
//! *NIST Digital Library of Mathematical Functions* (DLMF), eqs. 22.7.2 to 22.7.4,
//! <https://dlmf.nist.gov/22.7>), and the coefficient is `(1 - cn)/(1 + cn)`. That this is the
//! elliptic half-band filter of the stated transition and attenuation, whose response has equal
//! ripples, is a standard result, not proved in Lean. HIIR writes the same design with the modulus
//! `k = tan²((1 - 2·tb)·π/4)`.
//!
//! **Proved in exact arithmetic**, for `0 < tb < 1/2`:
//!
//! - every coefficient is in `(0, 1)`, and each is larger than the one before, for any number of
//!   steps `N` (`halfband.coeff_real_mem_Ioo`, `halfband.coeff_real_strictMonoOn`), so every pole
//!   is inside the unit circle (`halfband.design_real_pole_norm_lt_one`);
//! - `log_q < 0` (`halfband.logNome_real_neg`), and `e^log_q` is the nome
//!   `exp(-π·M(1, k')/M(1, k))` of HIIR's `k`, with `k' = √(1 - k²)`
//!   (`halfband.logNome_real_eq_hiir`);
//! - one step `t_j → t_{j-1}` is the Landen transformation of `cn/sn`, when `a_{j-1}`, `b_{j-1}`
//!   and `sn` are above 0 and `dn ≥ 0` (`halfband.descend_real_landen`), and `1/(t + √(1 + t²))²`
//!   is `(1 - cn)/(1 + cn)` for `t = cn/sn`, when `sn > 0` and `cn ≥ 0`
//!   (`halfband.coeffOf_real_eq`);
//! - undoing a doubling is exact: the logarithm of the nome of `2·√k/(1 + k)` is half that of `k`,
//!   for `0 < k < 1` (`halfband.modulusLogNome_real_landen`).
//!
//! The designer computes exactly the operations written in its functions' documentation and never
//! fails, given that libm's functions never panic (`halfband.design_f64_spec` and the others). No
//! error bound is proved for the stored coefficients.
//!
//! # Limits of the design
//!
//! Only the number format limits the filters. Rounding adds at most `3e-15 + 3e-16/tb` to the
//! magnitude of the stop band with the `f64` coefficients, and at most `4e-8/tb` when they are
//! rounded to `f32`; the rest is the designed attenuation, also at the very edge of the band
//! (measured, not proved: for 1 to 64 coefficients at 24 transitions from `1e-9` to 0.4999, at 201
//! frequencies from `fs·(1/4 + tb/2)` to `fs/2`, closer together near the edge, the response
//! computed in `f64` from the stored coefficients). For example, 24 coefficients at `tb = 0.01`,
//! designed for 210.7 dB, reach 123.7 dB in `f32` (measured, not proved).
//!
//! Rounded to `f32`, some coefficients are exactly 1 at `tb` of `1e-9` and `1e-8`, and none are
//! from `1e-7` up (measured, not proved, on the same grid). A cell with the coefficient 1 has its
//! pole on the unit circle, so its state does not decay.
//!
//! Call these through the module, as `halfband::upsample_f32`.

use crate::special::agm_f64;
use core::f64::consts::{LN_10, LN_2, PI};

/// The most steps [`agm_table_f64`] takes.
const MAX_STEPS: usize = 16;

/// The logarithm of the nome `q` of a transition width: `-2.0 * PI * agm_f64(1.0,
/// libm::sin(PI * transition)) / agm_f64(1.0, libm::sin(PI * (0.5 - transition)))`
/// (`halfband.log_nome_f64_eq`).
fn log_nome_f64(transition: f64) -> f64 {
    let kp = libm::sin(PI * transition);
    let k = libm::sin(PI * (0.5 - transition));
    -2.0 * PI * agm_f64(1.0, kp) / agm_f64(1.0, k)
}

/// The order for an attenuation, before it is rounded up to an integer, from the logarithm of the
/// nome; see [`coeff_count_f64`].
fn order_f64(attenuation_db: f64, log_q: f64) -> f64 {
    let log_qd = if attenuation_db > 170.0 {
        -2.0 * (attenuation_db * LN_10 / 10.0 + 2.0 * LN_2)
    } else {
        let p = libm::pow(10.0, -attenuation_db / 10.0);
        let kd = p / (1.0 - p);
        let kdp = libm::sqrt((1.0 - kd) * (1.0 + kd));
        -PI * agm_f64(1.0, kdp) / agm_f64(1.0, kd)
    };
    log_qd / log_q
}

/// The coefficient count for an attenuation, from the logarithm of the nome; see
/// [`coeff_count_f64`].
fn count_from_log_nome_f64(attenuation_db: f64, log_q: f64) -> usize {
    let order = libm::ceil(order_f64(attenuation_db, log_q)) as usize;
    // The order is made odd (one more if it is even), at least 3, and is `2 * count + 1`.
    let mut count = order / 2;
    if count == 0 {
        count = 1;
    }
    // Rounding can put the order just above or below an odd number.
    if count > 1 && attenuation_from_log_nome_f64(count - 1, log_q) >= attenuation_db {
        count - 1
    } else if attenuation_from_log_nome_f64(count, log_q) < attenuation_db {
        count + 1
    } else {
        count
    }
}

/// The designed attenuation from the logarithm of the nome; see [`attenuation_f64`].
fn attenuation_from_log_nome_f64(coeff_count: usize, log_q: f64) -> f64 {
    let log_qd = (2.0 * coeff_count as f64 + 1.0) * log_q;
    if log_qd < -80.0 {
        -10.0 / LN_10 * (2.0 * LN_2 + 0.5 * log_qd)
    } else {
        let kd = modulus_f64(log_qd);
        -10.0 * libm::log10(kd / (1.0 + kd))
    }
}

/// The modulus whose nome has the logarithm `log_q`: with `m = 0`, while `m < 32` and
/// `log_q > -40.0`, `log_q = log_q * 2.0` and `m = m + 1`; then `k = 4.0 * libm::exp(0.5 *
/// log_q)`, and `m` times `k = 2.0 * libm::sqrt(k) / (1.0 + k)` (`halfband.modulus_f64_eq`).
fn modulus_f64(log_q: f64) -> f64 {
    let mut log_q = log_q;
    let mut m: usize = 0;
    while m < 32 && log_q > -40.0 {
        log_q *= 2.0;
        m += 1;
    }
    let mut k = 4.0 * libm::exp(0.5 * log_q);
    while m > 0 {
        k = 2.0 * libm::sqrt(k) / (1.0 + k);
        m -= 1;
    }
    k
}

/// Writes `a_0`, …, `a_N` and `b_0`, …, `b_N` to the start of `a` and `b` and returns `N`: from
/// `a_0 = 1.0` and `b_0 = libm::sin(PI * transition)`, while `n < 16` and not
/// `a_n - b_n <= f64::EPSILON * a_n`, `a_{n+1} = 0.5 * (a_n + b_n)` and
/// `b_{n+1} = libm::sqrt(a_n * b_n)` (`halfband.agm_table_f64_spec`).
#[allow(clippy::neg_cmp_op_on_partial_ord)]
fn agm_table_f64(transition: f64, a: &mut [f64; 17], b: &mut [f64; 17]) -> usize {
    let mut an = 1.0;
    let mut bn = libm::sin(PI * transition);
    a[0] = an;
    b[0] = bn;
    let mut n: usize = 0;
    // The test is written as `!(an - bn <= …)`, not `an - bn > …`, so that a NaN keeps the loop
    // going to the cap.
    while n < MAX_STEPS && !(an - bn <= f64::EPSILON * an) {
        let next = 0.5 * (an + bn);
        bn = libm::sqrt(an * bn);
        an = next;
        n += 1;
        a[n] = an;
        b[n] = bn;
    }
    n
}

/// `t_0` from `t_n = t`: while `n > 0`,
/// `t = t * libm::sqrt((t * t + b[n] * b[n]) / (t * t + a[n] * a[n]))` and `n = n - 1`
/// (`halfband.descend_f64_eq`).
fn descend_f64(t: f64, n: usize, a: &[f64; 17], b: &[f64; 17]) -> f64 {
    let mut t = t;
    let mut n = n;
    while n > 0 {
        let t2 = t * t;
        t *= libm::sqrt((t2 + b[n] * b[n]) / (t2 + a[n] * a[n]));
        n -= 1;
    }
    t
}

/// Coefficient `index` of a filter of order `order`, from the `steps` steps of
/// [`agm_table_f64`]: with `c = (index + 1) as f64`, `cot = 1.0 / libm::tan(c * PI / order)` if
/// `4.0 * c < order` and `libm::tan((order - 2.0 * c) * PI / (2.0 * order))` otherwise,
/// `t = descend_f64(a[steps] * cot, steps, a, b)` and `s = t + libm::sqrt(1.0 + t * t)`, returns
/// `1.0 / (s * s)` (`halfband.coeff_f64_eq`).
fn coeff_f64(index: usize, order: f64, steps: usize, a: &[f64; 17], b: &[f64; 17]) -> f64 {
    let c = (index + 1) as f64;
    let cot = if 4.0 * c < order {
        1.0 / libm::tan(c * PI / order)
    } else {
        libm::tan((order - 2.0 * c) * PI / (2.0 * order))
    };
    let t = descend_f64(a[steps] * cot, steps, a, b);
    let s = t + libm::sqrt(1.0 + t * t);
    1.0 / (s * s)
}

/// The number of coefficients designed for a stop-band attenuation of at least `attenuation_db`
/// with a transition band of width `transition` (a fraction of the higher sample rate); at least 1.
///
/// With `log_q` the logarithm of the nome (see the [module documentation](self#design)), the order
/// is `libm::ceil(log_qd / log_q) as usize` (Rust's conversion: a negative number or a NaN gives 0,
/// and one too large `usize::MAX`), where
///
/// - for `attenuation_db > 170.0`,
///   `log_qd = -2.0 * (attenuation_db * LN_10 / 10.0 + 2.0 * LN_2)`;
/// - otherwise, with `p = libm::pow(10.0, -attenuation_db / 10.0)`, `kd = p / (1.0 - p)` and
///   `kdp = libm::sqrt((1.0 - kd) * (1.0 + kd))`,
///   `log_qd = -PI * agm_f64(1.0, kdp) / agm_f64(1.0, kd)`.
///
/// The count `c` is that order divided by 2, rounded down, or 1 if that is 0; then `c - 1` if
/// `c > 1` and [`attenuation_f64`] of `c - 1` is at least `attenuation_db`, and otherwise `c + 1`
/// if that of `c` is below it (`halfband.coeff_count_f64_eq`).
pub fn coeff_count_f64(attenuation_db: f64, transition: f64) -> usize {
    count_from_log_nome_f64(attenuation_db, log_nome_f64(transition))
}

/// The designed stop-band attenuation in dB of a filter of `coeff_count` coefficients with a
/// transition band of width `transition` (a fraction of the higher sample rate).
///
/// With `log_q` the logarithm of the nome and `modulus` the function of the [module
/// documentation](self#design), and `log_qd = (2.0 * (coeff_count as f64) + 1.0) * log_q`, returns
/// `-10.0 / LN_10 * (2.0 * LN_2 + 0.5 * log_qd)` if `log_qd < -80.0`, and otherwise, with
/// `kd = modulus(log_qd)`, `-10.0 * libm::log10(kd / (1.0 + kd))` (`halfband.attenuation_f64_eq`).
pub fn attenuation_f64(coeff_count: usize, transition: f64) -> f64 {
    attenuation_from_log_nome_f64(coeff_count, log_nome_f64(transition))
}

/// Fills the first `filled` entries of `coeffs` with those of a filter of `count` coefficients.
fn fill_f64(coeffs: &mut [f64], filled: usize, count: usize, transition: f64) {
    let mut a = [0.0; 17];
    let mut b = [0.0; 17];
    let steps = agm_table_f64(transition, &mut a, &mut b);
    let order = 2.0 * count as f64 + 1.0;
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < filled {
        coeffs[i] = coeff_f64(i, order, steps, &a, &b);
        i += 1;
    }
}

/// Designs a filter for a stop-band attenuation of `attenuation_db` and a transition band of width
/// `transition` (a fraction of the higher sample rate): returns the number of coefficients it
/// needs, `count = coeff_count_f64(attenuation_db, transition)`, and writes the first `min(count,
/// coeffs.len())` of them, leaving the rest of `coeffs` unchanged (`halfband.design_f64_spec`).
/// When the result is more than `coeffs.len()`, the coefficients written are not a complete filter.
///
/// The coefficients are computed as the [module documentation](self#design) says.
pub fn design_f64(attenuation_db: f64, transition: f64, coeffs: &mut [f64]) -> usize {
    let count = coeff_count_f64(attenuation_db, transition);
    let filled = if count < coeffs.len() {
        count
    } else {
        coeffs.len()
    };
    fill_f64(coeffs, filled, count, transition);
    count
}

/// Designs a filter of `coeffs.len()` coefficients with a transition band of width `transition` (a
/// fraction of the higher sample rate), and fills `coeffs` with them, computed as in [`design_f64`]
/// (`halfband.design_for_count_f64_spec`). Its designed attenuation is
/// `attenuation_f64(coeffs.len(), transition)`.
pub fn design_for_count_f64(transition: f64, coeffs: &mut [f64]) {
    let count = coeffs.len();
    fill_f64(coeffs, count, count, transition);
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

    /// Values computed by HIIR 1.50 itself, compiled with Apple clang, for transitions wide enough
    /// that its shorter series for the nome (cut off after `150·e^13`) is accurate: the next term,
    /// `1707·e^17`, is below `1e-15·e` for `e < 0.07`.
    #[test]
    #[allow(clippy::excessive_precision)] // as HIIR prints them
    fn matches_hiir_for_wide_transitions() {
        let designs: [(f64, f64, &[f64]); 4] = [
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
        ];
        for (tb, attenuation, want) in designs {
            // HIIR takes `4·√q` for the modulus `kd` with nome `q`, which is larger by a factor of
            // about `1 + 4q`, `q = kd²/16`. For 0.45 its nome is less accurate: it subtracts a
            // number near 1 from 1.
            let tol = if tb == 0.45 { 1e-11 } else { 1e-13 };
            let kd = libm::pow(10.0, -attenuation / 10.0);
            let above = attenuation_f64(want.len(), tb) - attenuation;
            let expected = 10.0 / core::f64::consts::LN_10 * 0.25 * kd * kd;
            assert!(
                (above - expected).abs() <= 0.05 * expected + tol * attenuation,
                "{tb}"
            );
            let got = design(want.len(), tb);
            for (g, w) in got.iter().zip(want) {
                close(*g, *w, tol);
            }
        }
        // HIIR's counts; its -1 for 0.5 dB with a transition of 0.001 is 1 here.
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

    /// The attenuations and the coefficients computed by mpmath with 300-bit precision from its own
    /// elliptic integral, Jacobi and theta functions: with `K` and `cn` of modulus `cos(π·tb)`,
    /// `(1 - cn(2K·c/n))/(1 + cn(2K·c/n))`.
    #[test]
    fn matches_high_precision_values() {
        let designs: [(f64, f64, &[f64]); 5] = [
            (
                0.01,
                69.1522667109832,
                &[
                    0.07711507983328052,
                    0.26596852652365566,
                    0.48207062506472625,
                    0.6651041532673053,
                    0.7968204713349449,
                    0.8841015085535116,
                    0.9412514277770155,
                    0.9820054141951103,
                ],
            ),
            (
                0.0001,
                32.52821135927886,
                &[
                    0.2550244154906201,
                    0.647645692631222,
                    0.8672914965016902,
                    0.9542687731375067,
                    0.9847281824377647,
                    0.9949683909205255,
                    0.9983950438093886,
                    0.9996324470741729,
                ],
            ),
            (
                1e-06,
                19.942140272269945,
                &[
                    0.4607705322144769,
                    0.8637353402680321,
                    0.9723736367788817,
                    0.9946543829569365,
                    0.9989750335213731,
                    0.9998038638157518,
                    0.9999627242405688,
                    0.9999941918991759,
                ],
            ),
            (
                1e-09,
                11.669888083736701,
                &[
                    0.7115130362333308,
                    0.9715886439329684,
                    0.997556393941689,
                    0.999792340736279,
                    0.9999823710409935,
                    0.9999985035494354,
                    0.9999998730499219,
                    0.9999999901324758,
                ],
            ),
            (
                0.49,
                288.66181524415947,
                &[
                    0.052118253145843924,
                    0.23198548710531844,
                    0.6360336519733638,
                ],
            ),
        ];
        for (tb, attenuation, want) in designs {
            close(attenuation_f64(want.len(), tb), attenuation, 2e-15);
            let got = design(want.len(), tb);
            for (g, w) in got.iter().zip(want) {
                close(*g, *w, 3e-15);
            }
        }
        for (tb, count, attenuation) in [
            (0.001, 1, 4.927199082132551),
            (0.001, 2, 9.501986278849213),
            (0.001, 24, 140.86711328856845),
            (0.0001, 40, 177.6415819643248),
            (0.003, 30, 210.04133985658007),
            (1e-06, 30, 86.98068162428817),
            (0.01, 40, 352.1559973693554),
            (1e-09, 64, 125.85134751736108),
            (0.1, 192, 3247.848248275127),
            (0.1, 193, 3264.751463070911),
            (0.45, 58, 3281.7818026787195),
            (0.0343747, 300, 3560.937397286387),
            (0.001, 1000, 5992.393973900963),
            (1e-09, 3000, 6128.5806135074035),
            (0.4999, 64, 10584.647496946545),
            (0.3, 100000, 3154594.3094052295),
        ] {
            close(attenuation_f64(count, tb), attenuation, 2e-15);
            assert_eq!(coeff_count_f64(attenuation - 1e-9, tb), count);
            assert_eq!(coeff_count_f64(attenuation + 1e-9, tb), count + 1);
        }
    }

    /// The modulus with a given nome, `(θ2/θ3)²` by mpmath with 300-bit precision.
    #[test]
    fn modulus_of_a_nome() {
        for (log_q, want) in [
            (-0.3, 0.9999999999999587),
            (-3.0, 0.7418393993343773),
            (-30.0, 1.2236092820068451e-06),
            (-39.9, 8.66732491384159e-09),
            (-41.0, 5.00061146554697e-09),
            (-700.0, 3.971836158505992e-152),
        ] {
            close(modulus_f64(log_q), want, 1e-15);
        }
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

    /// `|H|` at the frequency `1/4 + d` (a fraction of the higher rate), from the coefficients.
    /// With `φ = 4πd`, `z⁻² = -e^(-jφ)`, and a cell is
    /// `((a - 1) + v + j·sin φ)/((1 - a) + a·v + j·a·sin φ)` with `v = 2·sin²(φ/2)`,
    /// which does not cancel for `a` near 1 and small `d`.
    fn magnitude(coeffs: &[f64], d: f64) -> f64 {
        let (phi, half) = (4.0 * PI * d, 2.0 * PI * d);
        let (s, v) = (libm::sin(phi), 2.0 * libm::sin(half) * libm::sin(half));
        let mut path = [(1.0, 0.0), (-libm::sin(half), -libm::cos(half))];
        for (k, &a) in coeffs.iter().enumerate() {
            let (nr, ni, dr, di) = ((a - 1.0) + v, s, (1.0 - a) + a * v, a * s);
            let m = dr * dr + di * di;
            let cell = ((nr * dr + ni * di) / m, (ni * dr - nr * di) / m);
            path[k % 2] = mul(path[k % 2], cell);
        }
        let [p, q] = path;
        0.5 * libm::hypot(p.0 + q.0, p.1 + q.1)
    }

    /// The largest `|H|` over 201 frequencies of the stop band, from its edge `1/4 + tb/2` to 1/2,
    /// closer together near the edge.
    fn worst(coeffs: &[f64], tb: f64) -> f64 {
        let edge = 0.5 * tb;
        let mut most = 0.0;
        for i in 0..=200 {
            let t = i as f64 / 200.0;
            let m = magnitude(coeffs, edge + (0.25 - edge) * t * t * t * t);
            assert!(m.is_finite());
            most = f64::max(most, m);
        }
        most
    }

    /// The transitions of the tests below, from `1e-9` to nearly 1/2.
    const TRANSITIONS: [f64; 24] = [
        1e-9, 1e-8, 1e-7, 1e-6, 1e-5, 1e-4, 3e-4, 1e-3, 3e-3, 0.01, 0.02, 0.0343747, 0.05, 0.1,
        0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.45, 0.49, 0.499, 0.4999,
    ];

    #[test]
    fn designs_reach_the_designed_attenuation() {
        for tb in TRANSITIONS {
            for count in 1..=64 {
                let mut c = [0.0; 64];
                let c = &mut c[..count];
                design_for_count_f64(tb, c);
                let mut last = 0.0;
                for a in c.iter() {
                    assert!(*a > last && *a < 1.0, "{count}, {tb}: {a} after {last}");
                    last = *a;
                }
                let designed = libm::pow(10.0, -attenuation_f64(count, tb) / 20.0);
                let rounding = 3e-15 + 3e-16 / tb;
                let got = worst(c, tb);
                assert!(got <= designed + rounding, "{count}, {tb}: {got:e}");
                // The stop band starts where it was asked to: at its edge the attenuation is the
                // designed one, neither less nor more.
                let edge = magnitude(c, 0.5 * tb);
                assert!(
                    (edge - designed).abs() <= rounding,
                    "{count}, {tb}: {edge:e}"
                );
                for a in c.iter_mut() {
                    *a = (*a as f32) as f64;
                }
                let got = worst(c, tb);
                assert!(got <= designed + 4e-8 / tb, "{count}, {tb}: {got:e}");
                let last = c[count - 1];
                assert!(tb < 1e-7 || last < 1.0, "{count}, {tb}");
                assert!(tb >= 1e-7 || count < 64 || last == 1.0, "{count}, {tb}");
            }
        }
    }

    /// Narrow transitions with many coefficients, in dB.
    #[test]
    fn narrow_transitions() {
        for (tb, count, want) in [
            (0.001, 24, 140.87),
            (0.0001, 40, 177.64),
            (0.003, 30, 210.04),
            (1e-6, 30, 86.98),
        ] {
            let mut c = [0.0; 40];
            design_for_count_f64(tb, &mut c[..count]);
            let got = -20.0 * libm::log10(worst(&c[..count], tb));
            assert!((got - want).abs() < 0.01, "{got} against {want}");
            let designed = attenuation_f64(count, tb);
            assert!((designed - want).abs() < 0.01, "{designed} against {want}");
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
            let d = attenuation_f64(count, tb);
            let got = -20.0 * libm::log10(worst(&c[..count], tb));
            assert!((d - designed).abs() < 0.06, "{count}, {tb}: {d}");
            assert!((got - want).abs() < 0.06, "{count}, {tb}: {got}");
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

    /// Undoes `attenuation_f64` for every count, whatever the rounding of the order.
    #[test]
    fn count_of_a_designed_attenuation() {
        for tb in TRANSITIONS {
            for count in 1..=400 {
                let db = attenuation_f64(count, tb);
                assert!(db.is_finite());
                assert_eq!(coeff_count_f64(db, tb), count, "{count}, {tb}");
                assert_eq!(
                    coeff_count_f64(db.next_up(), tb),
                    count + 1,
                    "{count}, {tb}"
                );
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

    /// The loops end by their tolerances, before the caps.
    #[test]
    fn steps_stay_below_the_caps() {
        for tb in TRANSITIONS {
            let (mut a, mut b) = ([0.0; 17], [0.0; 17]);
            let n = agm_table_f64(tb, &mut a, &mut b);
            assert!(n <= 8, "{tb}: {n}");
            assert!(a[n] - b[n] <= f64::EPSILON * a[n]);
            // `2^10` times the logarithm of the nome is below -40.
            assert!(1024.0 * 3.0 * log_nome_f64(tb) < -40.0, "{tb}");
        }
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
        assert_eq!(coeff_count_f64(f64::INFINITY, 0.1), usize::MAX / 2 + 1);
        assert!(modulus_f64(0.0).is_finite());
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
