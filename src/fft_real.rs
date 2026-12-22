// This file is a port of FFTReal 2.11 by Laurent de Soras (https://ldesoras.fr/prod.html),
// Copyright (c) 1999-2010 Laurent de Soras, distributed under the following license.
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

//! doc

use core::f64::consts::PI;

/// `√2/2` in `f64`: the same value as FFTReal's `SQRT2 * 0.5` (checked by the tests).
const SQRT2_2_F64: f64 = core::f64::consts::FRAC_1_SQRT_2;
/// `√2/2` in `f32`: FFTReal's `DataType (SQRT2 * 0.5)`, the `f64` value rounded.
const SQRT2_2_F32: f32 = core::f64::consts::FRAC_1_SQRT_2 as f32;

/// The largest `bits` of a size `n = 2^bits` (FFTReal's `MAX_BIT_DEPTH`).
const MAX_BITS: usize = 30;

/// The number of entries of the cosine table a transform of size `n` needs: `n/2 - 4` for
/// `n >= 16`, else `0` (`fft_real.trig_len_eq`).
pub const fn trig_len(n: usize) -> usize {
    if n >= 16 {
        n / 2 - 4
    } else {
        0
    }
}

/// `bits` when `n = 2^bits` with `bits <= MAX_BITS`, else `MAX_BITS + 1`.
fn size_bits(n: usize) -> usize {
    let mut bits = 0;
    let mut len = 1;
    while bits <= MAX_BITS && len != n {
        len *= 2;
        bits += 1;
    }
    bits
}

/// The bit-reversed index after `r`, for `n` a power of two and `r < n`: adds 1 to `r` with the
/// carry going from the highest bit down (`init_br_lut`'s `++br_index`). After the last index,
/// `n - 1`, comes `0`.
fn next_reversed(r: usize, n: usize) -> usize {
    let mut r = r;
    let mut bit = n / 2;
    while bit > 0 && r >= bit {
        r -= bit;
        bit /= 2;
    }
    r + bit
}

/// Fills the first [`trig_len`]`(n)` entries of `trig` with the cosine table of size `n`, in
/// `f64`, and returns `true`. Returns `false`, writing nothing, when `n` is not `2^bits` with
/// `bits <= 30` or `trig` is shorter than `trig_len(n)` (`fft_real.init_trig_f64_eq`,
/// `fft_real.init_trig_f64_invalid`). Entries past the first `trig_len(n)` are left unchanged.
///
/// For each level `l = 3, ..., bits - 1`, with `len = 2^(l-1)`, entry `len - 4 + i`
/// (`0 <= i < len`) is `libm::cos((i as f64) * m)` with `m = PI / ((len * 2) as f64)`:
/// `cos(i·π/2^l)`, up to rounding and libm's error.
pub fn init_trig_f64(trig: &mut [f64], n: usize) -> bool {
    if size_bits(n) > MAX_BITS || trig.len() < trig_len(n) {
        return false;
    }
    let mut len = 4;
    while len < n / 2 {
        init_level_f64(trig, len, PI / ((len * 2) as f64));
        len *= 2;
    }
    true
}

/// One level of the table: `trig[len - 4 + i] = cos((i as f64) * m)` for `i < len`.
fn init_level_f64(trig: &mut [f64], len: usize, m: f64) {
    let mut i = 0;
    while i < len {
        trig[len - 4 + i] = libm::cos((i as f64) * m);
        i += 1;
    }
}

/// The forward transform of the `n = x.len()` samples of `x` into `f`, in `f64`, in the layout
/// `f[k] = Re X[k]` for `0 <= k <= n/2` and `f[n/2 + k] = -Im X[k]` for `1 <= k < n/2`. The
/// passes and every operation are in the [module documentation](self)
/// (`fft_real.forward_f64_eq`).
///
/// `f` has exactly `n` elements, `scratch` at least `n` (its first `n` are overwritten for
/// `n >= 8`; nothing else in it changes), and `trig` at least [`trig_len`]`(n)`, filled by
/// [`init_trig_f64`] for `n` or for a larger size. Returns `true`; or, when `n` is not `2^bits`
/// with `bits <= 30` or a buffer has the wrong length, returns `false` and writes nothing
/// (`fft_real.forward_f64_invalid`).
pub fn forward_f64(x: &[f64], f: &mut [f64], scratch: &mut [f64], trig: &[f64]) -> bool {
    let n = x.len();
    let bits = size_bits(n);
    if bits > MAX_BITS || f.len() != n || scratch.len() < n || trig.len() < trig_len(n) {
        return false;
    }
    if bits == 0 {
        f[0] = x[0];
    } else if bits == 1 {
        f[0] = x[0] + x[1];
        f[1] = x[0] - x[1];
    } else if bits == 2 {
        f[1] = x[0] - x[2];
        f[3] = x[1] - x[3];
        let b0 = x[0] + x[2];
        let b2 = x[1] + x[3];
        f[0] = b0 + b2;
        f[2] = b0 - b2;
    } else {
        // The passes alternate between the two buffers, so that the last one writes `f`.
        let mut to_scratch = bits % 2 == 1;
        if to_scratch {
            direct_pass_1_2_f64(scratch, x, n);
            direct_pass_3_f64(f, scratch, n);
        } else {
            direct_pass_1_2_f64(f, x, n);
            direct_pass_3_f64(scratch, f, n);
        }
        let mut nbr = 8;
        while nbr < n {
            if to_scratch {
                direct_pass_n_f64(scratch, f, trig, nbr, n);
            } else {
                direct_pass_n_f64(f, scratch, trig, nbr, n);
            }
            to_scratch = !to_scratch;
            nbr *= 2;
        }
    }
    true
}

/// Passes 1 and 2 of the forward transform (`compute_direct_pass_1_2`), with the bit reversal:
/// for each `b = 0, 4, 8, ...` below `n`, with `r0, ..., r3` the bit-reversed `b, ..., b + 3`.
fn direct_pass_1_2_f64(df: &mut [f64], x: &[f64], n: usize) {
    let mut b = 0;
    let mut r0 = 0;
    while b < n {
        let r1 = next_reversed(r0, n);
        let r2 = next_reversed(r1, n);
        let r3 = next_reversed(r2, n);
        df[b + 1] = x[r0] - x[r1];
        df[b + 3] = x[r2] - x[r3];
        let s0 = x[r0] + x[r1];
        let s2 = x[r2] + x[r3];
        df[b] = s0 + s2;
        df[b + 2] = s0 - s2;
        r0 = next_reversed(r3, n);
        b += 4;
    }
}

/// Pass 3 of the forward transform (`compute_direct_pass_3`), on blocks of 8.
fn direct_pass_3_f64(df: &mut [f64], sf: &[f64], n: usize) {
    let mut b = 0;
    while b < n {
        df[b] = sf[b] + sf[b + 4];
        df[b + 4] = sf[b] - sf[b + 4];
        df[b + 2] = sf[b + 2];
        df[b + 6] = sf[b + 6];
        let v = (sf[b + 5] - sf[b + 7]) * SQRT2_2_F64;
        df[b + 1] = sf[b + 1] + v;
        df[b + 3] = sf[b + 1] - v;
        let v = (sf[b + 5] + sf[b + 7]) * SQRT2_2_F64;
        df[b + 5] = v + sf[b + 3];
        df[b + 7] = v - sf[b + 3];
        b += 8;
    }
}

/// One later pass of the forward transform (`compute_direct_pass_n_lut`): each pair of blocks of
/// `nbr` becomes one block of `2·nbr`.
fn direct_pass_n_f64(df: &mut [f64], sf: &[f64], trig: &[f64], nbr: usize, n: usize) {
    let mut b = 0;
    while b < n {
        direct_block_f64(df, sf, trig, nbr, b);
        b += nbr * 2;
    }
}

/// One block of [`direct_pass_n_f64`], starting at `b`.
fn direct_block_f64(df: &mut [f64], sf: &[f64], trig: &[f64], nbr: usize, b: usize) {
    let h = nbr / 2;
    df[b] = sf[b] + sf[b + nbr];
    df[b + nbr] = sf[b] - sf[b + nbr];
    df[b + h] = sf[b + h];
    df[b + nbr + h] = sf[b + nbr + h];
    let mut i = 1;
    while i < h {
        let c = trig[h - 4 + i];
        let s = trig[h - 4 + (h - i)];
        let re = sf[b + nbr + i];
        let im = sf[b + nbr + h + i];
        let v = re * c - im * s;
        df[b + i] = sf[b + i] + v;
        df[b + (nbr - i)] = sf[b + i] - v;
        let v = re * s + im * c;
        df[b + nbr + i] = v + sf[b + h + i];
        df[b + nbr + (nbr - i)] = v - sf[b + h + i];
        i += 1;
    }
}

/// The inverse transform of the `n = f.len()` numbers of `f`, in the layout [`forward_f64`]
/// writes, into `x`, in `f64`. It is unscaled: in exact arithmetic the inverse of the forward
/// transform of `x` is `n·x`; [`rescale_f64`] divides by `n`. The passes and every operation are
/// in the [module documentation](self) (`fft_real.inverse_f64_eq`).
///
/// `x` has exactly `n` elements; `scratch` and `trig` are as for [`forward_f64`], and so is the
/// result (`fft_real.inverse_f64_invalid`).
pub fn inverse_f64(f: &[f64], x: &mut [f64], scratch: &mut [f64], trig: &[f64]) -> bool {
    let n = f.len();
    let bits = size_bits(n);
    if bits > MAX_BITS || x.len() != n || scratch.len() < n || trig.len() < trig_len(n) {
        return false;
    }
    if bits == 0 {
        x[0] = f[0];
    } else if bits == 1 {
        x[0] = f[0] + f[1];
        x[1] = f[0] - f[1];
    } else if bits == 2 {
        let b0 = f[0] + f[2];
        let b2 = f[0] - f[2];
        x[0] = b0 + f[1] * 2.0;
        x[2] = b0 - f[1] * 2.0;
        x[1] = b2 + f[3] * 2.0;
        x[3] = b2 - f[3] * 2.0;
    } else if bits == 3 {
        inverse_pass_3_f64(scratch, f, n);
        inverse_pass_1_2_f64(x, scratch, n);
    } else {
        // The first pass reads `f`; the others alternate between `x` and `scratch`, so that
        // pass 3 writes `scratch`.
        let mut nbr = n / 2;
        let mut to_scratch = bits % 2 == 1;
        if to_scratch {
            inverse_pass_n_f64(scratch, f, trig, nbr, n);
        } else {
            inverse_pass_n_f64(x, f, trig, nbr, n);
        }
        while nbr > 8 {
            to_scratch = !to_scratch;
            nbr /= 2;
            if to_scratch {
                inverse_pass_n_f64(scratch, x, trig, nbr, n);
            } else {
                inverse_pass_n_f64(x, scratch, trig, nbr, n);
            }
        }
        inverse_pass_3_f64(scratch, x, n);
        inverse_pass_1_2_f64(x, scratch, n);
    }
    true
}

/// One earlier pass of the inverse transform (`compute_inverse_pass_n_lut`): each block of
/// `2·nbr` becomes a pair of blocks of `nbr`.
fn inverse_pass_n_f64(df: &mut [f64], sf: &[f64], trig: &[f64], nbr: usize, n: usize) {
    let mut b = 0;
    while b < n {
        inverse_block_f64(df, sf, trig, nbr, b);
        b += nbr * 2;
    }
}

/// One block of [`inverse_pass_n_f64`], starting at `b`.
fn inverse_block_f64(df: &mut [f64], sf: &[f64], trig: &[f64], nbr: usize, b: usize) {
    let h = nbr / 2;
    df[b] = sf[b] + sf[b + nbr];
    df[b + nbr] = sf[b] - sf[b + nbr];
    df[b + h] = sf[b + h] * 2.0;
    df[b + nbr + h] = sf[b + nbr + h] * 2.0;
    let mut i = 1;
    while i < h {
        let r1 = sf[b + i];
        let r2 = sf[b + (nbr - i)];
        let i1 = sf[b + nbr + i];
        let i2 = sf[b + nbr + (nbr - i)];
        df[b + i] = r1 + r2;
        df[b + h + i] = i1 - i2;
        let c = trig[h - 4 + i];
        let s = trig[h - 4 + (h - i)];
        let vr = r1 - r2;
        let vi = i1 + i2;
        df[b + nbr + i] = vr * c + vi * s;
        df[b + nbr + h + i] = vi * c - vr * s;
        i += 1;
    }
}

/// Pass 3 of the inverse transform (`compute_inverse_pass_3`), on blocks of 8.
fn inverse_pass_3_f64(df: &mut [f64], sf: &[f64], n: usize) {
    let mut b = 0;
    while b < n {
        df[b] = sf[b] + sf[b + 4];
        df[b + 4] = sf[b] - sf[b + 4];
        df[b + 2] = sf[b + 2] * 2.0;
        df[b + 6] = sf[b + 6] * 2.0;
        df[b + 1] = sf[b + 1] + sf[b + 3];
        df[b + 3] = sf[b + 5] - sf[b + 7];
        let vr = sf[b + 1] - sf[b + 3];
        let vi = sf[b + 5] + sf[b + 7];
        df[b + 5] = (vr + vi) * SQRT2_2_F64;
        df[b + 7] = (vi - vr) * SQRT2_2_F64;
        b += 8;
    }
}

/// The last two passes of the inverse transform (`compute_inverse_pass_1_2`), written in
/// bit-reversed order: for each `b = 0, 4, 8, ...` below `n`, with `r0, ..., r3` the
/// bit-reversed `b, ..., b + 3`.
fn inverse_pass_1_2_f64(x: &mut [f64], sf: &[f64], n: usize) {
    let mut b = 0;
    let mut r0 = 0;
    while b < n {
        let r1 = next_reversed(r0, n);
        let r2 = next_reversed(r1, n);
        let r3 = next_reversed(r2, n);
        let b0 = sf[b] + sf[b + 2];
        let b2 = sf[b] - sf[b + 2];
        let b1 = sf[b + 1] * 2.0;
        let b3 = sf[b + 3] * 2.0;
        x[r0] = b0 + b1;
        x[r1] = b0 - b1;
        x[r2] = b2 + b3;
        x[r3] = b2 - b3;
        r0 = next_reversed(r3, n);
        b += 4;
    }
}

/// Multiplies every element by `m = 1.0 / (x.len() as f64)`, in `f64`: `x[i] = x[i] * m`
/// (`fft_real.rescale_f64_eq`). An empty `x` is left alone.
pub fn rescale_f64(x: &mut [f64]) {
    let n = x.len();
    let m = 1.0 / (n as f64);
    let mut i = 0;
    while i < n {
        x[i] *= m;
        i += 1;
    }
}

/// Fills the first [`trig_len`]`(n)` entries of `trig` with the cosine table of size `n`, in
/// `f64`, and returns `true`. Returns `false`, writing nothing, when `n` is not `2^bits` with
/// `bits <= 30` or `trig` is shorter than `trig_len(n)` (`fft_real.init_trig_f32_eq`,
/// `fft_real.init_trig_f32_invalid`). Entries past the first `trig_len(n)` are left unchanged.
///
/// For each level `l = 3, ..., bits - 1`, with `len = 2^(l-1)`, entry `len - 4 + i`
/// (`0 <= i < len`) is `libm::cos((i as f64) * m) as f32` with `m = PI / ((len * 2) as f64)`:
/// computed in `f64`, then rounded.
pub fn init_trig_f32(trig: &mut [f32], n: usize) -> bool {
    if size_bits(n) > MAX_BITS || trig.len() < trig_len(n) {
        return false;
    }
    let mut len = 4;
    while len < n / 2 {
        init_level_f32(trig, len, PI / ((len * 2) as f64));
        len *= 2;
    }
    true
}

/// One level of the table: `trig[len - 4 + i] = cos((i as f64) * m) as f32` for `i < len`.
fn init_level_f32(trig: &mut [f32], len: usize, m: f64) {
    let mut i = 0;
    while i < len {
        trig[len - 4 + i] = libm::cos((i as f64) * m) as f32;
        i += 1;
    }
}

/// The forward transform of the `n = x.len()` samples of `x` into `f`, in `f32`, in the layout
/// `f[k] = Re X[k]` for `0 <= k <= n/2` and `f[n/2 + k] = -Im X[k]` for `1 <= k < n/2`. The
/// passes and every operation are in the [module documentation](self)
/// (`fft_real.forward_f32_eq`).
///
/// `f` has exactly `n` elements, `scratch` at least `n` (its first `n` are overwritten for
/// `n >= 8`; nothing else in it changes), and `trig` at least [`trig_len`]`(n)`, filled by
/// [`init_trig_f32`] for `n` or for a larger size. Returns `true`; or, when `n` is not `2^bits`
/// with `bits <= 30` or a buffer has the wrong length, returns `false` and writes nothing
/// (`fft_real.forward_f32_invalid`).
pub fn forward_f32(x: &[f32], f: &mut [f32], scratch: &mut [f32], trig: &[f32]) -> bool {
    let n = x.len();
    let bits = size_bits(n);
    if bits > MAX_BITS || f.len() != n || scratch.len() < n || trig.len() < trig_len(n) {
        return false;
    }
    if bits == 0 {
        f[0] = x[0];
    } else if bits == 1 {
        f[0] = x[0] + x[1];
        f[1] = x[0] - x[1];
    } else if bits == 2 {
        f[1] = x[0] - x[2];
        f[3] = x[1] - x[3];
        let b0 = x[0] + x[2];
        let b2 = x[1] + x[3];
        f[0] = b0 + b2;
        f[2] = b0 - b2;
    } else {
        // The passes alternate between the two buffers, so that the last one writes `f`.
        let mut to_scratch = bits % 2 == 1;
        if to_scratch {
            direct_pass_1_2_f32(scratch, x, n);
            direct_pass_3_f32(f, scratch, n);
        } else {
            direct_pass_1_2_f32(f, x, n);
            direct_pass_3_f32(scratch, f, n);
        }
        let mut nbr = 8;
        while nbr < n {
            if to_scratch {
                direct_pass_n_f32(scratch, f, trig, nbr, n);
            } else {
                direct_pass_n_f32(f, scratch, trig, nbr, n);
            }
            to_scratch = !to_scratch;
            nbr *= 2;
        }
    }
    true
}

/// Passes 1 and 2 of the forward transform (`compute_direct_pass_1_2`), with the bit reversal:
/// for each `b = 0, 4, 8, ...` below `n`, with `r0, ..., r3` the bit-reversed `b, ..., b + 3`.
fn direct_pass_1_2_f32(df: &mut [f32], x: &[f32], n: usize) {
    let mut b = 0;
    let mut r0 = 0;
    while b < n {
        let r1 = next_reversed(r0, n);
        let r2 = next_reversed(r1, n);
        let r3 = next_reversed(r2, n);
        df[b + 1] = x[r0] - x[r1];
        df[b + 3] = x[r2] - x[r3];
        let s0 = x[r0] + x[r1];
        let s2 = x[r2] + x[r3];
        df[b] = s0 + s2;
        df[b + 2] = s0 - s2;
        r0 = next_reversed(r3, n);
        b += 4;
    }
}

/// Pass 3 of the forward transform (`compute_direct_pass_3`), on blocks of 8.
fn direct_pass_3_f32(df: &mut [f32], sf: &[f32], n: usize) {
    let mut b = 0;
    while b < n {
        df[b] = sf[b] + sf[b + 4];
        df[b + 4] = sf[b] - sf[b + 4];
        df[b + 2] = sf[b + 2];
        df[b + 6] = sf[b + 6];
        let v = (sf[b + 5] - sf[b + 7]) * SQRT2_2_F32;
        df[b + 1] = sf[b + 1] + v;
        df[b + 3] = sf[b + 1] - v;
        let v = (sf[b + 5] + sf[b + 7]) * SQRT2_2_F32;
        df[b + 5] = v + sf[b + 3];
        df[b + 7] = v - sf[b + 3];
        b += 8;
    }
}

/// One later pass of the forward transform (`compute_direct_pass_n_lut`): each pair of blocks of
/// `nbr` becomes one block of `2·nbr`.
fn direct_pass_n_f32(df: &mut [f32], sf: &[f32], trig: &[f32], nbr: usize, n: usize) {
    let mut b = 0;
    while b < n {
        direct_block_f32(df, sf, trig, nbr, b);
        b += nbr * 2;
    }
}

/// One block of [`direct_pass_n_f32`], starting at `b`.
fn direct_block_f32(df: &mut [f32], sf: &[f32], trig: &[f32], nbr: usize, b: usize) {
    let h = nbr / 2;
    df[b] = sf[b] + sf[b + nbr];
    df[b + nbr] = sf[b] - sf[b + nbr];
    df[b + h] = sf[b + h];
    df[b + nbr + h] = sf[b + nbr + h];
    let mut i = 1;
    while i < h {
        let c = trig[h - 4 + i];
        let s = trig[h - 4 + (h - i)];
        let re = sf[b + nbr + i];
        let im = sf[b + nbr + h + i];
        let v = re * c - im * s;
        df[b + i] = sf[b + i] + v;
        df[b + (nbr - i)] = sf[b + i] - v;
        let v = re * s + im * c;
        df[b + nbr + i] = v + sf[b + h + i];
        df[b + nbr + (nbr - i)] = v - sf[b + h + i];
        i += 1;
    }
}

/// The inverse transform of the `n = f.len()` numbers of `f`, in the layout [`forward_f32`]
/// writes, into `x`, in `f32`. It is unscaled: in exact arithmetic the inverse of the forward
/// transform of `x` is `n·x`; [`rescale_f32`] divides by `n`. The passes and every operation are
/// in the [module documentation](self) (`fft_real.inverse_f32_eq`).
///
/// `x` has exactly `n` elements; `scratch` and `trig` are as for [`forward_f32`], and so is the
/// result (`fft_real.inverse_f32_invalid`).
pub fn inverse_f32(f: &[f32], x: &mut [f32], scratch: &mut [f32], trig: &[f32]) -> bool {
    let n = f.len();
    let bits = size_bits(n);
    if bits > MAX_BITS || x.len() != n || scratch.len() < n || trig.len() < trig_len(n) {
        return false;
    }
    if bits == 0 {
        x[0] = f[0];
    } else if bits == 1 {
        x[0] = f[0] + f[1];
        x[1] = f[0] - f[1];
    } else if bits == 2 {
        let b0 = f[0] + f[2];
        let b2 = f[0] - f[2];
        x[0] = b0 + f[1] * 2.0;
        x[2] = b0 - f[1] * 2.0;
        x[1] = b2 + f[3] * 2.0;
        x[3] = b2 - f[3] * 2.0;
    } else if bits == 3 {
        inverse_pass_3_f32(scratch, f, n);
        inverse_pass_1_2_f32(x, scratch, n);
    } else {
        // The first pass reads `f`; the others alternate between `x` and `scratch`, so that
        // pass 3 writes `scratch`.
        let mut nbr = n / 2;
        let mut to_scratch = bits % 2 == 1;
        if to_scratch {
            inverse_pass_n_f32(scratch, f, trig, nbr, n);
        } else {
            inverse_pass_n_f32(x, f, trig, nbr, n);
        }
        while nbr > 8 {
            to_scratch = !to_scratch;
            nbr /= 2;
            if to_scratch {
                inverse_pass_n_f32(scratch, x, trig, nbr, n);
            } else {
                inverse_pass_n_f32(x, scratch, trig, nbr, n);
            }
        }
        inverse_pass_3_f32(scratch, x, n);
        inverse_pass_1_2_f32(x, scratch, n);
    }
    true
}

/// One earlier pass of the inverse transform (`compute_inverse_pass_n_lut`): each block of
/// `2·nbr` becomes a pair of blocks of `nbr`.
fn inverse_pass_n_f32(df: &mut [f32], sf: &[f32], trig: &[f32], nbr: usize, n: usize) {
    let mut b = 0;
    while b < n {
        inverse_block_f32(df, sf, trig, nbr, b);
        b += nbr * 2;
    }
}

/// One block of [`inverse_pass_n_f32`], starting at `b`.
fn inverse_block_f32(df: &mut [f32], sf: &[f32], trig: &[f32], nbr: usize, b: usize) {
    let h = nbr / 2;
    df[b] = sf[b] + sf[b + nbr];
    df[b + nbr] = sf[b] - sf[b + nbr];
    df[b + h] = sf[b + h] * 2.0;
    df[b + nbr + h] = sf[b + nbr + h] * 2.0;
    let mut i = 1;
    while i < h {
        let r1 = sf[b + i];
        let r2 = sf[b + (nbr - i)];
        let i1 = sf[b + nbr + i];
        let i2 = sf[b + nbr + (nbr - i)];
        df[b + i] = r1 + r2;
        df[b + h + i] = i1 - i2;
        let c = trig[h - 4 + i];
        let s = trig[h - 4 + (h - i)];
        let vr = r1 - r2;
        let vi = i1 + i2;
        df[b + nbr + i] = vr * c + vi * s;
        df[b + nbr + h + i] = vi * c - vr * s;
        i += 1;
    }
}

/// Pass 3 of the inverse transform (`compute_inverse_pass_3`), on blocks of 8.
fn inverse_pass_3_f32(df: &mut [f32], sf: &[f32], n: usize) {
    let mut b = 0;
    while b < n {
        df[b] = sf[b] + sf[b + 4];
        df[b + 4] = sf[b] - sf[b + 4];
        df[b + 2] = sf[b + 2] * 2.0;
        df[b + 6] = sf[b + 6] * 2.0;
        df[b + 1] = sf[b + 1] + sf[b + 3];
        df[b + 3] = sf[b + 5] - sf[b + 7];
        let vr = sf[b + 1] - sf[b + 3];
        let vi = sf[b + 5] + sf[b + 7];
        df[b + 5] = (vr + vi) * SQRT2_2_F32;
        df[b + 7] = (vi - vr) * SQRT2_2_F32;
        b += 8;
    }
}

/// The last two passes of the inverse transform (`compute_inverse_pass_1_2`), written in
/// bit-reversed order: for each `b = 0, 4, 8, ...` below `n`, with `r0, ..., r3` the
/// bit-reversed `b, ..., b + 3`.
fn inverse_pass_1_2_f32(x: &mut [f32], sf: &[f32], n: usize) {
    let mut b = 0;
    let mut r0 = 0;
    while b < n {
        let r1 = next_reversed(r0, n);
        let r2 = next_reversed(r1, n);
        let r3 = next_reversed(r2, n);
        let b0 = sf[b] + sf[b + 2];
        let b2 = sf[b] - sf[b + 2];
        let b1 = sf[b + 1] * 2.0;
        let b3 = sf[b + 3] * 2.0;
        x[r0] = b0 + b1;
        x[r1] = b0 - b1;
        x[r2] = b2 + b3;
        x[r3] = b2 - b3;
        r0 = next_reversed(r3, n);
        b += 4;
    }
}

/// Multiplies every element by `m = (1.0 / (x.len() as f64)) as f32`, in `f32`: `x[i] = x[i] * m`
/// (`fft_real.rescale_f32_eq`). An empty `x` is left alone.
pub fn rescale_f32(x: &mut [f32]) {
    let n = x.len();
    let m = (1.0 / (n as f64)) as f32;
    let mut i = 0;
    while i < n {
        x[i] *= m;
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sqrt2_2_is_fftreals() {
        // FFTReal's `SQRT2` literal, from `ffft/def.h`.
        #[allow(clippy::excessive_precision, clippy::approx_constant)]
        const SQRT2: f64 = 1.414_213_562_373_095_145_474_621_858_738_83;
        assert_eq!(SQRT2_2_F64.to_bits(), (SQRT2 * 0.5).to_bits());
        assert_eq!(SQRT2_2_F32.to_bits(), ((SQRT2 * 0.5) as f32).to_bits());
    }

    #[test]
    fn next_reversed_visits_every_bit_reversed_index() {
        for bits in 1..=12u32 {
            let n = 1usize << bits;
            let mut r = 0;
            for k in 0..n {
                assert_eq!(r, k.reverse_bits() >> (usize::BITS - bits));
                r = next_reversed(r, n);
            }
            assert_eq!(r, 0);
        }
    }
}
