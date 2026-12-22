//! DOCS

use crate::fft_real;

/// The largest block length, so that the FFT size `2·MAX_BLOCK` is the largest `fft_real` accepts.
const MAX_BLOCK: usize = 1 << 29;

/// The number of partitions in a slice of `len` spectrum values, for blocks of `block` samples:
/// `P` when `block = 2^b` with `b <= 29` and `len = P·2·block`, else `0`.
fn partitions(block: usize, len: usize) -> usize {
    let mut size = 1;
    while size < block && size < MAX_BLOCK {
        size *= 2;
    }
    let parts = len / (2 * size);
    if size == block && parts * (2 * size) == len {
        parts
    } else {
        0
    }
}

/// The slot before `slot mod parts`, going round, for `parts > 0`: where the next block's spectrum
/// goes.
fn previous_slot(slot: usize, parts: usize) -> usize {
    let s = slot % parts;
    if s == 0 {
        parts - 1
    } else {
        s - 1
    }
}

/// The number of partitions `P`, or `0` when a size [`process_f64`] states is wrong: for blocks of
/// `block` samples, with the lengths of the buffers it is named after.
#[allow(clippy::too_many_arguments)]
fn stream_partitions(
    block: usize,
    spectra: usize,
    input: usize,
    fdl: usize,
    acc: usize,
    time: usize,
    scratch: usize,
    trig: usize,
) -> usize {
    let parts = partitions(block, fdl);
    if parts == 0 || spectra != fdl {
        return 0;
    }
    let k = 2 * block;
    if input != k || acc != k || time != k || scratch < k || trig < fft_real::trig_len(k) {
        return 0;
    }
    parts
}

/// Prepares the filter `h` for [`process_f64`], in `f64`: fills `spectra` with the spectra of its
/// `P = spectra.len() / (2·block)` partitions, each divided by `K = 2·block`
/// (`convolution.set_filter_f64_eq`).
///
/// For each `p < P`: `time[i] = h[p·block + i]` for `i < block` (`0.0` past the end of `h`) and
/// `time[i] = 0.0` for `block <= i < K`; then [`fft_real::forward_f64`] of `time` into
/// `spectra[p·K .. (p+1)·K]`, and [`fft_real::rescale_f64`] of that range.
///
/// Returns `true`; or, when a size is wrong, returns `false` and writes nothing
/// (`convolution.set_filter_f64_invalid`). The sizes: `block = 2^b` with `b <= 29`; `spectra`
/// `P·K` with `P >= 1`; `h` at most `P·block`; `time` `K`; `scratch` at least `K`; `trig` at least
/// [`fft_real::trig_len`]`(K)`, filled by [`fft_real::init_trig_f64`].
pub fn set_filter_f64(
    h: &[f64],
    block: usize,
    spectra: &mut [f64],
    time: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
) -> bool {
    let parts = partitions(block, spectra.len());
    if parts == 0 || h.len() > parts * block {
        return false;
    }
    let k = 2 * block;
    if time.len() != k || scratch.len() < k || trig.len() < fft_real::trig_len(k) {
        return false;
    }
    let mut p = 0;
    while p < parts {
        load_partition_f64(time, h, p * block, block);
        let spectrum = &mut spectra[p * k..(p + 1) * k];
        fft_real::forward_f64(time, spectrum, scratch, trig);
        fft_real::rescale_f64(spectrum);
        p += 1;
    }
    true
}

/// Fills `time` with `block` samples of `h` from `start` on (`0.0` past its end), then `block`
/// zeros.
fn load_partition_f64(time: &mut [f64], h: &[f64], start: usize, block: usize) {
    let mut i = 0;
    while i < block {
        time[i] = if start + i < h.len() {
            h[start + i]
        } else {
            0.0
        };
        time[block + i] = 0.0;
        i += 1;
    }
}

/// Sets the stream's state to silence, in `f64`: every element of `input` and `fdl` to `0.0`, and
/// `slot` to `0` (`convolution.reset_f64_eq`).
pub fn reset_f64(input: &mut [f64], fdl: &mut [f64], slot: &mut usize) {
    clear_f64(input);
    clear_f64(fdl);
    *slot = 0;
}

/// Sets every element to `0.0`.
fn clear_f64(x: &mut [f64]) {
    let mut i = 0;
    while i < x.len() {
        x[i] = 0.0;
        i += 1;
    }
}

/// Filters one block of `B = audio.len()` samples in place, in `f64`, with the filter
/// [`set_filter_f64`] put in `spectra` (`convolution.process_f64_eq`). The steps and every operation
/// are in the [module documentation](self).
///
/// `input`, `fdl` and `slot` are the stream's state: start with [`reset_f64`], and pass the same
/// ones for every block. `acc`, `time` and `scratch` are work space, overwritten.
///
/// Returns `true`; or, when a size is wrong, returns `false` and writes nothing
/// (`convolution.process_f64_invalid`). The sizes, with `K = 2·B`: `B = 2^b` with `b <= 29`;
/// `spectra` and `fdl` `P·K` each, with `P >= 1`; `input`, `acc` and `time` `K` each; `scratch` at
/// least `K`; `trig` at least [`fft_real::trig_len`]`(K)`, filled by [`fft_real::init_trig_f64`].
/// Any `slot` is used modulo `P`.
#[allow(clippy::too_many_arguments)]
pub fn process_f64(
    audio: &mut [f64],
    spectra: &[f64],
    input: &mut [f64],
    fdl: &mut [f64],
    slot: &mut usize,
    acc: &mut [f64],
    time: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
) -> bool {
    let parts = stream_partitions(
        audio.len(),
        spectra.len(),
        input.len(),
        fdl.len(),
        acc.len(),
        time.len(),
        scratch.len(),
        trig.len(),
    );
    if parts == 0 {
        return false;
    }
    push_block_f64(input, audio);
    *slot = previous_slot(*slot, parts);
    store_spectrum_f64(fdl, input, *slot, scratch, trig);
    apply_filter_f64(acc, time, fdl, spectra, *slot, parts, scratch, trig);
    copy_output_f64(audio, time);
    true
}

/// Step 1: moves the second half of `input` to the first, and copies `audio` to the second.
fn push_block_f64(input: &mut [f64], audio: &[f64]) {
    let block = audio.len();
    let mut i = 0;
    while i < block {
        input[i] = input[block + i];
        input[block + i] = audio[i];
        i += 1;
    }
}

/// Step 2, for the new slot `s`: the spectrum of `input`, of `K` samples, into slot `s` of `fdl`.
fn store_spectrum_f64(fdl: &mut [f64], input: &[f64], s: usize, scratch: &mut [f64], trig: &[f64]) {
    let k = input.len();
    fft_real::forward_f64(input, &mut fdl[s * k..(s + 1) * k], scratch, trig);
}

/// Steps 3 and 4, for the new slot `s`: `time` becomes the inverse transform of the sum of the
/// `parts` products.
#[allow(clippy::too_many_arguments)]
fn apply_filter_f64(
    acc: &mut [f64],
    time: &mut [f64],
    fdl: &[f64],
    spectra: &[f64],
    s: usize,
    parts: usize,
    scratch: &mut [f64],
    trig: &[f64],
) {
    let k = acc.len();
    first_product_f64(acc, &fdl[s * k..(s + 1) * k], &spectra[0..k]);
    let mut q = s;
    let mut p = 1;
    while p < parts {
        q = if q + 1 == parts { 0 } else { q + 1 };
        add_product_f64(acc, &fdl[q * k..(q + 1) * k], &spectra[p * k..(p + 1) * k]);
        p += 1;
    }
    fft_real::inverse_f64(acc, time, scratch, trig);
}

/// `acc` becomes the product of the spectra `x` and `h`, in the layout of `fft_real`.
fn first_product_f64(acc: &mut [f64], x: &[f64], h: &[f64]) {
    let half = acc.len() / 2;
    acc[0] = x[0] * h[0];
    acc[half] = x[half] * h[half];
    let mut i = 1;
    while i < half {
        let xr = x[i];
        let xs = x[half + i];
        let hr = h[i];
        let hs = h[half + i];
        acc[i] = xr * hr - xs * hs;
        acc[half + i] = xr * hs + xs * hr;
        i += 1;
    }
}

/// Adds to `acc` the product of the spectra `x` and `h`, in the layout of `fft_real`.
fn add_product_f64(acc: &mut [f64], x: &[f64], h: &[f64]) {
    let half = acc.len() / 2;
    acc[0] += x[0] * h[0];
    acc[half] += x[half] * h[half];
    let mut i = 1;
    while i < half {
        let xr = x[i];
        let xs = x[half + i];
        let hr = h[i];
        let hs = h[half + i];
        acc[i] += xr * hr - xs * hs;
        acc[half + i] += xr * hs + xs * hr;
        i += 1;
    }
}

/// Step 4's end: copies the second half of `time` to `audio`.
fn copy_output_f64(audio: &mut [f64], time: &[f64]) {
    let block = audio.len();
    let mut i = 0;
    while i < block {
        audio[i] = time[block + i];
        i += 1;
    }
}

/// [`process_f64`] for the one block in which the filter changes, in `f64`: filters the block with
/// both `spectra_old` and `spectra_new`, and crossfades from the first output to the second
/// (`convolution.process_crossfade_f64_eq`). From the next block on, call [`process_f64`] with
/// `spectra_new`.
///
/// With `y_old` and `y_new` the two outputs of steps 3 and 4, `audio[i]` becomes
/// `y_old[i] * (1.0 - g) + y_new[i] * g` with `g = ((i + 1) as f64) / (B as f64)`.
///
/// Returns `true`; or, when a size is wrong, returns `false` and writes nothing
/// (`convolution.process_crossfade_f64_invalid`). The sizes are those of [`process_f64`], with
/// `spectra_old` and `spectra_new` of `P·K` values each, and `acc_new` and `time_new` of `K`.
#[allow(clippy::too_many_arguments)]
pub fn process_crossfade_f64(
    audio: &mut [f64],
    spectra_old: &[f64],
    spectra_new: &[f64],
    input: &mut [f64],
    fdl: &mut [f64],
    slot: &mut usize,
    acc: &mut [f64],
    acc_new: &mut [f64],
    time: &mut [f64],
    time_new: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
) -> bool {
    let parts = stream_partitions(
        audio.len(),
        spectra_old.len(),
        input.len(),
        fdl.len(),
        acc.len(),
        time.len(),
        scratch.len(),
        trig.len(),
    );
    if parts == 0 || spectra_new.len() != fdl.len() {
        return false;
    }
    if acc_new.len() != input.len() || time_new.len() != input.len() {
        return false;
    }
    push_block_f64(input, audio);
    *slot = previous_slot(*slot, parts);
    store_spectrum_f64(fdl, input, *slot, scratch, trig);
    apply_filter_f64(acc, time, fdl, spectra_old, *slot, parts, scratch, trig);
    apply_filter_f64(
        acc_new,
        time_new,
        fdl,
        spectra_new,
        *slot,
        parts,
        scratch,
        trig,
    );
    crossfade_output_f64(audio, time, time_new);
    true
}

/// The crossfade from the second half of `time` to the second half of `time_new`, into `audio`.
fn crossfade_output_f64(audio: &mut [f64], time: &[f64], time_new: &[f64]) {
    let block = audio.len();
    let mut i = 0;
    while i < block {
        let g = ((i + 1) as f64) / (block as f64);
        audio[i] = time[block + i] * (1.0 - g) + time_new[block + i] * g;
        i += 1;
    }
}

/// [`process_f64`] with fused multiply-adds, in `f64` (`convolution.process_fma_f64_eq`): the same but
/// for the products of the bins `0 < k < B` in step 3, which are `xr.mul_add(hr, -(xs * hs))` and
/// `xr.mul_add(hs, xs * hr)`. Needs the `std` feature.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub fn process_fma_f64(
    audio: &mut [f64],
    spectra: &[f64],
    input: &mut [f64],
    fdl: &mut [f64],
    slot: &mut usize,
    acc: &mut [f64],
    time: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
) -> bool {
    let parts = stream_partitions(
        audio.len(),
        spectra.len(),
        input.len(),
        fdl.len(),
        acc.len(),
        time.len(),
        scratch.len(),
        trig.len(),
    );
    if parts == 0 {
        return false;
    }
    push_block_f64(input, audio);
    *slot = previous_slot(*slot, parts);
    store_spectrum_f64(fdl, input, *slot, scratch, trig);
    apply_filter_fma_f64(acc, time, fdl, spectra, *slot, parts, scratch, trig);
    copy_output_f64(audio, time);
    true
}

/// [`apply_filter_f64`] with the fused products.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
fn apply_filter_fma_f64(
    acc: &mut [f64],
    time: &mut [f64],
    fdl: &[f64],
    spectra: &[f64],
    s: usize,
    parts: usize,
    scratch: &mut [f64],
    trig: &[f64],
) {
    let k = acc.len();
    first_product_fma_f64(acc, &fdl[s * k..(s + 1) * k], &spectra[0..k]);
    let mut q = s;
    let mut p = 1;
    while p < parts {
        q = if q + 1 == parts { 0 } else { q + 1 };
        add_product_fma_f64(acc, &fdl[q * k..(q + 1) * k], &spectra[p * k..(p + 1) * k]);
        p += 1;
    }
    fft_real::inverse_f64(acc, time, scratch, trig);
}

/// [`first_product_f64`] with the fused products.
#[cfg(feature = "std")]
fn first_product_fma_f64(acc: &mut [f64], x: &[f64], h: &[f64]) {
    let half = acc.len() / 2;
    acc[0] = x[0] * h[0];
    acc[half] = x[half] * h[half];
    let mut i = 1;
    while i < half {
        let xr = x[i];
        let xs = x[half + i];
        let hr = h[i];
        let hs = h[half + i];
        acc[i] = xr.mul_add(hr, -(xs * hs));
        acc[half + i] = xr.mul_add(hs, xs * hr);
        i += 1;
    }
}

/// [`add_product_f64`] with the fused products.
#[cfg(feature = "std")]
fn add_product_fma_f64(acc: &mut [f64], x: &[f64], h: &[f64]) {
    let half = acc.len() / 2;
    acc[0] += x[0] * h[0];
    acc[half] += x[half] * h[half];
    let mut i = 1;
    while i < half {
        let xr = x[i];
        let xs = x[half + i];
        let hr = h[i];
        let hs = h[half + i];
        acc[i] += xr.mul_add(hr, -(xs * hs));
        acc[half + i] += xr.mul_add(hs, xs * hr);
        i += 1;
    }
}

/// [`process_crossfade_f64`] with fused multiply-adds, in `f64` (`convolution.process_crossfade_fma_f64_eq`): the same but
/// for the products of the bins `0 < k < B` in step 3, which are `xr.mul_add(hr, -(xs * hs))` and
/// `xr.mul_add(hs, xs * hr)`. Needs the `std` feature.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub fn process_crossfade_fma_f64(
    audio: &mut [f64],
    spectra_old: &[f64],
    spectra_new: &[f64],
    input: &mut [f64],
    fdl: &mut [f64],
    slot: &mut usize,
    acc: &mut [f64],
    acc_new: &mut [f64],
    time: &mut [f64],
    time_new: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
) -> bool {
    let parts = stream_partitions(
        audio.len(),
        spectra_old.len(),
        input.len(),
        fdl.len(),
        acc.len(),
        time.len(),
        scratch.len(),
        trig.len(),
    );
    if parts == 0 || spectra_new.len() != fdl.len() {
        return false;
    }
    if acc_new.len() != input.len() || time_new.len() != input.len() {
        return false;
    }
    push_block_f64(input, audio);
    *slot = previous_slot(*slot, parts);
    store_spectrum_f64(fdl, input, *slot, scratch, trig);
    apply_filter_fma_f64(acc, time, fdl, spectra_old, *slot, parts, scratch, trig);
    apply_filter_fma_f64(
        acc_new,
        time_new,
        fdl,
        spectra_new,
        *slot,
        parts,
        scratch,
        trig,
    );
    crossfade_output_f64(audio, time, time_new);
    true
}

/// Prepares the filter `h` for [`process_f32`], in `f32`: fills `spectra` with the spectra of its
/// `P = spectra.len() / (2·block)` partitions, each divided by `K = 2·block`
/// (`convolution.set_filter_f32_eq`).
///
/// For each `p < P`: `time[i] = h[p·block + i]` for `i < block` (`0.0` past the end of `h`) and
/// `time[i] = 0.0` for `block <= i < K`; then [`fft_real::forward_f32`] of `time` into
/// `spectra[p·K .. (p+1)·K]`, and [`fft_real::rescale_f32`] of that range.
///
/// Returns `true`; or, when a size is wrong, returns `false` and writes nothing
/// (`convolution.set_filter_f32_invalid`). The sizes: `block = 2^b` with `b <= 29`; `spectra`
/// `P·K` with `P >= 1`; `h` at most `P·block`; `time` `K`; `scratch` at least `K`; `trig` at least
/// [`fft_real::trig_len`]`(K)`, filled by [`fft_real::init_trig_f32`].
pub fn set_filter_f32(
    h: &[f32],
    block: usize,
    spectra: &mut [f32],
    time: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
) -> bool {
    let parts = partitions(block, spectra.len());
    if parts == 0 || h.len() > parts * block {
        return false;
    }
    let k = 2 * block;
    if time.len() != k || scratch.len() < k || trig.len() < fft_real::trig_len(k) {
        return false;
    }
    let mut p = 0;
    while p < parts {
        load_partition_f32(time, h, p * block, block);
        let spectrum = &mut spectra[p * k..(p + 1) * k];
        fft_real::forward_f32(time, spectrum, scratch, trig);
        fft_real::rescale_f32(spectrum);
        p += 1;
    }
    true
}

/// Fills `time` with `block` samples of `h` from `start` on (`0.0` past its end), then `block`
/// zeros.
fn load_partition_f32(time: &mut [f32], h: &[f32], start: usize, block: usize) {
    let mut i = 0;
    while i < block {
        time[i] = if start + i < h.len() {
            h[start + i]
        } else {
            0.0
        };
        time[block + i] = 0.0;
        i += 1;
    }
}

/// Sets the stream's state to silence, in `f32`: every element of `input` and `fdl` to `0.0`, and
/// `slot` to `0` (`convolution.reset_f32_eq`).
pub fn reset_f32(input: &mut [f32], fdl: &mut [f32], slot: &mut usize) {
    clear_f32(input);
    clear_f32(fdl);
    *slot = 0;
}

/// Sets every element to `0.0`.
fn clear_f32(x: &mut [f32]) {
    let mut i = 0;
    while i < x.len() {
        x[i] = 0.0;
        i += 1;
    }
}

/// Filters one block of `B = audio.len()` samples in place, in `f32`, with the filter
/// [`set_filter_f32`] put in `spectra` (`convolution.process_f32_eq`). The steps and every operation
/// are in the [module documentation](self).
///
/// `input`, `fdl` and `slot` are the stream's state: start with [`reset_f32`], and pass the same
/// ones for every block. `acc`, `time` and `scratch` are work space, overwritten.
///
/// Returns `true`; or, when a size is wrong, returns `false` and writes nothing
/// (`convolution.process_f32_invalid`). The sizes, with `K = 2·B`: `B = 2^b` with `b <= 29`;
/// `spectra` and `fdl` `P·K` each, with `P >= 1`; `input`, `acc` and `time` `K` each; `scratch` at
/// least `K`; `trig` at least [`fft_real::trig_len`]`(K)`, filled by [`fft_real::init_trig_f32`].
/// Any `slot` is used modulo `P`.
#[allow(clippy::too_many_arguments)]
pub fn process_f32(
    audio: &mut [f32],
    spectra: &[f32],
    input: &mut [f32],
    fdl: &mut [f32],
    slot: &mut usize,
    acc: &mut [f32],
    time: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
) -> bool {
    let parts = stream_partitions(
        audio.len(),
        spectra.len(),
        input.len(),
        fdl.len(),
        acc.len(),
        time.len(),
        scratch.len(),
        trig.len(),
    );
    if parts == 0 {
        return false;
    }
    push_block_f32(input, audio);
    *slot = previous_slot(*slot, parts);
    store_spectrum_f32(fdl, input, *slot, scratch, trig);
    apply_filter_f32(acc, time, fdl, spectra, *slot, parts, scratch, trig);
    copy_output_f32(audio, time);
    true
}

/// Step 1: moves the second half of `input` to the first, and copies `audio` to the second.
fn push_block_f32(input: &mut [f32], audio: &[f32]) {
    let block = audio.len();
    let mut i = 0;
    while i < block {
        input[i] = input[block + i];
        input[block + i] = audio[i];
        i += 1;
    }
}

/// Step 2, for the new slot `s`: the spectrum of `input`, of `K` samples, into slot `s` of `fdl`.
fn store_spectrum_f32(fdl: &mut [f32], input: &[f32], s: usize, scratch: &mut [f32], trig: &[f32]) {
    let k = input.len();
    fft_real::forward_f32(input, &mut fdl[s * k..(s + 1) * k], scratch, trig);
}

/// Steps 3 and 4, for the new slot `s`: `time` becomes the inverse transform of the sum of the
/// `parts` products.
#[allow(clippy::too_many_arguments)]
fn apply_filter_f32(
    acc: &mut [f32],
    time: &mut [f32],
    fdl: &[f32],
    spectra: &[f32],
    s: usize,
    parts: usize,
    scratch: &mut [f32],
    trig: &[f32],
) {
    let k = acc.len();
    first_product_f32(acc, &fdl[s * k..(s + 1) * k], &spectra[0..k]);
    let mut q = s;
    let mut p = 1;
    while p < parts {
        q = if q + 1 == parts { 0 } else { q + 1 };
        add_product_f32(acc, &fdl[q * k..(q + 1) * k], &spectra[p * k..(p + 1) * k]);
        p += 1;
    }
    fft_real::inverse_f32(acc, time, scratch, trig);
}

/// `acc` becomes the product of the spectra `x` and `h`, in the layout of `fft_real`.
fn first_product_f32(acc: &mut [f32], x: &[f32], h: &[f32]) {
    let half = acc.len() / 2;
    acc[0] = x[0] * h[0];
    acc[half] = x[half] * h[half];
    let mut i = 1;
    while i < half {
        let xr = x[i];
        let xs = x[half + i];
        let hr = h[i];
        let hs = h[half + i];
        acc[i] = xr * hr - xs * hs;
        acc[half + i] = xr * hs + xs * hr;
        i += 1;
    }
}

/// Adds to `acc` the product of the spectra `x` and `h`, in the layout of `fft_real`.
fn add_product_f32(acc: &mut [f32], x: &[f32], h: &[f32]) {
    let half = acc.len() / 2;
    acc[0] += x[0] * h[0];
    acc[half] += x[half] * h[half];
    let mut i = 1;
    while i < half {
        let xr = x[i];
        let xs = x[half + i];
        let hr = h[i];
        let hs = h[half + i];
        acc[i] += xr * hr - xs * hs;
        acc[half + i] += xr * hs + xs * hr;
        i += 1;
    }
}

/// Step 4's end: copies the second half of `time` to `audio`.
fn copy_output_f32(audio: &mut [f32], time: &[f32]) {
    let block = audio.len();
    let mut i = 0;
    while i < block {
        audio[i] = time[block + i];
        i += 1;
    }
}

/// [`process_f32`] for the one block in which the filter changes, in `f32`: filters the block with
/// both `spectra_old` and `spectra_new`, and crossfades from the first output to the second
/// (`convolution.process_crossfade_f32_eq`). From the next block on, call [`process_f32`] with
/// `spectra_new`.
///
/// With `y_old` and `y_new` the two outputs of steps 3 and 4, `audio[i]` becomes
/// `y_old[i] * (1.0 - g) + y_new[i] * g` with `g = ((i + 1) as f32) / (B as f32)`.
///
/// Returns `true`; or, when a size is wrong, returns `false` and writes nothing
/// (`convolution.process_crossfade_f32_invalid`). The sizes are those of [`process_f32`], with
/// `spectra_old` and `spectra_new` of `P·K` values each, and `acc_new` and `time_new` of `K`.
#[allow(clippy::too_many_arguments)]
pub fn process_crossfade_f32(
    audio: &mut [f32],
    spectra_old: &[f32],
    spectra_new: &[f32],
    input: &mut [f32],
    fdl: &mut [f32],
    slot: &mut usize,
    acc: &mut [f32],
    acc_new: &mut [f32],
    time: &mut [f32],
    time_new: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
) -> bool {
    let parts = stream_partitions(
        audio.len(),
        spectra_old.len(),
        input.len(),
        fdl.len(),
        acc.len(),
        time.len(),
        scratch.len(),
        trig.len(),
    );
    if parts == 0 || spectra_new.len() != fdl.len() {
        return false;
    }
    if acc_new.len() != input.len() || time_new.len() != input.len() {
        return false;
    }
    push_block_f32(input, audio);
    *slot = previous_slot(*slot, parts);
    store_spectrum_f32(fdl, input, *slot, scratch, trig);
    apply_filter_f32(acc, time, fdl, spectra_old, *slot, parts, scratch, trig);
    apply_filter_f32(
        acc_new,
        time_new,
        fdl,
        spectra_new,
        *slot,
        parts,
        scratch,
        trig,
    );
    crossfade_output_f32(audio, time, time_new);
    true
}

/// The crossfade from the second half of `time` to the second half of `time_new`, into `audio`.
fn crossfade_output_f32(audio: &mut [f32], time: &[f32], time_new: &[f32]) {
    let block = audio.len();
    let mut i = 0;
    while i < block {
        let g = ((i + 1) as f32) / (block as f32);
        audio[i] = time[block + i] * (1.0 - g) + time_new[block + i] * g;
        i += 1;
    }
}

/// [`process_f32`] with fused multiply-adds, in `f32` (`convolution.process_fma_f32_eq`): the same but
/// for the products of the bins `0 < k < B` in step 3, which are `xr.mul_add(hr, -(xs * hs))` and
/// `xr.mul_add(hs, xs * hr)`. Needs the `std` feature.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub fn process_fma_f32(
    audio: &mut [f32],
    spectra: &[f32],
    input: &mut [f32],
    fdl: &mut [f32],
    slot: &mut usize,
    acc: &mut [f32],
    time: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
) -> bool {
    let parts = stream_partitions(
        audio.len(),
        spectra.len(),
        input.len(),
        fdl.len(),
        acc.len(),
        time.len(),
        scratch.len(),
        trig.len(),
    );
    if parts == 0 {
        return false;
    }
    push_block_f32(input, audio);
    *slot = previous_slot(*slot, parts);
    store_spectrum_f32(fdl, input, *slot, scratch, trig);
    apply_filter_fma_f32(acc, time, fdl, spectra, *slot, parts, scratch, trig);
    copy_output_f32(audio, time);
    true
}

/// [`apply_filter_f32`] with the fused products.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
fn apply_filter_fma_f32(
    acc: &mut [f32],
    time: &mut [f32],
    fdl: &[f32],
    spectra: &[f32],
    s: usize,
    parts: usize,
    scratch: &mut [f32],
    trig: &[f32],
) {
    let k = acc.len();
    first_product_fma_f32(acc, &fdl[s * k..(s + 1) * k], &spectra[0..k]);
    let mut q = s;
    let mut p = 1;
    while p < parts {
        q = if q + 1 == parts { 0 } else { q + 1 };
        add_product_fma_f32(acc, &fdl[q * k..(q + 1) * k], &spectra[p * k..(p + 1) * k]);
        p += 1;
    }
    fft_real::inverse_f32(acc, time, scratch, trig);
}

/// [`first_product_f32`] with the fused products.
#[cfg(feature = "std")]
fn first_product_fma_f32(acc: &mut [f32], x: &[f32], h: &[f32]) {
    let half = acc.len() / 2;
    acc[0] = x[0] * h[0];
    acc[half] = x[half] * h[half];
    let mut i = 1;
    while i < half {
        let xr = x[i];
        let xs = x[half + i];
        let hr = h[i];
        let hs = h[half + i];
        acc[i] = xr.mul_add(hr, -(xs * hs));
        acc[half + i] = xr.mul_add(hs, xs * hr);
        i += 1;
    }
}

/// [`add_product_f32`] with the fused products.
#[cfg(feature = "std")]
fn add_product_fma_f32(acc: &mut [f32], x: &[f32], h: &[f32]) {
    let half = acc.len() / 2;
    acc[0] += x[0] * h[0];
    acc[half] += x[half] * h[half];
    let mut i = 1;
    while i < half {
        let xr = x[i];
        let xs = x[half + i];
        let hr = h[i];
        let hs = h[half + i];
        acc[i] += xr.mul_add(hr, -(xs * hs));
        acc[half + i] += xr.mul_add(hs, xs * hr);
        i += 1;
    }
}

/// [`process_crossfade_f32`] with fused multiply-adds, in `f32` (`convolution.process_crossfade_fma_f32_eq`): the same but
/// for the products of the bins `0 < k < B` in step 3, which are `xr.mul_add(hr, -(xs * hs))` and
/// `xr.mul_add(hs, xs * hr)`. Needs the `std` feature.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub fn process_crossfade_fma_f32(
    audio: &mut [f32],
    spectra_old: &[f32],
    spectra_new: &[f32],
    input: &mut [f32],
    fdl: &mut [f32],
    slot: &mut usize,
    acc: &mut [f32],
    acc_new: &mut [f32],
    time: &mut [f32],
    time_new: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
) -> bool {
    let parts = stream_partitions(
        audio.len(),
        spectra_old.len(),
        input.len(),
        fdl.len(),
        acc.len(),
        time.len(),
        scratch.len(),
        trig.len(),
    );
    if parts == 0 || spectra_new.len() != fdl.len() {
        return false;
    }
    if acc_new.len() != input.len() || time_new.len() != input.len() {
        return false;
    }
    push_block_f32(input, audio);
    *slot = previous_slot(*slot, parts);
    store_spectrum_f32(fdl, input, *slot, scratch, trig);
    apply_filter_fma_f32(acc, time, fdl, spectra_old, *slot, parts, scratch, trig);
    apply_filter_fma_f32(
        acc_new,
        time_new,
        fdl,
        spectra_new,
        *slot,
        parts,
        scratch,
        trig,
    );
    crossfade_output_f32(audio, time, time_new);
    true
}
