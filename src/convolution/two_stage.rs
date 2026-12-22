//! Two-stage partitioned convolution: see "Long filters: two stages" in the documentation of
//! [`convolution`](super).

use super::*;

/// The lengths of the buffers for filtering in two stages, in numbers of `f64` or `f32`, from
/// [`two_stage_sizes`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TwoStageSizes {
    /// `spectra` and `fdl` each: `R·2B`.
    pub spectra: usize,
    /// `input`, `acc` and `time` each: `2B`.
    pub buffer: usize,
    /// `spectra_tail` and `fdl_tail` each: `Q·2RB`.
    pub spectra_tail: usize,
    /// `input_tail`, `acc_tail`, `time_tail` and `scratch` each: `2RB`.
    pub buffer_tail: usize,
    /// `collect`: `RB`.
    pub collect: usize,
    /// `trig`: [`fft_real::trig_len`]`(2RB)`.
    pub trig: usize,
}

/// The lengths of the buffers for filtering in two stages, with blocks of `block` samples (`B`),
/// long partitions `ratio` (`R`) times as long, and a filter of `len` samples: `Q` is the smallest
/// number, at least 1, for which `R·B + Q·R·B` is at least `len`
/// (`convolution.two_stage.two_stage_sizes_eq`).
///
/// Every length is 0 when `block` or `ratio` is not a power of two, `ratio < 2`,
/// `block·ratio > 2^29` or `len > usize::MAX / 2`
/// (`convolution.two_stage.two_stage_sizes_invalid`).
pub const fn two_stage_sizes(block: usize, ratio: usize, len: usize) -> TwoStageSizes {
    let none = TwoStageSizes {
        spectra: 0,
        buffer: 0,
        spectra_tail: 0,
        buffer_tail: 0,
        collect: 0,
        trig: 0,
    };
    if block == 0 || ratio < 2 || ratio > MAX_BLOCK / block || len > usize::MAX / 2 {
        return none;
    }
    let long = block * ratio;
    if partitions(long, 2 * long) == 0 {
        return none;
    }
    let tail = if len > long {
        (len - long - 1) / long + 1
    } else {
        1
    };
    TwoStageSizes {
        spectra: 2 * long,
        buffer: 2 * block,
        spectra_tail: tail * (2 * long),
        buffer_tail: 2 * long,
        collect: long,
        trig: fft_real::trig_len(2 * long),
    }
}

/// The ratio `R`, or `0` when a size [`process_two_stage_f64`] states is wrong: for blocks of
/// `block` samples, with the lengths of the buffers it is named after.
#[allow(clippy::too_many_arguments)]
fn two_stage_ratio(
    block: usize,
    spectra: usize,
    spectra_tail: usize,
    input: usize,
    fdl: usize,
    collect: usize,
    input_tail: usize,
    fdl_tail: usize,
    acc: usize,
    time: usize,
    acc_tail: usize,
    time_tail: usize,
    scratch: usize,
    trig: usize,
) -> usize {
    let ratio = stream_partitions(block, spectra, input, fdl, acc, time, scratch, trig);
    if ratio < 2 || collect != ratio * block {
        return 0;
    }
    let tail = stream_partitions(
        collect,
        spectra_tail,
        input_tail,
        fdl_tail,
        acc_tail,
        time_tail,
        scratch,
        trig,
    );
    if tail == 0 {
        return 0;
    }
    ratio
}

/// Prepares the filter `h` for [`process_two_stage_f64`], in `f64`: [`set_filter_f64`] of its first
/// `R·B` samples into `spectra`, in partitions of `B = block`, and of the rest into `spectra_tail`,
/// in partitions of `R·B`, where `R = spectra.len() / (2·B)`
/// (`convolution.two_stage.set_filter_two_stage_f64_eq`).
///
/// Returns `true`; or, when a size is wrong, returns `false` and writes nothing
/// (`convolution.two_stage.set_filter_two_stage_f64_invalid`). The sizes: those
/// [`two_stage_sizes`] gives for `B`, `R` and `h.len()`, where `spectra_tail` may have more
/// partitions, `h` fewer samples, and `scratch` and `trig` may be longer. `trig` is filled by
/// [`fft_real::init_trig_f64`] for the size `2·R·B`.
#[allow(clippy::too_many_arguments)]
pub fn set_filter_two_stage_f64(
    h: &[f64],
    block: usize,
    spectra: &mut [f64],
    spectra_tail: &mut [f64],
    time: &mut [f64],
    time_tail: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
) -> bool {
    let ratio = partitions(block, spectra.len());
    if ratio < 2 {
        return false;
    }
    let long = ratio * block;
    let tail = partitions(long, spectra_tail.len());
    if tail == 0 || time.len() != 2 * block || time_tail.len() != 2 * long {
        return false;
    }
    if scratch.len() < 2 * long || trig.len() < fft_real::trig_len(2 * long) {
        return false;
    }
    let split = if h.len() < long { h.len() } else { long };
    if h.len() - split > tail * long {
        return false;
    }
    set_filter_f64(&h[0..split], block, spectra, time, scratch, trig);
    set_filter_f64(
        &h[split..h.len()],
        long,
        spectra_tail,
        time_tail,
        scratch,
        trig,
    );
    true
}

/// Sets the state of a stream filtered in two stages to silence, in `f64`: every element of the
/// buffers to `0.0`, and `slot`, `slot_tail` and `call` to `0`
/// (`convolution.two_stage.reset_two_stage_f64_eq`).
#[allow(clippy::too_many_arguments)]
pub fn reset_two_stage_f64(
    input: &mut [f64],
    fdl: &mut [f64],
    slot: &mut usize,
    collect: &mut [f64],
    input_tail: &mut [f64],
    fdl_tail: &mut [f64],
    slot_tail: &mut usize,
    call: &mut usize,
) {
    reset_f64(input, fdl, slot);
    clear_f64(collect);
    reset_f64(input_tail, fdl_tail, slot_tail);
    *call = 0;
}

/// Filters one block of `B = audio.len()` samples in place, in two stages, in `f64`, with the
/// filter [`set_filter_two_stage_f64`] put in `spectra` and `spectra_tail`
/// (`convolution.two_stage.process_two_stage_f64_eq`). The steps are in the
/// [module documentation](super).
///
/// `input`, `fdl`, `slot`, `collect`, `input_tail`, `fdl_tail`, `slot_tail` and `call` are the
/// stream's state: start with [`reset_two_stage_f64`], and pass the same ones for every block.
/// `acc`, `time`, `acc_tail`, `time_tail` and `scratch` are work space, overwritten.
///
/// Returns `true`; or, when a size is wrong, returns `false` and writes nothing
/// (`convolution.two_stage.process_two_stage_f64_invalid`). The sizes are those [`two_stage_sizes`]
/// gives for `B`, a ratio `R` and the filter's length; `spectra_tail` and `fdl_tail` may have more
/// partitions, as many each, and `scratch` and `trig` may be longer. `trig` is filled by
/// [`fft_real::init_trig_f64`] for the size `2·R·B`. Any `slot` is used modulo `R`, any `slot_tail`
/// modulo `Q`, and any `call` modulo `R`.
#[allow(clippy::too_many_arguments)]
pub fn process_two_stage_f64(
    spectra: &[f64],
    spectra_tail: &[f64],
    input: &mut [f64],
    fdl: &mut [f64],
    slot: &mut usize,
    collect: &mut [f64],
    input_tail: &mut [f64],
    fdl_tail: &mut [f64],
    slot_tail: &mut usize,
    call: &mut usize,
    acc: &mut [f64],
    time: &mut [f64],
    acc_tail: &mut [f64],
    time_tail: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
    audio: &mut [f64],
) -> bool {
    let ratio = two_stage_ratio(
        audio.len(),
        spectra.len(),
        spectra_tail.len(),
        input.len(),
        fdl.len(),
        collect.len(),
        input_tail.len(),
        fdl_tail.len(),
        acc.len(),
        time.len(),
        acc_tail.len(),
        time_tail.len(),
        scratch.len(),
        trig.len(),
    );
    if ratio == 0 {
        return false;
    }
    let r = *call % ratio;
    if r == 0 {
        process_f64(
            spectra_tail,
            input_tail,
            fdl_tail,
            slot_tail,
            acc_tail,
            time_tail,
            scratch,
            trig,
            collect,
        );
    }
    push_block_f64(input, audio);
    swap_block_f64(collect, r * audio.len(), audio);
    *slot = previous_slot(*slot, ratio);
    store_spectrum_f64(fdl, input, *slot, scratch, trig);
    apply_filter_f64(acc, time, fdl, spectra, *slot, ratio, scratch, trig);
    add_output_f64(time, audio);
    *call = (r + 1) % ratio;
    true
}

/// Exchanges `audio` with the samples of `collect` from `start` on.
#[allow(clippy::manual_swap)] // written out for Aeneas
fn swap_block_f64(collect: &mut [f64], start: usize, audio: &mut [f64]) {
    let mut i = 0;
    while i < audio.len() {
        let x = audio[i];
        audio[i] = collect[start + i];
        collect[start + i] = x;
        i += 1;
    }
}

/// Adds the second half of `time` to `audio`, each sum as `time + audio`.
fn add_output_f64(time: &[f64], audio: &mut [f64]) {
    let block = audio.len();
    let mut i = 0;
    while i < block {
        let tail = audio[i];
        audio[i] = time[block + i] + tail;
        i += 1;
    }
}

/// [`process_two_stage_f64`] with the fused products of [`process_fma_f64`] in both stages, in
/// `f64` (`convolution.two_stage.process_two_stage_fma_f64_eq`). Needs the `std` feature.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub fn process_two_stage_fma_f64(
    spectra: &[f64],
    spectra_tail: &[f64],
    input: &mut [f64],
    fdl: &mut [f64],
    slot: &mut usize,
    collect: &mut [f64],
    input_tail: &mut [f64],
    fdl_tail: &mut [f64],
    slot_tail: &mut usize,
    call: &mut usize,
    acc: &mut [f64],
    time: &mut [f64],
    acc_tail: &mut [f64],
    time_tail: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
    audio: &mut [f64],
) -> bool {
    let ratio = two_stage_ratio(
        audio.len(),
        spectra.len(),
        spectra_tail.len(),
        input.len(),
        fdl.len(),
        collect.len(),
        input_tail.len(),
        fdl_tail.len(),
        acc.len(),
        time.len(),
        acc_tail.len(),
        time_tail.len(),
        scratch.len(),
        trig.len(),
    );
    if ratio == 0 {
        return false;
    }
    let r = *call % ratio;
    if r == 0 {
        process_fma_f64(
            spectra_tail,
            input_tail,
            fdl_tail,
            slot_tail,
            acc_tail,
            time_tail,
            scratch,
            trig,
            collect,
        );
    }
    push_block_f64(input, audio);
    swap_block_f64(collect, r * audio.len(), audio);
    *slot = previous_slot(*slot, ratio);
    store_spectrum_f64(fdl, input, *slot, scratch, trig);
    apply_filter_fma_f64(acc, time, fdl, spectra, *slot, ratio, scratch, trig);
    add_output_f64(time, audio);
    *call = (r + 1) % ratio;
    true
}

/// Prepares the filter `h` for [`process_two_stage_f32`], in `f32`: [`set_filter_f32`] of its first
/// `R·B` samples into `spectra`, in partitions of `B = block`, and of the rest into `spectra_tail`,
/// in partitions of `R·B`, where `R = spectra.len() / (2·B)`
/// (`convolution.two_stage.set_filter_two_stage_f32_eq`).
///
/// Returns `true`; or, when a size is wrong, returns `false` and writes nothing
/// (`convolution.two_stage.set_filter_two_stage_f32_invalid`). The sizes: those
/// [`two_stage_sizes`] gives for `B`, `R` and `h.len()`, where `spectra_tail` may have more
/// partitions, `h` fewer samples, and `scratch` and `trig` may be longer. `trig` is filled by
/// [`fft_real::init_trig_f32`] for the size `2·R·B`.
#[allow(clippy::too_many_arguments)]
pub fn set_filter_two_stage_f32(
    h: &[f32],
    block: usize,
    spectra: &mut [f32],
    spectra_tail: &mut [f32],
    time: &mut [f32],
    time_tail: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
) -> bool {
    let ratio = partitions(block, spectra.len());
    if ratio < 2 {
        return false;
    }
    let long = ratio * block;
    let tail = partitions(long, spectra_tail.len());
    if tail == 0 || time.len() != 2 * block || time_tail.len() != 2 * long {
        return false;
    }
    if scratch.len() < 2 * long || trig.len() < fft_real::trig_len(2 * long) {
        return false;
    }
    let split = if h.len() < long { h.len() } else { long };
    if h.len() - split > tail * long {
        return false;
    }
    set_filter_f32(&h[0..split], block, spectra, time, scratch, trig);
    set_filter_f32(
        &h[split..h.len()],
        long,
        spectra_tail,
        time_tail,
        scratch,
        trig,
    );
    true
}

/// Sets the state of a stream filtered in two stages to silence, in `f32`: every element of the
/// buffers to `0.0`, and `slot`, `slot_tail` and `call` to `0`
/// (`convolution.two_stage.reset_two_stage_f32_eq`).
#[allow(clippy::too_many_arguments)]
pub fn reset_two_stage_f32(
    input: &mut [f32],
    fdl: &mut [f32],
    slot: &mut usize,
    collect: &mut [f32],
    input_tail: &mut [f32],
    fdl_tail: &mut [f32],
    slot_tail: &mut usize,
    call: &mut usize,
) {
    reset_f32(input, fdl, slot);
    clear_f32(collect);
    reset_f32(input_tail, fdl_tail, slot_tail);
    *call = 0;
}

/// Filters one block of `B = audio.len()` samples in place, in two stages, in `f32`, with the
/// filter [`set_filter_two_stage_f32`] put in `spectra` and `spectra_tail`
/// (`convolution.two_stage.process_two_stage_f32_eq`). The steps are in the
/// [module documentation](super).
///
/// `input`, `fdl`, `slot`, `collect`, `input_tail`, `fdl_tail`, `slot_tail` and `call` are the
/// stream's state: start with [`reset_two_stage_f32`], and pass the same ones for every block.
/// `acc`, `time`, `acc_tail`, `time_tail` and `scratch` are work space, overwritten.
///
/// Returns `true`; or, when a size is wrong, returns `false` and writes nothing
/// (`convolution.two_stage.process_two_stage_f32_invalid`). The sizes are those [`two_stage_sizes`]
/// gives for `B`, a ratio `R` and the filter's length; `spectra_tail` and `fdl_tail` may have more
/// partitions, as many each, and `scratch` and `trig` may be longer. `trig` is filled by
/// [`fft_real::init_trig_f32`] for the size `2·R·B`. Any `slot` is used modulo `R`, any `slot_tail`
/// modulo `Q`, and any `call` modulo `R`.
#[allow(clippy::too_many_arguments)]
pub fn process_two_stage_f32(
    spectra: &[f32],
    spectra_tail: &[f32],
    input: &mut [f32],
    fdl: &mut [f32],
    slot: &mut usize,
    collect: &mut [f32],
    input_tail: &mut [f32],
    fdl_tail: &mut [f32],
    slot_tail: &mut usize,
    call: &mut usize,
    acc: &mut [f32],
    time: &mut [f32],
    acc_tail: &mut [f32],
    time_tail: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
    audio: &mut [f32],
) -> bool {
    let ratio = two_stage_ratio(
        audio.len(),
        spectra.len(),
        spectra_tail.len(),
        input.len(),
        fdl.len(),
        collect.len(),
        input_tail.len(),
        fdl_tail.len(),
        acc.len(),
        time.len(),
        acc_tail.len(),
        time_tail.len(),
        scratch.len(),
        trig.len(),
    );
    if ratio == 0 {
        return false;
    }
    let r = *call % ratio;
    if r == 0 {
        process_f32(
            spectra_tail,
            input_tail,
            fdl_tail,
            slot_tail,
            acc_tail,
            time_tail,
            scratch,
            trig,
            collect,
        );
    }
    push_block_f32(input, audio);
    swap_block_f32(collect, r * audio.len(), audio);
    *slot = previous_slot(*slot, ratio);
    store_spectrum_f32(fdl, input, *slot, scratch, trig);
    apply_filter_f32(acc, time, fdl, spectra, *slot, ratio, scratch, trig);
    add_output_f32(time, audio);
    *call = (r + 1) % ratio;
    true
}

/// Exchanges `audio` with the samples of `collect` from `start` on.
#[allow(clippy::manual_swap)] // written out for Aeneas
fn swap_block_f32(collect: &mut [f32], start: usize, audio: &mut [f32]) {
    let mut i = 0;
    while i < audio.len() {
        let x = audio[i];
        audio[i] = collect[start + i];
        collect[start + i] = x;
        i += 1;
    }
}

/// Adds the second half of `time` to `audio`, each sum as `time + audio`.
fn add_output_f32(time: &[f32], audio: &mut [f32]) {
    let block = audio.len();
    let mut i = 0;
    while i < block {
        let tail = audio[i];
        audio[i] = time[block + i] + tail;
        i += 1;
    }
}

/// [`process_two_stage_f32`] with the fused products of [`process_fma_f32`] in both stages, in
/// `f32` (`convolution.two_stage.process_two_stage_fma_f32_eq`). Needs the `std` feature.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub fn process_two_stage_fma_f32(
    spectra: &[f32],
    spectra_tail: &[f32],
    input: &mut [f32],
    fdl: &mut [f32],
    slot: &mut usize,
    collect: &mut [f32],
    input_tail: &mut [f32],
    fdl_tail: &mut [f32],
    slot_tail: &mut usize,
    call: &mut usize,
    acc: &mut [f32],
    time: &mut [f32],
    acc_tail: &mut [f32],
    time_tail: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
    audio: &mut [f32],
) -> bool {
    let ratio = two_stage_ratio(
        audio.len(),
        spectra.len(),
        spectra_tail.len(),
        input.len(),
        fdl.len(),
        collect.len(),
        input_tail.len(),
        fdl_tail.len(),
        acc.len(),
        time.len(),
        acc_tail.len(),
        time_tail.len(),
        scratch.len(),
        trig.len(),
    );
    if ratio == 0 {
        return false;
    }
    let r = *call % ratio;
    if r == 0 {
        process_fma_f32(
            spectra_tail,
            input_tail,
            fdl_tail,
            slot_tail,
            acc_tail,
            time_tail,
            scratch,
            trig,
            collect,
        );
    }
    push_block_f32(input, audio);
    swap_block_f32(collect, r * audio.len(), audio);
    *slot = previous_slot(*slot, ratio);
    store_spectrum_f32(fdl, input, *slot, scratch, trig);
    apply_filter_fma_f32(acc, time, fdl, spectra, *slot, ratio, scratch, trig);
    add_output_f32(time, audio);
    *call = (r + 1) % ratio;
    true
}
