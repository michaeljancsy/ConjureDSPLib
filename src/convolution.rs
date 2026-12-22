//! Filtering a stream of samples with a long finite impulse response (FIR) filter, block by block,
//! with the FFT: uniformly partitioned overlap-save convolution.
//!
//! ```text
//! y[n] = Σ_{m=0}^{n} h[m]·x[n - m]
//! ```
//!
//! `x` is the input since the start of the stream, `h` the filter (0 past its end) and `y` the
//! output. The stream comes in blocks of `B` samples, `B = 2^b` with `0 ≤ b ≤ 29`, filtered in
//! place. The filter has at most `P·B` samples, in `P ≥ 1` partitions of `B`. The FFTs are those of
//! [`fft_real`], of size `K = 2·B`.
//!
//! ```
//! use conjure_dsp_lib::{convolution::*, fft_real};
//!
//! const B: usize = 8; // samples in a block
//! const K: usize = 2 * B;
//! const P: usize = 3; // partitions, for a filter of at most P * B samples
//!
//! let mut trig = [0.0; fft_real::trig_len(K)];
//! assert!(fft_real::init_trig_f64(&mut trig, K));
//! let (mut acc, mut time, mut scratch) = ([0.0; K], [0.0; K], [0.0; K]);
//!
//! let h: [f64; 20] = core::array::from_fn(|m| 1.0 / (m + 1) as f64);
//! let mut spectra = [0.0; P * K];
//! assert!(set_filter_f64(&h, B, &mut spectra, &mut time, &mut scratch, &trig));
//!
//! let (mut input, mut fdl, mut slot) = ([0.0; K], [0.0; P * K], 0);
//! reset_f64(&mut input, &mut fdl, &mut slot);
//!
//! let mut audio = [0.0; 4 * B];
//! audio[2] = 1.0; // an impulse
//! for block in audio.chunks_mut(B) {
//!     assert!(process_f64(
//!         &spectra, &mut input, &mut fdl, &mut slot, &mut acc, &mut time, &mut scratch, &trig,
//!         block,
//!     ));
//! }
//! assert!((audio[2] - h[0]).abs() < 1e-14); // the filter, from the impulse on
//! assert!((audio[21] - h[19]).abs() < 1e-14);
//! ```
//!
//! # Buffers
//!
//! The caller owns every buffer. In numbers of `f64` or `f32`:
//!
//! | Buffer | Length | |
//! |---|---|---|
//! | `spectra` | `P·K` | the prepared filter |
//! | `fdl`, `input`, and `slot: usize` | `P·K`, `K` | the stream's state |
//! | `acc`, `time`, `scratch` | `K` each | work space; `scratch` may be longer |
//! | `trig` | [`fft_real::trig_len`]`(K)` | the FFT's table; may be longer |
//!
//! That is `2·P·K + 4·K + trig_len(K)` numbers: 67836 for `B = 256` and `P = 64`, a filter of
//! 16384 samples. A crossfade takes `P·K + 2·K` more, for `spectra_new`, `acc_new` and `time_new`.
//! The output does not depend on what `acc`, `time` and `scratch` held before
//! (`convolution.process_f64_eq`), so streams filtered in turn can share them. When a size is wrong
//! the functions return `false` and write nothing.
//!
//! # The steps
//!
//! **Preparing the filter** ([`set_filter_f64`]), for each partition `p`: the forward FFT of
//! `h[p·B], …, h[p·B + B - 1]` followed by `B` zeros, each value times `1.0 / K`, is
//! `H_p = spectra[p·K .. (p+1)·K]`.
//!
//! **Each block** ([`process_f64`]):
//!
//! 1. The second half of `input` moves to its first half, and the block becomes the second.
//! 2. `slot` becomes `s = (slot mod P) - 1`, or `P - 1` when `slot mod P = 0`, and the forward FFT
//!    of `input` goes to `fdl[s·K .. (s+1)·K]`. Then `X_p`, slot `(s + p) mod P` of `fdl`, is the
//!    spectrum of the input buffer `p` blocks ago.
//! 3. `A = X_0·H_0`, then `A = A + X_p·H_p` for `p = 1, …, P - 1`. The product of two spectra `X`
//!    and `H`, each stored as in [`fft_real`], is `X[k]·H[k]` for `k = 0` and `k = B`; and for
//!    `0 < k < B`, with `xr = X[k]`, `xs = X[B+k]`, `hr = H[k]` and `hs = H[B+k]`, it is
//!    `xr·hr - xs·hs` at `k` and `xr·hs + xs·hr` at `B + k`.
//! 4. The output block is the second half of the inverse FFT of `A`.
//!
//! The first output sample of a block uses the block's first input sample: with blocks of `B`
//! samples there is no delay. A host whose blocks have other lengths has to collect samples into
//! blocks of `B`, which adds up to `B` samples of latency (worked out outside Lean, not proved).
//!
//! **Changing the filter** ([`process_crossfade_f64`]): `fdl` holds spectra of the input only, so
//! another filter with the same `P` can take over at any block. For one block, steps 3 and 4 run
//! with both filters, and the output goes linearly from the old filter's to the new one's:
//! with `g = (i + 1)/B`, `y_new[i]` when `g = 1`, otherwise `(1 - g)·y_old[i] + g·y_new[i]`
//! ([`crossfade::linear_step_f64`]).
//!
//! The cost of a block is one forward and one inverse FFT of size `K`, and `P` products of spectra
//! (a crossfade block: one forward and two inverse FFTs, and `2·P` products) (a property of the
//! code, not proved).
//!
//! # Long filters: two stages
//!
//! A long filter costs fewer products of spectra per sample in long partitions (worked out outside
//! Lean, not proved), but blocks as long would add delay. [`process_two_stage_f64`] filters blocks
//! of `B` samples with no delay, with the filter's start in `R` partitions of `B` samples and the
//! rest in `Q ≥ 1` partitions of `L = R·B`. `R` is a power of two, `R ≥ 2` and `R·B ≤ 2^29`; the
//! filter has at most `L + Q·L` samples.
//!
//! ```
//! use conjure_dsp_lib::{convolution::*, fft_real};
//!
//! const B: usize = 4; // samples in a block
//! const N: TwoStageSizes = two_stage_sizes(B, 4, 50); // R = 4, a filter of 50 samples
//!
//! let mut trig = [0.0; N.trig];
//! assert!(fft_real::init_trig_f64(&mut trig, N.buffer_tail));
//! let (mut acc, mut time) = ([0.0; N.buffer], [0.0; N.buffer]);
//! let (mut acc_tail, mut time_tail) = ([0.0; N.buffer_tail], [0.0; N.buffer_tail]);
//! let mut scratch = [0.0; N.buffer_tail];
//!
//! let h: [f64; 50] = core::array::from_fn(|m| 1.0 / (m + 1) as f64);
//! let (mut spectra, mut spectra_tail) = ([0.0; N.spectra], [0.0; N.spectra_tail]);
//! assert!(set_filter_two_stage_f64(
//!     &h, B, &mut spectra, &mut spectra_tail, &mut time, &mut time_tail, &mut scratch, &trig,
//! ));
//!
//! let (mut input, mut fdl, mut slot) = ([0.0; N.buffer], [0.0; N.spectra], 0);
//! let (mut input_tail, mut fdl_tail) = ([0.0; N.buffer_tail], [0.0; N.spectra_tail]);
//! let (mut collect, mut slot_tail, mut call) = ([0.0; N.collect], 0, 0);
//! reset_two_stage_f64(
//!     &mut input, &mut fdl, &mut slot, &mut collect, &mut input_tail, &mut fdl_tail,
//!     &mut slot_tail, &mut call,
//! );
//!
//! let mut audio = [0.0; 16 * B];
//! audio[2] = 1.0; // an impulse
//! for block in audio.chunks_mut(B) {
//!     assert!(process_two_stage_f64(
//!         &spectra, &spectra_tail, &mut input, &mut fdl, &mut slot, &mut collect, &mut input_tail,
//!         &mut fdl_tail, &mut slot_tail, &mut call, &mut acc, &mut time, &mut acc_tail,
//!         &mut time_tail, &mut scratch, &trig, block,
//!     ));
//! }
//! assert!((audio[2] - h[0]).abs() < 1e-14); // the filter, from the impulse on
//! assert!((audio[51] - h[49]).abs() < 1e-14);
//! ```
//!
//! The buffers, whose lengths [`two_stage_sizes`] computes, in numbers of `f64` or `f32`:
//!
//! | Buffer | Length | |
//! |---|---|---|
//! | `spectra`, `spectra_tail` | `R·2B`, `Q·2L` | the prepared filter |
//! | `input`, `fdl`, and `slot: usize` | `2B`, `R·2B` | the first stage's state |
//! | `input_tail`, `fdl_tail`, and `slot_tail: usize` | `2L`, `Q·2L` | the second stage's state |
//! | `collect`, and `call: usize` | `L` | the state between the stages |
//! | `acc`, `time` | `2B` each | work space |
//! | `acc_tail`, `time_tail`, `scratch` | `2L` each | work space; `scratch` may be longer |
//! | `trig` | [`fft_real::trig_len`]`(2L)` | both stages' FFT table; may be longer |
//!
//! That is `4·R·B + 4·Q·L + 6·B + 9·L + trig_len(2L)` numbers: 396028 for `B = 128`, `R = 8` and a
//! filter of 96000 samples (`Q = 93`).
//!
//! **Preparing the filter** ([`set_filter_two_stage_f64`]): [`set_filter_f64`] of its first `L`
//! samples, in partitions of `B`, and of the rest, in partitions of `L`.
//!
//! **Each block** ([`process_two_stage_f64`]), with `r = call mod R`:
//!
//! 1. When `r = 0`, `collect` holds the last `L` input samples (zeros before the first), and
//!    [`process_f64`] filters it in place, as one block, with the rest of the filter.
//! 2. Step 1 of [the uniform method](#the-steps), for the block.
//! 3. The block changes places with samples `r·B, …, r·B + B - 1` of `collect`: the second stage's
//!    output for this block comes out, and the input goes in for the next run.
//! 4. Steps 2, 3 and 4 of the uniform method, for the first stage, give `y`, and output sample `i`
//!    is `y[i]` plus the second stage's.
//! 5. `call` becomes `(r + 1) mod R`.
//!
//! The second stage's input is `L` samples late, and its part of the filter starts at sample `L`,
//! so its output is on time (`convolution.two_stage.process_two_stage_f64_calls`).
//!
//! A call with `r = 0` does all of the second stage's work, two FFTs of size `2L` and `Q` products
//! of spectra, so it takes much longer than the others (expected, not measured). No function here
//! spreads that work over the `R` calls, or exchanges the filter of a stream in two stages (a
//! property of the code, not proved).
//!
//! # What is proved
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Convolution/`), under the assumptions in
//! `proofs/README.md`; each `_f64` theorem has an `_f32` counterpart:
//!
//! - **What each function computes.** The functions never fail, for any arguments
//!   (`convolution.set_filter_f64_ok`, `convolution.reset_f64_ok`, `convolution.process_f64_ok`,
//!   `convolution.process_crossfade_f64_ok`). For valid sizes they compute exactly the steps above,
//!   every operation rounded, in that grouping (`convolution.set_filter_f64_eq`,
//!   `convolution.reset_f64_eq`, `convolution.process_f64_eq`,
//!   `convolution.process_crossfade_f64_eq`); for others they return `false` and write nothing
//!   (`convolution.set_filter_f64_invalid`, `convolution.process_f64_invalid`,
//!   `convolution.process_crossfade_f64_invalid`).
//! - **The delay line.** After any number of calls of [`process_f64`] from [`reset_f64`], all with
//!   valid sizes and the same `B`, `P` and `trig`, slot `(slot + p) mod P` holds exactly the
//!   forward FFT of the input buffer of the call `p` before the last, and zeros when there was none
//!   (`convolution.process_f64_calls`).
//! - **The output is the convolution**, in exact arithmetic: with exact FFTs (`√2/2` and the
//!   table's cosines exact), from silence, every output sample is the sum `y[n]` above, at the time
//!   `n` of its own input sample (`convolution.filterOut_real_eq_convolution`).
//! - **Preparing the filter divides by `K` exactly** when the undivided value is finite and the
//!   exact quotient is 0 or at least `2^-1022` in size (`2^-126` in `f32`)
//!   (`convolution.set_filter_f64_exact`).
//! - **The crossfade.** A crossfade block's output is the formula above on the outputs
//!   [`process_f64`] gives with either filter from the same state, and it leaves the state either
//!   leaves (`convolution.process_crossfade_f64_eq_process`). Both weights, `g` and `1 - g`, are
//!   computed without rounding (`convolution.fadeGain_f64_exact`; in `f32`, for `B ≤ 2^24`). At the
//!   block's last sample `g` is exactly 1 (`convolution.fadeGain_f64_last`), so that sample is the
//!   new filter's, whatever the old one's is, bit for bit, except that a NaN is only known to stay
//!   NaN (`crossfade.linMix_f64_one`).
//! - **Two stages.** The functions never fail, for any arguments
//!   (`convolution.two_stage.set_filter_two_stage_f64_ok`,
//!   `convolution.two_stage.reset_two_stage_f64_ok`,
//!   `convolution.two_stage.process_two_stage_f64_ok`). For valid sizes they compute exactly the
//!   steps above (`convolution.two_stage.set_filter_two_stage_f64_eq`,
//!   `convolution.two_stage.reset_two_stage_f64_eq`,
//!   `convolution.two_stage.process_two_stage_f64_eq`); for others they return `false` and write
//!   nothing (`convolution.two_stage.set_filter_two_stage_f64_invalid`,
//!   `convolution.two_stage.process_two_stage_f64_invalid`). [`two_stage_sizes`] gives the lengths
//!   in the table above (`convolution.two_stage.two_stage_sizes_eq`), and zeros for sizes that are
//!   not valid (`convolution.two_stage.two_stage_sizes_invalid`).
//! - **The second stage is on time.** After any number of calls of [`process_two_stage_f64`] from
//!   [`reset_two_stage_f64`], all with valid sizes and the same `B`, `R`, `Q`, filter and `trig`:
//!   both delay lines hold the spectra of the input buffers of their last blocks, the second
//!   stage's input being `L` samples late; `collect` holds the samples named above; and each output
//!   sample is the sum of the two stages' outputs for its own time
//!   (`convolution.two_stage.process_two_stage_f64_calls`).
//! - **The sum is the convolution**, in exact arithmetic: with exact FFTs, from silence, that sum
//!   is `y[n]`, at the time `n` of the sample's own input
//!   (`convolution.two_stage.output_real_eq_convolution`).
//!
//! Not proved in Lean: any bound on the rounding error of the output. Against direct convolution,
//! with pseudo-random filters of `N ≤ 64·B` samples and input, both in `[-1, 1)`, and `B ≤ 256`,
//! the largest difference was below `2e-14·√N` in `f64` and `5e-7·√N` in `f32` (measured, not
//! proved). In two stages, with the same kinds of filter and input, `N` one of `L + 1`, `3·L` and
//! `20·L + 7`, and `(B, R)` one of `(1, 2)`, `(8, 8)`, `(64, 8)` and `(128, 4)`, it was below
//! `2e-14·√N` in `f64` and `1e-6·√N` in `f32` (measured, not proved).
//!
//! # Sources
//!
//! F. Wefers and M. Vorländer, "Optimal filter partitions for real-time FIR filtering using
//! uniformly-partitioned FFT-based convolution in the frequency-domain", *Proc. 14th Int. Conf. on
//! Digital Audio Effects (DAFx-11)*, Paris, 2011, 155–161,
//! <https://www.dafx.de/paper-archive/2011/Papers/74_e.pdf>, §3 and §4, with `K = 2·B`. They credit
//! the frequency-domain delay line to B. D. Kulp, "Digital equalization using Fourier transform
//! techniques", AES 85th Convention, paper 2694, 1988. Sectioned FFT convolution: T. G. Stockham
//! Jr., "High-speed convolution and correlation", *AFIPS Conference Proceedings* 28, 229–233, 1966,
//! doi:10.1145/1464182.1464209. Which samples are free of time aliasing: J. O. Smith III, *Spectral
//! Audio Signal Processing*, W3K Publishing, 2011, "Overlap-Save Method",
//! <https://ccrma.stanford.edu/~jos/sasp/Overlap_Save_Method.html>. Changing the filter: F. Wefers,
//! *Partitioned Convolution Algorithms for Real-Time Auralization*, dissertation, RWTH Aachen
//! University, 2014, doi:10.18154/RWTH-2015-02185; the one-block linear crossfade is this library's
//! choice. Two stages: W. G. Gardner, "Efficient convolution without input-output delay", *J. Audio
//! Eng. Soc.* 43(3), 127–136, 1995; Wefers and Vorländer, §1 and §7.
//!
//! Call these through the module, as `convolution::process_f32`.

use crate::{crossfade, fft_real};

mod two_stage;
pub use two_stage::{
    process_two_stage_f32, process_two_stage_f64, reset_two_stage_f32, reset_two_stage_f64,
    set_filter_two_stage_f32, set_filter_two_stage_f64, two_stage_sizes, TwoStageSizes,
};
#[cfg(feature = "std")]
pub use two_stage::{process_two_stage_fma_f32, process_two_stage_fma_f64};

/// The largest block length, so that the FFT size `2·MAX_BLOCK` is the largest `fft_real` accepts.
const MAX_BLOCK: usize = 1 << 29;

/// The number of partitions in a slice of `len` spectrum values, for blocks of `block` samples:
/// `P` when `block = 2^b` with `b <= 29` and `len = P·2·block`, else `0`.
const fn partitions(block: usize, len: usize) -> usize {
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
/// [`set_filter_f64`] put in `spectra` (`convolution.process_f64_eq`). The steps and every
/// operation are in the [module documentation](self).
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
    spectra: &[f64],
    input: &mut [f64],
    fdl: &mut [f64],
    slot: &mut usize,
    acc: &mut [f64],
    time: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
    audio: &mut [f64],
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
    copy_output_f64(time, audio);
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
fn copy_output_f64(time: &[f64], audio: &mut [f64]) {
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
/// [`crossfade::linear_step_f64`]`(g, y_old[i], y_new[i])` with
/// `g = ((i + 1) as f64) / (B as f64)`: `y_new[i]` when `g == 1.0`, otherwise
/// `(1.0 - g) * y_old[i] + g * y_new[i]`.
///
/// Returns `true`; or, when a size is wrong, returns `false` and writes nothing
/// (`convolution.process_crossfade_f64_invalid`). The sizes are those of [`process_f64`], with
/// `spectra_old` and `spectra_new` of `P·K` values each, and `acc_new` and `time_new` of `K`.
#[allow(clippy::too_many_arguments)]
pub fn process_crossfade_f64(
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
    audio: &mut [f64],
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
    crossfade_output_f64(time, time_new, audio);
    true
}

/// The crossfade from the second half of `time` to the second half of `time_new`, into `audio`.
fn crossfade_output_f64(time: &[f64], time_new: &[f64], audio: &mut [f64]) {
    let block = audio.len();
    let mut i = 0;
    while i < block {
        let g = ((i + 1) as f64) / (block as f64);
        audio[i] = crossfade::linear_step_f64(g, time[block + i], time_new[block + i]);
        i += 1;
    }
}

/// [`process_f64`] with fused multiply-adds, in `f64` (`convolution.process_fma_f64_eq`): the same
/// but for the products of the bins `0 < k < B` in step 3, which are
/// `xr.mul_add(hr, -(xs * hs))` and `xr.mul_add(hs, xs * hr)`. Needs the `std` feature.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub fn process_fma_f64(
    spectra: &[f64],
    input: &mut [f64],
    fdl: &mut [f64],
    slot: &mut usize,
    acc: &mut [f64],
    time: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
    audio: &mut [f64],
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
    copy_output_f64(time, audio);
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

/// [`process_crossfade_f64`] with the fused products of [`process_fma_f64`], in `f64`
/// (`convolution.process_crossfade_fma_f64_eq`). Needs the `std` feature.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub fn process_crossfade_fma_f64(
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
    audio: &mut [f64],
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
    crossfade_output_f64(time, time_new, audio);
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
/// [`set_filter_f32`] put in `spectra` (`convolution.process_f32_eq`). The steps and every
/// operation are in the [module documentation](self).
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
    spectra: &[f32],
    input: &mut [f32],
    fdl: &mut [f32],
    slot: &mut usize,
    acc: &mut [f32],
    time: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
    audio: &mut [f32],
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
    copy_output_f32(time, audio);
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
fn copy_output_f32(time: &[f32], audio: &mut [f32]) {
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
/// [`crossfade::linear_step_f32`]`(g, y_old[i], y_new[i])` with
/// `g = ((i + 1) as f32) / (B as f32)`: `y_new[i]` when `g == 1.0`, otherwise
/// `(1.0 - g) * y_old[i] + g * y_new[i]`.
///
/// Returns `true`; or, when a size is wrong, returns `false` and writes nothing
/// (`convolution.process_crossfade_f32_invalid`). The sizes are those of [`process_f32`], with
/// `spectra_old` and `spectra_new` of `P·K` values each, and `acc_new` and `time_new` of `K`.
#[allow(clippy::too_many_arguments)]
pub fn process_crossfade_f32(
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
    audio: &mut [f32],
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
    crossfade_output_f32(time, time_new, audio);
    true
}

/// The crossfade from the second half of `time` to the second half of `time_new`, into `audio`.
fn crossfade_output_f32(time: &[f32], time_new: &[f32], audio: &mut [f32]) {
    let block = audio.len();
    let mut i = 0;
    while i < block {
        let g = ((i + 1) as f32) / (block as f32);
        audio[i] = crossfade::linear_step_f32(g, time[block + i], time_new[block + i]);
        i += 1;
    }
}

/// [`process_f32`] with fused multiply-adds, in `f32` (`convolution.process_fma_f32_eq`): the same
/// but for the products of the bins `0 < k < B` in step 3, which are
/// `xr.mul_add(hr, -(xs * hs))` and `xr.mul_add(hs, xs * hr)`. Needs the `std` feature.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub fn process_fma_f32(
    spectra: &[f32],
    input: &mut [f32],
    fdl: &mut [f32],
    slot: &mut usize,
    acc: &mut [f32],
    time: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
    audio: &mut [f32],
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
    copy_output_f32(time, audio);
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

/// [`process_crossfade_f32`] with the fused products of [`process_fma_f32`], in `f32`
/// (`convolution.process_crossfade_fma_f32_eq`). Needs the `std` feature.
#[cfg(feature = "std")]
#[allow(clippy::too_many_arguments)]
pub fn process_crossfade_fma_f32(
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
    audio: &mut [f32],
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
    crossfade_output_f32(time, time_new, audio);
    true
}
