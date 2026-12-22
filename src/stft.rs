//! Short-time Fourier analysis: cuts a stream of samples into overlapping frames of `n`, one every
//! `n/2` samples, and gives the magnitude spectrum of each, for `n = 2^bits` with
//! `2 ≤ bits ≤ 30`.
//!
//! Frame `m` (from 0) covers the samples `m·n/2, …, m·n/2 + n - 1`, counted from the first one
//! after [`reset_f64`]. With `x` those `n` samples, `x[0]` the oldest, and `w` the window, its
//! spectrum is
//!
//! ```text
//! X[k] = Σ_{i=0}^{n-1} x[i]·w[i]·e^(-j2πki/n),   0 ≤ k ≤ n/2      (j the imaginary unit)
//! ```
//!
//! Time in `X[k]` is measured from the start of the frame. Measured from the start of the stream,
//! `X[k]` would be multiplied by `e^(-jπkm)`, which leaves the magnitude unchanged (worked out
//! outside Lean, not proved).
//!
//! # Use
//!
//! [`push_f64`] copies samples into a buffer of `n` until it is full; [`analyze_f64`] turns a full
//! buffer into `n/2 + 1` magnitudes and keeps the newer half of its samples for the next frame.
//! Alternate the two until the input is used up. If `analyze` returns `false` when `fill` is `n`, a
//! size is not valid: stop, because `push` will take no more samples.
//!
//! ```
//! use conjure_dsp_lib::{fft_real, fir_design, stft::*};
//!
//! const N: usize = 64;
//! let mut trig = [0.0; fft_real::trig_len(N)];
//! assert!(fft_real::init_trig_f64(&mut trig, N));
//! let mut window = [0.0; N];
//! fir_design::hann_periodic_f64(&mut window);
//!
//! let (mut buffer, mut fill) = ([0.0; N], 0);
//! reset_f64(&mut buffer, &mut fill);
//! let mut mag = [0.0; N / 2 + 1];
//! let (mut frame, mut spectrum, mut scratch) = ([0.0; N], [0.0; N], [0.0; N]);
//!
//! // A sine of amplitude 0.5 at bin 8 (an eighth of the sample rate).
//! let input: [f64; 200] =
//!     core::array::from_fn(|i| 0.5 * (core::f64::consts::FRAC_PI_4 * i as f64).sin());
//! let (mut used, mut frames) = (0, 0);
//! while used < input.len() {
//!     used += push_f64(&mut buffer, &mut fill, &input[used..]);
//!     if analyze_f64(
//!         &mut buffer, &mut fill, &window, &mut mag, &mut frame, &mut spectrum, &mut scratch,
//!         &trig,
//!     ) {
//!         assert!((mag[8] - 0.5).abs() < 1e-12);
//!         frames += 1;
//!     } else {
//!         assert!(fill < N, "a size is not valid");
//!     }
//! }
//! assert_eq!(frames, 5); // starting at samples 0, 32, 64, 96 and 128
//! ```
//!
//! # Buffers
//!
//! The caller owns every buffer. With `n = buffer.len()`: `window`, `frame` and `spectrum` have
//! exactly `n` elements; `scratch` at least `n`; `trig` at least [`trig_len`]`(n)`, filled by
//! [`init_trig_f64`](crate::fft_real::init_trig_f64) for `n` or a larger size; `mag` exactly
//! `n/2 + 1`. That is `5·n + n/2 + 1 + trig_len(n)` numbers in all, and `fill`, the number of
//! samples in `buffer`. `frame`, `spectrum` and `scratch` are work space.
//!
//! # The steps
//!
//! For a full buffer and valid sizes, [`analyze_f64`] computes:
//!
//! 1. `frame[i] = buffer[i] * window[i]`.
//! 2. `f = spectrum`, the forward FFT of `frame` ([`forward_f64`]): `f[k] = Re X[k]` for
//!    `0 ≤ k ≤ n/2`, and `f[n/2 + k] = -Im X[k]` for `1 ≤ k < n/2`, up to rounding.
//! 3. `mag[k] = abs(f[k]) * edge` for `k = 0` and `k = n/2`, with `edge = 2.0 / (n as f64)` and
//!    `abs(v)` being `-v` if `v < 0.0`, else `v` (so `-0.0` stays `-0.0`).
//! 4. `mag[k] = libm::sqrt(f[k] * f[k] + f[n/2 + k] * f[n/2 + k]) * inner` for `1 ≤ k < n/2`, with
//!    `inner = 4.0 / (n as f64)`.
//! 5. `buffer[i] = buffer[n/2 + i]` for `0 ≤ i < n/2`, and `fill = n/2`.
//!
//! In the `f32` version `edge` and `inner` are computed in `f64` and rounded to `f32`, and the
//! square root is `libm::sqrtf`.
//!
//! # What the magnitudes read
//!
//! In exact arithmetic, for every `n = 2^bits` with `bits ≥ 2` and exact cosines in `trig`,
//! `mag[k]` is `|X[k]|·4/n` for `1 ≤ k < n/2` and `|X[k]|·2/n` for `k = 0` and `k = n/2`, whatever
//! the window (`stft.frameMag_real_eq`). With the periodic Hann window
//! ([`hann_periodic_f64`](crate::fir_design::hann_periodic_f64)), also exact:
//!
//! - **A sine at the center of a bin reads its amplitude.** For `x[i] = A·cos(2πci/n + φ)` with a
//!   whole number `c`, `2 ≤ c ≤ n/2 - 2`: `mag[c] = |A|`, `mag[c - 1] = mag[c + 1] = |A|/2`, and
//!   every other `mag[k]` is 0 (`stft.frameMag_real_sine`). For `c = 1` or `c = n/2 - 1`, the
//!   reading at bin 0 or bin `n/2` depends on `φ` (worked out outside Lean, not proved).
//! - **A constant** `A` reads `|A|` at bins 0 and 1, and 0 at the others
//!   (`stft.frameMag_real_const`).
//! - **The highest frequency**, `x[i] = A·(-1)^i`, reads `|A|` at bins `n/2` and `n/2 - 1`, and 0
//!   at the others (`stft.frameMag_real_alternating`).
//!
//! # What is proved of the code
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Stft/`), under the assumptions in `proofs/README.md`,
//! libm's `sqrt` modeled as an unknown function; each `_f64` theorem has an `_f32` counterpart:
//!
//! - **What each function computes.** The functions never fail, for any arguments
//!   (`stft.reset_f64_ok`, `stft.push_f64_ok`, `stft.analyze_f64_ok`), and compute exactly the
//!   steps above, each operation rounded, in that grouping (`stft.reset_f64_eq`,
//!   `stft.push_f64_eq`, `stft.analyze_f64_eq`). When the buffer is not full or a size is not
//!   valid, [`analyze_f64`] returns `false` and changes nothing (`stft.analyze_f64_invalid`).
//! - **Framing.** After [`reset_f64`], for valid sizes and any calls of [`push_f64`] and
//!   [`analyze_f64`] in any order, with the input split among them in any way, successful call `m`
//!   of [`analyze_f64`] (from 0) gives the magnitudes of the samples `m·n/2, …, m·n/2 + n - 1`
//!   of all those that [`push_f64`] took (`stft.run_f64_frames`).
//! - **Scaling is exact.** For `n = 2^bits` with `2 ≤ bits ≤ 30`, `edge` and `inner` are exactly
//!   `2/n` and `4/n` (`stft.edge_f64_exact`, `stft.inner_f64_exact`). Multiplying a finite number
//!   by either is exact when the exact product is 0 or at least `2^-1022` in size (`2^-126` in
//!   `f32`) (`stft.mul_edge_f64_exact`, `stft.mul_inner_f64_exact`), and `abs` of a finite number
//!   is exact (`stft.abs_f64_exact`).
//!
//! Not proved: any bound on the rounding error of the magnitudes. For every power of two `n` from 8
//! to `2^14`, and sines at the center of four pseudo-random bins from 2 to `n/2 - 2` for each of
//! the amplitudes `A` = 0.001, 0.25, 1 and 100, every `mag[k]` was within `4·EPSILON·A` of the
//! reading above, `EPSILON` being the type's (measured, not proved).
//!
//! In step 4 a square, or the sum, overflows, and `mag[k]` is `+∞`, when `|X[k]|` is above about
//! `2^512` (`2^64` in `f32`) and the FFT itself has not overflowed; if it has, any `mag[k]` can be
//! `+∞` or NaN. A square below `2^-1022` (`2^-126`) can lose precision (follows from IEEE 754
//! rounding, not proved).
//!
//! # Sources
//!
//! J. B. Allen, "Short term spectral analysis, synthesis, and modification by discrete Fourier
//! transform", *IEEE Trans. Acoustics, Speech, and Signal Processing* 25(3), 235–238, 1977,
//! doi:10.1109/TASSP.1977.1162950; J. B. Allen and L. R. Rabiner, "A unified approach to short-time
//! Fourier analysis and synthesis", *Proc. IEEE* 65(11), 1558–1564, 1977,
//! doi:10.1109/PROC.1977.10770, eq. (2.1); J. O. Smith III, *Spectral Audio Signal Processing*, W3K
//! Publishing, 2011, "Mathematical Definition of the STFT" and "Hann or Hanning or Raised Cosine"
//! (<https://ccrma.stanford.edu/~jos/sasp/>); F. J. Harris, "On the use of windows for harmonic
//! analysis with the discrete Fourier transform", *Proc. IEEE* 66(1), 51–83, 1978 (the periodic
//! form of the window).
//!
//! Call these through the module, as `stft::analyze_f32`.

use crate::fft_real::{forward_f32, forward_f64, trig_len};

/// The largest frame length: the largest size of the FFT.
const MAX_LEN: usize = 1 << 30;

/// Whether `analyze_*` accepts frames of `n` samples and buffers of these lengths: `n` a power of
/// two from 4 to `2^30`, and the lengths in the [module documentation](self).
fn valid_sizes(
    n: usize,
    window: usize,
    mag: usize,
    frame: usize,
    spectrum: usize,
    scratch: usize,
    trig: usize,
) -> bool {
    // `n & (n - 1)` clears the lowest binary digit 1 of `n`; a power of two has only one.
    if n < 4 || n & (n - 1) != 0 {
        return false;
    }
    n <= MAX_LEN
        && window == n
        && mag == n / 2 + 1
        && frame == n
        && spectrum == n
        && scratch >= n
        && trig >= trig_len(n)
}

/// Empties the analysis buffer, in `f64`: every element of `buffer` becomes `0.0`, and `fill`
/// becomes 0 (`stft.reset_f64_eq`).
pub fn reset_f64(buffer: &mut [f64], fill: &mut usize) {
    let n = buffer.len();
    let mut i = 0;
    while i < n {
        buffer[i] = 0.0;
        i += 1;
    }
    *fill = 0;
}

/// Copies samples from the start of `input` into `buffer`, from index `fill` on, until `input` ends
/// or `buffer` is full, in `f64`. Adds the number copied to `fill` and returns it
/// (`stft.push_f64_eq`). A `fill` above `buffer.len()` counts as `buffer.len()`, and becomes it.
///
/// When it returns less than `input.len()`, call [`analyze_f64`], then this function again with the
/// rest of `input`.
pub fn push_f64(buffer: &mut [f64], fill: &mut usize, input: &[f64]) -> usize {
    let n = buffer.len();
    let start = if *fill < n { *fill } else { n };
    let room = n - start;
    let count = if input.len() < room {
        input.len()
    } else {
        room
    };
    let mut i = 0;
    while i < count {
        buffer[start + i] = input[i];
        i += 1;
    }
    *fill = start + count;
    count
}

/// The magnitude spectrum of a full `buffer`, in `f64`. When `fill >= n`, `n = buffer.len()`, and
/// the sizes are valid, computes the five steps in the [module documentation](self) and returns
/// `true`: `mag` holds the `n/2 + 1` magnitudes, `buffer` starts with the newer `n/2` samples, and
/// `fill` is `n/2` (`stft.analyze_f64_eq`). Otherwise returns `false` and changes nothing
/// (`stft.analyze_f64_invalid`).
///
/// `n` is a power of two from 4 to `2^30`; `window`, `frame` and `spectrum` have `n` elements,
/// `scratch` at least `n`, `trig` at least [`trig_len`]`(n)`, filled by
/// [`init_trig_f64`](crate::fft_real::init_trig_f64) for `n` or for a larger size, and `mag`
/// `n/2 + 1`.
#[allow(clippy::too_many_arguments)]
pub fn analyze_f64(
    buffer: &mut [f64],
    fill: &mut usize,
    window: &[f64],
    mag: &mut [f64],
    frame: &mut [f64],
    spectrum: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
) -> bool {
    let n = buffer.len();
    let valid = valid_sizes(
        n,
        window.len(),
        mag.len(),
        frame.len(),
        spectrum.len(),
        scratch.len(),
        trig.len(),
    );
    if !valid || *fill < n {
        return false;
    }
    apply_window_f64(buffer, window, frame);
    if !forward_f64(frame, spectrum, scratch, trig) {
        return false; // never happens: the sizes are valid
    }
    magnitudes_f64(spectrum, mag);
    keep_newer_half_f64(buffer);
    *fill = n / 2;
    true
}

/// Step 1: `frame[i] = buffer[i] * window[i]`. All three have the same length.
fn apply_window_f64(buffer: &[f64], window: &[f64], frame: &mut [f64]) {
    let n = buffer.len();
    let mut i = 0;
    while i < n {
        frame[i] = buffer[i] * window[i];
        i += 1;
    }
}

/// `|v|`: `-v` if `v < 0.0`, else `v`.
fn abs_f64(v: f64) -> f64 {
    if v < 0.0 {
        -v
    } else {
        v
    }
}

/// Steps 3 and 4: the scaled magnitudes of the bins `0, ..., n/2`, `n = f.len()`, from the FFT's
/// output `f`. `n` is at least 2 and `mag` has `n/2 + 1` elements.
fn magnitudes_f64(f: &[f64], mag: &mut [f64]) {
    let n = f.len();
    let half = n / 2;
    let edge = 2.0 / (n as f64);
    let inner = 4.0 / (n as f64);
    mag[0] = abs_f64(f[0]) * edge;
    mag[half] = abs_f64(f[half]) * edge;
    let mut k = 1;
    while k < half {
        let re = f[k];
        let im = f[half + k];
        mag[k] = libm::sqrt(re * re + im * im) * inner;
        k += 1;
    }
}

/// Step 5, without `fill`: `buffer[i] = buffer[half + i]` for `i < half`, `half` being half the
/// length (rounded down).
fn keep_newer_half_f64(buffer: &mut [f64]) {
    let half = buffer.len() / 2;
    let mut i = 0;
    while i < half {
        buffer[i] = buffer[half + i];
        i += 1;
    }
}

/// Empties the analysis buffer, in `f32`: every element of `buffer` becomes `0.0`, and `fill`
/// becomes 0 (`stft.reset_f32_eq`).
pub fn reset_f32(buffer: &mut [f32], fill: &mut usize) {
    let n = buffer.len();
    let mut i = 0;
    while i < n {
        buffer[i] = 0.0;
        i += 1;
    }
    *fill = 0;
}

/// Copies samples from the start of `input` into `buffer`, from index `fill` on, until `input` ends
/// or `buffer` is full, in `f32`. Adds the number copied to `fill` and returns it
/// (`stft.push_f32_eq`). A `fill` above `buffer.len()` counts as `buffer.len()`, and becomes it.
///
/// When it returns less than `input.len()`, call [`analyze_f32`], then this function again with the
/// rest of `input`.
pub fn push_f32(buffer: &mut [f32], fill: &mut usize, input: &[f32]) -> usize {
    let n = buffer.len();
    let start = if *fill < n { *fill } else { n };
    let room = n - start;
    let count = if input.len() < room {
        input.len()
    } else {
        room
    };
    let mut i = 0;
    while i < count {
        buffer[start + i] = input[i];
        i += 1;
    }
    *fill = start + count;
    count
}

/// The magnitude spectrum of a full `buffer`, in `f32`. When `fill >= n`, `n = buffer.len()`, and
/// the sizes are valid, computes the five steps in the [module documentation](self) and returns
/// `true`: `mag` holds the `n/2 + 1` magnitudes, `buffer` starts with the newer `n/2` samples, and
/// `fill` is `n/2` (`stft.analyze_f32_eq`). Otherwise returns `false` and changes nothing
/// (`stft.analyze_f32_invalid`).
///
/// `n` is a power of two from 4 to `2^30`; `window`, `frame` and `spectrum` have `n` elements,
/// `scratch` at least `n`, `trig` at least [`trig_len`]`(n)`, filled by
/// [`init_trig_f32`](crate::fft_real::init_trig_f32) for `n` or for a larger size, and `mag`
/// `n/2 + 1`.
#[allow(clippy::too_many_arguments)]
pub fn analyze_f32(
    buffer: &mut [f32],
    fill: &mut usize,
    window: &[f32],
    mag: &mut [f32],
    frame: &mut [f32],
    spectrum: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
) -> bool {
    let n = buffer.len();
    let valid = valid_sizes(
        n,
        window.len(),
        mag.len(),
        frame.len(),
        spectrum.len(),
        scratch.len(),
        trig.len(),
    );
    if !valid || *fill < n {
        return false;
    }
    apply_window_f32(buffer, window, frame);
    if !forward_f32(frame, spectrum, scratch, trig) {
        return false; // never happens: the sizes are valid
    }
    magnitudes_f32(spectrum, mag);
    keep_newer_half_f32(buffer);
    *fill = n / 2;
    true
}

/// Step 1: `frame[i] = buffer[i] * window[i]`. All three have the same length.
fn apply_window_f32(buffer: &[f32], window: &[f32], frame: &mut [f32]) {
    let n = buffer.len();
    let mut i = 0;
    while i < n {
        frame[i] = buffer[i] * window[i];
        i += 1;
    }
}

/// `|v|`: `-v` if `v < 0.0`, else `v`.
fn abs_f32(v: f32) -> f32 {
    if v < 0.0 {
        -v
    } else {
        v
    }
}

/// Steps 3 and 4: the scaled magnitudes of the bins `0, ..., n/2`, `n = f.len()`, from the FFT's
/// output `f`. `n` is at least 2 and `mag` has `n/2 + 1` elements.
fn magnitudes_f32(f: &[f32], mag: &mut [f32]) {
    let n = f.len();
    let half = n / 2;
    let edge = (2.0 / (n as f64)) as f32;
    let inner = (4.0 / (n as f64)) as f32;
    mag[0] = abs_f32(f[0]) * edge;
    mag[half] = abs_f32(f[half]) * edge;
    let mut k = 1;
    while k < half {
        let re = f[k];
        let im = f[half + k];
        mag[k] = libm::sqrtf(re * re + im * im) * inner;
        k += 1;
    }
}

/// Step 5, without `fill`: `buffer[i] = buffer[half + i]` for `i < half`, `half` being half the
/// length (rounded down).
fn keep_newer_half_f32(buffer: &mut [f32]) {
    let half = buffer.len() / 2;
    let mut i = 0;
    while i < half {
        buffer[i] = buffer[half + i];
        i += 1;
    }
}
