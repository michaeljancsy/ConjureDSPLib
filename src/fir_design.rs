//! Finite impulse response (FIR) filter design from a target given at the `n/2 + 1` frequencies
//! `2πk/n`, `k = 0 … n/2`, `n = 2^bits` with `1 ≤ bits ≤ 30`: a linear-phase filter whose magnitude
//! follows the target (the window method), or a filter whose magnitude and phase do (frequency
//! sampling); and the periodic Hann window.
//!
//! The filter is `y[p] = Σ_{i=0}^{n-1} kernel[i]·x[p-i]`. [`linear_phase_f64`] takes the target
//! `amplitude[k]`, `k = 0 … n/2` (a magnitude, so normally `≥ 0`), and a window `window[i]`, and
//! computes, with [`fft_real`](crate::fft_real)'s inverse FFT:
//!
//! 1. `spectrum[k] = amplitude[k]` for `0 ≤ k ≤ n/2`, and `0.0` for `n/2 < k < n`: the target with
//!    zero phase, in the FFT's layout.
//! 2. `t = inverse(spectrum)`, unscaled ([`inverse_f64`]).
//! 3. `t[i] ↔ t[i + n/2]` for `0 ≤ i < n/2`: a circular shift by `n/2`, which centers the response.
//! 4. `kernel[i] = (t[i] * inv_n) * window[i]`, with `inv_n = 1.0 / (n as f64)`, rounded to
//!    `f32` in the `f32` version.
//!
//! [`from_response_f64`] takes a complex target, `H[k] = re[k] + j·im[k]` with `j` the imaginary
//! unit, and differs in step 1 only: `spectrum[k] = re[k]` for `0 ≤ k ≤ n/2`, and
//! `spectrum[n/2 + k] = -im[k]` for `1 ≤ k < n/2`. `im[0]` and `im[n/2]` are not used: the response
//! of a filter with real taps is real at those two frequencies, 0 and `π` radians per sample, in
//! exact arithmetic (`fft_real.sinSum_zero`, `fft_real.sinSum_half`).
//!
//! The periodic Hann window ([`hann_periodic_f64`]) is `w[i] = 1/2 - 1/2·cos(2πi/n)`: 0 at
//! `i = 0`, 1 at `i = n/2` (for even `n`), and symmetric about `n/2`, in exact arithmetic
//! (`fir_design.hann_real_zero`, `fir_design.hann_real_half`, `fir_design.hann_real_symm`).
//!
//! ```
//! use conjure_dsp_lib::{fft_real, fir_design::*};
//!
//! const N: usize = 64;
//! let mut trig = [0.0; fft_real::trig_len(N)];
//! assert!(fft_real::init_trig_f64(&mut trig, N));
//! let mut window = [0.0; N];
//! hann_periodic_f64(&mut window);
//!
//! // A low-pass: 1 up to bin 8 (an eighth of the sample rate), 0 above.
//! let amplitude: [f64; N / 2 + 1] = core::array::from_fn(|k| if k <= 8 { 1.0 } else { 0.0 });
//! let (mut kernel, mut spectrum, mut scratch) = ([0.0; N], [0.0; N], [0.0; N]);
//! assert!(linear_phase_f64(
//!     &amplitude, &window, &mut kernel, &mut spectrum, &mut scratch, &trig
//! ));
//! let dc: f64 = kernel.iter().sum(); // the gain at frequency 0
//! assert!((dc - 1.0).abs() < 1e-12);
//! ```
//!
//! # Buffers
//!
//! The caller owns every buffer. With `n = kernel.len()`: `amplitude`, `re` and `im` have exactly
//! `n/2 + 1` elements; `window` and `spectrum` exactly `n`; `scratch` at least `n`; `trig` at least
//! [`trig_len`](crate::fft_real::trig_len)`(n)`, filled by
//! [`init_trig_f64`](crate::fft_real::init_trig_f64) for `n` or a larger size. `spectrum` and
//! `scratch` are work space, overwritten. When `n` is not `2^bits` with `1 ≤ bits ≤ 30`, or a
//! buffer has the wrong length, the function returns `false` and leaves `kernel` unchanged
//! (`fir_design.linear_phase_f64_invalid`, `fir_design.from_response_f64_invalid`).
//!
//! # What the linear-phase filter does
//!
//! In exact arithmetic, for every such `n`, with exact cosines in `trig`, and with
//! `K[k] = Σ_{i=0}^{n-1} kernel[i]·e^(-j2πki/n)` the kernel's discrete Fourier transform (DFT):
//!
//! - **Without a window** (every `window[i] = 1`), `K[k] = (-1)^k·amplitude[k]` for `0 ≤ k ≤ n/2`
//!   (`fir_design.linearPhase_real_dft`): the filter has the target's magnitude at those
//!   frequencies, with a delay of `n/2` samples. The kernel is symmetric about `n/2`:
//!   `kernel[n-i] = kernel[i]` for `0 < i < n` (`fir_design.linearPhase_real_symm`).
//! - **With the Hann window**, for `0 ≤ k ≤ n/2`,
//!   `K[k] = (-1)^k·(amplitude[k]/2 + amplitude[k-1]/4 + amplitude[k+1]/4)`, where
//!   `amplitude[-1]` stands for `amplitude[1]` and `amplitude[n/2+1]` for `amplitude[n/2-1]`
//!   (`fir_design.linearPhase_real_dft_hann`): the window smooths the target.
//! - **The delay is `n/2` samples at every frequency** when the window is symmetric about `n/2` and
//!   `window[0] = 0`, as the Hann window is: the frequency response at `ω` radians per sample is
//!   `e^(-jωn/2)` times a real number (`fir_design.linearPhase_real_response`). A window of `n`
//!   entries symmetric about its middle, `(n-1)/2`, does not qualify: put one of `n - 1` entries in
//!   `window[1..]` and 0 in `window[0]`; for a Kaiser window, `kaiser::window_f64(beta, &mut
//!   window[1..])`. When `kernel[0]` is not 0 it has no partner at `i = n`, and between the
//!   frequencies `2πk/n` the delay need not be `n/2` (worked out outside Lean, not proved).
//!
//! # What the filter with a chosen phase does
//!
//! In exact arithmetic, for every such `n`, with exact cosines in `trig` and `K` as above, let
//! `H[k]` be `re[k] + j·im[k]` for `1 ≤ k < n/2`, `re[k]` at `k = 0` and `k = n/2`, the complex
//! conjugate of `H[n-k]` for `n/2 < k < n`, and repeat with period `n`:
//!
//! - **Without a window**, `K[k] = (-1)^k·H[k]` (`fir_design.fromResponse_real_dft`,
//!   `fir_design.fromResponse_real_dft_all`): the filter has the target's magnitude and phase at
//!   the frequencies `2πk/n`, with a further delay of `n/2` samples.
//! - **With the Hann window**, `K[k] = (-1)^k·(H[k]/2 + H[k-1]/4 + H[k+1]/4)`
//!   (`fir_design.fromResponse_real_dft_hann`).
//!
//! # Choosing the target
//!
//! For both designs (worked out outside Lean, not proved): without a window, the filter need not
//! follow the target between the frequencies `2πk/n`. Sampling the target at `n` points makes the
//! impulse response wrap around (time aliasing); a smooth target, or a larger `n`, keeps this
//! small, and the window does not remove it.
//!
//! For [`from_response_f64`] also (worked out outside Lean, not proved): to keep the time aliasing
//! small, the target's own delay must stay well inside `±n/2` samples. And only a real value can be
//! matched at `π`, so a target to be followed near `π` should be real there.
//!
//! # What is proved of the code
//!
//! Proved in Lean (`proofs/ConjureDSPLib/FirDesign/`), under the assumptions in `proofs/README.md`,
//! libm's `cos` modeled as an unknown function; each `_f64` theorem has an `_f32` counterpart:
//!
//! - The functions never fail, for any arguments (`fir_design.linear_phase_f64_ok`,
//!   `fir_design.from_response_f64_ok`, `fir_design.hann_periodic_f64_ok`), and compute exactly the
//!   operations above, each rounded, in that grouping (`fir_design.linear_phase_f64_eq`,
//!   `fir_design.from_response_f64_eq`, `fir_design.hann_periodic_f64_eq`).
//! - For valid sizes, when `im[k]` is `0.0` or `-0.0` for `1 ≤ k < n/2`, `from_response` gives the
//!   same taps as `linear_phase` with `amplitude = re` and the same window, except that a zero may
//!   have either sign and that a NaN is only known to stay a NaN
//!   (`fir_design.linear_phase_f64_eq_from_response`).
//! - Multiplying `t[i]`, when finite, by `inv_n` divides it by `n` with no rounding when the exact
//!   quotient `t[i]/n` is 0 or at least `2^-1022` in size (`2^-126` in `f32`)
//!   (`fir_design.mul_inv_n_f64_exact`).
//!
//! Not proved: any bound on the rounding error of a computed kernel, or that the computed Hann
//! window and `linear_phase`'s kernel are symmetric. For every power of two `n` from 2 to `2^20`,
//! the window's entries `i` and `n - i` were equal in `f32` and within `2·f64::EPSILON` in `f64`;
//! for a pseudo-random smooth target between 0 and 1 of each size, without a window and with the
//! Hann window, the kernel's were within half the type's `EPSILON` (measured, not proved).
//!
//! # Sources
//!
//! L. R. Rabiner, "Techniques for designing finite-duration impulse-response digital filters",
//! *IEEE Trans. Communication Technology* COM-19(2), 188–195, 1971, section A and Fig. 2 (the
//! linear-phase design) and "Frequency Sampling", eqs. (10) and (11) (the design from a complex
//! response;
//! <https://web.ece.ucsb.edu/Faculty/Rabiner/ece259/Reprints/029_fir%20design_trans_comm.pdf>);
//! L. R. Rabiner, B. Gold and C. A. McGonegal, "An approach to the approximation problem for
//! nonrecursive digital filters", *IEEE Trans. Audio and Electroacoustics* AU-18(2), 83–106, 1970
//! (frequency sampling;
//! <https://web.ece.ucsb.edu/Faculty/Rabiner/ece259/Reprints/020_nonrecursive%20design.pdf>);
//! J. O. Smith III, *Spectral Audio Signal Processing*, W3K Publishing, 2011, "The Window Method
//! for FIR Filter Design", "Frequency-Sampling FIR Filter Design", "Generalized Window Method" and
//! "Hann or Hanning or Raised Cosine" (<https://ccrma.stanford.edu/~jos/sasp/>); F. J. Harris, "On
//! the use of windows for harmonic analysis with the discrete Fourier transform", *Proc. IEEE*
//! 66(1), 51–83, 1978 (the periodic form of the window).
//!
//! Call these through the module, as `fir_design::linear_phase_f32`.

use crate::fft_real::{inverse_f32, inverse_f64};
use core::f64::consts::TAU;

/// Fills `window` with the periodic Hann window of length `n = window.len()`, in `f64`:
/// `window[i] = 0.5 - 0.5 * libm::cos((TAU * (i as f64)) / (n as f64))`
/// (`fir_design.hann_periodic_f64_eq`). An empty `window` is left alone.
pub fn hann_periodic_f64(window: &mut [f64]) {
    let n = window.len();
    let mut i = 0;
    while i < n {
        window[i] = 0.5 - 0.5 * libm::cos((TAU * (i as f64)) / (n as f64));
        i += 1;
    }
}

/// Designs a linear-phase FIR filter in `f64`: fills `kernel` with the `n = kernel.len()` taps of
/// the filter whose magnitude at the frequencies `2πk/n`, `0 <= k <= n/2`, follows `amplitude[k]`,
/// smoothed by `window`, and returns `true`. The exact steps and what the filter does, with the
/// condition on `window` for a delay of `n/2` samples at every frequency (symmetric about `n/2` and
/// `window[0] = 0`), are in the [module documentation](self) (`fir_design.linear_phase_f64_eq`).
///
/// `amplitude` has `n/2 + 1` elements, `window` and `spectrum` have `n`, `scratch` at least `n`,
/// and `trig` at least [`trig_len`](crate::fft_real::trig_len)`(n)`, filled by
/// [`init_trig_f64`](crate::fft_real::init_trig_f64) for `n` or for a larger size. Returns `false`
/// and leaves `kernel` unchanged when `n` is not `2^bits` with `1 <= bits <= 30` or a buffer has
/// the wrong length (`fir_design.linear_phase_f64_invalid`); `spectrum` may then have been
/// overwritten.
pub fn linear_phase_f64(
    amplitude: &[f64],
    window: &[f64],
    kernel: &mut [f64],
    spectrum: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
) -> bool {
    let n = kernel.len();
    let half = n / 2;
    if n < 2 || amplitude.len() != half + 1 || window.len() != n || spectrum.len() != n {
        return false;
    }
    let mut k = 0;
    while k < n {
        spectrum[k] = if k <= half { amplitude[k] } else { 0.0 };
        k += 1;
    }
    kernel_from_spectrum_f64(spectrum, window, kernel, scratch, trig)
}

/// Designs an FIR filter in `f64` from a complex frequency response: fills `kernel` with the
/// `n = kernel.len()` taps of the filter whose response at the frequencies `2πk/n`,
/// `0 <= k <= n/2`, follows `re[k] + j·im[k]`, delayed by a further `n/2` samples and smoothed by
/// `window`, and returns `true`. `im[0]` and `im[n/2]` are not used. The exact steps and what the
/// filter does are in the [module documentation](self) (`fir_design.from_response_f64_eq`).
///
/// `re` and `im` have `n/2 + 1` elements, `window` and `spectrum` have `n`, `scratch` at least `n`,
/// and `trig` at least [`trig_len`](crate::fft_real::trig_len)`(n)`, filled by
/// [`init_trig_f64`](crate::fft_real::init_trig_f64) for `n` or for a larger size. Returns `false`
/// and leaves `kernel` unchanged when `n` is not `2^bits` with `1 <= bits <= 30` or a buffer has
/// the wrong length (`fir_design.from_response_f64_invalid`); `spectrum` may then have been
/// overwritten.
pub fn from_response_f64(
    re: &[f64],
    im: &[f64],
    window: &[f64],
    kernel: &mut [f64],
    spectrum: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
) -> bool {
    let n = kernel.len();
    let half = n / 2;
    if n < 2
        || re.len() != half + 1
        || im.len() != half + 1
        || window.len() != n
        || spectrum.len() != n
    {
        return false;
    }
    let mut k = 0;
    while k < n {
        spectrum[k] = if k <= half { re[k] } else { -im[k - half] };
        k += 1;
    }
    kernel_from_spectrum_f64(spectrum, window, kernel, scratch, trig)
}

/// Steps 2 to 4 of the design, from the target in the FFT's layout: `kernel` gets the inverse FFT
/// of `spectrum`, its halves swapped, divided by `n` and multiplied by `window`. `window` and
/// `kernel` have the same length. Returns `false`, writing nothing, when the inverse FFT does.
fn kernel_from_spectrum_f64(
    spectrum: &[f64],
    window: &[f64],
    kernel: &mut [f64],
    scratch: &mut [f64],
    trig: &[f64],
) -> bool {
    if !inverse_f64(spectrum, kernel, scratch, trig) {
        return false;
    }
    swap_halves_f64(kernel);
    let n = kernel.len();
    let inv_n = 1.0 / (n as f64);
    let mut i = 0;
    while i < n {
        kernel[i] = (kernel[i] * inv_n) * window[i];
        i += 1;
    }
    true
}

/// Swaps `t[i]` and `t[i + half]` for `i < half`, `half` being half the length (rounded down).
fn swap_halves_f64(t: &mut [f64]) {
    let half = t.len() / 2;
    let mut i = 0;
    while i < half {
        let low = t[i];
        let high = t[i + half];
        t[i] = high;
        t[i + half] = low;
        i += 1;
    }
}

/// Fills `window` with the periodic Hann window of length `n = window.len()`, in `f32`:
/// `window[i] = (0.5 - 0.5 * libm::cos((TAU * (i as f64)) / (n as f64))) as f32`, computed in
/// `f64`, then rounded (`fir_design.hann_periodic_f32_eq`). An empty `window` is left alone.
pub fn hann_periodic_f32(window: &mut [f32]) {
    let n = window.len();
    let mut i = 0;
    while i < n {
        window[i] = (0.5 - 0.5 * libm::cos((TAU * (i as f64)) / (n as f64))) as f32;
        i += 1;
    }
}

/// Designs a linear-phase FIR filter in `f32`: fills `kernel` with the `n = kernel.len()` taps of
/// the filter whose magnitude at the frequencies `2πk/n`, `0 <= k <= n/2`, follows `amplitude[k]`,
/// smoothed by `window`, and returns `true`. The exact steps and what the filter does, with the
/// condition on `window` for a delay of `n/2` samples at every frequency (symmetric about `n/2` and
/// `window[0] = 0`), are in the [module documentation](self) (`fir_design.linear_phase_f32_eq`).
///
/// `amplitude` has `n/2 + 1` elements, `window` and `spectrum` have `n`, `scratch` at least `n`,
/// and `trig` at least [`trig_len`](crate::fft_real::trig_len)`(n)`, filled by
/// [`init_trig_f32`](crate::fft_real::init_trig_f32) for `n` or for a larger size. Returns `false`
/// and leaves `kernel` unchanged when `n` is not `2^bits` with `1 <= bits <= 30` or a buffer has
/// the wrong length (`fir_design.linear_phase_f32_invalid`); `spectrum` may then have been
/// overwritten.
pub fn linear_phase_f32(
    amplitude: &[f32],
    window: &[f32],
    kernel: &mut [f32],
    spectrum: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
) -> bool {
    let n = kernel.len();
    let half = n / 2;
    if n < 2 || amplitude.len() != half + 1 || window.len() != n || spectrum.len() != n {
        return false;
    }
    let mut k = 0;
    while k < n {
        spectrum[k] = if k <= half { amplitude[k] } else { 0.0 };
        k += 1;
    }
    kernel_from_spectrum_f32(spectrum, window, kernel, scratch, trig)
}

/// Designs an FIR filter in `f32` from a complex frequency response: fills `kernel` with the
/// `n = kernel.len()` taps of the filter whose response at the frequencies `2πk/n`,
/// `0 <= k <= n/2`, follows `re[k] + j·im[k]`, delayed by a further `n/2` samples and smoothed by
/// `window`, and returns `true`. `im[0]` and `im[n/2]` are not used. The exact steps and what the
/// filter does are in the [module documentation](self) (`fir_design.from_response_f32_eq`).
///
/// `re` and `im` have `n/2 + 1` elements, `window` and `spectrum` have `n`, `scratch` at least `n`,
/// and `trig` at least [`trig_len`](crate::fft_real::trig_len)`(n)`, filled by
/// [`init_trig_f32`](crate::fft_real::init_trig_f32) for `n` or for a larger size. Returns `false`
/// and leaves `kernel` unchanged when `n` is not `2^bits` with `1 <= bits <= 30` or a buffer has
/// the wrong length (`fir_design.from_response_f32_invalid`); `spectrum` may then have been
/// overwritten.
pub fn from_response_f32(
    re: &[f32],
    im: &[f32],
    window: &[f32],
    kernel: &mut [f32],
    spectrum: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
) -> bool {
    let n = kernel.len();
    let half = n / 2;
    if n < 2
        || re.len() != half + 1
        || im.len() != half + 1
        || window.len() != n
        || spectrum.len() != n
    {
        return false;
    }
    let mut k = 0;
    while k < n {
        spectrum[k] = if k <= half { re[k] } else { -im[k - half] };
        k += 1;
    }
    kernel_from_spectrum_f32(spectrum, window, kernel, scratch, trig)
}

/// Steps 2 to 4 of the design, from the target in the FFT's layout: `kernel` gets the inverse FFT
/// of `spectrum`, its halves swapped, divided by `n` and multiplied by `window`. `window` and
/// `kernel` have the same length. Returns `false`, writing nothing, when the inverse FFT does.
fn kernel_from_spectrum_f32(
    spectrum: &[f32],
    window: &[f32],
    kernel: &mut [f32],
    scratch: &mut [f32],
    trig: &[f32],
) -> bool {
    if !inverse_f32(spectrum, kernel, scratch, trig) {
        return false;
    }
    swap_halves_f32(kernel);
    let n = kernel.len();
    let inv_n = (1.0 / (n as f64)) as f32;
    let mut i = 0;
    while i < n {
        kernel[i] = (kernel[i] * inv_n) * window[i];
        i += 1;
    }
    true
}

/// Swaps `t[i]` and `t[i + half]` for `i < half`, `half` being half the length (rounded down).
fn swap_halves_f32(t: &mut [f32]) {
    let half = t.len() / 2;
    let mut i = 0;
    while i < half {
        let low = t[i];
        let high = t[i + half];
        t[i] = high;
        t[i + half] = low;
        i += 1;
    }
}
