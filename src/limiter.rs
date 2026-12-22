//! A look-ahead peak limiter: it turns the signal down before a peak arrives, so that no output is
//! above the threshold.
//!
//! **Source.** P. Hämäläinen, "Smoothing of the Control Signal without Clipped Output in Digital
//! Peak Limiters", *Proc. 5th Int. Conference on Digital Audio Effects (DAFx-02)*, Hamburg,
//! 26–28 September 2002, pp. 195–198,
//! <https://dafx.de/paper-archive/2002/DAFX02_Hamalainen_smoothing_peak_limiters.pdf>. The
//! equation numbers below are the paper's. It credits the look-ahead itself to G. W. McNally,
//! "Dynamic Range Control of Digital Audio Signals", *Journal of the Audio Engineering Society*,
//! vol. 32, no. 5, pp. 316–327, May 1984.
//!
//! **The equations.** With the look-ahead `N` samples, the threshold `T`, the coefficient `a` and
//! `β = (1 - a)^(N + 1)` (eq. 13), for each sample `x(n)`:
//!
//! ```text
//! c(n)    = max(|x(n)|, (|x(n)| - β·e(n-1))/(1 - β))    the clipping control   (eq. 14)
//! xmax(n) = max(c(n-N), …, c(n))                        the max filter
//! e(n)    = a·xmax(n) + (1 - a)·e(n-1)                  the level              (eq. 7)
//! g(n)    = min(1, T/e(n))                              the gain               (eq. 3)
//! y(n)    = x(n-N)·g(n)                                 the output
//! ```
//!
//! The code divides by the larger of `e(n)` and `|x(n-N)|`, and limits the product to `-T … T`. In
//! exact arithmetic, for `0 < a <= 1` and `0 <= a_release <= a`, that changes nothing
//! (`limiter.out_real_eq_paper`): it is there for rounding and for settings that change.
//!
//! Three cases are outside the equations. In the detector, the size of an infinite or NaN sample
//! counts as 0. Where the quotient in `c(n)` is infinite or NaN, `c(n) = |x(n)|`. Where the sum in
//! `e(n)` is infinite or NaN, `e(n)` is the larger of `xmax(n)` and `e(n-1)`.
//!
//! The max filter holds a peak long enough for the level to reach it by the time the peak comes out
//! of the delay, and the clipping control raises the target just enough for the smoothed level to
//! get all the way there.
//!
//! **Release.** `a_release` replaces `a` in the level's equation while the level falls
//! (`xmax(n) < e(n-1)`). With `a_release = a` this is the paper's limiter; a smaller value lets the
//! gain come back more slowly (this option is not in the paper).
//!
//! **Latency:** the output is `N` samples behind the input.
//!
//! **Storage.** The caller owns two buffers, for the audio and for `c`; `N` is the smaller of their
//! lengths less 1 (extra elements are not used). An empty buffer means `N = 0`, with nothing
//! stored. Before the first sample, fill both with zeros and use `StateF64::default()`; then pass
//! the same state and buffers every time. Each channel needs its own. Compute `beta` for the
//! `N` in use.
//!
//! ```
//! use conjure_dsp_lib::limiter;
//!
//! const N: usize = 64; // look-ahead, and latency, in samples
//! let a = limiter::coeff_f32(N, 1.01);
//! let params = limiter::ParamsF32 {
//!     threshold: 0.5,
//!     a,
//!     a_release: a / 50.0,
//!     beta: limiter::beta_f32(a, N),
//! };
//! let mut state = limiter::StateF32::default();
//! let (mut audio_buf, mut c_buf) = ([0.0_f32; N + 1], [0.0_f32; N + 1]);
//!
//! let mut block = [0.0_f32; 256]; // your audio
//! limiter::process_f32(&params, &mut state, &mut audio_buf, &mut c_buf, &mut block);
//! ```
//!
//! **Choosing `a`.** [`coeff_f64`] gives the `a` for the largest `c(n)/|x(n)|` you accept, the
//! overshoot `α = 1/(1 - β)` (eqs. 15 and 16). A smaller overshoot gives a larger `a`: a faster
//! level, and less turning down beyond what the peak needs.
//!
//! # The guarantee
//!
//! **No computed output is above the threshold `T` in size**, exactly, for a finite `T >= 0` and
//! samples that are not NaN, in the audio buffer and the input (`limiter.process_f64_no_clipping`).
//! An infinite sample comes out as `T` or `-T` (`limiter.limitOut_f64_inf_sample`). The other
//! settings, the level, the position, `c_buf` and the buffers' lengths can be anything, so every
//! setting may change at any sample. Next to NaN samples, the same holds for each output that comes
//! from a sample that is not NaN (`limiter.process_f64_no_clipping_each`, for buffers that are not
//! empty).
//!
//! **The level is there in time.** With settings that belong together and stay the same, the smooth
//! level sets the gain, and the sample's own size matters only for rounding: when the sample `x`
//! comes out, `|x| <= (e + 6·(N + 1)·η)·(1 + 20·(N + 1)·u)`, `u = 2^-53` and `η = 2^-1075` (`2^-24`
//! and `2^-150` in `f32`) (`limiter.process_f64_level_ge`; for a run in several blocks, with
//! `limiter.process_f64_append`), when
//!
//! - neither buffer is empty, and `N + 1 <= 2^16`;
//! - `a` and `a_release` are finite, `0 < a <= 1` and `0 <= a_release <= a`;
//! - `beta` is what `beta_f64(a, N)` returns, and at most 1/2: check it, since an overshoot of 2,
//!   or just below 2 for a long look-ahead, can give slightly more;
//! - the level starts finite and at least 0, and both buffers start as zeros;
//! - every input sample is finite and at most a quarter of `f64::MAX` in size.
//!
//! Where the level is late, after a change of `a`, `beta` or `N`, the output is held at `T` sample
//! by sample, without the smoothing.
//!
//! **A NaN or infinite sample** counts as silence to the detector: it leaves the level, the
//! position and `c_buf` that a sample of 0 leaves (`limiter.stepMem_f64_not_finite`). A NaN sample
//! comes out as NaN `N` samples later (`limiter.limitOut_f64_nan`). **The state stays finite**:
//! from a finite level and finite values in `c_buf`, any samples and any settings leave them finite
//! (`limiter.process_f64_state_finite`).
//!
//! # Also proved
//!
//! In Lean (`proofs/ConjureDSPLib/Limiter/`), under the assumptions in `proofs/README.md`:
//!
//! - **Never panics**, for any arguments (`limiter.step_f64_ok`, `limiter.process_f64_ok`,
//!   `limiter.coeff_f64_eq`, `limiter.beta_f64_eq`), and computes exactly the stated operations
//!   (`limiter.step_f64_spec`, `limiter.process_f64_spec`).
//! - **Latency.** With at least one element in each buffer, each output is made from the sample
//!   `N` samples earlier (`limiter.process_f64_history`). With `threshold = +∞` it is
//!   that sample exactly, for every input (a NaN is only known to stay NaN)
//!   (`limiter.process_f64_inf_threshold`).
//! - **Splitting a block changes nothing** (`limiter.process_f64_append`).
//! - **A finite sample never comes out larger than it went in, or with the other sign**, for a
//!   finite `T >= 0` (`limiter.limitOut_f64_abs_le`). The level stays at least 0, for coefficients
//!   between 0 and 1 and a finite `xmax >= 0` and level (`limiter.levelStep_f64_nonneg`).
//! - **In exact arithmetic** no output is above `T >= 0` in size, for any coefficients
//!   (`limiter.out_real_abs_le`), and the paper's level reaches every sample in time
//!   (`limiter.abs_le_level_real`).
//! - **The overshoot, in exact arithmetic**, for `0 <= a_release <= a <= 1` and `0 <= β < 1`:
//!   `c(n) <= |x(n)|/(1 - β)` (`limiter.clip_real_le`), reached at the first sample
//!   (`limiter.clip_real_first`), and for inputs at most `M` in size the level is at most
//!   `M/(1 - β)` (`limiter.level_real_le`).
//!
//! Call these through the module, as `limiter::process_f64`.

use crate::compressor::{finite_or_f32, finite_or_f64};

/// The limiter's settings, in `f64`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ParamsF64 {
    /// The largest output size, at least 0; `+∞` turns the limiter into a pure delay.
    pub threshold: f64,
    /// The detector's coefficient `a`, usually from [`coeff_f64`].
    pub a: f64,
    /// The detector's coefficient while its level falls: `a` for the paper's limiter, or a smaller
    /// one (at least 0) for a slower release.
    pub a_release: f64,
    /// `(1 - a)^(N + 1)` for the look-ahead `N` in use, from [`beta_f64`].
    pub beta: f64,
}

/// The state of one limiter channel besides its two buffers, in `f64`. `StateF64::default()` is
/// the start: level 0, position 0.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct StateF64 {
    /// The detector's level `e` after the last sample.
    pub e: f64,
    /// Where the next sample goes in both buffers.
    pub position: usize,
}

/// The coefficient `a` for the look-ahead `N` = `lookahead` and the largest overshoot
/// `α` = `overshoot`: `a = 1 - ((α - 1)/α)^(1/(N + 1))` (eq. 16), computed as
/// `1.0 - pow((overshoot - 1.0)/overshoot, 1.0/(lookahead + 1.0))` with `lookahead` converted to
/// `f64` (`limiter.coeff_f64_eq`).
///
/// For `overshoot > 1`. In exact arithmetic `0 < a < 1`, and `1/(1 - β)` with
/// `β = (1 - a)^(N + 1)` is `α` (`limiter.coeff_real_overshoot`). The accuracy of libm's `pow` is
/// not proved. Ask for less than 2 and check that `beta` is at most 1/2: that is where the level is
/// proved to come in time.
pub fn coeff_f64(lookahead: usize, overshoot: f64) -> f64 {
    1.0 - libm::pow(
        (overshoot - 1.0) / overshoot,
        1.0 / (lookahead as f64 + 1.0),
    )
}

/// `β = (1 - a)^(N + 1)` (eq. 13) for the look-ahead `N` = `lookahead`: `1.0 - a`, multiplied by
/// `1.0 - a` another `N` times (`limiter.beta_f64_eq`).
///
/// For a finite `a` with `0 <= a <= 1` the result is between 0 and 1, and not below the exact power
/// by more than `(3N + 2)·2^-53 + N·2^-1075` (`limiter.betaPow_f64_ge`). For `a = 1` it is 0
/// (`limiter.beta_f64_one`): then `c` is `|x|` itself for a finite `x` and a finite level at least
/// 0 (`limiter.clipControl_f64_zero`). It takes `N` multiplications, so compute it when the
/// settings change, not for every sample.
pub fn beta_f64(a: f64, lookahead: usize) -> f64 {
    let m = 1.0 - a;
    let mut beta = m;
    let mut i = 0;
    while i < lookahead {
        beta *= m;
        i += 1;
    }
    beta
}

/// The clipping control: the detector input `c` for a sample of size `ax`, from the level `e`
/// before it. A quotient that is infinite or NaN is not used.
#[inline]
fn clip_control_f64(ax: f64, e: f64, beta: f64) -> f64 {
    let c = finite_or_f64((ax - beta * e) / (1.0 - beta), ax);
    if c > ax {
        c
    } else {
        ax
    }
}

/// The max filter: the largest of `buf[0]`, …, `buf[len - 1]`, for `1 <= len <= buf.len()`.
#[inline]
fn window_max_f64(buf: &[f64], len: usize) -> f64 {
    let mut m = buf[0];
    let mut i = 1;
    while i < len {
        if buf[i] > m {
            m = buf[i];
        }
        i += 1;
    }
    m
}

/// The detector: the new level from the max filter's output `xmax` and the level `e` before it, or
/// the larger of the two where that is infinite or NaN.
#[inline]
fn level_f64(p: &ParamsF64, xmax: f64, e: f64) -> f64 {
    let (k, larger) = if xmax < e {
        (p.a_release, e)
    } else {
        (p.a, xmax)
    };
    finite_or_f64(k * xmax + (1.0 - k) * e, larger)
}

/// The output for the sample `x` and the level `e`: with `l` the larger of `e` and the size of `x`,
/// `x * (threshold / l)` if `l` is above the threshold, and `x` elsewhere. An infinite `x` gives
/// the threshold with the sign of `x`.
#[inline]
fn limit_f64(threshold: f64, e: f64, x: f64) -> f64 {
    let ax = if x < 0.0 { -x } else { x };
    let l = if e > ax { e } else { ax };
    if l > threshold {
        // For an infinite `x` the product is NaN: `x` itself is then limited.
        let y = finite_or_f64(x * (threshold / l), x);
        // The two roundings can take `y` just past the threshold.
        if y > threshold {
            threshold
        } else if y < -threshold {
            -threshold
        } else {
            y
        }
    } else {
        x
    }
}

/// One sample, in `f64`: takes the input `x` and returns the output for the input from `N`
/// samples earlier. Changes the state and both buffers. See the module documentation.
///
/// With `L = min(audio_buf.len(), c_buf.len()) >= 1` and `w = position mod L`, it computes `c`,
/// writes `x` at `audio_buf[w]` and `c` at `c_buf[w]`, moves `position` on to `(w + 1) mod L`,
/// updates the level from the largest of `c_buf[0]`, …, `c_buf[L - 1]`, and takes the delayed
/// sample `v = audio_buf[(w + 1) mod L]`. With `L = 0` it writes nothing and takes `v = x`. With
/// `l` the larger of the level and `|v|`, it returns `v * (threshold / l)` (`v` where that is
/// infinite or NaN), limited to `-threshold … threshold`, if `l > threshold`, and `v` otherwise
/// (`limiter.step_f64_spec`). The maximum looks at all `L` elements for every sample.
///
/// In `c`, the size of an infinite or NaN `x` counts as 0, and an infinite or NaN quotient is
/// replaced by that size; an infinite or NaN level is replaced by the larger of the maximum and the
/// level before it.
pub fn step_f64(
    p: &ParamsF64,
    state: &mut StateF64,
    audio_buf: &mut [f64],
    c_buf: &mut [f64],
    x: f64,
) -> f64 {
    let ax = finite_or_f64(if x < 0.0 { -x } else { x }, 0.0);
    let c = clip_control_f64(ax, state.e, p.beta);
    let len = if audio_buf.len() < c_buf.len() {
        audio_buf.len()
    } else {
        c_buf.len()
    };
    if len == 0 {
        // No storage: a look-ahead of 0.
        state.e = level_f64(p, c, state.e);
        return limit_f64(p.threshold, state.e, x);
    }
    let w = state.position % len;
    audio_buf[w] = x;
    c_buf[w] = c;
    // The next index holds the oldest sample, `len - 1` samples back.
    let next = if w + 1 == len { 0 } else { w + 1 };
    state.position = next;
    state.e = level_f64(p, window_max_f64(c_buf, len), state.e);
    limit_f64(p.threshold, state.e, audio_buf[next])
}

/// Limits `audio` in place, in `f64`: [`step_f64`] on each sample in order
/// (`limiter.process_f64_spec`). The output is `N` samples behind the input. See the module
/// documentation for the storage, the settings and the guarantee.
pub fn process_f64(
    p: &ParamsF64,
    state: &mut StateF64,
    audio_buf: &mut [f64],
    c_buf: &mut [f64],
    audio: &mut [f64],
) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < audio.len() {
        audio[i] = step_f64(p, state, audio_buf, c_buf, audio[i]);
        i += 1;
    }
}

/// The limiter's settings, in `f32`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ParamsF32 {
    /// The largest output size, at least 0; `+∞` turns the limiter into a pure delay.
    pub threshold: f32,
    /// The detector's coefficient `a`, usually from [`coeff_f32`].
    pub a: f32,
    /// The detector's coefficient while its level falls: `a` for the paper's limiter, or a smaller
    /// one (at least 0) for a slower release.
    pub a_release: f32,
    /// `(1 - a)^(N + 1)` for the look-ahead `N` in use, from [`beta_f32`].
    pub beta: f32,
}

/// The state of one limiter channel besides its two buffers, in `f32`. `StateF32::default()` is
/// the start: level 0, position 0.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct StateF32 {
    /// The detector's level `e` after the last sample.
    pub e: f32,
    /// Where the next sample goes in both buffers.
    pub position: usize,
}

/// The coefficient `a` for the look-ahead `N` = `lookahead` and the largest overshoot
/// `α` = `overshoot`: `a = 1 - ((α - 1)/α)^(1/(N + 1))` (eq. 16), computed as
/// `1.0 - pow((overshoot - 1.0)/overshoot, 1.0/(lookahead + 1.0))` with `lookahead` converted to
/// `f32` (`limiter.coeff_f32_eq`).
///
/// For `overshoot > 1`. In exact arithmetic `0 < a < 1`, and `1/(1 - β)` with
/// `β = (1 - a)^(N + 1)` is `α` (`limiter.coeff_real_overshoot`). The accuracy of libm's `pow` is
/// not proved. Ask for less than 2 and check that `beta` is at most 1/2: that is where the level is
/// proved to come in time.
pub fn coeff_f32(lookahead: usize, overshoot: f32) -> f32 {
    1.0 - libm::powf(
        (overshoot - 1.0) / overshoot,
        1.0 / (lookahead as f32 + 1.0),
    )
}

/// `β = (1 - a)^(N + 1)` (eq. 13) for the look-ahead `N` = `lookahead`: `1.0 - a`, multiplied by
/// `1.0 - a` another `N` times (`limiter.beta_f32_eq`).
///
/// For a finite `a` with `0 <= a <= 1` the result is between 0 and 1, and not below the exact power
/// by more than `(3N + 2)·2^-24 + N·2^-150` (`limiter.betaPow_f32_ge`). For `a = 1` it is 0
/// (`limiter.beta_f32_one`): then `c` is `|x|` itself for a finite `x` and a finite level at least
/// 0 (`limiter.clipControl_f32_zero`). It takes `N` multiplications, so compute it when the
/// settings change, not for every sample.
pub fn beta_f32(a: f32, lookahead: usize) -> f32 {
    let m = 1.0 - a;
    let mut beta = m;
    let mut i = 0;
    while i < lookahead {
        beta *= m;
        i += 1;
    }
    beta
}

/// The clipping control: the detector input `c` for a sample of size `ax`, from the level `e`
/// before it. A quotient that is infinite or NaN is not used.
#[inline]
fn clip_control_f32(ax: f32, e: f32, beta: f32) -> f32 {
    let c = finite_or_f32((ax - beta * e) / (1.0 - beta), ax);
    if c > ax {
        c
    } else {
        ax
    }
}

/// The max filter: the largest of `buf[0]`, …, `buf[len - 1]`, for `1 <= len <= buf.len()`.
#[inline]
fn window_max_f32(buf: &[f32], len: usize) -> f32 {
    let mut m = buf[0];
    let mut i = 1;
    while i < len {
        if buf[i] > m {
            m = buf[i];
        }
        i += 1;
    }
    m
}

/// The detector: the new level from the max filter's output `xmax` and the level `e` before it, or
/// the larger of the two where that is infinite or NaN.
#[inline]
fn level_f32(p: &ParamsF32, xmax: f32, e: f32) -> f32 {
    let (k, larger) = if xmax < e {
        (p.a_release, e)
    } else {
        (p.a, xmax)
    };
    finite_or_f32(k * xmax + (1.0 - k) * e, larger)
}

/// The output for the sample `x` and the level `e`: with `l` the larger of `e` and the size of `x`,
/// `x * (threshold / l)` if `l` is above the threshold, and `x` elsewhere. An infinite `x` gives
/// the threshold with the sign of `x`.
#[inline]
fn limit_f32(threshold: f32, e: f32, x: f32) -> f32 {
    let ax = if x < 0.0 { -x } else { x };
    let l = if e > ax { e } else { ax };
    if l > threshold {
        // For an infinite `x` the product is NaN: `x` itself is then limited.
        let y = finite_or_f32(x * (threshold / l), x);
        // The two roundings can take `y` just past the threshold.
        if y > threshold {
            threshold
        } else if y < -threshold {
            -threshold
        } else {
            y
        }
    } else {
        x
    }
}

/// One sample, in `f32`: takes the input `x` and returns the output for the input from `N`
/// samples earlier. Changes the state and both buffers. See the module documentation.
///
/// With `L = min(audio_buf.len(), c_buf.len()) >= 1` and `w = position mod L`, it computes `c`,
/// writes `x` at `audio_buf[w]` and `c` at `c_buf[w]`, moves `position` on to `(w + 1) mod L`,
/// updates the level from the largest of `c_buf[0]`, …, `c_buf[L - 1]`, and takes the delayed
/// sample `v = audio_buf[(w + 1) mod L]`. With `L = 0` it writes nothing and takes `v = x`. With
/// `l` the larger of the level and `|v|`, it returns `v * (threshold / l)` (`v` where that is
/// infinite or NaN), limited to `-threshold … threshold`, if `l > threshold`, and `v` otherwise
/// (`limiter.step_f32_spec`). The maximum looks at all `L` elements for every sample.
///
/// In `c`, the size of an infinite or NaN `x` counts as 0, and an infinite or NaN quotient is
/// replaced by that size; an infinite or NaN level is replaced by the larger of the maximum and the
/// level before it.
pub fn step_f32(
    p: &ParamsF32,
    state: &mut StateF32,
    audio_buf: &mut [f32],
    c_buf: &mut [f32],
    x: f32,
) -> f32 {
    let ax = finite_or_f32(if x < 0.0 { -x } else { x }, 0.0);
    let c = clip_control_f32(ax, state.e, p.beta);
    let len = if audio_buf.len() < c_buf.len() {
        audio_buf.len()
    } else {
        c_buf.len()
    };
    if len == 0 {
        // No storage: a look-ahead of 0.
        state.e = level_f32(p, c, state.e);
        return limit_f32(p.threshold, state.e, x);
    }
    let w = state.position % len;
    audio_buf[w] = x;
    c_buf[w] = c;
    // The next index holds the oldest sample, `len - 1` samples back.
    let next = if w + 1 == len { 0 } else { w + 1 };
    state.position = next;
    state.e = level_f32(p, window_max_f32(c_buf, len), state.e);
    limit_f32(p.threshold, state.e, audio_buf[next])
}

/// Limits `audio` in place, in `f32`: [`step_f32`] on each sample in order
/// (`limiter.process_f32_spec`). The output is `N` samples behind the input. See the module
/// documentation for the storage, the settings and the guarantee.
pub fn process_f32(
    p: &ParamsF32,
    state: &mut StateF32,
    audio_buf: &mut [f32],
    c_buf: &mut [f32],
    audio: &mut [f32],
) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < audio.len() {
        audio[i] = step_f32(p, state, audio_buf, c_buf, audio[i]);
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::noise;

    /// The same tests for both precisions. `$u` is the unit roundoff.
    macro_rules! limiter_tests {
        ($name:ident, $t:ident, $params:ident, $state:ident, $coeff:ident, $beta:ident,
            $limit:ident, $step:ident, $process:ident, $fill:ident, $u:expr) => {
            mod $name {
                use super::*;

                /// The longest look-ahead tested, plus 1, and the length of the test signals.
                const MAX_L: usize = 65;
                const LEN: usize = 4096;
                const SIGNALS: usize = 6;

                /// Settings from a look-ahead and an overshoot, with the release at `release`
                /// times `a`.
                fn settings(threshold: $t, n: usize, overshoot: $t, release: $t) -> $params {
                    let a = $coeff(n, overshoot);
                    $params {
                        threshold,
                        a,
                        a_release: a * release,
                        beta: $beta(a, n),
                    }
                }

                /// Runs `audio` from the start state and zeroed buffers with look-ahead `n`.
                fn run(p: &$params, n: usize, audio: &mut [$t]) -> $state {
                    let mut state = $state::default();
                    let (mut audio_buf, mut c_buf) = ([0.0; MAX_L], [0.0; MAX_L]);
                    $process(
                        p,
                        &mut state,
                        &mut audio_buf[..n + 1],
                        &mut c_buf[..n + 1],
                        audio,
                    );
                    state
                }

                /// Test signal `which`: a sine whose level jumps, noise, noise held for 20 samples,
                /// single spikes, peaks 1 to 5 samples long, and steps between two levels.
                fn signal(which: usize) -> [$t; LEN] {
                    let mut rng = noise::LcgState::new(which as u32 + 1);
                    let mut x: [$t; LEN] = [0.0; LEN];
                    noise::$fill(&mut rng, 2.0, &mut x);
                    let r = x;
                    for i in 0..LEN {
                        x[i] = match which {
                            0 => {
                                let level = [0.1, 2.0, 0.6, 8.0][(i / 300) % 4];
                                (level * libm::sin(0.05 * i as f64)) as $t
                            }
                            1 => r[i],
                            2 => r[i / 20],
                            3 => {
                                if i % 97 == 50 {
                                    4.0 * r[i]
                                } else {
                                    0.01 * r[i]
                                }
                            }
                            4 => {
                                if i % 41 <= (i / 41) % 5 {
                                    2.0 * r[i / 41]
                                } else {
                                    0.0
                                }
                            }
                            _ => {
                                if (i / 150) % 2 == 0 {
                                    0.25
                                } else {
                                    -3.0
                                }
                            }
                        };
                    }
                    x
                }

                /// Runs `audio` one sample at a time and returns the largest output size, and the
                /// largest quotient of a delayed sample's size by the level when it comes out,
                /// for the samples above the threshold.
                fn largest(p: &$params, n: usize, audio: &[$t]) -> (f64, f64) {
                    let mut state = $state::default();
                    let (mut audio_buf, mut c_buf) = ([0.0; MAX_L], [0.0; MAX_L]);
                    let (mut top, mut quotient) = (0.0f64, 0.0f64);
                    for i in 0..audio.len() {
                        let y = $step(
                            p,
                            &mut state,
                            &mut audio_buf[..n + 1],
                            &mut c_buf[..n + 1],
                            audio[i],
                        );
                        assert!(y.is_finite() && state.e.is_finite());
                        top = top.max((y as f64).abs());
                        if i >= n && audio[i - n].abs() > p.threshold {
                            quotient = quotient.max((audio[i - n] as f64).abs() / state.e as f64);
                        }
                    }
                    (top, quotient)
                }

                #[test]
                fn no_output_above_the_threshold() {
                    // The threshold is reached and never passed, and the level has reached every
                    // sample in time, up to the proved factor 1 + 20·(N + 1)·u (computed in f64).
                    // Without the clipping control (beta = 0) the level would come too late.
                    for n in [0, 1, 5, 20, 64] {
                        let limit = 1.0 + 20.0 * (n as f64 + 1.0) * $u;
                        for overshoot in [1.01, 1.5, 2.0] {
                            for release in [1.0, 0.1, 0.0] {
                                for threshold in [1.0, 0.3, 0.7123] {
                                    let mut p = settings(threshold, n, overshoot, release);
                                    // For an overshoot of 2 the computed beta can be just above
                                    // 1/2.
                                    if p.beta > 0.5 {
                                        p.a += 4.0 * $t::EPSILON;
                                        p.a_release = p.a * release;
                                        p.beta = $beta(p.a, n);
                                    }
                                    assert!(p.beta <= 0.5);
                                    let t = threshold as f64;
                                    for which in 0..SIGNALS {
                                        let x = signal(which);
                                        let (top, quotient) = largest(&p, n, &x);
                                        assert!(top <= t && top > 0.5 * t, "{top} {t}");
                                        assert!(quotient <= limit, "{n} {which} {quotient}");
                                    }
                                    let late = $params { beta: 0.0, ..p };
                                    let (top, quotient) = largest(&late, n, &signal(3));
                                    assert!(top <= t);
                                    assert!(n == 0 || overshoot < 1.5 || quotient > 1.1);
                                }
                            }
                        }
                    }
                }

                #[test]
                fn no_output_above_the_threshold_from_any_state() {
                    // Random settings changed every few samples without a reset, also ones that do
                    // not belong together, buffers cut short, and a start from random memory.
                    let mut rng = noise::LcgState::new(99);
                    let mut limited = 0;
                    for round in 0..300 {
                        let mut r = [0.0; 200];
                        noise::$fill(&mut rng, 3.0, &mut r);
                        let mut state = $state {
                            e: r[0],
                            position: round,
                        };
                        let mut audio_buf: [$t; 21] = core::array::from_fn(|i| r[i]);
                        let mut c_buf: [$t; 21] = core::array::from_fn(|i| r[30 + i].abs());
                        let mut p = settings(1.0, 20, 1.01, 1.0);
                        let mut len = 21;
                        for i in 0..200 {
                            if i % 9 == 0 {
                                let v = |k: usize| r[(i + k) % 200].abs() / 3.0;
                                p = $params {
                                    threshold: 0.01 + v(1),
                                    a: v(2),
                                    a_release: v(3),
                                    beta: v(4),
                                };
                                len = (21.0 * v(5)) as usize;
                            }
                            let y = $step(
                                &p,
                                &mut state,
                                &mut audio_buf[..len],
                                &mut c_buf[..len],
                                r[i],
                            );
                            assert!(y.is_finite() && state.e.is_finite());
                            assert!(y.abs() <= p.threshold, "{y} {}", p.threshold);
                            limited += (y.abs() > 0.999 * p.threshold) as usize;
                        }
                    }
                    assert!(limited > 1_000);
                }

                #[test]
                fn matches_the_equations_written_out() {
                    // The paper's equations with the whole history of c kept, and the max filter
                    // taken over the last N + 1 values: every output and level is the same.
                    for n in [0, 1, 7, 20] {
                        for release in [1.0, 0.2] {
                            let p = settings(0.7123, n, 1.05, release);
                            for which in 0..SIGNALS {
                                let x = signal(which);
                                let mut state = $state::default();
                                let (mut audio_buf, mut c_buf) = ([0.0; MAX_L], [0.0; MAX_L]);
                                let mut c = [0.0; LEN];
                                let mut e: $t = 0.0;
                                for i in 0..LEN {
                                    let ax = x[i].abs();
                                    c[i] = ax.max((ax - p.beta * e) / (1.0 - p.beta));
                                    let from = i.saturating_sub(n);
                                    let xmax =
                                        c[from..i + 1].iter().fold(0.0, |m: $t, v| m.max(*v));
                                    let k = if xmax < e { p.a_release } else { p.a };
                                    e = k * xmax + (1.0 - k) * e;
                                    let old = if i >= n { x[i - n] } else { 0.0 };
                                    let l = e.max(old.abs());
                                    let g = if l > 0.7123 { 0.7123 / l } else { 1.0 };
                                    let y = (old * g).clamp(-0.7123, 0.7123);
                                    let got = $step(
                                        &p,
                                        &mut state,
                                        &mut audio_buf[..n + 1],
                                        &mut c_buf[..n + 1],
                                        x[i],
                                    );
                                    assert!(got.is_finite() && e.is_finite());
                                    assert_eq!(got, y);
                                    assert_eq!(state.e, e);
                                }
                            }
                        }
                    }
                }

                #[test]
                fn settings_may_change_without_a_reset() {
                    // A peak, then a much slower `a` with its own beta: the level comes too late
                    // for the peak, which still comes out at the threshold.
                    let n = 20;
                    let (before, after) = (
                        settings(0.7123, n, 1.001, 1.0),
                        settings(0.7123, n, 1.99, 1.0),
                    );
                    let mut state = $state::default();
                    let (mut audio_buf, mut c_buf) = ([0.0; 21], [0.0; 21]);
                    $step(&before, &mut state, &mut audio_buf, &mut c_buf, 8.0);
                    let mut y = [0.0; 20];
                    $process(&after, &mut state, &mut audio_buf, &mut c_buf, &mut y);
                    assert!(state.e < 6.0);
                    assert!(y[19] <= 0.7123 && y[19] > 0.7122);
                }

                #[test]
                fn the_threshold_may_change_at_any_sample() {
                    let n = 20;
                    let mut p = settings(1.0, n, 1.05, 0.1);
                    for which in 0..SIGNALS {
                        let mut state = $state::default();
                        let (mut audio_buf, mut c_buf) = ([0.0; 21], [0.0; 21]);
                        for (i, x) in signal(which).into_iter().enumerate() {
                            p.threshold = [1.0, 0.1, 0.7123][(i / 7) % 3];
                            let y = $step(&p, &mut state, &mut audio_buf, &mut c_buf, x);
                            assert!(y.is_finite() && y.abs() <= p.threshold);
                        }
                    }
                }

                #[test]
                fn beta_is_the_power() {
                    // Within the proved distance below, and as far above.
                    for n in [0, 1, 5, 20, 64] {
                        for a in [0.01, 0.2, 0.5, 0.9] {
                            let q = 1.0 - (a as $t) as f64;
                            let mut power = q;
                            for _ in 0..n {
                                power *= q;
                            }
                            let d = $beta(a as $t, n) as f64 - power;
                            assert!(d.is_finite() && d.abs() <= (3.0 * n as f64 + 3.0) * $u);
                        }
                        assert_eq!($beta(1.0, n), 0.0);
                        assert_eq!($beta(0.0, n), 1.0);
                    }
                    assert_eq!($beta(0.5, 3), 0.0625);
                }

                #[test]
                fn the_first_sample_reaches_the_overshoot() {
                    for n in [0, 3, 20] {
                        let p = settings(1.0, n, 1.25, 1.0);
                        for x in [1.0, -1.0, 0.75, -6.0] {
                            let mut state = $state::default();
                            let (mut audio_buf, mut c_buf) = ([0.0; MAX_L], [0.0; MAX_L]);
                            $step(
                                &p,
                                &mut state,
                                &mut audio_buf[..n + 1],
                                &mut c_buf[..n + 1],
                                x,
                            );
                            let x: $t = x;
                            assert_eq!(c_buf[0], x.abs() / (1.0 - p.beta));
                            // 1/(1 - beta) is the overshoot asked for.
                            let ratio = (c_buf[0] / x.abs()) as f64;
                            assert!((ratio - 1.25).abs() <= 1000.0 * $u);
                        }
                    }
                }

                #[test]
                fn latency_is_the_look_ahead() {
                    // A threshold above every level, then an infinite one.
                    for threshold in [1.0e6, $t::INFINITY] {
                        for n in [0, 1, 5, 64] {
                            let p = settings(threshold, n, 1.01, 0.5);
                            let x = signal(0);
                            let mut y = x;
                            run(&p, n, &mut y);
                            for i in 0..LEN {
                                let expected = if i >= n { x[i - n] } else { 0.0 };
                                assert_eq!(y[i], expected);
                            }
                        }
                    }
                }

                #[test]
                fn a_steady_level_settles_at_the_threshold() {
                    let p = settings(0.5, 20, 1.01, 1.0);
                    let mut y = [2.0; 1000];
                    run(&p, 20, &mut y);
                    // Silence for the latency, then T.
                    assert_eq!(y[..20], [0.0; 20]);
                    for v in &y[500..] {
                        assert!(v.is_finite() && (*v as f64 - 0.5).abs() <= 64.0 * $u);
                    }
                }

                #[test]
                fn a_smaller_release_lets_the_gain_back_more_slowly() {
                    let n = 5;
                    let (fast, slow) = (settings(1.0, n, 1.01, 1.0), settings(1.0, n, 1.01, 0.01));
                    let mut x = [0.5; 200];
                    x[0] = 4.0;
                    let (mut y, mut z) = (x, x);
                    run(&fast, n, &mut y);
                    run(&slow, n, &mut z);
                    assert!(y[199] == 0.5);
                    assert!(z[199] > 0.0 && z[199] < 0.5);
                    for i in n + 1..200 {
                        assert!(z[i] <= y[i]);
                    }
                }

                #[test]
                fn splitting_a_block_changes_nothing() {
                    let n = 20;
                    let p = settings(0.5, n, 1.01, 0.1);
                    for which in 0..SIGNALS {
                        let x = signal(which);
                        let mut whole = x;
                        let end = run(&p, n, &mut whole);
                        for size in [1, 7, 64] {
                            let mut parts = x;
                            let mut state = $state::default();
                            let (mut audio_buf, mut c_buf) = ([0.0; 21], [0.0; 21]);
                            for block in parts.chunks_mut(size) {
                                $process(&p, &mut state, &mut audio_buf, &mut c_buf, block);
                            }
                            assert_eq!(parts, whole);
                            assert_eq!(state, end);
                        }
                    }
                }

                #[test]
                fn short_buffers_and_any_position() {
                    let p = settings(0.5, 0, 1.01, 1.0);
                    let x = signal(1);
                    let mut one = x;
                    run(&p, 0, &mut one);
                    // No storage does what buffers of one element do, and changes neither the
                    // position nor the other buffer.
                    for (la, lc) in [(0, 0), (0, 5), (5, 0)] {
                        let (mut audio_buf, mut c_buf) = ([7.0; 5], [7.0; 5]);
                        let mut state = $state {
                            e: 0.0,
                            position: 9,
                        };
                        let mut y = x;
                        $process(
                            &p,
                            &mut state,
                            &mut audio_buf[..la],
                            &mut c_buf[..lc],
                            &mut y,
                        );
                        assert_eq!(y, one);
                        assert_eq!(state.position, 9);
                        assert_eq!((audio_buf, c_buf), ([7.0; 5], [7.0; 5]));
                    }
                    // Any position, and buffers of different lengths: the smaller one counts, and
                    // the extra elements are not touched.
                    let n = 3;
                    let p = settings(0.5, n, 1.01, 1.0);
                    let mut four = x;
                    run(&p, n, &mut four);
                    for position in [0, 2, 4, 5, 1001, usize::MAX] {
                        let (mut audio_buf, mut c_buf) = ([0.0; 4], [0.0; 6]);
                        c_buf[4] = 1.0e9;
                        c_buf[5] = $t::NAN;
                        let mut state = $state { e: 0.0, position };
                        let mut y = x;
                        $process(&p, &mut state, &mut audio_buf, &mut c_buf, &mut y);
                        assert_eq!(y, four);
                        assert_eq!(state.position, (position % 4 + LEN) % 4);
                        assert!(c_buf[4] == 1.0e9 && c_buf[5].is_nan());
                    }
                    // An empty block changes nothing.
                    let mut state = $state {
                        e: 0.25,
                        position: 9,
                    };
                    $process(&p, &mut state, &mut [0.0; 4], &mut [0.0; 4], &mut []);
                    assert_eq!((state.e, state.position), (0.25, 9));
                }

                #[test]
                fn a_of_one_follows_the_peaks_at_once() {
                    // The level is the largest size of the last N + 1 samples.
                    let n = 4;
                    let p = $params {
                        threshold: 1.0,
                        a: 1.0,
                        a_release: 1.0,
                        beta: $beta(1.0, n),
                    };
                    let mut y = [0.5, 4.0, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5];
                    run(&p, n, &mut y);
                    let g = 0.125;
                    assert_eq!(
                        y,
                        [0.0, 0.0, 0.0, 0.0, g, 1.0, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5]
                    );
                }

                #[test]
                fn the_output_for_a_level_and_a_sample() {
                    let p = settings(0.5, 0, 1.01, 0.0);
                    let mut state = $state {
                        e: -0.0,
                        position: 0,
                    };
                    let y = $step(&p, &mut state, &mut [0.0], &mut [0.0], 0.0);
                    assert_eq!(y, 0.0);
                    // The level, the sample and the output.
                    for (e, x, y) in [
                        (-0.0, 0.25, 0.25),
                        (0.5, -0.5, -0.5),
                        (2.0, 1.0, 0.25),
                        (2.0, -8.0, -0.5),
                        ($t::NAN, 8.0, 0.5),
                        ($t::INFINITY, 8.0, 0.0),
                    ] {
                        assert_eq!($limit(0.5, e, x), y);
                    }
                    // Infinite samples come out at the threshold, for any level.
                    for e in [-0.0, 0.3, 8.0, $t::MAX, $t::INFINITY, $t::NAN] {
                        for threshold in [0.0, 1.0e-30, 0.7123, $t::MAX, $t::INFINITY] {
                            assert_eq!($limit(threshold, e, $t::INFINITY), threshold);
                            assert_eq!($limit(threshold, e, $t::NEG_INFINITY), -threshold);
                            assert!($limit(threshold, e, $t::NAN).is_nan());
                        }
                    }
                }

                #[test]
                fn a_nan_or_infinite_sample_counts_as_silence() {
                    // Next to a run with 0 instead of the bad samples, every level and every other
                    // output is the same, wherever the bad samples fall in the buffers.
                    let n = 3;
                    for (overshoot, release) in [(1.01, 0.5), (1.5, 1.0)] {
                        let p = settings(0.7123, n, overshoot, release);
                        for bad in [$t::NAN, $t::INFINITY, $t::NEG_INFINITY] {
                            for first in 5..10 {
                                let x: [$t; 40] = core::array::from_fn(|i| (i % 7) as $t - 3.5);
                                let (mut got, mut want) = (x, x);
                                for i in [first, first + 1, first + 9] {
                                    got[i] = bad;
                                    want[i] = 0.0;
                                }
                                let end = run(&p, n, &mut got);
                                assert_eq!(end, run(&p, n, &mut want));
                                assert!(end.e.is_finite() && end.e > 0.7123);
                                for i in 0..40 {
                                    if i >= n && [first, first + 1, first + 9].contains(&(i - n)) {
                                        if bad.is_nan() {
                                            assert!(got[i].is_nan());
                                        } else {
                                            assert_eq!(got[i], (0.7123 as $t).copysign(bad));
                                        }
                                    } else {
                                        assert!(got[i].abs() <= 0.7123);
                                        assert_eq!(got[i], want[i]);
                                    }
                                }
                            }
                        }
                    }
                }

                #[test]
                fn the_largest_samples_leave_a_finite_level() {
                    for (n, overshoot) in [(3, 1.01), (3, 1.9), (0, 1.01)] {
                        for release in [1.0, 0.5, 0.0] {
                            let p = settings(0.7123, n, overshoot, release);
                            let mut y = [$t::MAX; 400];
                            for i in (0..400).step_by(3) {
                                y[i] = -$t::MAX;
                            }
                            let end = run(&p, n, &mut y);
                            assert!(end.e.is_finite() && end.e > 0.0);
                            assert!(y.iter().all(|v| v.abs() <= 0.7123));
                            assert!(y[399].abs() > 0.7);
                        }
                    }
                }
            }
        };
    }

    limiter_tests!(
        double,
        f64,
        ParamsF64,
        StateF64,
        coeff_f64,
        beta_f64,
        limit_f64,
        step_f64,
        process_f64,
        fill_f64,
        1.0 / (1u64 << 53) as f64
    );
    limiter_tests!(
        single,
        f32,
        ParamsF32,
        StateF32,
        coeff_f32,
        beta_f32,
        limit_f32,
        step_f32,
        process_f32,
        fill_f32,
        1.0 / (1u64 << 24) as f64
    );

    #[test]
    fn coefficient_of_the_paper() {
        // The paper's example, N = 20 and an overshoot of 1.01 (§3.2), gives a = 0.1973.
        assert_eq!((coeff_f64(20, 1.01) * 1.0e4).round(), 1973.0);
        assert_eq!((coeff_f32(20, 1.01) * 1.0e4).round(), 1973.0);
        // N = 0: a = 1 - (α - 1)/α = 1/α.
        assert_eq!(coeff_f64(0, 2.0), 0.5);
        assert_eq!(coeff_f32(0, 2.0), 0.5);
        // The computed pair gives β = (α - 1)/α = 1/101.
        assert!((beta_f64(coeff_f64(20, 1.01), 20) - 1.0 / 101.0).abs() < 1.0e-15);
        assert!((beta_f32(coeff_f32(20, 1.01), 20) as f64 - 1.0 / 101.0).abs() < 1.0e-6);
    }
}
