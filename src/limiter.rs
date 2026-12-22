//! A look-ahead peak limiter: it turns the signal down before a peak arrives, so that no output is
//! above the threshold, apart from rounding (the exact guarantee is below).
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
//! the same state and buffers every time. Each channel needs its own. `beta` must be computed for
//! the `N` in use.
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
//! **In exact arithmetic, no output is above `T` in size**, for every input and every `N`, when
//! `T > 0`, `0 < a <= 1`, `a_release <= a` and `β = (1 - a)^(N + 1)`, starting from the level 0 and
//! silence (`limiter.out_real_abs_le`).
//!
//! **The computed output can be above `T` by rounding** (measured, not proved): every output `y` is
//! finite with `|y| <= T·(1 + 20·(N + 1)·u)`, `u = 2^-53` (`2^-24` in `f32`)
//! (`limiter.process_f64_no_clipping`; for a run in several blocks, with
//! `limiter.process_f64_append`), when
//!
//! - neither buffer is empty (`limiter.process_f64_abs_le` covers an empty one);
//! - `N + 1 <= 2^16` and `T` is finite and at least `2^-60`;
//! - `a` and `a_release` are finite, `0 < a <= 1` and `0 <= a_release <= a`;
//! - `beta` is what `beta_f64(a, N)` returns, and at most 1/2: check it, since an overshoot of 2,
//!   or just below 2 for a long look-ahead, can give slightly more;
//! - the level starts finite and at least 0, and both buffers start as zeros;
//! - every input sample is finite and at most `2^64` in size.
//!
//! For `N = 64` the excess is at most a factor `1 + 1.5e-13` (`1 + 7.8e-5`, or 0.0007 dB, in `f32`)
//! (worked out outside Lean, not proved). To keep every output at or below a ceiling `C`, choose
//! `T` with `T·(1 + 20·(N + 1)·u) <= C`. `limiter.process_f64_abs_le` is a longer bound for any
//! `beta` below 1 and inputs of any finite size.
//!
//! A `beta` that does not belong to `a` and `N` can clip; `a_release > a` is not covered by the
//! proof.
//!
//! **Changing the settings.** Apart from `threshold`, the settings must stay the same for the whole
//! run. After changing `a`, `beta` or `N`, zero both buffers and use `StateF64::default()`;
//! otherwise the output can go well above `T` (measured, not proved). `threshold` may change at any
//! sample: each output then meets the bound for the threshold in use when it comes out, not the one
//! when its sample went in (worked out outside Lean, not proved).
//!
//! # Also proved
//!
//! In Lean (`proofs/ConjureDSPLib/Limiter/`), under the assumptions in `proofs/README.md`:
//!
//! - **Never panics**, for any arguments (`limiter.step_f64_ok`, `limiter.process_f64_ok`,
//!   `limiter.coeff_f64_eq`, `limiter.beta_f64_eq`), and computes exactly the stated operations
//!   (`limiter.step_f64_spec`, `limiter.process_f64_spec`).
//! - **Latency.** With at least one element in each buffer, each output is the sample from `N`
//!   samples earlier times the gain (`limiter.process_f64_history`). With `threshold = +∞` it is
//!   that sample exactly, for every input (a NaN is only known to stay NaN)
//!   (`limiter.process_f64_inf_threshold`).
//! - **Splitting a block changes nothing** (`limiter.process_f64_append`).
//! - **The gain is between 0 and 1**, for a threshold and a level that are each `+∞` or at least 0,
//!   so a finite sample never comes out larger than it went in (`limiter.gainFor_f64_le_one`). The
//!   level stays at least 0, for coefficients between 0 and 1 and a finite `xmax >= 0` and level
//!   (`limiter.levelStep_f64_nonneg`).
//! - **The overshoot, in exact arithmetic**, for `0 <= a_release <= a <= 1` and `0 <= β < 1`:
//!   `c(n) <= |x(n)|/(1 - β)` (`limiter.clip_real_le`), reached at the first sample
//!   (`limiter.clip_real_first`), and for inputs at most `M` in size the level is at most
//!   `M/(1 - β)` (`limiter.level_real_le`).
//!
//! # Unusual inputs
//!
//! Nothing is checked at run time (a property of the code, not proved). The following follows from
//! IEEE 754 rounding, not proved; the tests check it.
//!
//! - **A NaN sample** comes out as NaN, and can leave NaN in the level. The gain is then 1 and
//!   nothing is limited until the state and buffers are reset.
//! - **An infinite sample**, for `a < 1` and a finite threshold, makes the level `+∞` and the gain
//!   0 from then on: that sample comes out as NaN (`∞·0`) and every other one as 0, until the state
//!   and buffers are reset. A finite sample so large that `c` overflows has the same effect, and
//!   comes out as 0 itself. With `a = 1`, an infinite sample can come out infinite, and can leave
//!   NaN in the level; nothing is limited from then on.
//!
//! Call these through the module, as `limiter::process_f64`.

/// The limiter's settings, in `f64`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ParamsF64 {
    /// The largest output size aimed for, above 0; `+∞` turns the limiter into a pure delay.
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
/// not proved. For the bound on the computed output, ask for less than 2 and check that `beta` is
/// at most 1/2.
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
/// before it.
#[inline]
fn clip_control_f64(ax: f64, e: f64, beta: f64) -> f64 {
    let c = (ax - beta * e) / (1.0 - beta);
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

/// The detector: the new level from the max filter's output `xmax` and the level `e` before it.
#[inline]
fn level_f64(p: &ParamsF64, xmax: f64, e: f64) -> f64 {
    let k = if xmax < e { p.a_release } else { p.a };
    k * xmax + (1.0 - k) * e
}

/// The gain for the level `e`: `threshold / e` above the threshold, and 1 elsewhere.
#[inline]
fn gain_f64(threshold: f64, e: f64) -> f64 {
    if e > threshold {
        threshold / e
    } else {
        1.0
    }
}

/// One sample, in `f64`: takes the input `x` and returns the output, the input from `N` samples
/// earlier times the gain. Changes the state and both buffers. See the module documentation.
///
/// With `L = min(audio_buf.len(), c_buf.len()) >= 1` and `w = position mod L`, it computes `c`,
/// writes `x` at `audio_buf[w]` and `c` at `c_buf[w]`, moves `position` on to `(w + 1) mod L`,
/// updates the level from the largest of `c_buf[0]`, …, `c_buf[L - 1]`, and returns
/// `audio_buf[(w + 1) mod L]` times the gain. With `L = 0` it writes nothing and returns `x` times
/// the gain (`limiter.step_f64_spec`). The gain is `threshold / e` if `e > threshold` and 1
/// otherwise. The maximum looks at all `L` elements for every sample.
///
/// Keep `a`, `beta` and the buffers' lengths the same for the whole run, or reset the
/// state and buffers; otherwise the output can go well above the threshold (measured, not proved).
/// After a NaN or infinite sample the output can be wrong until such a reset (follows from IEEE 754
/// rounding, not proved).
pub fn step_f64(
    p: &ParamsF64,
    state: &mut StateF64,
    audio_buf: &mut [f64],
    c_buf: &mut [f64],
    x: f64,
) -> f64 {
    let ax = if x < 0.0 { -x } else { x };
    let c = clip_control_f64(ax, state.e, p.beta);
    let len = if audio_buf.len() < c_buf.len() {
        audio_buf.len()
    } else {
        c_buf.len()
    };
    if len == 0 {
        // No storage: a look-ahead of 0.
        state.e = level_f64(p, c, state.e);
        return x * gain_f64(p.threshold, state.e);
    }
    let w = state.position % len;
    audio_buf[w] = x;
    c_buf[w] = c;
    // The next index holds the oldest sample, `len - 1` samples back.
    let next = if w + 1 == len { 0 } else { w + 1 };
    state.position = next;
    state.e = level_f64(p, window_max_f64(c_buf, len), state.e);
    audio_buf[next] * gain_f64(p.threshold, state.e)
}

/// Limits `audio` in place, in `f64`: [`step_f64`] on each sample in order
/// (`limiter.process_f64_spec`). The output is `N` samples behind the input. See the module
/// documentation for the storage, the settings and the guarantee.
///
/// Keep `a`, `beta` and the buffers' lengths the same for the whole run, or reset the
/// state and buffers; otherwise the output can go well above the threshold (measured, not proved).
/// After a NaN or infinite sample the output can be wrong until such a reset (follows from IEEE 754
/// rounding, not proved).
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
    /// The largest output size aimed for, above 0; `+∞` turns the limiter into a pure delay.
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
/// not proved. For the bound on the computed output, ask for less than 2 and check that `beta` is
/// at most 1/2.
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
/// before it.
#[inline]
fn clip_control_f32(ax: f32, e: f32, beta: f32) -> f32 {
    let c = (ax - beta * e) / (1.0 - beta);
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

/// The detector: the new level from the max filter's output `xmax` and the level `e` before it.
#[inline]
fn level_f32(p: &ParamsF32, xmax: f32, e: f32) -> f32 {
    let k = if xmax < e { p.a_release } else { p.a };
    k * xmax + (1.0 - k) * e
}

/// The gain for the level `e`: `threshold / e` above the threshold, and 1 elsewhere.
#[inline]
fn gain_f32(threshold: f32, e: f32) -> f32 {
    if e > threshold {
        threshold / e
    } else {
        1.0
    }
}

/// One sample, in `f32`: takes the input `x` and returns the output, the input from `N` samples
/// earlier times the gain. Changes the state and both buffers. See the module documentation.
///
/// With `L = min(audio_buf.len(), c_buf.len()) >= 1` and `w = position mod L`, it computes `c`,
/// writes `x` at `audio_buf[w]` and `c` at `c_buf[w]`, moves `position` on to `(w + 1) mod L`,
/// updates the level from the largest of `c_buf[0]`, …, `c_buf[L - 1]`, and returns
/// `audio_buf[(w + 1) mod L]` times the gain. With `L = 0` it writes nothing and returns `x` times
/// the gain (`limiter.step_f32_spec`). The gain is `threshold / e` if `e > threshold` and 1
/// otherwise. The maximum looks at all `L` elements for every sample.
///
/// Keep `a`, `beta` and the buffers' lengths the same for the whole run, or reset the
/// state and buffers; otherwise the output can go well above the threshold (measured, not proved).
/// After a NaN or infinite sample the output can be wrong until such a reset (follows from IEEE 754
/// rounding, not proved).
pub fn step_f32(
    p: &ParamsF32,
    state: &mut StateF32,
    audio_buf: &mut [f32],
    c_buf: &mut [f32],
    x: f32,
) -> f32 {
    let ax = if x < 0.0 { -x } else { x };
    let c = clip_control_f32(ax, state.e, p.beta);
    let len = if audio_buf.len() < c_buf.len() {
        audio_buf.len()
    } else {
        c_buf.len()
    };
    if len == 0 {
        // No storage: a look-ahead of 0.
        state.e = level_f32(p, c, state.e);
        return x * gain_f32(p.threshold, state.e);
    }
    let w = state.position % len;
    audio_buf[w] = x;
    c_buf[w] = c;
    // The next index holds the oldest sample, `len - 1` samples back.
    let next = if w + 1 == len { 0 } else { w + 1 };
    state.position = next;
    state.e = level_f32(p, window_max_f32(c_buf, len), state.e);
    audio_buf[next] * gain_f32(p.threshold, state.e)
}

/// Limits `audio` in place, in `f32`: [`step_f32`] on each sample in order
/// (`limiter.process_f32_spec`). The output is `N` samples behind the input. See the module
/// documentation for the storage, the settings and the guarantee.
///
/// Keep `a`, `beta` and the buffers' lengths the same for the whole run, or reset the
/// state and buffers; otherwise the output can go well above the threshold (measured, not proved).
/// After a NaN or infinite sample the output can be wrong until such a reset (follows from IEEE 754
/// rounding, not proved).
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
            $gain:ident, $step:ident, $process:ident, $fill:ident, $u:expr) => {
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
                    noise::$fill(2.0, &mut rng, &mut x);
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

                #[test]
                fn no_output_above_the_threshold() {
                    // The tolerance is the proved bound, T·(1 + 20·(N + 1)·u), computed in f64.
                    // Rounding does take some outputs above T itself, and without the clipping
                    // control (beta = 0) the limit would not hold.
                    let mut above = 0;
                    let mut limited = 0;
                    let mut without = 0;
                    for n in [0, 1, 5, 20, 64] {
                        let limit = 1.0 + 20.0 * (n as f64 + 1.0) * $u;
                        for overshoot in [1.01, 1.5, 2.0] {
                            for release in [1.0, 0.1, 0.0] {
                                for threshold in [1.0, 0.3] {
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
                                        let mut y = x;
                                        run(&p, n, &mut y);
                                        for i in 0..LEN {
                                            assert!(y[i].is_finite());
                                            let size = (y[i] as f64).abs();
                                            assert!(size <= t * limit, "{} {} {}", n, which, i);
                                            above += (size > t) as usize;
                                            limited += (i >= n && y[i] != x[i - n]) as usize;
                                        }
                                        let mut z = x;
                                        run(&$params { beta: 0.0, ..p }, n, &mut z);
                                        for v in z {
                                            assert!(v.is_finite());
                                            without += ((v as f64).abs() > t * 1.001) as usize;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    assert!(above > 0);
                    assert!(limited > 10_000);
                    assert!(without > 1_000);
                }

                #[test]
                fn matches_the_equations_written_out() {
                    // The paper's equations with the whole history of c kept, and the max filter
                    // taken over the last N + 1 values: every output and level is the same.
                    for n in [0, 1, 7, 20] {
                        for release in [1.0, 0.2] {
                            let p = settings(0.5, n, 1.05, release);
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
                                    let g = if e > 0.0 { (0.5 / e).min(1.0) } else { 1.0 };
                                    let y = if i >= n { x[i - n] * g } else { 0.0 };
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
                fn changing_the_settings_needs_a_reset() {
                    // A peak, then a much slower `a` with its own beta, without a reset: the peak
                    // comes out well above the threshold. With a reset it does not.
                    let n = 20;
                    let (before, after) =
                        (settings(1.0, n, 1.001, 1.0), settings(1.0, n, 1.99, 1.0));
                    assert!(after.beta <= 0.5);
                    let mut state = $state::default();
                    let (mut audio_buf, mut c_buf) = ([0.0; 21], [0.0; 21]);
                    $step(&before, &mut state, &mut audio_buf, &mut c_buf, 8.0);
                    let mut y = [0.0; 20];
                    $process(&after, &mut state, &mut audio_buf, &mut c_buf, &mut y);
                    assert!(y[19].is_finite() && y[19] > 1.5);
                    let mut y = [0.0; 21];
                    y[0] = 8.0;
                    run(&after, n, &mut y);
                    let limit = 1.0 + 20.0 * 21.0 * $u;
                    assert!(y[20] > 0.9 && y[20] as f64 <= limit);
                }

                #[test]
                fn the_threshold_may_change_at_any_sample() {
                    let n = 20;
                    let mut p = settings(1.0, n, 1.05, 0.1);
                    for which in 0..SIGNALS {
                        let mut state = $state::default();
                        let (mut audio_buf, mut c_buf) = ([0.0; 21], [0.0; 21]);
                        for (i, x) in signal(which).into_iter().enumerate() {
                            p.threshold = [1.0, 0.1, 0.5][(i / 7) % 3];
                            let y = $step(&p, &mut state, &mut audio_buf, &mut c_buf, x);
                            let limit = p.threshold as f64 * (1.0 + 20.0 * 21.0 * $u);
                            assert!(y.is_finite() && (y as f64).abs() <= limit);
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
                fn a_negative_zero_level_gives_the_gain_one() {
                    let p = settings(0.5, 0, 1.01, 0.0);
                    let mut state = $state {
                        e: -0.0,
                        position: 0,
                    };
                    let y = $step(&p, &mut state, &mut [0.0], &mut [0.0], 0.0);
                    assert_eq!(y, 0.0);
                    assert_eq!($gain(0.5, -0.0), 1.0);
                    assert_eq!($gain(0.5, 0.5), 1.0);
                    assert_eq!($gain(0.5, 2.0), 0.25);
                }

                #[test]
                fn unusual_samples() {
                    let n = 3;
                    let p = settings(0.5, n, 1.01, 0.5);
                    // NaN: it comes out N samples later, and here it leaves NaN in the level (it is
                    // stored in element 0, where the maximum starts), so nothing is limited.
                    let mut y = [2.0; 40];
                    y[8] = $t::NAN;
                    let end = run(&p, n, &mut y);
                    assert!(end.e.is_nan());
                    assert!(y[8 + n].is_nan());
                    assert_eq!(y[9 + n..], [2.0; 40][9 + n..]);
                    // An infinite sample: NaN when it comes out, and 0 otherwise.
                    for bad in [$t::INFINITY, $t::NEG_INFINITY] {
                        let mut y = [2.0; 40];
                        y[9] = bad;
                        let end = run(&p, n, &mut y);
                        assert_eq!(end.e, $t::INFINITY);
                        for i in 9..40 {
                            assert!(if i == 9 + n {
                                y[i].is_nan()
                            } else {
                                y[i] == 0.0
                            });
                        }
                    }
                    // With a = 1 it comes out infinite, and leaves NaN in the level.
                    let one = $params {
                        a: 1.0,
                        a_release: 1.0,
                        beta: $beta(1.0, n),
                        ..p
                    };
                    let mut y = [2.0; 40];
                    y[9] = $t::INFINITY;
                    let end = run(&one, n, &mut y);
                    assert!(end.e.is_nan());
                    assert_eq!(y[9 + n], $t::INFINITY);
                    assert_eq!(y[10 + n..], [2.0; 40][10 + n..]);
                    // A finite sample for which c overflows: every later output is 0.
                    let mut y = [2.0; 40];
                    y[9] = -$t::MAX;
                    let end = run(&p, n, &mut y);
                    assert_eq!(end.e, $t::INFINITY);
                    for v in &y[..9] {
                        assert!(v.is_finite());
                    }
                    for v in &y[9..] {
                        assert_eq!(*v, 0.0);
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
        gain_f64,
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
        gain_f32,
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
