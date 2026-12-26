//! Fixed-capacity delay line: each output sample is the input sample from `delay_samples`
//! samples earlier, up to the buffer's limit (exact rules below).
//!
//! The caller owns the storage: a `buffer` of any length `L`, chosen at run time (for example
//! two seconds at the current sample rate), and a write `position`. Both carry the delay line's
//! state from block to block, so pass the same ones every time. Each channel needs its own
//! buffer and position. This module never allocates memory (see the crate documentation; not
//! proved in Lean).
//!
//! Write `L` for the length of `buffer`, `d = min(delay_samples, L - 1)` for the delay used and
//! `p = position mod L` for the write index. For each sample `x` of `audio`, in order, `process`
//! does three things:
//!
//! 1. writes `x` at `buffer[p]`;
//! 2. replaces `x` with `buffer[(p + L - d) mod L]`, the sample written `d` samples earlier (so a
//!    delay of 0 returns `x` itself);
//! 3. moves `p` on by one, back to 0 when it reaches `L`.
//!
//! At the end, `position` is set to `p`. The delay is a whole number of samples: `process` does
//! no interpolation between samples (for that, see `read_interp` below). The longest delay is
//! `L - 1` samples, so for delays of up to `D` samples, use a buffer of `D + 1` samples.
//!
//! Calling `process` on one block and then on the next, with the same `buffer`, `position` and
//! `delay_samples`, gives the same outputs, `buffer` and `position` as one call on the two blocks
//! joined. Before the first block, fill `buffer` with zeros (silence): then the first
//! `min(delay_samples, L - 1)` outputs of the first call are 0 (all of them, if `audio` is
//! shorter).
//!
//! `delay_samples` may change between calls. The new `buffer` and `position` do not depend on it
//! (`process_f64_state_indep`), so the stored history is kept, and the new delay takes effect
//! from the first sample of the next call, with no smoothing (`process_f64_spec`).
//!
//! `process` never panics, whatever its arguments:
//!
//! - an empty `buffer` (`L = 0`) can store nothing, so it behaves as a delay of 0: `audio` passes
//!   through unchanged, and `position` is left unchanged;
//! - a `delay_samples` larger than `L - 1` is treated as `L - 1`;
//! - a `position` of `L` or more is first replaced by `position mod L` (so after a call with a
//!   non-empty `buffer`, `position` is always less than `L`).
//!
//! What `process` computes is proved in Lean (`proofs/README.md`): the steps above are
//! `process_f64_spec`, joining blocks is `process_f64_append`, the zeros are
//! `process_f64_zero_prefix`, the empty buffer is `process_f64_empty_buffer` and never panicking
//! is `process_f64_ok` (and the same names with `f32`), under the assumptions in
//! `proofs/README.md`.
//!
//! **One sample at a time, reading first.** `process` writes each input before reading the
//! delayed sample, so the output cannot feed back into the input it is delayed from. For
//! feedback, use `read` and then `write` on each sample, with the same `buffer` and `position`:
//!
//! 1. `read(buffer, position, delay_samples)` returns `buffer[(p + L - d) mod L]` and changes
//!    nothing (`read_f64_spec`); for `d >= 1` that is element `L - d` of the buffer read oldest
//!    first from `position` (`read_f64_rotate`), the sample written `d` writes ago (worked out
//!    outside Lean, not proved: it also needs `write_f64_rotate` and at least `d` earlier
//!    writes);
//! 2. the caller computes the sample `x` to store, for example the input plus a fraction of what
//!    `read` returned;
//! 3. `write(buffer, position, x)` stores `x` at `buffer[p]` and moves `position` on by one, back
//!    to 0 when it reaches `L` (`write_f64_spec`).
//!
//! `write` changes `buffer` and `position` exactly as `process` does on a one-sample block, for
//! any delay (`write_f64_eq_process_state`), and with `d >= 1`, `read` then `write` gives the
//! output `process` would give on that sample (`read_write_f64_eq_process`), so the two styles
//! can be mixed on the same delay line. A delay of 0 is the exception: `read` cannot return the
//! sample not yet written, and returns `buffer[p]`, the one `write` then overwrites. Neither
//! panics: with an empty `buffer`, `read` returns `0.0` and `write` does nothing, leaving
//! `position` unchanged (`read_f64_empty_buffer`, `write_f64_empty_buffer`, `read_f64_ok`,
//! `write_f64_ok`, and the same names with `f32`).
//!
//! **Reading between samples.** `read_interp(buffer, position, delay)` reads at a delay that need
//! not be a whole number, by four-point cubic Lagrange interpolation over the same `buffer` and
//! `position`, and writes nothing; it is used like `read`, before `write`. The delay is clamped to
//! the range from 2 to `L - 2` samples, and a buffer shorter than 5 samples gives `0.0` (exact
//! rules in its documentation). It never panics (`read_interp_f64_ok`), and at a whole-number
//! delay from 2 to `L - 2`, with `L <= 2^53` and the buffer's samples finite, it returns the
//! sample `read` returns, in value (`read_interp_f64_whole_eq_read`). The delay is an `f64` in both
//! versions.
//!
//! **Reading between samples from delay 0.** `read_interp_with_input(buffer, position, delay, x)`
//! reads the same way, but at any delay from 0 to `L - 2` samples: `x` is the sample about to be
//! written, and stands in for the sample at delay 0. It is used like `read_interp`, before
//! writing `x`. From a delay of 2 up it returns exactly what `read_interp` returns
//! (`read_interp_with_input_f64_eq_read_interp`); with a buffer of at least 5 samples, at a delay
//! of 0, below 0 (`-∞` included) or NaN it returns `x` (`read_interp_with_input_f64_nonpos`,
//! `zero_lt_f64_iff`); at a whole-number delay from 1 to `L - 2`, under the conditions in its
//! documentation, it returns the sample `read` returns, in value
//! (`read_interp_with_input_f64_whole_eq_read`). It never panics
//! (`read_interp_with_input_f64_ok`).
//!
//! Call these through the module, as `delay::process_f32` or `delay::read_f64`.

/// Delays `audio` in place by `delay_samples` samples, in `f64`, using `buffer` and `position`
/// as the delay line's state (see the module documentation for the exact steps and limits).
pub fn process_f64(
    buffer: &mut [f64],
    position: &mut usize,
    delay_samples: usize,
    audio: &mut [f64],
) {
    let len = buffer.len();
    if len == 0 {
        return;
    }
    let d = if delay_samples < len {
        delay_samples
    } else {
        len - 1
    };
    // The write index, and the read index `(w + len - d) mod len`, each moved on by one per
    // sample with a compare and wrap rather than `%`.
    let mut w = *position % len;
    let mut r = if d <= w { w - d } else { w + (len - d) };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < audio.len() {
        buffer[w] = audio[i];
        audio[i] = buffer[r];
        w += 1;
        if w == len {
            w = 0;
        }
        r += 1;
        if r == len {
            r = 0;
        }
        i += 1;
    }
    *position = w;
}

/// Delays `audio` in place by `delay_samples` samples, in `f32`, using `buffer` and `position`
/// as the delay line's state (see the module documentation for the exact steps and limits).
pub fn process_f32(
    buffer: &mut [f32],
    position: &mut usize,
    delay_samples: usize,
    audio: &mut [f32],
) {
    let len = buffer.len();
    if len == 0 {
        return;
    }
    let d = if delay_samples < len {
        delay_samples
    } else {
        len - 1
    };
    // The write index, and the read index `(w + len - d) mod len`, each moved on by one per
    // sample with a compare and wrap rather than `%`.
    let mut w = *position % len;
    let mut r = if d <= w { w - d } else { w + (len - d) };
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < audio.len() {
        buffer[w] = audio[i];
        audio[i] = buffer[r];
        w += 1;
        if w == len {
            w = 0;
        }
        r += 1;
        if r == len {
            r = 0;
        }
        i += 1;
    }
    *position = w;
}

/// Reads one sample from the delay line, in `f64`, without writing: returns
/// `buffer[(p + L - d) mod L]`, where `L` is the length of `buffer`, `p = position mod L` and
/// `d = min(delay_samples, L - 1)`, the same clamping as `process_f64` (see the module
/// documentation). With an empty `buffer` it returns `0.0`. It never panics.
///
/// When `d >= 1`, it returns element `L - d` of the buffer read oldest first from `position`
/// (`delay.read_f64_rotate`), which, called before `write_f64` at the same `position`, is the
/// sample written `d` writes ago (worked out outside Lean, not proved: it also needs
/// `delay.write_f64_rotate` and at least `d` earlier writes). When `d >= 1`, reading and then
/// writing one sample gives the same output, buffer and position as `process_f64` on that one
/// sample (`delay.read_write_f64_eq_process`). A delay of 0 reads `buffer[p]`
/// (`delay.read_f64_spec`), the sample `write_f64` then overwrites (`delay.write_f64_spec`), not
/// the sample being written: so for delays of 1 to `D` samples, use a buffer of `D + 1` samples,
/// as for `process_f64`.
pub fn read_f64(buffer: &[f64], position: usize, delay_samples: usize) -> f64 {
    let len = buffer.len();
    if len == 0 {
        0.0
    } else {
        let d = if delay_samples < len {
            delay_samples
        } else {
            len - 1
        };
        let w = position % len;
        let r = if d <= w { w - d } else { w + (len - d) };
        buffer[r]
    }
}

/// Writes one sample into the delay line, in `f64`: stores `x` at `buffer[position mod L]`,
/// where `L` is the length of `buffer`, and sets `position` to the next index, back to 0 when it
/// reaches `L`, so that afterwards `position < L`. With an empty `buffer` it does nothing:
/// `position` is left unchanged. It never panics. The new `buffer` and `position` are exactly
/// those `process_f64` leaves after a one-sample block holding `x`, whatever its delay
/// (`delay.write_f64_eq_process_state`).
pub fn write_f64(buffer: &mut [f64], position: &mut usize, x: f64) {
    let len = buffer.len();
    if len == 0 {
        return;
    }
    let w = *position % len;
    buffer[w] = x;
    let next = w + 1;
    *position = if next == len { 0 } else { next };
}

/// Reads one sample from the delay line, in `f32`, without writing: the same as `read_f64`
/// (`delay.read_f32_spec`).
pub fn read_f32(buffer: &[f32], position: usize, delay_samples: usize) -> f32 {
    let len = buffer.len();
    if len == 0 {
        0.0
    } else {
        let d = if delay_samples < len {
            delay_samples
        } else {
            len - 1
        };
        let w = position % len;
        let r = if d <= w { w - d } else { w + (len - d) };
        buffer[r]
    }
}

/// Writes one sample into the delay line, in `f32`: the same as `write_f64`
/// (`delay.write_f32_spec`).
pub fn write_f32(buffer: &mut [f32], position: &mut usize, x: f32) {
    let len = buffer.len();
    if len == 0 {
        return;
    }
    let w = *position % len;
    buffer[w] = x;
    let next = w + 1;
    *position = if next == len { 0 } else { next };
}

/// Reads the delay line between samples, in `f64`, without writing: four-point cubic Lagrange
/// interpolation at a delay of `delay` samples, which need not be a whole number. It uses the same
/// `buffer` and `position` as [`read_f64`] and [`write_f64`], and reads only.
///
/// With `L` the length of `buffer`:
///
/// - If `L < 5` it returns `0.0`.
/// - `whole = delay as usize`: Rust's conversion, which rounds toward zero, gives 0 for a NaN or
///   a negative `delay` and saturates at `usize::MAX`.
/// - Then the sample index `n` and the fraction `t` are `n = 2`, `t = 0.0` if `whole < 2`;
///   `n = L - 3`, `t = 1.0` if `whole > L - 3`; and otherwise `n = whole` and
///   `t = delay - (whole as f64)`.
/// - The four samples are those [`read_f64`] returns at delays `n - 1`, `n`, `n + 1` and `n + 2`:
///   `xm1`, `x0`, `x1` and `x2`.
/// - With `tp1 = t + 1`, `tm1 = t - 1` and `tm2 = t - 2`, the weights are
///   `wm1 = -(t * tm1 * tm2) / 6`, `w0 = tp1 * tm1 * tm2 * 0.5`, `w1 = -(tp1 * t * tm2) * 0.5` and
///   `w2 = tp1 * t * tm1 / 6`, each product taken left to right, and the result is
///   `((wm1 * xm1 + w0 * x0) + w1 * x1) + w2 * x2`, every operation rounded in `f64` in that
///   order.
///
/// So the delay is clamped to the range from 2 to `L - 2` samples: a shorter delay, or a negative
/// one, reads at 2 samples, and a longer one at `L - 2` (`delay.read_interp_f64_frac`, for finite
/// delays); a NaN or `-∞` reads at 2 and `+∞` at `L - 2` (worked out outside Lean, not proved).
/// For delays of up to `D` samples, use a buffer of at least `D + 2` samples (and at least 5).
/// Called before `write_f64` at the same `position`, the sample at delay `k >= 1` is the one
/// written `k` writes ago (worked out outside Lean, not proved; see [`read_f64`]).
///
/// It never panics, for any arguments (`delay.read_interp_f64_ok`); what it computes is
/// `delay.read_interp_f64_spec`. When `delay` is finite and `L <= 2^53`, `t` is between 0 and 1:
/// the fractional part of the delay between 2 and `L - 2`, 0 below, and 1 at `L - 2` and above
/// (`delay.read_interp_f64_frac`). In exact
/// arithmetic, for `0 <= t <= 1`, the weights are the cubic Lagrange polynomials through the four
/// samples placed at `-1`, `0`, `1` and `2`, read at `t` (worked out outside Lean, not proved).
/// At a whole-number delay `d` from 2 to `L - 2`, with `L <= 2^53` and the buffer's samples
/// finite, it returns a value equal to the sample `read_f64` returns at delay `d`
/// (`delay.read_interp_f64_whole`, `delay.read_interp_f64_whole_eq_read`; equal in value, so a
/// zero may come back with the other sign). In exact arithmetic, for `0 <= t <= 1` and samples
/// at most `M` in size, the formula is at most `1.25·M` in size (`delay.lagrange4_real_abs_le`);
/// a bound on the rounded result is not proved.
pub fn read_interp_f64(buffer: &[f64], position: usize, delay: f64) -> f64 {
    let len = buffer.len();
    if len < 5 {
        return 0.0;
    }
    // `as` rounds toward zero, sends NaN to 0 and saturates at the largest `usize`, so for any
    // delay from 0 up, `whole` is its whole number of samples.
    let whole = delay as usize;
    let (n, t) = if whole < 2 {
        (2, 0.0)
    } else if whole > len - 3 {
        (len - 3, 1.0)
    } else {
        (whole, delay - whole as f64)
    };
    // The index of the sample at delay `n + 2`, then one newer sample at a time.
    let w = position % len;
    let k = n + 2;
    let mut r = if k <= w { w - k } else { w + (len - k) };
    let x2 = buffer[r];
    r = if r + 1 == len { 0 } else { r + 1 };
    let x1 = buffer[r];
    r = if r + 1 == len { 0 } else { r + 1 };
    let x0 = buffer[r];
    r = if r + 1 == len { 0 } else { r + 1 };
    let xm1 = buffer[r];
    let tp1 = t + 1.0;
    let tm1 = t - 1.0;
    let tm2 = t - 2.0;
    let wm1 = -(t * tm1 * tm2) / 6.0;
    let w0 = tp1 * tm1 * tm2 * 0.5;
    let w1 = -(tp1 * t * tm2) * 0.5;
    let w2 = tp1 * t * tm1 / 6.0;
    wm1 * xm1 + w0 * x0 + w1 * x1 + w2 * x2
}

/// Reads the delay line between samples, for `f32` samples: as [`read_interp_f64`], with samples,
/// weights and sum in `f32` and the delay in `f64` (`delay.read_interp_f32_spec`). `n` and `t` are
/// computed as there, in `f64`, and then `t` is rounded to `f32`; with `delay` finite and
/// `L <= 2^53`, that is the only error in `t`, at any delay (`delay.read_interp_f32_frac`). At a
/// whole-number delay from 2 to `L - 2`, with `L <= 2^53` and the buffer's samples finite, it
/// returns the value [`read_f32`] returns (`delay.read_interp_f32_whole_eq_read`).
///
/// Keep the delay in `f64` in the caller too: an `f32` near 96,000 samples is a multiple of 1/128
/// of a sample, so a slowly moving delay moves in steps (follows from IEEE 754 rounding, not
/// proved).
pub fn read_interp_f32(buffer: &[f32], position: usize, delay: f64) -> f32 {
    let len = buffer.len();
    if len < 5 {
        return 0.0;
    }
    // `as` rounds toward zero, sends NaN to 0 and saturates at the largest `usize`, so for any
    // delay from 0 up, `whole` is its whole number of samples.
    let whole = delay as usize;
    let (n, t) = if whole < 2 {
        (2, 0.0)
    } else if whole > len - 3 {
        (len - 3, 1.0)
    } else {
        (whole, (delay - whole as f64) as f32)
    };
    // The index of the sample at delay `n + 2`, then one newer sample at a time.
    let w = position % len;
    let k = n + 2;
    let mut r = if k <= w { w - k } else { w + (len - k) };
    let x2 = buffer[r];
    r = if r + 1 == len { 0 } else { r + 1 };
    let x1 = buffer[r];
    r = if r + 1 == len { 0 } else { r + 1 };
    let x0 = buffer[r];
    r = if r + 1 == len { 0 } else { r + 1 };
    let xm1 = buffer[r];
    let tp1 = t + 1.0;
    let tm1 = t - 1.0;
    let tm2 = t - 2.0;
    let wm1 = -(t * tm1 * tm2) / 6.0;
    let w0 = tp1 * tm1 * tm2 * 0.5;
    let w1 = -(tp1 * t * tm2) * 0.5;
    let w2 = tp1 * t * tm1 / 6.0;
    wm1 * xm1 + w0 * x0 + w1 * x1 + w2 * x2
}

/// Reads the delay line between samples at any delay from 0 samples up, in `f64`, without
/// writing: the same four-point cubic Lagrange interpolation as [`read_interp_f64`], but the
/// sample at delay 0 is `x`, the sample arriving now. Call it before `write_f64(buffer, position,
/// x)` at the same `position`, as [`read_interp_f64`] is called before [`write_f64`].
///
/// With `L` the length of `buffer`:
///
/// - If `L < 5` it returns `0.0`.
/// - If `delay > 0.0` is false (a NaN, a zero of either sign, a negative delay or `-∞`), it
///   returns `x`.
/// - Otherwise `whole = delay as usize` (Rust's conversion, which rounds toward zero and
///   saturates at `usize::MAX`), and the sample index `n` and the offset `t` are `n = L - 3`,
///   `t = 1.0` if `whole > L - 3`, and otherwise `n` is the larger of `whole` and 1, and
///   `t = delay - (n as f64)`.
/// - The four samples `xm1`, `x0`, `x1` and `x2` are those at delays `n - 1`, `n`, `n + 1` and
///   `n + 2`, where the sample at delay 0 is `x` and the sample at a delay `k >= 1` is the one
///   [`read_f64`] returns at delay `k`. So below a delay of 2 they are always those at delays 0
///   to 3, and below a delay of 1, `t` is negative.
/// - The weights and the sum are those of [`read_interp_f64`], every operation rounded in `f64`
///   in the same order.
///
/// So the delay is clamped to the range from 0 to `L - 2` samples: with `L <= 2^53`, a finite
/// delay of `L - 2` or more reads at `L - 2` (`delay.read_interp_with_input_f64_frac`), and so does
/// `+∞` (`delay.interpPointIn_f64_inf`). For delays of up to `D` samples, use a buffer of at least
/// `D + 2` samples (and at least 5). Called before `write_f64` at the same `position`, the sample
/// at delay `k >= 1` is the one written `k` writes ago (worked out outside Lean, not proved; see
/// [`read_f64`]).
///
/// It never panics, for any arguments (`delay.read_interp_with_input_f64_ok`); what it computes
/// when `delay > 0.0` is `delay.read_interp_with_input_f64_spec`. `delay > 0.0` is true exactly
/// for a positive finite `delay` or `+∞` (`delay.zero_lt_f64_iff`). Otherwise, with `L >= 5`, it
/// returns `x`, whatever `x` and the buffer hold (`delay.read_interp_with_input_f64_nonpos`); in
/// particular at a delay of 0, of either sign (`delay.read_interp_with_input_f64_zero`). When
/// `delay` is finite with a value `D >= 0` and `L <= 2^53`, `t` is between -1 and 1: for `D < 1`,
/// `n = 1` and `t` is `D - 1`, rounded; from 1 up, `n = floor(D)` and `t` is exactly `D - n` below
/// `L - 2`, and `t = 1` from `L - 2` up (`delay.read_interp_with_input_f64_frac`).
///
/// When `delay as usize` is at least 2 (for example a finite `delay` of value at least 2, or
/// `+∞`), it returns exactly what `read_interp_f64(buffer, position, delay)` returns, whatever `x`
/// is (`delay.read_interp_with_input_f64_eq_read_interp`,
/// `delay.read_interp_with_input_f64_eq_read_interp_of`). At a whole-number delay `d` from 1 to
/// `L - 2`, with `L <= 2^53`, the buffer's samples finite and, for `d = 1`, `x` finite, it returns
/// a value equal to the sample `read_f64` returns at delay `d`
/// (`delay.read_interp_with_input_f64_whole`, `delay.read_interp_with_input_f64_whole_eq_read`;
/// equal in value, so a zero may come back with the other sign: worked out outside Lean, not
/// proved).
///
/// In exact arithmetic, write `s(k)` for the sample at delay `k` (`s(0) = x`) and `f(D)` for the
/// formula above at a delay `D >= 0`, without the clamp at `L - 2`: `f(k) = s(k)` at every
/// whole-number `k` (`delay.interpIn_real_natCast`), `f` is continuous
/// (`delay.interpIn_real_continuous`), and if the samples follow a polynomial `s` of degree at most
/// 3, `f(D) = s(D)` at every `D >= 0` (`delay.interpIn_real_cubic`). Below a delay of 1, with the
/// samples at most `M` in size, `f` is at most `1.64·M` in size
/// (`delay.lagrange4_real_abs_le_of_nonpos`). That `delay.interpIn_real` is this formula, in exact
/// arithmetic, for `0 <= D < L - 2`, is worked out outside Lean, not proved. Continuity of the
/// rounded result is not proved.
pub fn read_interp_with_input_f64(buffer: &[f64], position: usize, delay: f64, x: f64) -> f64 {
    let len = buffer.len();
    if len < 5 {
        return 0.0;
    }
    if delay > 0.0 {
        // `as` rounds toward zero and saturates at the largest `usize`.
        let whole = delay as usize;
        let (n, t) = if whole > len - 3 {
            (len - 3, 1.0)
        } else {
            // Below a delay of 1 there is no sample at delay `whole - 1`: use the cubic of
            // `n = 1`, through the samples at delays 0 to 3, with `t` below 0.
            let n = if whole == 0 { 1 } else { whole };
            (n, delay - n as f64)
        };
        // The index of the sample at delay `n + 2`, then one newer sample at a time; the sample
        // at delay 0 is `x`.
        let w = position % len;
        let k = n + 2;
        let mut r = if k <= w { w - k } else { w + (len - k) };
        let x2 = buffer[r];
        r = if r + 1 == len { 0 } else { r + 1 };
        let x1 = buffer[r];
        r = if r + 1 == len { 0 } else { r + 1 };
        let x0 = buffer[r];
        r = if r + 1 == len { 0 } else { r + 1 };
        let xm1 = if n == 1 { x } else { buffer[r] };
        let tp1 = t + 1.0;
        let tm1 = t - 1.0;
        let tm2 = t - 2.0;
        let wm1 = -(t * tm1 * tm2) / 6.0;
        let w0 = tp1 * tm1 * tm2 * 0.5;
        let w1 = -(tp1 * t * tm2) * 0.5;
        let w2 = tp1 * t * tm1 / 6.0;
        wm1 * xm1 + w0 * x0 + w1 * x1 + w2 * x2
    } else {
        x
    }
}

/// Reads the delay line between samples at any delay from 0 samples up, for `f32` samples: the same
/// as [`read_interp_with_input_f64`], with the samples, the weights and the sum in `f32` and the
/// delay in `f64` (`delay.read_interp_with_input_f32_spec`). `n` and `t` are computed as there, in
/// `f64`, and then `t` is rounded to `f32`. With `delay` finite and at least 0 and `L <= 2^53`,
/// that rounding is the only error in `t` from a delay of 1 up
/// (`delay.read_interp_with_input_f32_frac`). As for [`read_interp_f32`], keep the delay in `f64`
/// in the caller too.
pub fn read_interp_with_input_f32(buffer: &[f32], position: usize, delay: f64, x: f32) -> f32 {
    let len = buffer.len();
    if len < 5 {
        return 0.0;
    }
    if delay > 0.0 {
        // `as` rounds toward zero and saturates at the largest `usize`.
        let whole = delay as usize;
        let (n, t) = if whole > len - 3 {
            (len - 3, 1.0)
        } else {
            // Below a delay of 1 there is no sample at delay `whole - 1`: use the cubic of
            // `n = 1`, through the samples at delays 0 to 3, with `t` below 0.
            let n = if whole == 0 { 1 } else { whole };
            (n, (delay - n as f64) as f32)
        };
        // The index of the sample at delay `n + 2`, then one newer sample at a time; the sample
        // at delay 0 is `x`.
        let w = position % len;
        let k = n + 2;
        let mut r = if k <= w { w - k } else { w + (len - k) };
        let x2 = buffer[r];
        r = if r + 1 == len { 0 } else { r + 1 };
        let x1 = buffer[r];
        r = if r + 1 == len { 0 } else { r + 1 };
        let x0 = buffer[r];
        r = if r + 1 == len { 0 } else { r + 1 };
        let xm1 = if n == 1 { x } else { buffer[r] };
        let tp1 = t + 1.0;
        let tm1 = t - 1.0;
        let tm2 = t - 2.0;
        let wm1 = -(t * tm1 * tm2) / 6.0;
        let w0 = tp1 * tm1 * tm2 * 0.5;
        let w1 = -(tp1 * t * tm2) * 0.5;
        let w2 = tp1 * t * tm1 / 6.0;
        wm1 * xm1 + w0 * x0 + w1 * x1 + w2 * x2
    } else {
        x
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A tiny deterministic random number generator (xorshift64), so the tests give the same
    /// numbers on every run and need no dependency.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }

        /// A number in `[-4, 4)`.
        fn sample(&mut self) -> f64 {
            (self.next() >> 11) as f64 / (1u64 << 53) as f64 * 8.0 - 4.0
        }
    }

    /// The same tests for both precisions.
    macro_rules! delay_tests {
        (
            $name:ident,
            $t:ty,
            $process:ident,
            $read:ident,
            $write:ident,
            $read_interp:ident,
            $read_interp_in:ident
        ) => {
            mod $name {
                use super::*;

                #[test]
                fn delay_zero_passes_through() {
                    let input: [$t; 5] = [0.5, -1.0, 2.0, 0.25, 3.0];
                    let mut audio = input;
                    let mut buffer: [$t; 4] = [0.0; 4];
                    let mut position = 0;
                    $process(&mut buffer, &mut position, 0, &mut audio);
                    assert_eq!(audio, input);
                    assert_eq!(position, 1);
                }

                #[test]
                fn impulse_comes_out_delay_samples_later() {
                    let mut audio: [$t; 6] = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0];
                    let mut buffer: [$t; 8] = [0.0; 8];
                    let mut position = 0;
                    $process(&mut buffer, &mut position, 3, &mut audio);
                    assert_eq!(audio, [0.0, 0.0, 0.0, 1.0, 0.0, 0.0]);
                    assert_eq!(position, 6);
                }

                #[test]
                fn blocks_of_different_sizes_match_one_long_block() {
                    let mut input: [$t; 23] = [0.0; 23];
                    for (k, x) in input.iter_mut().enumerate() {
                        *x = (k as $t) + 1.0;
                    }
                    let mut whole = input;
                    let mut whole_buffer: [$t; 7] = [0.0; 7];
                    let mut whole_position = 0;
                    $process(&mut whole_buffer, &mut whole_position, 5, &mut whole);

                    let mut split = input;
                    let mut split_buffer: [$t; 7] = [0.0; 7];
                    let mut split_position = 0;
                    let (a, rest) = split.split_at_mut(1);
                    let (b, rest) = rest.split_at_mut(9);
                    let (c, d) = rest.split_at_mut(0);
                    for block in [a, b, c, d] {
                        $process(&mut split_buffer, &mut split_position, 5, block);
                    }

                    assert_eq!(whole, split);
                    assert_eq!(whole_buffer, split_buffer);
                    assert_eq!(whole_position, split_position);
                    // The sample written 5 samples earlier, or 0 before the start.
                    for (k, y) in whole.iter().enumerate() {
                        let expected = if k >= 5 { input[k - 5] } else { 0.0 };
                        assert_eq!(*y, expected);
                    }
                }

                #[test]
                fn reads_and_writes_wrap_around_the_buffer_end() {
                    // Start near the end, so both indices wrap during the block.
                    let mut buffer: [$t; 4] = [10.0, 11.0, 12.0, 13.0];
                    let mut position = 2;
                    let mut audio: [$t; 6] = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0];
                    $process(&mut buffer, &mut position, 3, &mut audio);
                    // The history before the block, oldest first, is 12, 13, 10, 11.
                    assert_eq!(audio, [13.0, 10.0, 11.0, 1.0, 2.0, 3.0]);
                    assert_eq!(position, 0);
                    assert_eq!(buffer, [3.0, 4.0, 5.0, 6.0]);
                }

                #[test]
                fn too_large_delay_is_clamped_and_position_wrapped() {
                    let input: [$t; 5] = [1.0, 2.0, 3.0, 4.0, 5.0];

                    let mut audio = input;
                    let mut buffer: [$t; 3] = [7.0, 8.0, 9.0];
                    let mut position = 7; // 7 mod 3 = 1
                    $process(&mut buffer, &mut position, 100, &mut audio);

                    let mut want = input;
                    let mut want_buffer: [$t; 3] = [7.0, 8.0, 9.0];
                    let mut want_position = 1;
                    $process(&mut want_buffer, &mut want_position, 2, &mut want);

                    assert_eq!(audio, want);
                    assert_eq!(buffer, want_buffer);
                    assert_eq!(position, want_position);
                    // History 8, 9, 7, then the input; a delay of 2.
                    assert_eq!(audio, [9.0, 7.0, 1.0, 2.0, 3.0]);
                }

                #[test]
                fn delay_equal_to_buffer_length_is_clamped() {
                    // L = 4, so a delay of 4 is treated as 3.
                    let mut buffer: [$t; 4] = [10.0, 11.0, 12.0, 13.0];
                    let mut position = 0;
                    let mut audio: [$t; 5] = [1.0, 2.0, 3.0, 4.0, 5.0];
                    $process(&mut buffer, &mut position, 4, &mut audio);
                    // History 10, 11, 12, 13, then the input; a delay of 3.
                    assert_eq!(audio, [11.0, 12.0, 13.0, 1.0, 2.0]);
                    assert_eq!(position, 1);
                    assert_eq!(buffer, [5.0, 2.0, 3.0, 4.0]);
                }

                #[test]
                fn read_behind_write_without_wrapping() {
                    // Position 5 and delay 2: reads start at index 3 and stay below the end.
                    let mut buffer: [$t; 8] = [10.0, 11.0, 12.0, 13.0, 14.0, 15.0, 16.0, 17.0];
                    let mut position = 5;
                    let mut audio: [$t; 3] = [1.0, 2.0, 3.0];
                    $process(&mut buffer, &mut position, 2, &mut audio);
                    assert_eq!(audio, [13.0, 14.0, 1.0]);
                    assert_eq!(position, 0);
                    assert_eq!(buffer, [10.0, 11.0, 12.0, 13.0, 14.0, 1.0, 2.0, 3.0]);
                }

                #[test]
                fn one_sample_buffer_passes_audio_through() {
                    // L = 1: every delay is treated as 0.
                    for delay_samples in [0, 1, 5] {
                        let input: [$t; 3] = [1.0, -2.0, 3.0];
                        let mut audio = input;
                        let mut buffer: [$t; 1] = [7.0];
                        let mut position = 0;
                        $process(&mut buffer, &mut position, delay_samples, &mut audio);
                        assert_eq!(audio, input);
                        assert_eq!(position, 0);
                        assert_eq!(buffer, [3.0]);
                    }
                }

                #[test]
                fn empty_buffer_leaves_audio_unchanged() {
                    let input: [$t; 3] = [1.0, -2.0, 3.0];
                    let mut audio = input;
                    let mut position = 5;
                    $process(&mut [], &mut position, 2, &mut audio);
                    assert_eq!(audio, input);
                    assert_eq!(position, 5);
                }

                #[test]
                fn empty_audio_leaves_state_unchanged() {
                    let mut buffer: [$t; 3] = [1.0, 2.0, 3.0];
                    let mut position = 2;
                    $process(&mut buffer, &mut position, 1, &mut []);
                    assert_eq!(buffer, [1.0, 2.0, 3.0]);
                    assert_eq!(position, 2);
                }

                #[test]
                fn read_then_write_matches_process_for_delays_of_one_or_more() {
                    let mut input: [$t; 13] = [0.0; 13];
                    for (k, x) in input.iter_mut().enumerate() {
                        *x = (k as $t) * 0.5 - 2.0;
                    }
                    // Delays past L - 1 = 4 are clamped to 4 by both.
                    for delay_samples in [1, 2, 3, 4, 5, 100] {
                        let start: [$t; 5] = [7.0, 8.0, 9.0, 10.0, 11.0];

                        let mut want = input;
                        let mut want_buffer = start;
                        let mut want_position = 7; // 7 mod 5 = 2
                        $process(
                            &mut want_buffer,
                            &mut want_position,
                            delay_samples,
                            &mut want,
                        );

                        let mut got = input;
                        let mut buffer = start;
                        let mut position = 7;
                        for y in got.iter_mut() {
                            let x = *y;
                            *y = $read(&buffer, position, delay_samples);
                            $write(&mut buffer, &mut position, x);
                        }

                        assert_eq!(got, want);
                        assert_eq!(buffer, want_buffer);
                        assert_eq!(position, want_position);
                    }
                }

                #[test]
                fn read_returns_the_sample_written_delay_samples_writes_ago() {
                    let mut buffer: [$t; 4] = [0.0; 4];
                    let mut position = 0;
                    for x in [1.0, 2.0, 3.0] {
                        $write(&mut buffer, &mut position, x);
                    }
                    assert_eq!(position, 3);
                    assert_eq!($read(&buffer, position, 1), 3.0);
                    assert_eq!($read(&buffer, position, 2), 2.0);
                    assert_eq!($read(&buffer, position, 3), 1.0);
                    // A delay of 0 reads the sample about to be overwritten (here the initial 0).
                    assert_eq!($read(&buffer, position, 0), 0.0);
                    // Reading writes nothing.
                    assert_eq!(buffer, [1.0, 2.0, 3.0, 0.0]);
                }

                #[test]
                fn write_wraps_position_and_reduces_it_mod_the_length() {
                    let mut buffer: [$t; 3] = [0.0; 3];
                    let mut position = 8; // 8 mod 3 = 2
                    $write(&mut buffer, &mut position, 5.0);
                    assert_eq!(buffer, [0.0, 0.0, 5.0]);
                    assert_eq!(position, 0);
                    $write(&mut buffer, &mut position, 6.0);
                    assert_eq!(buffer, [6.0, 0.0, 5.0]);
                    assert_eq!(position, 1);
                    // A position past the end is read mod L too.
                    assert_eq!($read(&buffer, 4, 1), 6.0);
                }

                #[test]
                fn interpolated_read_at_whole_delays_matches_read() {
                    let mut buffer: [$t; 11] = [0.0; 11];
                    let mut position = 0;
                    for k in 0..27 {
                        $write(&mut buffer, &mut position, (k as $t) * 0.37 - 3.0);
                        // Delays 2 to L - 2 = 9.
                        for d in 2..=9 {
                            let want = $read(&buffer, position, d);
                            let got = $read_interp(&buffer, position, d as f64);
                            assert_eq!(got, want, "delay {d} at position {position}");
                        }
                    }
                }

                #[test]
                fn interpolated_read_follows_a_cubic() {
                    // Write x(k) = cubic in k; cubic Lagrange reproduces it up to rounding.
                    let f = |k: f64| 0.001 * k * k * k - 0.02 * k * k + 0.3 * k - 1.0;
                    let mut buffer: [$t; 16] = [0.0; 16];
                    let mut position = 5;
                    for k in 0..40 {
                        $write(&mut buffer, &mut position, f(k as f64) as $t);
                    }
                    // The last write was k = 39, so delay j (j >= 1) holds x(40 - j).
                    for step in 0..=120 {
                        let d = 2.0 + (step as f64) * 0.1;
                        let got = $read_interp(&buffer, position, d) as f64;
                        let want = f(40.0 - d);
                        assert!((got - want).abs() < 1e-4, "delay {d}: {got} vs {want}");
                    }
                }

                #[test]
                fn interpolated_read_clamps_and_never_panics() {
                    let buffer: [$t; 8] = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
                    let position = 3;
                    let lo = $read(&buffer, position, 2);
                    let hi = $read(&buffer, position, 6);
                    for d in [-1.0, 0.0, 1.5, 2.0, f64::NAN, f64::NEG_INFINITY, -0.0] {
                        assert_eq!($read_interp(&buffer, position, d), lo, "delay {d}");
                    }
                    for d in [6.0, 6.5, 1.0e30, 1.0e300, f64::INFINITY] {
                        assert_eq!($read_interp(&buffer, position, d), hi, "delay {d}");
                    }
                    // Positions past the end are reduced mod L, as for read.
                    assert_eq!(
                        $read_interp(&buffer, position + 8 * 3, 3.25),
                        $read_interp(&buffer, position, 3.25)
                    );
                    // Too short: 0.
                    for len in 0..5 {
                        assert_eq!($read_interp(&buffer[..len], 2, 2.5), 0.0);
                    }
                    // Size bound (exact arithmetic gives at most 1.25 times the largest sample).
                    let ones: [$t; 8] = [1.0, -1.0, 1.0, -1.0, 1.0, -1.0, 1.0, -1.0];
                    for step in 0..=40 {
                        let d = 2.0 + (step as f64) * 0.1;
                        assert!($read_interp(&ones, 0, d).abs() <= 1.2501);
                    }
                }

                /// A buffer of length `L` filled with random samples, written one at a time,
                /// and its position.
                fn random_line<const L: usize>(rng: &mut Rng) -> ([$t; L], usize) {
                    let mut buffer: [$t; L] = [0.0; L];
                    let mut position = (rng.next() % 1000) as usize;
                    for _ in 0..(L + 3) {
                        $write(&mut buffer, &mut position, rng.sample() as $t);
                    }
                    (buffer, position)
                }

                #[test]
                fn read_with_input_at_zero_returns_the_input_bit_for_bit() {
                    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
                    let (mut buffer, position) = random_line::<9>(&mut rng);
                    // Even with samples that would make the formula NaN or infinite.
                    buffer[(position + 9 - 1) % 9] = <$t>::INFINITY;
                    buffer[(position + 9 - 2) % 9] = <$t>::NAN;
                    let inputs: [$t; 7] = [
                        1.5,
                        -0.0,
                        0.0,
                        -3.25,
                        <$t>::INFINITY,
                        <$t>::NEG_INFINITY,
                        <$t>::MIN_POSITIVE,
                    ];
                    let delays = [0.0, -0.0, -0.5, -7.0, f64::NEG_INFINITY, f64::NAN];
                    for x in inputs {
                        for d in delays {
                            let y = $read_interp_in(&buffer, position, d, x);
                            assert_eq!(y.to_bits(), x.to_bits(), "x {x}, delay {d}");
                        }
                    }
                    let x = <$t>::NAN;
                    assert!($read_interp_in(&buffer, position, 0.0, x).is_nan());
                }

                #[test]
                fn read_with_input_at_whole_delays_returns_the_stored_sample() {
                    let mut buffer: [$t; 11] = [0.0; 11];
                    let mut position = 3;
                    for k in 0..27 {
                        let x = (k as $t) * 0.37 - 3.0;
                        assert_eq!($read_interp_in(&buffer, position, 0.0, x), x);
                        // Delays 1 to L - 2 = 9.
                        for d in 1..=9 {
                            let want = $read(&buffer, position, d);
                            let got = $read_interp_in(&buffer, position, d as f64, x);
                            assert_eq!(got, want, "delay {d} at position {position}");
                        }
                        $write(&mut buffer, &mut position, x);
                    }
                }

                #[test]
                fn read_with_input_is_continuous_at_one_and_two() {
                    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
                    for _ in 0..200 {
                        let (buffer, position) = random_line::<12>(&mut rng);
                        let x = rng.sample() as $t;
                        for d in [1.0, 2.0] {
                            let at = $read_interp_in(&buffer, position, d, x) as f64;
                            for eps in [1.0e-3, 1.0e-2] {
                                for e in [d - eps, d + eps] {
                                    let y = $read_interp_in(&buffer, position, e, x) as f64;
                                    // The slope is at most a few times the largest sample (4).
                                    assert!(
                                        (y - at).abs() <= 40.0 * eps + 1.0e-5,
                                        "delay {e}: {y} vs {at} at {d}"
                                    );
                                }
                            }
                        }
                    }
                }

                #[test]
                fn read_with_input_from_two_up_is_read_interp_bit_for_bit() {
                    let mut rng = Rng(0x0123_4567_89ab_cdef);
                    for _ in 0..100 {
                        let (buffer, position) = random_line::<13>(&mut rng);
                        let x = rng.sample() as $t;
                        for _ in 0..50 {
                            // Delays from 2 to past the top of the range, L - 2 = 11.
                            let d = 2.0 + (rng.next() >> 11) as f64 / (1u64 << 53) as f64 * 14.0;
                            let want = $read_interp(&buffer, position, d);
                            let got = $read_interp_in(&buffer, position, d, x);
                            assert_eq!(got.to_bits(), want.to_bits(), "delay {d}");
                        }
                        for d in [2.0, 3.0, 11.0, 1.0e30, f64::MAX, f64::INFINITY] {
                            let want = $read_interp(&buffer, position, d);
                            let got = $read_interp_in(&buffer, position, d, x);
                            assert_eq!(got.to_bits(), want.to_bits(), "delay {d}");
                        }
                    }
                }

                #[test]
                fn read_with_input_below_two_is_one_cubic() {
                    // The cubic through the samples at delays 0 to 3, computed independently in
                    // f64.
                    let mut rng = Rng(0xdead_beef_cafe_f00d);
                    for _ in 0..100 {
                        let (buffer, position) = random_line::<8>(&mut rng);
                        let x = rng.sample() as $t;
                        let s = [
                            x as f64,
                            $read(&buffer, position, 1) as f64,
                            $read(&buffer, position, 2) as f64,
                            $read(&buffer, position, 3) as f64,
                        ];
                        for step in 0..=33 {
                            let d = (step as f64) * 0.06;
                            let z = d;
                            let want = -(z - 1.0) * (z - 2.0) * (z - 3.0) / 6.0 * s[0]
                                + z * (z - 2.0) * (z - 3.0) / 2.0 * s[1]
                                - z * (z - 1.0) * (z - 3.0) / 2.0 * s[2]
                                + z * (z - 1.0) * (z - 2.0) / 6.0 * s[3];
                            let got = $read_interp_in(&buffer, position, d, x) as f64;
                            let tol = 40.0 * <$t>::EPSILON as f64;
                            assert!((got - want).abs() <= tol, "delay {d}: {got} vs {want}");
                        }
                    }
                }

                #[test]
                fn read_with_input_follows_a_cubic_from_delay_zero() {
                    let f = |k: f64| 0.001 * k * k * k - 0.02 * k * k + 0.3 * k - 1.0;
                    let mut buffer: [$t; 16] = [0.0; 16];
                    let mut position = 5;
                    for k in 0..40 {
                        $write(&mut buffer, &mut position, f(k as f64) as $t);
                    }
                    let x = f(40.0) as $t;
                    for step in 0..=140 {
                        let d = (step as f64) * 0.1;
                        let got = $read_interp_in(&buffer, position, d, x) as f64;
                        let want = f(40.0 - d);
                        // The largest sample is about 44.
                        let tol = 400.0 * <$t>::EPSILON as f64;
                        assert!((got - want).abs() < tol, "delay {d}: {got} vs {want}");
                    }
                }

                #[test]
                fn read_with_input_size_stays_within_its_bound() {
                    // Below a delay of 1 the exact formula is at most 1.64 times the largest
                    // sample; samples with the signs of the weights come within 0.01 of that.
                    let ones: [$t; 8] = [1.0, -1.0, 1.0, -1.0, 1.0, -1.0, 1.0, -1.0];
                    let mut largest: $t = 0.0;
                    for step in 0..=100 {
                        let y = $read_interp_in(&ones, 0, (step as f64) * 0.01, -1.0).abs();
                        assert!(y <= 1.64, "{y}");
                        largest = if y > largest { y } else { largest };
                    }
                    assert!(largest >= 1.63, "{largest}");
                }

                #[test]
                fn read_with_input_between_one_and_two_uses_the_input_once() {
                    // The formula on the points (x, x1, x2, x3), computed independently in f64,
                    // with x far from the buffer's samples so a wrong first point shows.
                    let mut rng = Rng(0x5851_f42d_4c95_7f2d);
                    for _ in 0..100 {
                        let (buffer, position) = random_line::<9>(&mut rng);
                        let x = (rng.sample() + 20.0) as $t;
                        let xf = x as f64;
                        let x1 = $read(&buffer, position, 1) as f64;
                        let x2 = $read(&buffer, position, 2) as f64;
                        let x3 = $read(&buffer, position, 3) as f64;
                        for step in 1..=19 {
                            let d = 1.0 + (step as f64) * 0.05;
                            let t = d - 1.0;
                            let want = -(t * (t - 1.0) * (t - 2.0)) / 6.0 * xf
                                + (t + 1.0) * (t - 1.0) * (t - 2.0) / 2.0 * x1
                                - (t + 1.0) * t * (t - 2.0) / 2.0 * x2
                                + (t + 1.0) * t * (t - 1.0) / 6.0 * x3;
                            let got = $read_interp_in(&buffer, position, d, x) as f64;
                            assert!((got - want).abs() <= 1.0e-4, "delay {d}: {got} vs {want}");
                        }
                    }
                }

                #[test]
                fn read_with_input_clamps_and_never_panics() {
                    let buffer: [$t; 8] = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
                    let position = 3;
                    let x = 9.5;
                    let hi = $read(&buffer, position, 6);
                    for d in [6.0, 6.5, 7.0, 1.0e30, f64::MAX, f64::INFINITY] {
                        assert_eq!($read_interp_in(&buffer, position, d, x), hi, "delay {d}");
                    }
                    for d in [-1.0, -0.0, 0.0, f64::NAN, f64::NEG_INFINITY, -1.0e30] {
                        assert_eq!($read_interp_in(&buffer, position, d, x), x, "delay {d}");
                    }
                    // Positions past the end are reduced mod L, as for read.
                    for d in [0.25, 1.5, 3.25] {
                        assert_eq!(
                            $read_interp_in(&buffer, position + 8 * 3, d, x),
                            $read_interp_in(&buffer, position, d, x)
                        );
                    }
                    // Too short: 0, at every delay.
                    for len in 0..5 {
                        for d in [0.0, 0.5, 1.0, 2.5, f64::NAN, f64::INFINITY] {
                            assert_eq!($read_interp_in(&buffer[..len], 2, d, x), 0.0);
                        }
                    }
                    // Any position and delay, on the shortest buffer and with huge positions.
                    let mut rng = Rng(7);
                    for _ in 0..2000 {
                        let p = rng.next() as usize;
                        let d = f64::from_bits(rng.next());
                        let _ = $read_interp_in(&buffer[..5], p, d, x);
                        let _ = $read_interp_in(&buffer, usize::MAX - (p % 4), d, x);
                    }
                }

                #[test]
                fn read_and_write_on_an_empty_buffer() {
                    let mut position = 5;
                    assert_eq!($read(&[], position, 2), 0.0);
                    $write(&mut [], &mut position, 1.0);
                    assert_eq!(position, 5);
                }
            }
        };
    }

    delay_tests!(
        f64_tests,
        f64,
        process_f64,
        read_f64,
        write_f64,
        read_interp_f64,
        read_interp_with_input_f64
    );
    delay_tests!(
        f32_tests,
        f32,
        process_f32,
        read_f32,
        write_f32,
        read_interp_f32,
        read_interp_with_input_f32
    );

    #[test]
    fn interpolated_read_in_f32_is_as_accurate_at_long_delays_as_at_short_ones() {
        const L: usize = 100_000;
        let mut rng = Rng(0x1234_5678_9abc_def1);
        let mut buffer = [0.0_f32; L];
        for x in buffer.iter_mut() {
            *x = rng.sample() as f32;
        }
        for base in [3.0, 100.0, 24_000.0, 96_000.0] {
            for k in 0..20_000 {
                // A slowly moving delay.
                let (position, d) = (k * 7, base + k as f64 * 0.000_37);
                let n = d as usize;
                // The same four samples at delays 2 to 5 of a short `f64` line, read at the same
                // fraction.
                let mut short = [0.0_f64; 8];
                for j in 2..=5 {
                    short[8 - j] = f64::from(read_f32(&buffer, position, n + j - 3));
                }
                let want = read_interp_f64(&short, 0, 3.0 + (d - n as f64));
                let x = rng.sample() as f32;
                for got in [
                    read_interp_f32(&buffer, position, d),
                    read_interp_with_input_f32(&buffer, position, d, x),
                ] {
                    // The samples are at most 4 in size, so one rounding is about 2.4e-7.
                    let e = (f64::from(got) - want).abs();
                    assert!(e <= 3.0e-6, "delay {d}: {got} vs {want}");
                }
            }
        }
    }
}
