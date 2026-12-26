//! Biquad (second-order) filter, in transposed direct form II (`step_f64`, `process_f64`) and in
//! direct form I (`step_df1_f64`, `process_df1_f64`), with cascades and per-sample coefficients in
//! direct form I.
//!
//! With the coefficients normalized so that `a0 = 1`, the filter is the textbook recurrence
//!
//! `y[n] = b0·x[n] + b1·x[n-1] + b2·x[n-2] - a1·y[n-1] - a2·y[n-2]`.
//!
//! Transposed direct form II computes it with two state values per channel:
//!
//! ```text
//! y  = b0·x + s1
//! s1 = b1·x - a1·y + s2
//! s2 = b2·x - a2·y
//! ```
//!
//! In exact arithmetic the two forms give the same output when the starting state matches the
//! textbook form's history, in particular from zero state and zero history
//! (`biquad.filt_real_eq_df1_real`, `biquad.filt_real_eq_df1_real_zero`). In floating point they
//! can round differently (worked out outside Lean, not proved). `step_f64` computes exactly the
//! steps above, in that order and grouping (`s1 = (b1·x - a1·y) + s2`), with no fused
//! multiply-add (`biquad.step_f64_eq`, `biquad.step_f32_eq`, under the assumptions in
//! `proofs/README.md`). Other code doing the same operations in the same order, also without
//! fused multiply-add, given the same rounding mode and subnormal handling, gets the same output,
//! NaN bit patterns aside (follows from IEEE 754 rounding, not proved).
//!
//! With the `std` feature, `step_fma_f64` / `process_fma_f64` (and the `f32` ones) compute
//! the same steps with fused multiply-adds, in the grouping their documentation gives
//! (`biquad.step_fma_f64_eq`), with the same whole-block error bounds
//! (`biquad.process_fma_f64_block_error`). `step_df1_fma_f64` and its block functions do the same
//! steps as the unfused direct form I functions, with fused multiply-adds
//! (`biquad.step_df1_fma_f64_eq`); `process_df1_fma_f64` has the same whole-block error bound as
//! `process_df1_f64` (`biquad.process_df1_fma_f64_block_error`). Where the build cannot assume a
//! fused multiply-add instruction, `mul_add` is expected to be a call to the C library's `fma`,
//! which can be much slower (expected, not measured).
//!
//! One set of coefficients can be shared by several channels, each with its own state. The
//! coefficients can change between calls; the state is kept.
//!
//! Coefficients can come from an analog section by the bilinear transform, or from the band-pass
//! and magnitude-matched formulas below, all in `f64`. For `f32` audio, use them with the `mixed`
//! functions (the next section). The filter is stable when both poles are inside the unit circle,
//! that is when `|a2| < 1` and `|a1| < 1 + a2` (a standard result, not proved in Lean). Proved in
//! Lean: for distinct real poles, these two inequalities hold exactly when both poles are inside
//! the unit circle (`biquad.realPoles_lt_one_iff`); and for poles inside the unit circle, the
//! proofs supply the `Contraction` the error-bound theorems need (`biquad.complexPolesContraction`,
//! `biquad.realPolesContraction`, `biquad.repeatedPoleContraction`, `biquad.closePolesContraction`,
//! in `Biquad/Contraction.lean`).
//!
//! # f32 audio with f64 inside
//!
//! `step_mixed_f32`, `process_mixed_f32`, `step_df1_mixed_f32`, `process_df1_mixed_f32`,
//! `process_df1_cascade_mixed_f32` and `process_df1_varying_mixed_f32` filter `f32` samples with
//! [`CoeffsF64`] and `f64` state. Each sample is converted to `f64`, which is exact, filtered by
//! the `f64` step, and rounded to `f32` once at the end; a cascade rounds only after its last
//! section (`biquad.process_mixed_f32_spec`, `biquad.process_df1_cascade_mixed_f32_spec`). With the
//! `std` feature, the `mixed_fma` functions do the same with the fused steps.
//!
//! Proved in Lean, for one section with fixed coefficients: with `Δ` the whole-block error bound of
//! the `f64` filter, every output is within `Δ + (u·(|e| + Δ) + η)` of the exact output `e`, with
//! `u` = 2⁻²⁴ and `η` = 2⁻¹⁵⁰, for a block of any length, under the conditions in
//! `proofs/README.md` (`biquad.process_mixed_f32_block_error_of_inputs`,
//! `biquad.process_df1_mixed_f32_block_error_of_inputs`).
//!
//! Prefer these to the functions that take [`CoeffsF32`], which hold the coefficients and the state
//! in `f32` too. At low cutoffs the poles are close to `z = 1`, and rounding the coefficients to
//! `f32` can move them onto or outside the unit circle (worked out outside Lean, not proved; see
//! "Observations" in `proofs/README.md`). One case is proved for specific stored values: the
//! binary32 coefficients in `lowPass1Hz_f32`, which are those of a 1 Hz Butterworth low-pass at
//! 48 kHz (worked out outside Lean, not proved), have a pole at exactly 1
//! (`biquad.lowPass1Hz_pole_one_f32`).
//!
//! # Direct form I
//!
//! `step_df1_f64` computes the recurrence at the top directly. Its state [`Df1StateF64`] is the
//! previous two inputs and outputs, and one step is
//!
//! ```text
//! y = (((b0·x + b1·x1) + b2·x2) - a1·y1) - a2·y2
//! new state: x1 = x, x2 = old x1, y1 = y, y2 = old y1
//! ```
//!
//! each operation rounded, in that order (`biquad.step_df1_f64_eq`). The form is the textbook one
//! (A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, Prentice Hall,
//! "Structures for Discrete-Time Systems"; J. O. Smith III, *Introduction to Digital Filters with
//! Audio Applications*, W3K Publishing, 2007, "Direct-Form I"). `process_df1_f64` runs a block,
//! `process_df1_cascade_f64` runs several sections in series, and `process_df1_varying_f64` takes
//! one set of coefficients per sample.
//!
//! **Changing coefficients.** The state is the signal, whatever the coefficients
//! (`biquad.step_df1_f64_state`), so prefer this form when the coefficients change while the filter
//! runs: every output is the step's formula with that sample's coefficients applied to the actual
//! previous inputs and outputs (`biquad.process_df1_varying_f64_signal`). The transposed form's
//! state holds sums made with the old coefficients, so after a change its output is in general not
//! that (worked out outside Lean, not proved). Neither form is claimed to be stable while its
//! coefficients change: a direct form can be unstable then, even if every set of coefficients is
//! stable (a standard result, not proved in Lean: J. Laroche, "On the Stability of Time-Varying
//! Recursive Filters", *J. Audio Eng. Soc.* 55(6), 2007; A. Wishnick, "Time-Varying Filters for
//! Musical Applications", *Proc. DAFx-14*, 2014, section 2). No error bound is proved for changing
//! coefficients, and nothing about clicks when they change.
//!
//! Also proved, for the `f64` and `f32` functions, fused or not:
//!
//! - **Blocks join.** Two blocks in turn give the outputs and final state of one block holding both
//!   (`biquad.process_df1_f64_append`, `biquad.process_df1_cascade_f64_append`, and
//!   `biquad.process_df1_varying_f64_append` when the first block has one set of coefficients per
//!   sample).
//! - **A cascade is its sections in turn**, each filtering the output of the one before
//!   (`biquad.process_df1_cascade_f64_spec`, `biquad.process_df1_cascade_f64_append_sections`).
//! - **Whole-block error bound**, for one section with fixed coefficients: every output is within a
//!   stated distance of the recurrence in exact arithmetic, under the conditions in
//!   `proofs/README.md` (`biquad.process_df1_f64_block_error`,
//!   `biquad.process_df1_f64_block_error_of_inputs`). The same `Contraction`s serve both forms.
//!
//! # Coefficients from an analog section: the bilinear transform
//!
//! [`CoeffsF64::bilinear`] turns an analog section [`analog::SectionF64`],
//! `H(s) = (n2·s² + n1·s + n0)/(d2·s² + d1·s + d0)` with `s` normalized so that `s = j` (`j` the
//! imaginary unit) is the frequency `freq_hz`, into coefficients at `sample_rate_hz`. With
//! `ω0 = 2π·freq_hz/sample_rate_hz` and `K = tan(ω0/2)` it substitutes
//! `s = (1/K)·(1 - z⁻¹)/(1 + z⁻¹)`: the bilinear transform, prewarped so that `freq_hz` lands
//! exactly (J. O. Smith III, *Introduction to Digital Filters with Audio Applications*, W3K
//! Publishing, 2007, "Bilinear Transformation" and "Frequency Warping"; R. Bristow-Johnson,
//! *Audio EQ Cookbook*, ed. R. Toy, W3C Working Group Note, 8 June 2021, the normalized form in
//! the text after its coefficient formulas). With `a0 = d2 + d1·K + d0·K²`:
//!
//! ```text
//! b0 = (n2 + n1·K + n0·K²)/a0    b1 = 2·(n0·K² - n2)/a0    b2 = (n2 - n1·K + n0·K²)/a0
//! a1 = 2·(d0·K² - d2)/a0         a2 = (d2 - d1·K + d0·K²)/a0
//! ```
//!
//! [`CoeffsF64::bilinear1`] does the same for a first-order section, reading only `n1`, `n0`,
//! `d1` and `d0`: with `a0 = d1 + d0·K`, `b0 = (n1 + n0·K)/a0`, `b1 = (n0·K - n1)/a0`,
//! `a1 = (d0·K - d1)/a0` and `b2 = a2 = 0`. `bilinear` uses the same formulas when `n2` and `d2`
//! are both 0 (compare equal to `0.0`): the second-order ones would add a pole at `z = -1` and a
//! zero there to cancel it (`biquad.bilinear_real_sums`), which rounding need not do.
//! For the same reason, when `n1` and `d1` are both 0 too, `bilinear1` returns the constant
//! `b0 = n0/d0`, with the other coefficients 0.
//!
//! Both compute the operations their documentation lists, in that order, with libm's `tan`,
//! and never panic, for any arguments (`biquad.CoeffsF64.bilinear_eq`,
//! `biquad.CoeffsF64.bilinear1_eq`, under the assumptions in `proofs/README.md`, where libm's `tan`
//! is an unknown function that always returns).
//!
//! For a first-order section, one whose `n2` and `d2` are zeros, `bilinear` returns what
//! `bilinear1` does, with `b2 = a2 = 0` (`biquad.bilinear_first_order_f64`), and the stored
//! coefficients are stable: when `d1`, `d0` and the computed `k` are finite and above 0 and the
//! computed `d0 * k` and `d1 + d0 * k` are finite, `|a1| <= 1`, and `|a1| < 1` when also `4u·d1 <=
//! P` and `4u·P <= d1`, `P` the value of the computed `d0 * k` and `u` = 2⁻⁵³
//! (`biquad.bilinear1_stable_f64`). A constant section, one whose `n1` and `d1` are zeros too,
//! gives `b0 = n0 / d0` and `b1 = b2 = a1 = a2 = 0` (`biquad.bilinear_constant_f64`).
//!
//! Proved in Lean of the formulas above in exact arithmetic, for real coefficients and a real
//! `K`, when `a0 ≠ 0` (`proofs/ConjureDSPLib/Biquad/Exact.lean`):
//!
//! - **It is the bilinear transform.** For `K ≠ 0` and every complex `z ≠ 0, -1` at which `H`'s
//!   denominator is nonzero, `(b0 + b1·z⁻¹ + b2·z⁻²)/(1 + a1·z⁻¹ + a2·z⁻²) = H(s)` with
//!   `s = (1/K)·(1 - z⁻¹)/(1 + z⁻¹)` (`biquad.bilinear_real_transfer`).
//! - **DC and Nyquist.** `(b0 + b1 + b2)/(1 + a1 + a2) = n0/d0` (for `K ≠ 0` and `d0 ≠ 0`) and
//!   `(b0 - b1 + b2)/(1 - a1 + a2) = n2/d2` (for `d2 ≠ 0`) (`biquad.bilinear_real_dc`,
//!   `biquad.bilinear_real_nyquist`): the gains at `z = 1` and `z = -1` are `H(0)` and the limit
//!   of `H(jω)` as `ω → ∞` (`analog.transfer_real_zero`,
//!   `analog.cookbook.tendsto_transfer_real_atTop`).
//! - **The matching frequency.** For `0 < ω0 < π` and `K = tan(ω0/2)`, the response at
//!   `z = e^{jω0}` is `H(j)`, when `H`'s denominator at `j` is nonzero
//!   (`biquad.bilinear_real_match`).
//! - **Stability carries over.** For `K > 0` and `d2, d1, d0 > 0`, `|a2| < 1` and
//!   `|a1| < 1 + a2` (`biquad.bilinear_real_stable`), the stability conditions above.
//! - **First order.** The same for `bilinear1`, with `(n1·s + n0)/(d1·s + d0)` in place of `H`,
//!   `(b0 + b1)/(1 + a1) = n0/d0` (for `K ≠ 0` and `d0 ≠ 0`), `(b0 - b1)/(1 - a1) = n1/d1` (for
//!   `d1 ≠ 0`), and `|a1| < 1` for `K > 0` and `d1, d0 > 0` (`biquad.bilinear1_real_transfer`,
//!   `biquad.bilinear1_real_dc`, `biquad.bilinear1_real_nyquist`, `biquad.bilinear1_real_match`,
//!   `biquad.bilinear1_real_stable`); and for `n2 = d2 = 0`, `K ≠ 0` and `d1 + d0·K ≠ 0` it has the
//!   transfer function of the second-order formulas at every `z ≠ -1`
//!   (`biquad.bilinear_real_first_order`).
//!
//! Not proved: the frequency response of the stored floating-point coefficients, that rounding
//! keeps the poles of a second-order section inside the unit circle, and anything that depends on
//! how accurate libm's `tan` is.
//!
//! Intended arguments: `0 < freq_hz < sample_rate_hz / 2`, and finite section coefficients with `a0
//! ≠ 0`. Nothing is checked. Outside these ranges the coefficients may be infinite or NaN: `a0 = 0`
//! divides by zero (follows from IEEE 754 rounding, not proved; checked by the tests), and a NaN
//! `freq_hz` or `sample_rate_hz` gives NaN coefficients, but `bilinear1`'s `b2 = a2 = 0` and those
//! of a constant section (a property of the code, not proved; checked by the tests). At 0 Hz, `K =
//! 0`, and a section with finite coefficients and `d2 ≠ 0` gets `a1 = -2` and `a2 = 1`, both poles
//! at `z = 1` (worked out outside Lean, not proved; checked by the tests for one section). At or
//! above `sample_rate_hz / 2`, `K` can be very large or of either sign, and the result is not the
//! intended filter (worked out outside Lean, not proved).
//!
//! # Band-pass with constant 0 dB peak gain
//!
//! [`CoeffsF64::band_pass`] is the band-pass "BPF (constant 0 dB peak gain)" of the *Audio EQ
//! Cookbook* (cited above; <https://www.w3.org/TR/audio-eq-cookbook/>). With
//! `ω0 = 2π·center_hz/sample_rate_hz` and `α = sin(ω0)/(2Q)`:
//!
//! ```text
//! b0 = α/(1 + α)               b1 = 0    b2 = -α/(1 + α)
//! a1 = -2·cos(ω0)/(1 + α)      a2 = (1 - α)/(1 + α)
//! ```
//!
//! It computes the operations its documentation lists, in that order, with libm's `sin` and `cos`,
//! and never panics, for any arguments (`biquad.CoeffsF64.band_pass_eq`, under the assumptions in
//! `proofs/README.md`, where they are unknown functions that always return). The stored
//! coefficients have `b1 = 0` and `b2 = -b0` for any arguments (`biquad.CoeffsF64.band_pass_num`).
//!
//! Proved in Lean of the formulas above in exact arithmetic, for `0 < ω0 < π` and `Q > 0`
//! (`proofs/ConjureDSPLib/Biquad/CookbookExact.lean`):
//!
//! - **Unit gain at the center.** The response at `z = e^{jω0}` is 1, so the phase there is 0 too
//!   (`biquad.bandPass_real_center`), and the magnitude at `z = e^{jω}` is at most 1 for every
//!   real `ω` (`biquad.bandPass_real_norm_le_one`).
//! - **Zeros at DC and Nyquist.** The response is 0 at `z = 1` and `z = -1`
//!   (`biquad.bandPass_real_dc`, `biquad.bandPass_real_nyquist`).
//! - **Stable.** `|a2| < 1` and `|a1| < 1 + a2` (`biquad.bandPass_real_stable`).
//! - **It is the bilinear transform.** The coefficients equal those of the bilinear transform
//!   above, with `K = tan(ω0/2)`, of `(s/Q)/(s² + s/Q + 1)`
//!   ([`analog::cookbook::band_pass_peak_f64`]) (`biquad.bandPass_real_eq_bilinear`).
//!
//! The gain is `1/√2` (-3 dB) at the two frequencies `0 < ω < π` with `|x - 1/x| = 1/Q`, where
//! `x = tan(ω/2)/tan(ω0/2)` (worked out outside Lean, not proved).
//!
//! Not proved: the frequency response of the stored floating-point coefficients, that rounding
//! keeps the poles inside the unit circle, and anything that depends on how accurate libm's `sin`
//! and `cos` are.
//!
//! Intended arguments: `0 < center_hz < sample_rate_hz / 2`, and a finite `q > 0`. Nothing is
//! checked. Outside these ranges the coefficients may be infinite or NaN: at 1 kHz and 48 kHz,
//! `q = 0` makes `α` infinite and `b0`, `b2` and `a2` NaN, and a NaN argument makes every
//! coefficient but `b1` NaN (follows from IEEE 754 rounding, not proved; checked by the tests). A
//! positive `q` so small that `α` overflows does the same as `q = 0` (worked out outside Lean,
//! not proved). They can also be finite but unstable: 30 kHz at 48 kHz with `q = 1` gives
//! `a2 ≈ 2.09` (measured, not proved).
//!
//! # Magnitude-matched designs
//!
//! The bilinear transform squeezes the response near Nyquist, half the sample rate (a standard
//! result, not proved in Lean). The `matched_*` functions instead follow M. Vicanek, "Matched
//! Second Order Digital Filters", technical note, 14 February 2016
//! (<https://www.vicanek.de/articles/BiquadFits.pdf>; equation and section numbers are his): the
//! poles come from the analog ones by impulse invariance, and the numerator is chosen so that the
//! magnitude equals the analog prototype's at a few frequencies, in exact arithmetic.
//!
//! With `ω0 = 2π·freq_hz/sample_rate_hz` and the damping ratio `ζ = 1/(2Q)` (Vicanek's `q`), the
//! poles are (eq. (12))
//!
//! ```text
//! a1 = -2·e^(-ζω0)·cos(√(1 - ζ²)·ω0)     if ζ <= 1        a2 = e^(-2ζω0)
//! a1 = -2·e^(-ζω0)·cosh(√(ζ² - 1)·ω0)    if ζ > 1
//! ```
//!
//! and, with `φ1 = sin²(ω/2)`, `φ0 = 1 - φ1` and `φ2 = 4·φ0·φ1`, the squared magnitude at
//! `z = e^{jω}` is (eqs. (25) to (27))
//!
//! ```text
//! |H|² = (B0·φ0 + B1·φ1 + B2·φ2)/(A0·φ0 + A1·φ1 + A2·φ2)
//! A0 = (1 + a1 + a2)²      A1 = (1 - a1 + a2)²      A2 = -4·a2
//! B0 = (b0 + b1 + b2)²     B1 = (b0 - b1 + b2)²     B2 = -4·b0·b2
//! ```
//!
//! Below, the `φ`s are at `ω0`, `P = A0·φ0 + A1·φ1 + A2·φ2` and
//! `S = -A0 + A1 + 4·(φ0 - φ1)·A2`. The designs of section 4 match at DC and at `ω0`, in exact
//! arithmetic:
//!
//! - [`CoeffsF64::matched_low_pass`] (eqs. (31) to (34)): `B1 = (P·Q² - A0·φ0)/φ1`,
//!   `b0 = (1 + a1 + a2 + √B1)/2`, `b1 = 1 + a1 + a2 - b0`, `b2 = 0`.
//! - [`CoeffsF64::matched_high_pass`] (eq. (36)): `b0 = Q·√P/(4·φ1)`, `b1 = -2·b0`, `b2 = b0`.
//! - [`CoeffsF64::matched_band_pass`] (eqs. (39) to (41)): `B2 = (P - S·φ1)/(4·φ1²)`,
//!   `B1 = S + 4·(φ1 - φ0)·B2`, `b1 = -√B1/2`, `b0 = (√(B2 + b1²) - b1)/2`, `b2 = -b0 - b1`.
//! - [`CoeffsF64::matched_peak`] (eqs. (44), (45), (29)), with the gain
//!   `G = 10^(gain_db/20)` and `ζ = 1/(2·√G·Q)` (the resonance of eq. (42)'s denominator, worked
//!   out outside Lean, not proved): `B0 = A0`, `B2 = (P·G² - S·G²·φ1 - A0)/(4·φ1²)`,
//!   `B1 = S·G² + A0 + 4·(φ1 - φ0)·B2`, and with `W = (√B0 + √B1)/2`:
//!   `b0 = (W + √(W² + B2))/2`, `b1 = (√B0 - √B1)/2`, `b2 = -B2/(4·b0)`.
//!
//! The simpler fits of section 5 match at DC and at Nyquist, with `f0 = ω0/π` (the frequency as a
//! fraction of Nyquist) and `D = √((1 - f0²)² + f0²/Q²)`:
//!
//! - [`CoeffsF64::matched_low_pass_simple`] (eqs. (46), (47)): `r1 = (1 - a1 + a2)·f0²/D`,
//!   `b0 = (1 + a1 + a2 + r1)/2`, `b1 = 1 + a1 + a2 - b0`, `b2 = 0`.
//! - [`CoeffsF64::matched_high_pass_simple`] (eqs. (48), (49)): `b0 = (1 - a1 + a2)/(4·D)`,
//!   `b1 = -2·b0`, `b2 = b0`.
//! - [`CoeffsF64::matched_band_pass_simple`] (eqs. (50), (51)): `r0 = (1 + a1 + a2)/(π·f0·Q)`,
//!   `r1 = (1 - a1 + a2)·(f0/Q)/D`, `b1 = -r1/2`, `b0 = (r0 - b1)/2`, `b2 = -b0 - b1`.
//!
//! These formulas cancel at low cutoffs and at high `Q`, so the code computes them rearranged. With
//! `e = e^(-ζω0)`, `m = (1 - e)²`, `D = 1 + a1 + a2 - 4·e·φ1` and `δ = D/(2·φ1)`, which is in
//! `[0, m]` (`biquad.matchedDelta_real_mem`), the band-pass has
//!
//! ```text
//! B1 = 4·(m - δ)·(φ0·(m + δ + 4e) + φ1·(m - δ))        B2 = δ·(δ + 4e)
//! ```
//!
//! and the peaking EQ, from this `B1` and `B2` at its own `ζ` and with `h = (1 + a1 + a2)/(2·φ1)`,
//! has `G²·B1 + (2·φ0·h)²` and `G²·B2 - h²`. For `ζ <= 1`, `D` is computed as
//! `m - 4·e·sin(k·ω0/2)·sin((ζ²/k)·ω0/2)` with `k = 1 + √(1 - ζ²)`. The code also keeps `δ` in
//! `[0, m]`, the low-pass's `B1` at 0 or above, `a2` in `[0, 1 - 2^-53]`, and then `a1` in
//! `[-l, l]` with `l = 1 + a2 - 2^-52`.
//!
//! In exact arithmetic, for `0 < ω0 < π`, `Q > 0` and `G > 0`, these limits change nothing, except
//! that `a1` moves by at most `2^-52` (`biquad.matchedA1Code_real_close`), and not at all where
//! `1 + a1 + a2` and `1 - a1 + a2` are at least `2^-52`; there the code's formulas have the same
//! values as the ones above (`biquad.matchedLowPassCode_real_eq`,
//! `biquad.matchedHighPassCode_real_eq`, `biquad.matchedBandPassCode_real_eq`,
//! `biquad.matchedPeakCode_real_eq`, and `biquad.matchedA1Code_real_eq` for `a1`).
//!
//! Each function computes the operations its documentation lists, in that order, in `f64`, with
//! libm's functions, and never panics, for any arguments (`biquad.CoeffsF64.matched_low_pass_eq`
//! and one for each other design, under the assumptions in `proofs/README.md`, where libm's
//! functions are unknown functions that always return).
//!
//! **The stored coefficients are stable.** For all arguments, if the stored `a1` and `a2` of a
//! design are not NaN, they are finite, `|a2| < 1` and `|a1| < 1 + a2`, whatever libm's functions
//! return (`biquad.CoeffsF64.matched_low_pass_stable`, and one for each other design). That
//! this puts the poles inside the unit circle is a standard result, not proved in Lean.
//!
//! Proved in Lean of the formulas above in exact arithmetic
//! (`proofs/ConjureDSPLib/Biquad/MatchedExact.lean`), for `0 < ω0 < π`, `Q > 0` and `G > 0`:
//!
//! - **Magnitude.** The formula for `|H|²` above, for any real coefficients and every real `ω`
//!   where its denominator is not 0 (`biquad.norm_zTransfer_real_sq`).
//! - **Stable.** `|a2| < 1` and `|a1| < 1 + a2`, for every `ζ > 0`
//!   (`biquad.matched_real_stable`).
//! - **Square roots.** Their arguments are not negative: `B1` of the low-pass
//!   (`biquad.matchedLowPassB1_real_nonneg`), `B1` and `B2` of the band-pass
//!   (`biquad.matchedBandPass_real_nonneg`), `B1` and `W² + B2` of the peaking EQ
//!   (`biquad.matchedPeak_real_nonneg`), and `P` of the high-pass, which is positive
//!   (`biquad.matchedHighPass_real_cutoff`).
//! - **Low-pass.** Gain 1 at DC (`biquad.matchedLowPass_real_dc`), and gain `Q` at `ω0`
//!   (`biquad.matchedLowPass_real_cutoff`).
//! - **High-pass.** A double zero at DC (`biquad.matchedHighPass_real_dc`), and gain `Q` at `ω0`
//!   (`biquad.matchedHighPass_real_cutoff`).
//! - **Band-pass.** Response 0 at DC (`biquad.matchedBandPass_real_dc`), and gain 1 at `ω0`, where
//!   `|H|²` has zero slope (`biquad.matchedBandPass_real_center`).
//! - **Peaking EQ.** Response 1 at DC, and gain `G` at `ω0`, where `|H|²` has zero slope
//!   (`biquad.matchedPeak_real_match`). At 0 dB (`G = 1`) the numerator equals the denominator
//!   (`biquad.matchedPeak_real_flat`). For any `B0, B1 >= 0` with `W² + B2 >= 0` and `b0 ≠ 0`, eq.
//!   (29) gives a numerator with exactly those `B0`, `B1` and `B2`
//!   (`biquad.matchedNum_real_inverts`), and it is minimum phase (eq. (28): `b0 > |b2|` and
//!   `b0 + b2 > |b1|`) exactly when `B0`, `B1` and `W² + B2` are positive
//!   (`biquad.matchedNum_real_minPhase_iff`).
//! - **Simpler fits.** The low-pass has response 1 at DC, the high-pass a double zero there, and
//!   the band-pass response 0 there with the analog band-pass's slope; and each has its analog
//!   prototype's magnitude at Nyquist (`biquad.matchedLowPassSimple_real_match`,
//!   `biquad.matchedHighPassSimple_real_match`, `biquad.matchedBandPassSimple_real_match`).
//!
//! Not proved: how close the response is to the analog one at other frequencies; the frequency
//! response of the stored coefficients; that they are finite; and anything that depends on libm's
//! accuracy. The tests check the following (measured, not proved):
//!
//! - For cutoffs of 0.0512, 0.128, 0.32 and 0.8 of Nyquist, up to Nyquist, the low-pass, high-pass
//!   and band-pass with `Q = 3` are within 3.2, 2.5 and 2.3 dB of the analog magnitude, and the
//!   peaking EQ with `Q = 1` and -20 dB within 4.0 dB; the simpler low-pass, high-pass and
//!   band-pass with `Q = 3` within 1.5, 5.0 and 1.9 dB. The bilinear transform's low-pass and
//!   band-pass are more than 18 dB below the analog magnitude at 0.95 of Nyquist.
//! - On a grid of `ω0` from 1e-9 to just under `π`, `Q` from 0.03 to 10,000 and gains from -60 to
//!   60 dB, all stored coefficients are finite. The gain at `ω0` of the section-4
//!   designs is within 2e-3 of the exact one, relative to it, at cutoffs of at least 1e-6 of the
//!   sample rate, and for the peaking EQ of at least 1e-5. Below that, the `f64` numbers nearest
//!   `a1` and `a2` can be too far apart to place the poles, whichever way they are computed.
//!
//! Intended arguments: `0 < freq_hz < sample_rate_hz / 2`, a finite `q > 0`, and a finite
//! `gain_db`. Nothing is checked. Outside these ranges the coefficients may be infinite or NaN: a
//! NaN frequency, rate or `q` makes every coefficient NaN but the low-passes' `b2 = 0`, and at
//! 0 Hz the exact poles are both at `z = 1` and the section-4 numerators have a NaN `b0` (follows
//! from IEEE 754 rounding, not proved; checked by the tests).
//!
//! Flushing subnormal numbers to zero is the caller's job (if the caller turns on the processor's
//! flush-to-zero mode, the error bounds are not proved for that mode; see `proofs/README.md`).
//!
//! Call these through the module, as `biquad::process_mixed_f32`.

use crate::analog;
use core::f64::consts::PI as PI_F64;

mod cookbook;
mod matched;

/// Biquad coefficients in `f64`, normalized so that `a0 = 1`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CoeffsF64 {
    /// Feed-forward coefficient of `x[n]`.
    pub b0: f64,
    /// Feed-forward coefficient of `x[n-1]`.
    pub b1: f64,
    /// Feed-forward coefficient of `x[n-2]`.
    pub b2: f64,
    /// Feedback coefficient of `y[n-1]` (subtracted).
    pub a1: f64,
    /// Feedback coefficient of `y[n-2]` (subtracted).
    pub a2: f64,
}

impl CoeffsF64 {
    /// Coefficients `b0 = 1`, all others 0. From the zero state, every finite nonzero input and
    /// `+0.0` pass through unchanged, bit for bit. `-0.0` comes out as `+0.0` or `-0.0`,
    /// depending on the inputs before it. An infinite or NaN input makes every output after it
    /// NaN (worked out outside Lean, not proved).
    pub const IDENTITY: Self = Self {
        b0: 1.0,
        b1: 0.0,
        b2: 0.0,
        a1: 0.0,
        a2: 0.0,
    };

    /// Coefficients from the analog section `section` by the bilinear transform, prewarped so
    /// that `s = j` lands at `freq_hz`; see the module documentation for the method, the
    /// intended arguments and what is proved. When `n2 == 0.0` and `d2 == 0.0`, the result of
    /// [`Self::bilinear1`]. Otherwise computed, each operation in `f64`, as
    /// `k = libm::tan(PI * freq_hz / sample_rate_hz)` (`PI` is `core::f64::consts::PI`; the
    /// multiplication first, then the division), `k2 = k * k`,
    /// `a0 = (d2 + d1 * k) + d0 * k2`, then
    ///
    /// ```text
    /// b0 = ((n2 + n1 * k) + n0 * k2) / a0
    /// b1 = (2.0 * (n0 * k2 - n2)) / a0
    /// b2 = ((n2 - n1 * k) + n0 * k2) / a0
    /// a1 = (2.0 * (d0 * k2 - d2)) / a0
    /// a2 = ((d2 - d1 * k) + d0 * k2) / a0
    /// ```
    ///
    /// (`biquad.CoeffsF64.bilinear_eq`).
    pub fn bilinear(section: &analog::SectionF64, freq_hz: f64, sample_rate_hz: f64) -> Self {
        if section.n2 == 0.0 && section.d2 == 0.0 {
            return Self::bilinear1(section, freq_hz, sample_rate_hz);
        }
        let k = libm::tan(PI_F64 * freq_hz / sample_rate_hz);
        let k2 = k * k;
        let a0 = (section.d2 + section.d1 * k) + section.d0 * k2;
        Self {
            b0: ((section.n2 + section.n1 * k) + section.n0 * k2) / a0,
            b1: (2.0 * (section.n0 * k2 - section.n2)) / a0,
            b2: ((section.n2 - section.n1 * k) + section.n0 * k2) / a0,
            a1: (2.0 * (section.d0 * k2 - section.d2)) / a0,
            a2: ((section.d2 - section.d1 * k) + section.d0 * k2) / a0,
        }
    }

    /// Coefficients from a first-order analog section by the bilinear transform, as
    /// [`Self::bilinear`]; reads only `n1`, `n0`, `d1` and `d0`. When `n1 == 0.0` and `d1 == 0.0`,
    /// a constant: `b0 = n0 / d0` and the others `0.0`. Otherwise computed, each operation in
    /// `f64`, as `k = libm::tan(PI * freq_hz / sample_rate_hz)` (as in [`Self::bilinear`]),
    /// `a0 = d1 + d0 * k`, then `b0 = (n1 + n0 * k) / a0`, `b1 = (n0 * k - n1) / a0`,
    /// `a1 = (d0 * k - d1) / a0` and `b2 = a2 = 0.0` (`biquad.CoeffsF64.bilinear1_eq`).
    pub fn bilinear1(section: &analog::SectionF64, freq_hz: f64, sample_rate_hz: f64) -> Self {
        if section.n1 == 0.0 && section.d1 == 0.0 {
            return Self {
                b0: section.n0 / section.d0,
                b1: 0.0,
                b2: 0.0,
                a1: 0.0,
                a2: 0.0,
            };
        }
        let k = libm::tan(PI_F64 * freq_hz / sample_rate_hz);
        let a0 = section.d1 + section.d0 * k;
        Self {
            b0: (section.n1 + section.n0 * k) / a0,
            b1: (section.n0 * k - section.n1) / a0,
            b2: 0.0,
            a1: (section.d0 * k - section.d1) / a0,
            a2: 0.0,
        }
    }
}

/// The two state values of one biquad channel, in `f64`. `StateF64::default()` is the zero
/// state, for a filter that has seen only silence.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct StateF64 {
    /// Carried into the next output: `y = b0·x + s1`.
    pub s1: f64,
    /// Carried into the next `s1`: `s1 = b1·x - a1·y + s2`.
    pub s2: f64,
}

/// One sample of the filter, in `f64`: returns the output and updates `state`.
#[inline]
pub fn step_f64(c: &CoeffsF64, state: &mut StateF64, x: f64) -> f64 {
    let y = c.b0 * x + state.s1;
    state.s1 = c.b1 * x - c.a1 * y + state.s2;
    state.s2 = c.b2 * x - c.a2 * y;
    y
}

/// Filters `buf` in place, in `f64`, carrying `state` from block to block. An empty block leaves
/// `state` unchanged (`biquad.process_f64_spec`).
pub fn process_f64(c: &CoeffsF64, state: &mut StateF64, buf: &mut [f64]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_f64(c, state, buf[i]);
        i += 1;
    }
}

/// Biquad coefficients in `f32`, normalized so that `a0 = 1`. For `f32` audio, prefer [`CoeffsF64`]
/// with [`process_mixed_f32`]; see the module documentation.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CoeffsF32 {
    /// Feed-forward coefficient of `x[n]`.
    pub b0: f32,
    /// Feed-forward coefficient of `x[n-1]`.
    pub b1: f32,
    /// Feed-forward coefficient of `x[n-2]`.
    pub b2: f32,
    /// Feedback coefficient of `y[n-1]` (subtracted).
    pub a1: f32,
    /// Feedback coefficient of `y[n-2]` (subtracted).
    pub a2: f32,
}

impl CoeffsF32 {
    /// Coefficients `b0 = 1`, all others 0. From the zero state, every finite nonzero input and
    /// `+0.0` pass through unchanged, bit for bit. `-0.0` comes out as `+0.0` or `-0.0`,
    /// depending on the inputs before it. An infinite or NaN input makes every output after it
    /// NaN (worked out outside Lean, not proved).
    pub const IDENTITY: Self = Self {
        b0: 1.0,
        b1: 0.0,
        b2: 0.0,
        a1: 0.0,
        a2: 0.0,
    };
}

/// The two state values of one biquad channel, in `f32`. `StateF32::default()` is the zero
/// state, for a filter that has seen only silence.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct StateF32 {
    /// Carried into the next output: `y = b0·x + s1`.
    pub s1: f32,
    /// Carried into the next `s1`: `s1 = b1·x - a1·y + s2`.
    pub s2: f32,
}

/// One sample of the filter, in `f32`: returns the output and updates `state`.
#[inline]
pub fn step_f32(c: &CoeffsF32, state: &mut StateF32, x: f32) -> f32 {
    let y = c.b0 * x + state.s1;
    state.s1 = c.b1 * x - c.a1 * y + state.s2;
    state.s2 = c.b2 * x - c.a2 * y;
    y
}

/// Filters `buf` in place, in `f32`, carrying `state` from block to block. An empty block leaves
/// `state` unchanged (`biquad.process_f32_spec`).
pub fn process_f32(c: &CoeffsF32, state: &mut StateF32, buf: &mut [f32]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_f32(c, state, buf[i]);
        i += 1;
    }
}

/// One sample of the filter, in `f64`, with fused multiply-adds: returns the output and updates
/// `state`. The grouping is how clang contracts the expressions of [`step_f64`] on Apple silicon
/// (its default `-ffp-contract=on`, which fuses a product into the addition or subtraction it
/// feeds, within one expression; worked out outside Lean, not proved: checked against Apple
/// clang 17, arm64, -O2):
///
/// ```text
/// y  = b0.mul_add(x, s1)
/// s1 = b1.mul_add(x, -(a1·y)) + s2
/// s2 = b2.mul_add(x, -(a2·y))
/// ```
///
/// Six roundings instead of nine (a property of the code, not proved). Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn step_fma_f64(c: &CoeffsF64, state: &mut StateF64, x: f64) -> f64 {
    let y = c.b0.mul_add(x, state.s1);
    state.s1 = c.b1.mul_add(x, -(c.a1 * y)) + state.s2;
    state.s2 = c.b2.mul_add(x, -(c.a2 * y));
    y
}

/// [`process_f64`] with [`step_fma_f64`] for each sample. Needs the `std` feature. An empty block
/// leaves `state` unchanged (`biquad.process_fma_f64_spec`).
#[cfg(feature = "std")]
pub fn process_fma_f64(c: &CoeffsF64, state: &mut StateF64, buf: &mut [f64]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_fma_f64(c, state, buf[i]);
        i += 1;
    }
}

/// One sample of the filter, in `f32`, with fused multiply-adds: returns the output and updates
/// `state`. The grouping is how clang contracts the expressions of [`step_f32`] on Apple silicon
/// (its default `-ffp-contract=on`, which fuses a product into the addition or subtraction it
/// feeds, within one expression; worked out outside Lean, not proved: checked against Apple
/// clang 17, arm64, -O2):
///
/// ```text
/// y  = b0.mul_add(x, s1)
/// s1 = b1.mul_add(x, -(a1·y)) + s2
/// s2 = b2.mul_add(x, -(a2·y))
/// ```
///
/// Six roundings instead of nine (a property of the code, not proved). Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn step_fma_f32(c: &CoeffsF32, state: &mut StateF32, x: f32) -> f32 {
    let y = c.b0.mul_add(x, state.s1);
    state.s1 = c.b1.mul_add(x, -(c.a1 * y)) + state.s2;
    state.s2 = c.b2.mul_add(x, -(c.a2 * y));
    y
}

/// [`process_f32`] with [`step_fma_f32`] for each sample. Needs the `std` feature. An empty block
/// leaves `state` unchanged (`biquad.process_fma_f32_spec`).
#[cfg(feature = "std")]
pub fn process_fma_f32(c: &CoeffsF32, state: &mut StateF32, buf: &mut [f32]) {
    // An index loop rather than an iterator, so that Aeneas can translate it.
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_fma_f32(c, state, buf[i]);
        i += 1;
    }
}

/// The state of one direct form I biquad channel, in `f64`: the previous two inputs and the
/// previous two outputs. `Df1StateF64::default()` is the zero state, for a filter that has seen
/// only silence.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Df1StateF64 {
    /// The previous input, `x[n-1]`.
    pub x1: f64,
    /// The input before that, `x[n-2]`.
    pub x2: f64,
    /// The previous output, `y[n-1]`.
    pub y1: f64,
    /// The output before that, `y[n-2]`.
    pub y2: f64,
}

/// One sample of the direct form I filter, in `f64`: returns the output and updates `state`.
/// Computed, each operation in `f64`, as
/// `y = (((b0 * x + b1 * x1) + b2 * x2) - a1 * y1) - a2 * y2`; the new state is
/// `x1 = x`, `x2 = ` the old `x1`, `y1 = y`, `y2 = ` the old `y1` (`biquad.step_df1_f64_eq`).
#[inline]
pub fn step_df1_f64(c: &CoeffsF64, state: &mut Df1StateF64, x: f64) -> f64 {
    let y = c.b0 * x + c.b1 * state.x1 + c.b2 * state.x2 - c.a1 * state.y1 - c.a2 * state.y2;
    state.x2 = state.x1;
    state.x1 = x;
    state.y2 = state.y1;
    state.y1 = y;
    y
}

/// Filters `buf` in place with [`step_df1_f64`], carrying `state` from block to block. An empty
/// block leaves `state` unchanged (`biquad.process_df1_f64_spec`).
pub fn process_df1_f64(c: &CoeffsF64, state: &mut Df1StateF64, buf: &mut [f64]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_df1_f64(c, state, buf[i]);
        i += 1;
    }
}

/// Filters `buf` in place through a cascade: section `k` has coefficients `c[k]` and state
/// `states[k]`, and runs [`process_df1_f64`] over the whole block before section `k + 1` does.
/// Runs `min(c.len(), states.len())` sections; extra coefficients are ignored and extra states
/// left unchanged. With no sections, `buf` is left unchanged
/// (`biquad.process_df1_cascade_f64_spec`).
pub fn process_df1_cascade_f64(c: &[CoeffsF64], states: &mut [Df1StateF64], buf: &mut [f64]) {
    let mut k = 0;
    while k < c.len() && k < states.len() {
        process_df1_f64(&c[k], &mut states[k], buf);
        k += 1;
    }
}

/// Filters `buf` in place with new coefficients at every sample: [`step_df1_f64`] with `c[i]`
/// for sample `i`. Runs over the first `min(c.len(), buf.len())` samples; samples after those are
/// left unchanged and do not enter `state`, and extra coefficients are ignored
/// (`biquad.process_df1_varying_f64_spec`).
pub fn process_df1_varying_f64(c: &[CoeffsF64], state: &mut Df1StateF64, buf: &mut [f64]) {
    let mut i = 0;
    while i < c.len() && i < buf.len() {
        buf[i] = step_df1_f64(&c[i], state, buf[i]);
        i += 1;
    }
}

/// The state of one direct form I biquad channel, in `f32`: the previous two inputs and the
/// previous two outputs. `Df1StateF32::default()` is the zero state, for a filter that has seen
/// only silence.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Df1StateF32 {
    /// The previous input, `x[n-1]`.
    pub x1: f32,
    /// The input before that, `x[n-2]`.
    pub x2: f32,
    /// The previous output, `y[n-1]`.
    pub y1: f32,
    /// The output before that, `y[n-2]`.
    pub y2: f32,
}

/// One sample of the direct form I filter, in `f32`: returns the output and updates `state`.
/// Computed, each operation in `f32`, as
/// `y = (((b0 * x + b1 * x1) + b2 * x2) - a1 * y1) - a2 * y2`; the new state is
/// `x1 = x`, `x2 = ` the old `x1`, `y1 = y`, `y2 = ` the old `y1` (`biquad.step_df1_f32_eq`).
#[inline]
pub fn step_df1_f32(c: &CoeffsF32, state: &mut Df1StateF32, x: f32) -> f32 {
    let y = c.b0 * x + c.b1 * state.x1 + c.b2 * state.x2 - c.a1 * state.y1 - c.a2 * state.y2;
    state.x2 = state.x1;
    state.x1 = x;
    state.y2 = state.y1;
    state.y1 = y;
    y
}

/// Filters `buf` in place with [`step_df1_f32`], carrying `state` from block to block. An empty
/// block leaves `state` unchanged (`biquad.process_df1_f32_spec`).
pub fn process_df1_f32(c: &CoeffsF32, state: &mut Df1StateF32, buf: &mut [f32]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_df1_f32(c, state, buf[i]);
        i += 1;
    }
}

/// Filters `buf` in place through a cascade: section `k` has coefficients `c[k]` and state
/// `states[k]`, and runs [`process_df1_f32`] over the whole block before section `k + 1` does.
/// Runs `min(c.len(), states.len())` sections; extra coefficients are ignored and extra states
/// left unchanged. With no sections, `buf` is left unchanged
/// (`biquad.process_df1_cascade_f32_spec`).
pub fn process_df1_cascade_f32(c: &[CoeffsF32], states: &mut [Df1StateF32], buf: &mut [f32]) {
    let mut k = 0;
    while k < c.len() && k < states.len() {
        process_df1_f32(&c[k], &mut states[k], buf);
        k += 1;
    }
}

/// Filters `buf` in place with new coefficients at every sample: [`step_df1_f32`] with `c[i]`
/// for sample `i`. Runs over the first `min(c.len(), buf.len())` samples; samples after those are
/// left unchanged and do not enter `state`, and extra coefficients are ignored
/// (`biquad.process_df1_varying_f32_spec`).
pub fn process_df1_varying_f32(c: &[CoeffsF32], state: &mut Df1StateF32, buf: &mut [f32]) {
    let mut i = 0;
    while i < c.len() && i < buf.len() {
        buf[i] = step_df1_f32(&c[i], state, buf[i]);
        i += 1;
    }
}

/// One sample of the direct form I filter, in `f64`, with fused multiply-adds: returns the output
/// and updates `state` as [`step_df1_f64`] does (`biquad.step_df1_fma_f64_eq`). The output is
///
/// ```text
/// y = (-a2).mul_add(y2, (-a1).mul_add(y1, b2.mul_add(x2, b1.mul_add(x1, b0 * x))))
/// ```
///
/// Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn step_df1_fma_f64(c: &CoeffsF64, state: &mut Df1StateF64, x: f64) -> f64 {
    let feed_forward = c.b2.mul_add(state.x2, c.b1.mul_add(state.x1, c.b0 * x));
    let y = (-c.a2).mul_add(state.y2, (-c.a1).mul_add(state.y1, feed_forward));
    state.x2 = state.x1;
    state.x1 = x;
    state.y2 = state.y1;
    state.y1 = y;
    y
}

/// [`process_df1_f64`] with [`step_df1_fma_f64`] for each sample. Needs the `std` feature
/// (`biquad.process_df1_fma_f64_spec`).
#[cfg(feature = "std")]
pub fn process_df1_fma_f64(c: &CoeffsF64, state: &mut Df1StateF64, buf: &mut [f64]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_df1_fma_f64(c, state, buf[i]);
        i += 1;
    }
}

/// [`process_df1_cascade_f64`] with [`process_df1_fma_f64`] for each section; the same rule for
/// slices of different lengths. Needs the `std` feature
/// (`biquad.process_df1_cascade_fma_f64_spec`).
#[cfg(feature = "std")]
pub fn process_df1_cascade_fma_f64(c: &[CoeffsF64], states: &mut [Df1StateF64], buf: &mut [f64]) {
    let mut k = 0;
    while k < c.len() && k < states.len() {
        process_df1_fma_f64(&c[k], &mut states[k], buf);
        k += 1;
    }
}

/// [`process_df1_varying_f64`] with [`step_df1_fma_f64`] for each sample; the same rule for
/// slices of different lengths. Needs the `std` feature
/// (`biquad.process_df1_varying_fma_f64_spec`).
#[cfg(feature = "std")]
pub fn process_df1_varying_fma_f64(c: &[CoeffsF64], state: &mut Df1StateF64, buf: &mut [f64]) {
    let mut i = 0;
    while i < c.len() && i < buf.len() {
        buf[i] = step_df1_fma_f64(&c[i], state, buf[i]);
        i += 1;
    }
}

/// One sample of the direct form I filter, in `f32`, with fused multiply-adds: returns the output
/// and updates `state` as [`step_df1_f32`] does (`biquad.step_df1_fma_f32_eq`). The output is
///
/// ```text
/// y = (-a2).mul_add(y2, (-a1).mul_add(y1, b2.mul_add(x2, b1.mul_add(x1, b0 * x))))
/// ```
///
/// Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn step_df1_fma_f32(c: &CoeffsF32, state: &mut Df1StateF32, x: f32) -> f32 {
    let feed_forward = c.b2.mul_add(state.x2, c.b1.mul_add(state.x1, c.b0 * x));
    let y = (-c.a2).mul_add(state.y2, (-c.a1).mul_add(state.y1, feed_forward));
    state.x2 = state.x1;
    state.x1 = x;
    state.y2 = state.y1;
    state.y1 = y;
    y
}

/// [`process_df1_f32`] with [`step_df1_fma_f32`] for each sample. Needs the `std` feature
/// (`biquad.process_df1_fma_f32_spec`).
#[cfg(feature = "std")]
pub fn process_df1_fma_f32(c: &CoeffsF32, state: &mut Df1StateF32, buf: &mut [f32]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_df1_fma_f32(c, state, buf[i]);
        i += 1;
    }
}

/// [`process_df1_cascade_f32`] with [`process_df1_fma_f32`] for each section; the same rule for
/// slices of different lengths. Needs the `std` feature
/// (`biquad.process_df1_cascade_fma_f32_spec`).
#[cfg(feature = "std")]
pub fn process_df1_cascade_fma_f32(c: &[CoeffsF32], states: &mut [Df1StateF32], buf: &mut [f32]) {
    let mut k = 0;
    while k < c.len() && k < states.len() {
        process_df1_fma_f32(&c[k], &mut states[k], buf);
        k += 1;
    }
}

/// [`process_df1_varying_f32`] with [`step_df1_fma_f32`] for each sample; the same rule for
/// slices of different lengths. Needs the `std` feature
/// (`biquad.process_df1_varying_fma_f32_spec`).
#[cfg(feature = "std")]
pub fn process_df1_varying_fma_f32(c: &[CoeffsF32], state: &mut Df1StateF32, buf: &mut [f32]) {
    let mut i = 0;
    while i < c.len() && i < buf.len() {
        buf[i] = step_df1_fma_f32(&c[i], state, buf[i]);
        i += 1;
    }
}

/// One sample of `f32` audio through the filter of [`step_f64`]: `step_f64(c, state, x as f64)`,
/// rounded to `f32`. The coefficients and the state stay in `f64`
/// (`biquad.step_mixed_f32_eq`).
#[inline]
pub fn step_mixed_f32(c: &CoeffsF64, state: &mut StateF64, x: f32) -> f32 {
    step_f64(c, state, x as f64) as f32
}

/// Filters `buf` in place with [`step_mixed_f32`], carrying `state` from block to block. An empty
/// block leaves `state` unchanged (`biquad.process_mixed_f32_spec`).
pub fn process_mixed_f32(c: &CoeffsF64, state: &mut StateF64, buf: &mut [f32]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_mixed_f32(c, state, buf[i]);
        i += 1;
    }
}

/// [`step_mixed_f32`] with [`step_fma_f64`] in place of [`step_f64`]. Needs the `std` feature
/// (`biquad.step_mixed_fma_f32_eq`).
#[cfg(feature = "std")]
#[inline]
pub fn step_mixed_fma_f32(c: &CoeffsF64, state: &mut StateF64, x: f32) -> f32 {
    step_fma_f64(c, state, x as f64) as f32
}

/// [`process_mixed_f32`] with [`step_mixed_fma_f32`] for each sample. Needs the `std` feature
/// (`biquad.process_mixed_fma_f32_spec`).
#[cfg(feature = "std")]
pub fn process_mixed_fma_f32(c: &CoeffsF64, state: &mut StateF64, buf: &mut [f32]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_mixed_fma_f32(c, state, buf[i]);
        i += 1;
    }
}

/// One sample of `f32` audio through the filter of [`step_df1_f64`]:
/// `step_df1_f64(c, state, x as f64)`, rounded to `f32`. The state keeps the `f64` output, before
/// that rounding (`biquad.step_df1_mixed_f32_eq`).
#[inline]
pub fn step_df1_mixed_f32(c: &CoeffsF64, state: &mut Df1StateF64, x: f32) -> f32 {
    step_df1_f64(c, state, x as f64) as f32
}

/// Filters `buf` in place with [`step_df1_mixed_f32`], carrying `state` from block to block. An
/// empty block leaves `state` unchanged (`biquad.process_df1_mixed_f32_spec`).
pub fn process_df1_mixed_f32(c: &CoeffsF64, state: &mut Df1StateF64, buf: &mut [f32]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_df1_mixed_f32(c, state, buf[i]);
        i += 1;
    }
}

/// One sample through the sections in turn, in `f64`, with [`step_df1_f64`] for each.
fn step_df1_cascade_f64(c: &[CoeffsF64], states: &mut [Df1StateF64], x: f64) -> f64 {
    let mut y = x;
    let mut k = 0;
    while k < c.len() && k < states.len() {
        y = step_df1_f64(&c[k], &mut states[k], y);
        k += 1;
    }
    y
}

/// Filters `buf` in place through a cascade: section `k` has coefficients `c[k]` and state
/// `states[k]`. Each sample goes through all the sections in `f64`, and is rounded to `f32` once,
/// after the last: the outputs and final states are those of [`process_df1_cascade_f64`] on the
/// samples converted to `f64`, each output then rounded
/// (`biquad.process_df1_cascade_mixed_f32_spec`). Runs `min(c.len(), states.len())` sections;
/// extra coefficients are ignored and extra states left unchanged.
pub fn process_df1_cascade_mixed_f32(c: &[CoeffsF64], states: &mut [Df1StateF64], buf: &mut [f32]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_df1_cascade_f64(c, states, buf[i] as f64) as f32;
        i += 1;
    }
}

/// Filters `buf` in place with new coefficients at every sample: [`step_df1_mixed_f32`] with `c[i]`
/// for sample `i`. Runs over the first `min(c.len(), buf.len())` samples; samples after those are
/// left unchanged and do not enter `state`, and extra coefficients are ignored
/// (`biquad.process_df1_varying_mixed_f32_spec`).
pub fn process_df1_varying_mixed_f32(c: &[CoeffsF64], state: &mut Df1StateF64, buf: &mut [f32]) {
    let mut i = 0;
    while i < c.len() && i < buf.len() {
        buf[i] = step_df1_mixed_f32(&c[i], state, buf[i]);
        i += 1;
    }
}

/// [`step_df1_mixed_f32`] with [`step_df1_fma_f64`] in place of [`step_df1_f64`]. Needs the `std`
/// feature (`biquad.step_df1_mixed_fma_f32_eq`).
#[cfg(feature = "std")]
#[inline]
pub fn step_df1_mixed_fma_f32(c: &CoeffsF64, state: &mut Df1StateF64, x: f32) -> f32 {
    step_df1_fma_f64(c, state, x as f64) as f32
}

/// [`process_df1_mixed_f32`] with [`step_df1_mixed_fma_f32`] for each sample. Needs the `std`
/// feature (`biquad.process_df1_mixed_fma_f32_spec`).
#[cfg(feature = "std")]
pub fn process_df1_mixed_fma_f32(c: &CoeffsF64, state: &mut Df1StateF64, buf: &mut [f32]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_df1_mixed_fma_f32(c, state, buf[i]);
        i += 1;
    }
}

/// One sample through the sections in turn, in `f64`, with [`step_df1_fma_f64`] for each.
#[cfg(feature = "std")]
fn step_df1_cascade_fma_f64(c: &[CoeffsF64], states: &mut [Df1StateF64], x: f64) -> f64 {
    let mut y = x;
    let mut k = 0;
    while k < c.len() && k < states.len() {
        y = step_df1_fma_f64(&c[k], &mut states[k], y);
        k += 1;
    }
    y
}

/// [`process_df1_cascade_mixed_f32`] with [`step_df1_fma_f64`] for each section; the same rule for
/// slices of different lengths. Needs the `std` feature
/// (`biquad.process_df1_cascade_mixed_fma_f32_spec`).
#[cfg(feature = "std")]
pub fn process_df1_cascade_mixed_fma_f32(
    c: &[CoeffsF64],
    states: &mut [Df1StateF64],
    buf: &mut [f32],
) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = step_df1_cascade_fma_f64(c, states, buf[i] as f64) as f32;
        i += 1;
    }
}

/// [`process_df1_varying_mixed_f32`] with [`step_df1_mixed_fma_f32`] for each sample; the same rule
/// for slices of different lengths. Needs the `std` feature
/// (`biquad.process_df1_varying_mixed_fma_f32_spec`).
#[cfg(feature = "std")]
pub fn process_df1_varying_mixed_fma_f32(
    c: &[CoeffsF64],
    state: &mut Df1StateF64,
    buf: &mut [f32],
) {
    let mut i = 0;
    while i < c.len() && i < buf.len() {
        buf[i] = step_df1_mixed_fma_f32(&c[i], state, buf[i]);
        i += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The same tests for both precisions.
    macro_rules! biquad_tests {
        ($name:ident, $t:ty, $coeffs:ident, $state:ident, $step:ident, $process:ident) => {
            mod $name {
                use super::*;

                // b = [0.5, 0.25, 0.125], a1 = -0.5, a2 = 0.25: exact in binary for short runs.
                const C: $coeffs = $coeffs {
                    b0: 0.5,
                    b1: 0.25,
                    b2: 0.125,
                    a1: -0.5,
                    a2: 0.25,
                };

                /// The textbook direct form I recurrence, for comparison.
                fn direct_form_1(c: &$coeffs, xs: &[$t; 6]) -> [$t; 6] {
                    let mut out = [0.0; 6];
                    let (mut x1, mut x2, mut y1, mut y2): ($t, $t, $t, $t) = (0.0, 0.0, 0.0, 0.0);
                    for (o, &x) in out.iter_mut().zip(xs) {
                        let y = c.b0 * x + c.b1 * x1 + c.b2 * x2 - c.a1 * y1 - c.a2 * y2;
                        (x2, x1, y2, y1) = (x1, x, y1, y);
                        *o = y;
                    }
                    out
                }

                #[test]
                fn impulse_response_matches_textbook_recurrence() {
                    let mut buf: [$t; 6] = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0];
                    let expected = direct_form_1(&C, &buf);
                    let mut state = $state::default();
                    $process(&C, &mut state, &mut buf);
                    assert_eq!(buf, expected);
                    // By hand: 0.5, 0.5, 0.25, 0, -0.0625, -0.03125.
                    assert_eq!(buf, [0.5, 0.5, 0.25, 0.0, -0.0625, -0.03125]);
                }

                #[test]
                fn identity_coefficients_pass_input_through() {
                    let id = $coeffs::IDENTITY;
                    assert_eq!(id.b0, 1.0);
                    assert_eq!((id.b1, id.b2, id.a1, id.a2), (0.0, 0.0, 0.0, 0.0));
                    let input: [$t; 4] = [0.3, -1.0, 2.5, 0.0];
                    let mut buf = input;
                    let mut state = $state::default();
                    $process(&id, &mut state, &mut buf);
                    assert_eq!(buf, input);
                }

                #[test]
                fn identity_after_a_non_finite_input_gives_nan() {
                    for bad in [<$t>::INFINITY, <$t>::NEG_INFINITY, <$t>::NAN] {
                        let mut buf: [$t; 8] = [0.3, -1.0, bad, 0.5, 0.0, -2.0, 1.0, 0.25];
                        $process(&$coeffs::IDENTITY, &mut $state::default(), &mut buf);
                        assert_eq!(buf[..2], [0.3, -1.0]);
                        assert!(buf[3..].iter().all(|y| y.is_nan()));
                    }
                }

                #[test]
                fn state_carries_across_blocks() {
                    let input: [$t; 7] = [1.0, -2.0, 0.5, 3.0, 0.0, -1.0, 0.25];
                    let mut whole = input;
                    let mut whole_state = $state {
                        s1: 0.125,
                        s2: -0.25,
                    };
                    $process(&C, &mut whole_state, &mut whole);

                    let mut split = input;
                    let mut split_state = $state {
                        s1: 0.125,
                        s2: -0.25,
                    };
                    let (first, second) = split.split_at_mut(3);
                    $process(&C, &mut split_state, first);
                    $process(&C, &mut split_state, second);

                    assert_eq!(whole, split);
                    assert_eq!(whole_state, split_state);
                }

                /// The step written out the usual way: `z` holds `[s1, s2]`, `y = b0·x + z0`,
                /// `z0 = b1·x - a1·y + z1`, `z1 = b2·x - a2·y`.
                fn reference_step(c: &$coeffs, z: &mut [$t; 2], x: $t) -> $t {
                    let y = c.b0 * x + z[0];
                    z[0] = c.b1 * x - c.a1 * y + z[1];
                    z[1] = c.b2 * x - c.a2 * y;
                    y
                }

                #[test]
                fn same_bits_as_the_reference_order() {
                    // Coefficients and inputs that are not exact in binary, so a different
                    // operation order would round differently (checked below).
                    let c = $coeffs {
                        b0: 0.3,
                        b1: -0.7,
                        b2: 0.11,
                        a1: -1.3,
                        a2: 0.47,
                    };
                    // 64 varied inputs in [-0.5, 0.5).
                    let mut input: [$t; 64] = [0.0; 64];
                    for (k, x) in input.iter_mut().enumerate() {
                        *x = ((k * 37 % 101) as $t) / 101.0 - 0.5;
                    }
                    let mut buf = input;
                    let mut state = $state::default();
                    $process(&c, &mut state, &mut buf);

                    let mut z: [$t; 2] = [0.0, 0.0];
                    let mut reordered: [$t; 2] = [0.0, 0.0];
                    let mut differs = false;
                    for (out, x) in buf.iter().zip(input) {
                        let y = reference_step(&c, &mut z, x);
                        assert_eq!(out.to_bits(), y.to_bits());
                        // The same math in another order: s1 = (b1·x + s2) - a1·y.
                        let y2 = c.b0 * x + reordered[0];
                        reordered[0] = c.b1 * x + reordered[1] - c.a1 * y2;
                        reordered[1] = c.b2 * x - c.a2 * y2;
                        differs |= y2.to_bits() != y.to_bits();
                    }
                    assert_eq!(state, $state { s1: z[0], s2: z[1] });
                    // This test can tell the orders apart.
                    assert!(differs);
                }

                #[test]
                fn empty_block_leaves_state_alone() {
                    let mut state = $state { s1: 0.3, s2: -0.7 };
                    $process(&C, &mut state, &mut []);
                    assert_eq!(state, $state { s1: 0.3, s2: -0.7 });
                }

                #[test]
                fn process_matches_step() {
                    let input: [$t; 5] = [0.1, -0.2, 0.3, 1.0, -1.0];
                    let mut buf = input;
                    let mut state = $state { s1: -0.5, s2: 0.25 };
                    $process(&C, &mut state, &mut buf);
                    let mut s = $state { s1: -0.5, s2: 0.25 };
                    for (out, x) in buf.iter().zip(input) {
                        assert_eq!(*out, $step(&C, &mut s, x));
                    }
                    assert_eq!(state, s);
                }
            }
        };
    }

    biquad_tests!(f64_tests, f64, CoeffsF64, StateF64, step_f64, process_f64);
    biquad_tests!(f32_tests, f32, CoeffsF32, StateF32, step_f32, process_f32);
}

#[cfg(all(test, feature = "std"))]
mod fma_tests {
    use super::*;

    /// The same tests for both precisions.
    macro_rules! biquad_fma_tests {
        ($name:ident, $t:ty, $coeffs:ident, $state:ident, $process:ident, $process_fma:ident,
         $tol:expr) => {
            mod $name {
                use super::*;

                // A low-pass near 1 kHz at 48 kHz (rounded coefficients; any stable set will do).
                const C: $coeffs = $coeffs {
                    b0: 0.003916,
                    b1: 0.007832,
                    b2: 0.003916,
                    a1: -1.815341,
                    a2: 0.831006,
                };
                const INPUT: [$t; 8] = [1.0, -0.5, 0.25, 0.0, 0.75, -1.0, 0.3, 0.1];

                #[test]
                fn process_is_the_documented_grouping() {
                    let mut buf = INPUT;
                    let mut state = $state {
                        s1: 0.01,
                        s2: -0.02,
                    };
                    $process_fma(&C, &mut state, &mut buf);
                    let (mut s1, mut s2): ($t, $t) = (0.01, -0.02);
                    for (out, x) in buf.iter().zip(INPUT) {
                        let y = C.b0.mul_add(x, s1);
                        s1 = C.b1.mul_add(x, -(C.a1 * y)) + s2;
                        s2 = C.b2.mul_add(x, -(C.a2 * y));
                        assert_eq!(out.to_bits(), y.to_bits());
                    }
                    assert_eq!(state.s1.to_bits(), s1.to_bits());
                    assert_eq!(state.s2.to_bits(), s2.to_bits());
                }

                #[test]
                fn close_to_unfused() {
                    let mut fused = INPUT;
                    let mut plain = INPUT;
                    let mut st1 = $state::default();
                    let mut st2 = $state::default();
                    $process_fma(&C, &mut st1, &mut fused);
                    $process(&C, &mut st2, &mut plain);
                    for (f, p) in fused.iter().zip(plain) {
                        assert!((f - p).abs() <= $tol, "{f} vs {p}");
                    }
                    assert!((st1.s1 - st2.s1).abs() <= $tol);
                    assert!((st1.s2 - st2.s2).abs() <= $tol);
                }

                #[test]
                fn empty_block_leaves_state_alone() {
                    let mut state = $state { s1: 0.3, s2: -0.1 };
                    $process_fma(&C, &mut state, &mut []);
                    assert_eq!(state, $state { s1: 0.3, s2: -0.1 });
                }
            }
        };
    }

    biquad_fma_tests!(
        f64_tests,
        f64,
        CoeffsF64,
        StateF64,
        process_f64,
        process_fma_f64,
        1e-13
    );
    biquad_fma_tests!(
        f32_tests,
        f32,
        CoeffsF32,
        StateF32,
        process_f32,
        process_fma_f32,
        1e-5
    );
}

#[cfg(test)]
mod bilinear_tests {
    use super::*;

    /// `|H(e^{jω})|` of coefficients `[b0, b1, b2, a1, a2]` at `ω = 2π·freq_hz / fs`, evaluated
    /// in `f64`.
    fn magnitude(c: [f64; 5], freq_hz: f64, fs: f64) -> f64 {
        let [b0, b1, b2, a1, a2] = c;
        let w = 2.0 * PI_F64 * freq_hz / fs;
        // z⁻¹ = cos w - j·sin w and z⁻² = cos 2w - j·sin 2w.
        let (c1, s1) = (libm::cos(w), -libm::sin(w));
        let (c2, s2) = (libm::cos(2.0 * w), -libm::sin(2.0 * w));
        let (nr, ni) = (b0 + b1 * c1 + b2 * c2, b1 * s1 + b2 * s2);
        let (dr, di) = (1.0 + a1 * c1 + a2 * c2, a1 * s1 + a2 * s2);
        libm::sqrt((nr * nr + ni * ni) / (dr * dr + di * di))
    }

    fn arr64(c: &CoeffsF64) -> [f64; 5] {
        [c.b0, c.b1, c.b2, c.a1, c.a2]
    }

    /// A small deterministic generator (xorshift64), so the "random" inputs are the same on
    /// every run: values in `[lo, hi)`.
    pub(super) struct Rng(pub(super) u64);
    impl Rng {
        pub(super) fn next(&mut self, lo: f64, hi: f64) -> f64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            lo + (hi - lo) * ((self.0 >> 11) as f64 / (1u64 << 53) as f64)
        }
    }

    const FS: f64 = 48000.0;
    const FC: f64 = 1000.0;
    const INV_SQRT2: f64 = core::f64::consts::FRAC_1_SQRT_2;

    /// The second-order Butterworth low-pass prototype `1 / (s² + √2·s + 1)`.
    const BUTTER_64: analog::SectionF64 = analog::SectionF64 {
        n2: 0.0,
        n1: 0.0,
        n0: 1.0,
        d2: 1.0,
        d1: core::f64::consts::SQRT_2,
        d0: 1.0,
    };

    /// The first-order low-pass prototype `1 / (s + 1)`.
    const LP1_64: analog::SectionF64 = analog::SectionF64 {
        n2: 0.0,
        n1: 0.0,
        n0: 1.0,
        d2: 0.0,
        d1: 1.0,
        d0: 1.0,
    };
    fn bits(c: &CoeffsF64) -> [u64; 5] {
        [c.b0, c.b1, c.b2, c.a1, c.a2].map(|v| v.to_bits())
    }

    #[test]
    fn bilinear_matches_its_formula() {
        let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
        for _ in 0..1000 {
            let s = analog::SectionF64 {
                n2: rng.next(-3.0, 3.0),
                n1: rng.next(-3.0, 3.0),
                n0: rng.next(-3.0, 3.0),
                d2: rng.next(0.1, 3.0),
                d1: rng.next(0.1, 3.0),
                d0: rng.next(0.1, 3.0),
            };
            let fs = rng.next(8000.0, 192000.0);
            let f = rng.next(0.0, 0.5) * fs;
            let k = libm::tan(PI_F64 * f / fs);
            let k2 = k * k;
            let a0 = (s.d2 + s.d1 * k) + s.d0 * k2;
            let expected = CoeffsF64 {
                b0: ((s.n2 + s.n1 * k) + s.n0 * k2) / a0,
                b1: (2.0 * (s.n0 * k2 - s.n2)) / a0,
                b2: ((s.n2 - s.n1 * k) + s.n0 * k2) / a0,
                a1: (2.0 * (s.d0 * k2 - s.d2)) / a0,
                a2: ((s.d2 - s.d1 * k) + s.d0 * k2) / a0,
            };
            assert_eq!(bits(&CoeffsF64::bilinear(&s, f, fs)), bits(&expected));

            let a0 = s.d1 + s.d0 * k;
            let expected = CoeffsF64 {
                b0: (s.n1 + s.n0 * k) / a0,
                b1: (s.n0 * k - s.n1) / a0,
                b2: 0.0,
                a1: (s.d0 * k - s.d1) / a0,
                a2: 0.0,
            };
            assert_eq!(bits(&CoeffsF64::bilinear1(&s, f, fs)), bits(&expected));
        }
    }

    /// A first-order section gives the same coefficients, bit for bit, from
    /// `bilinear` as from `bilinear1`: a low-pass, a high-pass and a shelf, at 1999
    /// frequencies spaced evenly in log from 7 Hz to 14.6 kHz, all stable.
    #[test]
    fn first_order_sections_stay_first_order() {
        for (n1, n0) in [(0.0, 1.0), (1.0, 0.0), (0.3, 1.7)] {
            let s = analog::SectionF64 {
                n2: 0.0,
                n1,
                n0,
                d2: 0.0,
                d1: 1.0,
                d0: 1.0,
            };
            for i in 0..1999 {
                let f = 7.0 * libm::pow(14600.0 / 7.0, i as f64 / 1998.0);
                let c = CoeffsF64::bilinear(&s, f, 48000.0);
                let c1 = CoeffsF64::bilinear1(&s, f, 48000.0);
                assert_eq!(bits(&c), bits(&c1), "{f}");
                assert_eq!((c.b2.to_bits(), c.a2.to_bits()), (0, 0));
                assert!(c.a1.abs() < 1.0, "{f}");
            }
        }
    }

    /// A constant section gives a plain gain, whatever the signs of the zeros.
    #[test]
    fn constant_sections_are_a_gain() {
        for zero in [0.0, -0.0] {
            for (n0, d0) in [(1.7, 0.9), (-0.3, 1.1), (0.0, 1.0)] {
                let s = analog::SectionF64 {
                    n2: zero,
                    n1: -zero,
                    n0,
                    d2: -zero,
                    d1: zero,
                    d0,
                };
                let c = CoeffsF64::bilinear(&s, 1234.5, 48000.0);
                let c1 = CoeffsF64::bilinear1(&s, 1234.5, 48000.0);
                assert_eq!(bits(&c), bits(&c1));
                assert_eq!(c.b0, n0 / d0);
                assert_eq!([c.b1, c.b2, c.a1, c.a2], [0.0; 4]);
            }
        }
    }

    #[test]
    fn extreme_arguments_do_not_panic() {
        let odd: [f64; 8] = [
            0.0,
            -1.0,
            24000.0,
            48000.0,
            1e30,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ];
        for &a in &odd {
            for &b in &odd {
                let s = analog::SectionF64 {
                    n2: a,
                    n1: b,
                    n0: 1.0,
                    d2: b,
                    d1: a,
                    d0: 1.0,
                };
                let _ = CoeffsF64::bilinear(&s, a, b);
                let _ = CoeffsF64::bilinear1(&s, a, b);
                let _ = CoeffsF64::bilinear(&s, 1000.0, 48000.0);
                let _ = CoeffsF64::bilinear1(&s, b, 48000.0);
            }
        }
    }

    #[test]
    fn outside_the_intended_ranges() {
        // A zero denominator divides by zero: `b0 = 1 / 0 = +∞`.
        let s = analog::SectionF64 {
            n2: 0.0,
            n1: 0.0,
            n0: 1.0,
            d2: 0.0,
            d1: 0.0,
            d0: 0.0,
        };
        let c = CoeffsF64::bilinear(&s, 1000.0, 48000.0);
        assert_eq!(c.b0, f64::INFINITY);
        let c = CoeffsF64::bilinear1(&s, 1000.0, 48000.0);
        assert_eq!(c.b0, f64::INFINITY);
        // A NaN frequency or sample rate gives NaN coefficients (b2 = a2 = 0 in
        // `bilinear1`).
        let second = analog::SectionF64 { d2: 1.0, ..s };
        let c = CoeffsF64::bilinear(&second, f64::NAN, 48000.0);
        assert!(c.b0.is_nan() && c.b1.is_nan() && c.b2.is_nan());
        assert!(c.a1.is_nan() && c.a2.is_nan());
        let first = analog::SectionF64 { d1: 1.0, ..s };
        let c = CoeffsF64::bilinear1(&first, 1000.0, f64::NAN);
        assert!(c.b0.is_nan() && c.b1.is_nan() && c.a1.is_nan());
        assert_eq!((c.b2, c.a2), (0.0, 0.0));
        // At 0 Hz, K = 0: a low-pass `1/(s² + 1.5·s + 1)` gives b = 0 and both
        // poles at z = 1 (a1 = -2, a2 = 1).
        let butter = analog::SectionF64 {
            n2: 0.0,
            n1: 0.0,
            n0: 1.0,
            d2: 1.0,
            d1: 1.5,
            d0: 1.0,
        };
        let c = CoeffsF64::bilinear(&butter, 0.0, 48000.0);
        assert_eq!((c.b0, c.b1, c.b2, c.a1, c.a2), (0.0, 0.0, 0.0, -2.0, 1.0));
    }

    #[test]
    fn butterworth_low_pass_magnitude_f64() {
        let c = CoeffsF64::bilinear(&BUTTER_64, FC, FS);
        assert!((magnitude(arr64(&c), 0.0, FS) - 1.0).abs() <= 1e-14);
        assert!((magnitude(arr64(&c), FC, FS) - INV_SQRT2).abs() <= 1e-14);
        // At Nyquist the numerator b0 - b1 + b2 is exactly 0 here.
        assert_eq!(c.b0 - c.b1 + c.b2, 0.0);
        assert!(magnitude(arr64(&c), FS / 2.0, FS) <= 1e-15);
    }

    /// The magnitude measured from 4096 samples of the impulse response (a sum
    /// `Σ h[n]·e^{-jωn}`) agrees with the one computed from the coefficients.
    #[test]
    fn butterworth_low_pass_impulse_response_f64() {
        let c = CoeffsF64::bilinear(&BUTTER_64, FC, FS);
        let mut h = [0.0f64; 4096];
        h[0] = 1.0;
        process_f64(&c, &mut StateF64::default(), &mut h);
        for f in [0.0, FC, FS / 2.0] {
            let w = 2.0 * PI_F64 * f / FS;
            let (mut re, mut im) = (0.0, 0.0);
            for (n, &x) in h.iter().enumerate() {
                re += x * libm::cos(w * n as f64);
                im -= x * libm::sin(w * n as f64);
            }
            let measured = libm::sqrt(re * re + im * im);
            assert!(
                (measured - magnitude(arr64(&c), f, FS)).abs() <= 1e-12,
                "{f}"
            );
        }
    }

    /// The Audio EQ Cookbook's LPF (section 2, "Biquad Filter Formulae"), with `Q = 1/√2`,
    /// computed here: `b0 = b2 = (1 - cos ω0)/2`, `b1 = 1 - cos ω0`, `a0 = 1 + α`,
    /// `a1 = -2·cos ω0`, `a2 = 1 - α`, `α = sin ω0/(2Q)`, each divided by `a0`.
    #[test]
    fn butterworth_low_pass_matches_the_cookbook_f64() {
        let w0 = 2.0 * PI_F64 * FC / FS;
        let alpha = libm::sin(w0) / (2.0 * INV_SQRT2);
        let cw = libm::cos(w0);
        let a0 = 1.0 + alpha;
        let cookbook = [
            (1.0 - cw) / 2.0 / a0,
            (1.0 - cw) / a0,
            (1.0 - cw) / 2.0 / a0,
            -2.0 * cw / a0,
            (1.0 - alpha) / a0,
        ];
        let got = arr64(&CoeffsF64::bilinear(&BUTTER_64, FC, FS));
        for (g, e) in got.iter().zip(cookbook) {
            assert!((g - e).abs() <= 1e-14 * e.abs(), "{g} vs {e}");
        }
    }

    #[test]
    fn first_order_low_pass() {
        let c = CoeffsF64::bilinear1(&LP1_64, FC, FS);
        assert_eq!((c.b2, c.a2), (0.0, 0.0));
        assert!((magnitude(arr64(&c), 0.0, FS) - 1.0).abs() <= 1e-14);
        assert!((magnitude(arr64(&c), FC, FS) - INV_SQRT2).abs() <= 1e-14);
    }

    /// The stored `f64` coefficients of `1 / (s² + s/Q + 1)` satisfy `|a2| < 1` and
    /// `|a1| < 1 + a2` at sample rates 44.1, 48, 96 and 192 kHz, for 200 frequencies spaced
    /// evenly in log frequency from 0.5 Hz to 0.499 times the sample rate, and 50 values of `Q`
    /// spaced evenly in log `Q` from 0.1 to 100.
    #[test]
    fn stored_f64_coefficients_stable_on_a_grid() {
        for fs in [44100.0, 48000.0, 96000.0, 192000.0] {
            for i in 0..200 {
                let f = 0.5 * libm::pow(0.499 * fs / 0.5, i as f64 / 199.0);
                for j in 0..50 {
                    let q = 0.1 * libm::pow(1000.0, j as f64 / 49.0);
                    let s = analog::SectionF64 {
                        n2: 0.0,
                        n1: 0.0,
                        n0: 1.0,
                        d2: 1.0,
                        d1: 1.0 / q,
                        d0: 1.0,
                    };
                    let c = CoeffsF64::bilinear(&s, f, fs);
                    assert!(c.a2.abs() < 1.0 && c.a1.abs() < 1.0 + c.a2, "{fs} {f} {q}");
                }
            }
        }
    }
}

#[cfg(test)]
mod df1_tests {
    use super::bilinear_tests::Rng;
    use super::*;

    /// The same tests for both precisions; `$step`, `$process`, `$cascade` and `$varying` are the
    /// direct form I functions and `$formula` one step's output written out, from
    /// `(c, x, x1, x2, y1, y2)`.
    macro_rules! df1_tests {
        ($name:ident, $t:ty, $bits:ty, $coeffs:ident, $state:ident, $step:ident, $process:ident,
         $cascade:ident, $varying:ident, $formula:expr, $tdf2_state:ident, $tdf2_process:ident,
         $tol:expr) => {
            mod $name {
                use super::*;

                // Two low-passes, near 1 kHz and 3 kHz at 48 kHz (rounded coefficients).
                const C1: $coeffs = $coeffs {
                    b0: 0.003916,
                    b1: 0.007832,
                    b2: 0.003916,
                    a1: -1.815341,
                    a2: 0.831006,
                };
                const C2: $coeffs = $coeffs {
                    b0: 0.029955,
                    b1: 0.059910,
                    b2: 0.029955,
                    a1: -1.454244,
                    a2: 0.574062,
                };
                const N: usize = 200;

                /// `N` inputs in `[-1, 1)`.
                fn noise() -> [$t; N] {
                    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
                    core::array::from_fn(|_| rng.next(-1.0, 1.0) as $t)
                }

                fn start() -> $state {
                    $state {
                        x1: 0.3,
                        x2: -0.7,
                        y1: 0.11,
                        y2: 0.23,
                    }
                }

                fn bits(xs: &[$t; N]) -> [$bits; N] {
                    xs.map(<$t>::to_bits)
                }

                /// The difference equation on the whole signal, sample `n` with `c(n)`.
                fn difference_equation(
                    c: impl Fn(usize) -> $coeffs,
                    s: $state,
                    xs: &[$t; N],
                ) -> [$t; N] {
                    let mut ys = [0.0; N];
                    for n in 0..N {
                        let x1 = if n >= 1 { xs[n - 1] } else { s.x1 };
                        let y1 = if n >= 1 { ys[n - 1] } else { s.y1 };
                        let (x2, y2) = match n {
                            0 => (s.x2, s.y2),
                            1 => (s.x1, s.y1),
                            _ => (xs[n - 2], ys[n - 2]),
                        };
                        ys[n] = $formula(&c(n), xs[n], x1, x2, y1, y2);
                    }
                    ys
                }

                #[test]
                fn resonator_impulse_response_matches_closed_form() {
                    let (r, theta) = (0.95_f64, 0.3_f64);
                    let c = $coeffs {
                        b0: 1.0,
                        b1: 0.0,
                        b2: 0.0,
                        a1: (-2.0 * r * libm::cos(theta)) as $t,
                        a2: (r * r) as $t,
                    };
                    let mut buf: [$t; N] = [0.0; N];
                    buf[0] = 1.0;
                    $process(&c, &mut $state::default(), &mut buf);
                    for (n, y) in buf.iter().enumerate() {
                        let n = n as f64;
                        let h = libm::pow(r, n) * libm::sin((n + 1.0) * theta) / libm::sin(theta);
                        assert!((f64::from(*y) - h).abs() <= $tol, "{n}: {y} vs {h}");
                    }
                }

                #[test]
                fn identity_after_a_non_finite_input_gives_nan() {
                    for bad in [<$t>::INFINITY, <$t>::NEG_INFINITY, <$t>::NAN] {
                        let mut buf: [$t; 8] = [0.3, -1.0, bad, 0.5, 0.0, -2.0, 1.0, 0.25];
                        $process(&$coeffs::IDENTITY, &mut $state::default(), &mut buf);
                        assert_eq!(buf[..2], [0.3, -1.0]);
                        assert!(buf[3..].iter().all(|y| y.is_nan()));
                    }
                }

                #[test]
                fn close_to_the_transposed_form() {
                    let mut df1 = noise();
                    let mut tdf2 = df1;
                    $process(&C1, &mut $state::default(), &mut df1);
                    $tdf2_process(&C1, &mut $tdf2_state::default(), &mut tdf2);
                    for (a, b) in df1.iter().zip(tdf2) {
                        assert!(f64::from((a - b).abs()) <= $tol, "{a} vs {b}");
                    }
                }

                #[test]
                fn same_bits_as_the_difference_equation() {
                    let input = noise();
                    let mut buf = input;
                    let mut state = start();
                    $process(&C1, &mut state, &mut buf);
                    let expected = difference_equation(|_| C1, start(), &input);
                    assert_eq!(bits(&buf), bits(&expected));
                    let mut s = start();
                    for (x, y) in input.iter().zip(buf) {
                        assert_eq!($step(&C1, &mut s, *x).to_bits(), y.to_bits());
                    }
                    assert_eq!(state, s);
                }

                #[test]
                fn coefficients_switched_mid_block() {
                    const SWITCH: usize = 77;
                    let c = |n: usize| if n < SWITCH { C1 } else { C2 };
                    let input = noise();
                    let expected = difference_equation(c, start(), &input);

                    // Between two calls.
                    let mut buf = input;
                    let mut state = start();
                    let (first, second) = buf.split_at_mut(SWITCH);
                    $process(&C1, &mut state, first);
                    let at_switch = $state {
                        x1: input[SWITCH - 1],
                        x2: input[SWITCH - 2],
                        y1: first[SWITCH - 1],
                        y2: first[SWITCH - 2],
                    };
                    assert_eq!(state, at_switch);
                    $process(&C2, &mut state, second);
                    assert_eq!(bits(&buf), bits(&expected));
                    let at_end = $state {
                        x1: input[N - 1],
                        x2: input[N - 2],
                        y1: buf[N - 1],
                        y2: buf[N - 2],
                    };
                    assert_eq!(state, at_end);

                    // With one set of coefficients per sample.
                    let cs: [$coeffs; N] = core::array::from_fn(c);
                    let mut buf = input;
                    let mut state = start();
                    $varying(&cs, &mut state, &mut buf);
                    assert_eq!(bits(&buf), bits(&expected));
                    assert_eq!(state, at_end);

                    // The transposed form is not the difference equation after a switch.
                    let zero = $state::default();
                    let expected = difference_equation(c, zero, &input);
                    let mut buf = input;
                    let mut state = $tdf2_state::default();
                    let (first, second) = buf.split_at_mut(SWITCH);
                    $tdf2_process(&C1, &mut state, first);
                    $tdf2_process(&C2, &mut state, second);
                    let distance = |r: core::ops::Range<usize>| {
                        r.map(|n| f64::from((buf[n] - expected[n]).abs()))
                            .fold(0.0, f64::max)
                    };
                    assert!(distance(0..SWITCH) <= $tol);
                    assert!(distance(SWITCH..N) > 1e-3);
                }

                #[test]
                fn cascade_is_its_sections_in_turn() {
                    let input = noise();
                    let states = [start(), $state::default()];
                    let mut expected = input;
                    let mut expected_states = states;
                    $process(&C1, &mut expected_states[0], &mut expected);
                    $process(&C2, &mut expected_states[1], &mut expected);

                    for block in [1, 7, 64, N] {
                        let mut buf = input;
                        let mut s = states;
                        for b in buf.chunks_mut(block) {
                            $cascade(&[C1, C2], &mut s, b);
                        }
                        assert_eq!(bits(&buf), bits(&expected));
                        assert_eq!(s, expected_states);
                    }
                }

                #[test]
                fn varying_in_blocks_of_any_size() {
                    let input = noise();
                    let cs: [$coeffs; N] =
                        core::array::from_fn(|n| if n % 3 == 0 { C1 } else { C2 });
                    let mut whole = input;
                    let mut whole_state = start();
                    $varying(&cs, &mut whole_state, &mut whole);
                    for block in [1, 7, 64] {
                        let mut buf = input;
                        let mut state = start();
                        for (b, c) in buf.chunks_mut(block).zip(cs.chunks(block)) {
                            $varying(c, &mut state, b);
                        }
                        assert_eq!(bits(&buf), bits(&whole));
                        assert_eq!(state, whole_state);
                    }
                }

                #[test]
                fn slices_of_different_lengths() {
                    let input = noise();
                    let mut one = input;
                    let mut one_state = start();
                    $process(&C1, &mut one_state, &mut one);

                    // A cascade runs as many sections as both slices have.
                    let mut buf = input;
                    let mut states = [start()];
                    $cascade(&[C1, C2], &mut states, &mut buf);
                    assert_eq!((bits(&buf), states), (bits(&one), [one_state]));
                    let mut buf = input;
                    let mut states = [start(), start()];
                    $cascade(&[C1], &mut states, &mut buf);
                    assert_eq!((bits(&buf), states), (bits(&one), [one_state, start()]));
                    let mut buf = input;
                    $cascade(&[], &mut states, &mut buf);
                    $cascade(&[C1], &mut [], &mut buf);
                    assert_eq!(bits(&buf), bits(&input));
                    assert_eq!(states, [one_state, start()]);

                    // Samples without coefficients are left alone.
                    let mut buf = input;
                    let mut state = start();
                    $varying(&[C1; 5], &mut state, &mut buf);
                    assert_eq!(buf[..5], one[..5]);
                    assert_eq!(buf[5..], input[5..]);
                    let after_five = $state {
                        x1: input[4],
                        x2: input[3],
                        y1: one[4],
                        y2: one[3],
                    };
                    assert_eq!(state, after_five);
                    let mut buf = input;
                    let mut state = start();
                    $varying(&[C1; N + 3], &mut state, &mut buf);
                    assert_eq!((bits(&buf), state), (bits(&one), one_state));

                    // Empty slices change nothing.
                    let mut state = start();
                    $process(&C1, &mut state, &mut []);
                    $varying(&[], &mut state, &mut buf);
                    $varying(&[C1], &mut state, &mut []);
                    assert_eq!((bits(&buf), state), (bits(&one), start()));
                }
            }
        };
    }

    df1_tests!(
        f64_tests,
        f64,
        u64,
        CoeffsF64,
        Df1StateF64,
        step_df1_f64,
        process_df1_f64,
        process_df1_cascade_f64,
        process_df1_varying_f64,
        |c: &CoeffsF64, x: f64, x1: f64, x2: f64, y1: f64, y2: f64| {
            (((c.b0 * x + c.b1 * x1) + c.b2 * x2) - c.a1 * y1) - c.a2 * y2
        },
        StateF64,
        process_f64,
        1e-12
    );
    df1_tests!(
        f32_tests,
        f32,
        u32,
        CoeffsF32,
        Df1StateF32,
        step_df1_f32,
        process_df1_f32,
        process_df1_cascade_f32,
        process_df1_varying_f32,
        |c: &CoeffsF32, x: f32, x1: f32, x2: f32, y1: f32, y2: f32| {
            (((c.b0 * x + c.b1 * x1) + c.b2 * x2) - c.a1 * y1) - c.a2 * y2
        },
        StateF32,
        process_f32,
        2e-5
    );
    #[cfg(feature = "std")]
    df1_tests!(
        fma_f64_tests,
        f64,
        u64,
        CoeffsF64,
        Df1StateF64,
        step_df1_fma_f64,
        process_df1_fma_f64,
        process_df1_cascade_fma_f64,
        process_df1_varying_fma_f64,
        |c: &CoeffsF64, x: f64, x1: f64, x2: f64, y1: f64, y2: f64| {
            let feed_forward = c.b2.mul_add(x2, c.b1.mul_add(x1, c.b0 * x));
            (-c.a2).mul_add(y2, (-c.a1).mul_add(y1, feed_forward))
        },
        StateF64,
        process_f64,
        1e-12
    );
    #[cfg(feature = "std")]
    df1_tests!(
        fma_f32_tests,
        f32,
        u32,
        CoeffsF32,
        Df1StateF32,
        step_df1_fma_f32,
        process_df1_fma_f32,
        process_df1_cascade_fma_f32,
        process_df1_varying_fma_f32,
        |c: &CoeffsF32, x: f32, x1: f32, x2: f32, y1: f32, y2: f32| {
            let feed_forward = c.b2.mul_add(x2, c.b1.mul_add(x1, c.b0 * x));
            (-c.a2).mul_add(y2, (-c.a1).mul_add(y1, feed_forward))
        },
        StateF32,
        process_f32,
        2e-5
    );
}

#[cfg(test)]
mod mixed_tests {
    use super::bilinear_tests::Rng;
    use super::*;

    const N: usize = 200;

    /// Low-passes at 20 Hz and 3 kHz, `Q` = 0.7 and 10, at 192 kHz.
    fn coeffs() -> [CoeffsF64; 2] {
        [(20.0, 0.7), (3000.0, 10.0)].map(|(freq_hz, q)| {
            CoeffsF64::bilinear(&analog::cookbook::low_pass_f64(q), freq_hz, 192000.0)
        })
    }

    /// `N` inputs in `[-1, 1)`.
    fn noise() -> [f32; N] {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        core::array::from_fn(|_| rng.next(-1.0, 1.0) as f32)
    }

    /// `xs` converted to `f64`, `run`, and rounded to `f32`, as bits.
    fn through_f64(xs: &[f32; N], run: impl FnOnce(&mut [f64])) -> [u32; N] {
        let mut wide = xs.map(f64::from);
        run(&mut wide);
        wide.map(|y| (y as f32).to_bits())
    }

    fn bits(xs: &[f32; N]) -> [u32; N] {
        xs.map(f32::to_bits)
    }

    /// Blocks of every size give the outputs and the final states of the `f64` functions on the
    /// whole signal converted to `f64`, each output rounded to `f32`.
    macro_rules! mixed_tests {
        ($name:ident, $step:ident, $process:ident, $process_f64:ident, $step_df1:ident,
         $process_df1:ident, $cascade:ident, $varying:ident, $process_df1_f64:ident,
         $cascade_f64:ident, $varying_f64:ident) => {
            mod $name {
                use super::*;

                #[test]
                fn transposed_form() {
                    let xs = noise();
                    for c in coeffs() {
                        let start = StateF64 { s1: 0.3, s2: -0.2 };
                        let mut end = start;
                        let expected = through_f64(&xs, |b| $process_f64(&c, &mut end, b));
                        for block in [1, 7, N] {
                            let (mut buf, mut state) = (xs, start);
                            for b in buf.chunks_mut(block) {
                                $process(&c, &mut state, b);
                            }
                            assert_eq!((bits(&buf), state), (expected, end));
                        }
                        let mut state = start;
                        let ys = xs.map(|x| $step(&c, &mut state, x));
                        assert_eq!((bits(&ys), state), (expected, end));
                    }
                }

                #[test]
                fn direct_form_1() {
                    let xs = noise();
                    let start = Df1StateF64 {
                        x1: 0.3,
                        x2: -0.7,
                        y1: 0.11,
                        y2: 0.23,
                    };
                    for c in coeffs() {
                        let mut end = start;
                        let expected = through_f64(&xs, |b| $process_df1_f64(&c, &mut end, b));
                        for block in [1, 7, N] {
                            let (mut buf, mut state) = (xs, start);
                            for b in buf.chunks_mut(block) {
                                $process_df1(&c, &mut state, b);
                            }
                            assert_eq!((bits(&buf), state), (expected, end));
                        }
                        let mut state = start;
                        let ys = xs.map(|x| $step_df1(&c, &mut state, x));
                        assert_eq!((bits(&ys), state), (expected, end));
                    }

                    let c = coeffs();
                    let mut ends = [start; 3];
                    let expected = through_f64(&xs, |b| $cascade_f64(&c, &mut ends, b));
                    // Rounding between the sections would give other outputs.
                    let mut rounded = xs;
                    $process_df1(&c[0], &mut start.clone(), &mut rounded);
                    $process_df1(&c[1], &mut start.clone(), &mut rounded);
                    assert_ne!(bits(&rounded), expected);
                    for block in [1, 7, N] {
                        let (mut buf, mut states) = (xs, [start; 3]);
                        for b in buf.chunks_mut(block) {
                            $cascade(&c, &mut states, b);
                        }
                        assert_eq!((bits(&buf), states), (expected, ends));
                    }

                    let cs: [CoeffsF64; N] = core::array::from_fn(|n| c[n % 2]);
                    let mut end = start;
                    let expected = through_f64(&xs, |b| $varying_f64(&cs, &mut end, b));
                    let (mut buf, mut state) = (xs, start);
                    $varying(&cs, &mut state, &mut buf);
                    assert_eq!((bits(&buf), state), (expected, end));
                }

                #[test]
                fn slices_of_different_lengths() {
                    let xs = noise();
                    let c = coeffs();
                    let zero = Df1StateF64::default();

                    // Samples without coefficients are left alone.
                    let (mut buf, mut state) = (xs, zero);
                    $varying(&[c[1]; 5], &mut state, &mut buf);
                    let (mut five, mut after_five) = (xs, zero);
                    $process_df1(&c[1], &mut after_five, &mut five[..5]);
                    assert_eq!((bits(&buf), state), (bits(&five), after_five));

                    // A cascade runs as many sections as both slices have; none leave the samples.
                    let (mut one, mut end) = (xs, zero);
                    $process_df1(&c[1], &mut end, &mut one);
                    let (mut buf, mut states) = (xs, [zero]);
                    $cascade(&[c[1], c[0]], &mut states, &mut buf);
                    assert_eq!((bits(&buf), states), (bits(&one), [end]));
                    let mut buf = xs;
                    $cascade(&[], &mut states, &mut buf);
                    $cascade(&c, &mut [], &mut buf);
                    assert_eq!((bits(&buf), states), (bits(&xs), [end]));

                    // Empty blocks change nothing.
                    let mut state = StateF64 { s1: 0.3, s2: -0.7 };
                    $process(&c[0], &mut state, &mut []);
                    assert_eq!(state, StateF64 { s1: 0.3, s2: -0.7 });
                    $process_df1(&c[0], &mut end, &mut []);
                    $varying(&c, &mut end, &mut []);
                    $cascade(&c, &mut states, &mut []);
                    assert_eq!(states, [end]);
                }
            }
        };
    }

    mixed_tests!(
        plain,
        step_mixed_f32,
        process_mixed_f32,
        process_f64,
        step_df1_mixed_f32,
        process_df1_mixed_f32,
        process_df1_cascade_mixed_f32,
        process_df1_varying_mixed_f32,
        process_df1_f64,
        process_df1_cascade_f64,
        process_df1_varying_f64
    );
    #[cfg(feature = "std")]
    mixed_tests!(
        fused,
        step_mixed_fma_f32,
        process_mixed_fma_f32,
        process_fma_f64,
        step_df1_mixed_fma_f32,
        process_df1_mixed_fma_f32,
        process_df1_cascade_mixed_fma_f32,
        process_df1_varying_mixed_fma_f32,
        process_df1_fma_f64,
        process_df1_cascade_fma_f64,
        process_df1_varying_fma_f64
    );
}
