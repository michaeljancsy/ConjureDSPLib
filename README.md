# ConjureDSPLib

A Rust library of audio DSP building blocks, verified in Lean.

What sets it apart is a set of machine-checked [Lean 4](https://lean-lang.org) proofs about the
code. For each function they state exactly which floating-point operations it performs and that it
never fails (no panic, no out-of-bounds index). They also bound how far the filters' outputs can be
from exact arithmetic, and the gain ramp's gains from the exact straight line, under stated
conditions and assumptions.

The proofs are about a translation of the Rust into Lean by
[Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas),
and hold under stated conditions and the assumptions listed [below](#what-is-assumed-not-proved).

## What's in it

Every module has `f32` and `f64` versions (functions end in `_f32` / `_f64`, types in `F32` /
`F64`). The exceptions are `noise::LcgState`, `noise::next_u15`, `analog::shelf_sections_needed`,
`fft_real::trig_len`, `convolution::two_stage_sizes` and `convolution::TwoStageSizes`, integer code
shared by both precisions; the design functions of `halfband` and `biquad`, which are `f64` only;
the `mixed` functions of `biquad`, which filter `f32` audio with `f64` coefficients and state; and
`smoother`, `compressor` and `limiter`, whose `f32` functions keep their level and its coefficients
in `f64`, so the coefficient functions, the smoother's steps and the compressor's detector steps are
`f64` only.

- `gain`: multiply by a fixed gain (`apply`), or by a gain that moves in a straight line across a
  block (`ramp`).
- `one_pole`: one-pole feedback filter, `y[n] = x[n] + a·y[n-1]`.
- `smoother`: one-pole smoother, `y[n] = y[n-1] + (1 - a)·(x[n] - y[n-1])`, for gliding toward a
  target; `step_coeff` and `process_coeff` take the fraction `c = 1 - a` directly.
- `linear_smoother`: a value that moves in a straight line to a new target over a set number of
  samples, then stays there (`set_target`, `step`, `process`), with its state kept across blocks.
- `crossfade`: a blend from one signal to another, `y = w_from·from + w_to·to`, at a fade position
  `f` from 0 (`from`) to 1 (`to`) taken from a `linear_smoother`, on the linear curve
  (`w_from = 1 - f`, `w_to = f`: `linear`, `linear_step`) or the equal-power curve
  (`w_from = cos(f·π/2)`, `w_to = sin(f·π/2)`: `equal_power`, `equal_power_step`).
- `bypass`: switches between a processed signal and the unprocessed input, delayed by the
  processor's latency, with a crossfade (`set_bypassed`, `process`); built from `delay`,
  `linear_smoother` and `crossfade`.
- `allpass1`: first-order all-pass filter, `y[n] = c·(x[n] - y[n-1]) + x[n-1]`, with a design
  function for `c` from a corner frequency (`coeff`).
- `mid_side`: a stereo pair as mid (half the sum) and side (half the difference), and back
  (`encode`, `decode`, and `encode_block`, `decode_block` in place on two slices).
- `output_stage`: a stereo output's gain, position (-1 is left, 0 the center, 1 right) and polarity
  per channel, applied in place (`process`), each gliding to its new value with
  `linear_smoother`. The position gains (`pan_gains`) follow a balance law (the far channel falls
  in a straight line to 0) or a constant-power one (`cos` and `sin` curves), and a change of law
  glides too (`blend_gains`).
- `clip`: soft clippers, `y = post·f(pre·x)` with a gain before and after the curve `f`: a cubic
  (`v - v³/3` between -1 and 1, `±2/3` outside), `tanh(v)`, `v/√(1 + v²)` and
  `(2/π)·arctan((π/2)·v)` (`process_cubic`, `process_tanh`, `process_algebraic`, `process_arctan`
  in place on a block; `cubic`, `tanh`, `algebraic`, `arctan` for one sample, without the gains).
- `biquad`: second-order filter in transposed direct form II, with coefficients you supply or
  compute from an analog section (`analog::SectionF64`) by the bilinear transform, prewarped so that
  a chosen frequency lands exactly (`CoeffsF64::bilinear`; `bilinear1` reads only a first-order
  section's coefficients); and a band-pass from a center frequency and a quality factor `Q`, with
  gain 1 (0 dB) at the center for every `Q > 0` in exact arithmetic, by the closed form in R.
  Bristow-Johnson's *Audio EQ Cookbook* (`CoeffsF64::band_pass`); and low-pass, high-pass, band-pass
  and peaking EQ designs whose magnitude, in exact arithmetic, equals the analog prototype's at
  chosen frequencies, after M. Vicanek, with his formulas rearranged (`CoeffsF64::matched_low_pass`,
  `matched_high_pass`, `matched_band_pass`, `matched_peak`, and the simpler
  `matched_low_pass_simple`, `matched_high_pass_simple`, `matched_band_pass_simple`). Also in direct
  form I, whose state is the previous two inputs and outputs (`step_df1`, `process_df1`), with
  cascades (`process_df1_cascade`) and one set of coefficients per sample (`process_df1_varying`).
  The coefficient formulas are in `f64`. For `f32` audio, the `mixed` functions
  (`process_mixed_f32`, `process_df1_mixed_f32` and the others) take those coefficients, compute in
  `f64` inside and round only the output.
- `svf`: trapezoidal state-variable filter, with design functions for eight shapes (low-pass,
  high-pass, band-pass, notch, all-pass, bell, low shelf, high shelf), whose formulas follow
  A. Simper (Cytomic); `CoeffsF64::design` picks the design function by a `Shape`.
- `svf_smoothed`: the `svf` filter with a cutoff, `Q` and gain that glide to new values (each a
  `linear_smoother`), its coefficients recomputed every `control_period` samples whatever the
  block sizes (`process`), and a glide length in proportion to the size of the jump (`ramp_steps`).
- `halfband`: half-band low-pass filters for doubling and halving the sample rate, as two chains of
  first-order all-pass cells that run at the lower rate: `upsample`, `downsample`, and
  `downsample_split`, which also returns the upper half-band; in slices or one sample at a time
  (the `_step` ones). The design functions, in `f64`, give the coefficients for a stop-band
  attenuation and a transition width (`design_f64`) or for a number of coefficients
  (`design_for_count_f64`). A port of HIIR 1.50 by Laurent de Soras, with different formulas in the
  design functions.
- `delay`: delay line of a whole number of samples, in a buffer the caller owns; a block at a time
  (`process`), or one sample at a time, reading before writing, for feedback (`read`, `write`);
  and reads between samples, by four-point cubic Lagrange interpolation (`read_interp`), also
  from a delay of 0 by taking the sample about to be written (`read_interp_with_input`). Both take
  the delay in `f64`, for `f32` samples too.
- `compressor`: feed-forward dynamic range compressor, after D. Giannoulis, M. Massberg and
  J. D. Reiss (2012): threshold, ratio (an infinite one gives a limiter), soft or hard knee,
  attack, release and make-up gain. The level is measured in decibels, and the attack and release
  smooth the gain reduction in decibels. A block at a time, from the audio itself (`process`) or a
  separate side chain (`process_sidechain`), or the gain for one sample (`step`); and its parts:
  the static curve (`gain_computer`, `gain_reduction`), the level (`level_db`), the coefficient of
  a time constant (`coeff`), and two peak detectors (`detector_step`, and the alternative
  `detector_branching_step`).
- `limiter`: look-ahead peak limiter with a max filter, after P. Hämäläinen (DAFx-02): it turns the
  signal down before a peak arrives, so that no output is above the threshold
  (`step`, `process`). The output is `N` samples behind the input, `N` the look-ahead. `coeff` gives
  the coefficient `a` of its smoothed level and `beta` the constant `β = (1 - a)^(N + 1)`; an
  optional smaller coefficient `a_release` slows the release. The caller owns the two buffers.
- `interp2`: interpolation to twice the sample rate with an FIR filter you supply, split into its
  even-indexed and odd-indexed taps (`process`), a block at a time, with the last inputs in a
  buffer the caller owns.
- `complex`: complex numbers (`ComplexF64`, `ComplexF32`) for filter design, with plain functions
  (no operators): add, subtract, negate, conjugate, scale by a real number, squared magnitude,
  multiply and divide. Multiplication and division follow the C standard's Annex G, without its
  recovery of infinities. Division scales the divisor by a power of two so that it does not
  overflow or underflow needlessly. Also the principal square root (`sqrt`) and the roots of
  `a·x² + b·x + c = 0` for complex `a`, `b`, `c` (`quad_roots`), each computed in a form that
  avoids cancellation, the quadratic's discriminant with the rounding errors added back.
- `analog`: analog filter sections `H(s) = (n2·s² + n1·s + n0)/(d2·s² + d1·s + d0)` of order one
  or two (`SectionF64`, `SectionF32`), and their frequency response at `s = jω` (`s` the Laplace
  variable, `j` the imaginary unit), for a frequency `ω`: `H(jω)` (`response`), `|H(jω)|²`
  (`power`), and the same for sections in series (`cascade_response`, `cascade_power`); the
  frequencies of one section's magnitude peaks and dips, in closed form, with `|H(jω)|²` at each
  (`extrema`); and the sections of a constant-slope filter (`fractional_slope`), whose magnitude
  approximately follows a straight line of slope `α` (about `6.02·α` dB per octave,
  `-1 < α < 1`) across a band, from real poles and zeros interleaved in log frequency, and the
  slope at one frequency (`fractional_slope_slope`); the sections of a Butterworth low shelf of any
  order with its corner at 1 rad/s (`butterworth_low_shelf`; `shelf_sections_needed` counts them),
  which the transforms that follow turn into a low shelf, a high shelf or a band shelf (a peaking
  filter) at any frequency; and the sections of a filter from normalized
  low-pass prototype sections (cutoff 1 rad/s): low-pass at `ω₀` (`lp_to_lp`, `s → s/ω₀`),
  high-pass (`lp_to_hp`, `s → ω₀/s`) and band-pass with center `ω₀` and quality factor `Q`
  (`lp_to_bp`, `s → (s² + ω₀²)/(B·s)` with `B = ω₀/Q`, two sections for each second-order one;
  `bp_sections_needed` counts them), and the prototype's sections from one pole per conjugate
  pair, a real pole and zeros on the axis (`sections_from_poles`); and the two edge frequencies of
  a band from its center `ω₀` and `Q` (`band_edges`: geometric mean `ω₀`, difference `ω₀/Q`) and
  back (`q_from_edges`), and its bandwidth in octaves from `Q` and back (`octaves_from_q`,
  `q_from_octaves`).
- `analog::cookbook`: the analog prototype sections of R. Bristow-Johnson's *Audio EQ Cookbook*,
  normalized to 1 rad/s: low-pass, high-pass, two band-passes, notch, all-pass, peaking EQ, low
  shelf and high shelf, from a quality factor `Q` and (for the last three) a gain in decibels
  `gain_db`, through `A = 10^(gain_db/40)`; and the `Q` of a shelf from the Cookbook's shelf
  slope (`q_from_shelf_slope`).
- `prototype`: the poles, zeros and gain of normalized analog low-pass filters (band edge 1 rad/s)
  of any order: Butterworth (`butterworth`), Chebyshev type I with a chosen pass-band ripple
  (`chebyshev1`) and type II with a chosen stop-band attenuation (`chebyshev2`), and elliptic with
  both (`elliptic`; `elliptic_selectivity` gives the ratio of its band edges). One pole is stored
  per conjugate pair, then the real pole of an odd order, ready for `analog::sections_from_poles`.
  The `f32` functions compute in `f64` and round the finished values.
- `fft_real`: fast Fourier transform of a block of `n` real samples, `n` a power of two up to
  `2^30`, into `n` real numbers (`forward`), and back (`inverse`, which returns `n` times the
  samples; `rescale` divides by `n`), with a cosine table computed once per size (`init_trig`). A
  port of L. de Soras's FFTReal 2.11.
- `convolution`: a stream of samples filtered with a long finite impulse response (FIR) filter,
  block by block, through `fft_real` (uniformly partitioned overlap-save convolution): the filter
  prepared once (`set_filter`), blocks of `B` samples filtered in place with no delay, `B` a power
  of two up to `2^29` (`process`), one block that crossfades to another filter
  (`process_crossfade`), and silence (`reset`). Also with the filter's start in short partitions
  and the rest in longer ones, still with no delay (`set_filter_two_stage`, `process_two_stage`,
  `reset_two_stage`; `two_stage_sizes` gives the buffers' lengths).
- `fir_design`: FIR (finite impulse response) filter design from a target at the frequencies
  `2πk/n`, `0 ≤ k ≤ n/2`, for `n` taps, `n` a power of two from 2 to `2^30`, and a window: a
  linear-phase filter from a magnitude (`linear_phase`), or a filter from a magnitude and phase
  given as real and imaginary parts (`from_response`); and the periodic Hann window
  (`hann_periodic`).
- `kaiser`: linear-phase low-pass FIR (finite impulse response) filter design by the Kaiser window
  method: the taps from a cutoff in radians per sample and a shape parameter `β` (`low_pass`),
  Kaiser's estimates of `β` and of the filter's order from a stop-band attenuation in decibels and
  a transition width (`beta`, `order`), and the window itself (`window`).
- `stft`: short-time Fourier analysis: a stream of samples cut into overlapping frames of `n`, one
  every `n/2` samples (`push`), and the magnitude spectrum of each, windowed, through `fft_real`
  (`analyze`), for `n` a power of two from 4 to `2^30`; `reset` starts again.
- `noise`: noise in `[-1, 1)` from the linear congruential generator of the C standard's example
  `rand` (15 output bits from a 31-bit state), the same on every run: one value at a time
  (`next`), or a block filled (`fill`) or added to (`add`). Not for statistical work.
- `special`: the modified Bessel function of the first kind of order zero, `I₀(x)`
  (`bessel_i0`), by its power series; the arithmetic-geometric mean `M(a, b)` (`agm`); the
  complete elliptic integral of the first kind, `K = π/(2·M(1, k'))`, from the modulus `k`
  (`ellipk`) or from `k' = √(1 - k²)` (`ellipk_kp`); and the Jacobi elliptic functions `sn(u, k)`,
  `cn(u, k)` and `dn(u, k)`, from `u`, `k` and `k'` (`jacobi`).

With the optional cargo feature `std`, `one_pole`, `smoother`, `allpass1`, `biquad`, `svf` and
`svf_smoothed` also have fused multiply-add versions (`step_fma_f64`, `process_fma_f64` and the
`_f32` ones, for the smoother also `step_coeff_fma_f64` and `process_coeff_fma_f64` and no `f32`
steps, and for the direct form I biquad `step_df1_fma_f64`, `process_df1_fma_f64`,
`process_df1_cascade_fma_f64` and `process_df1_varying_fma_f64`, and `mixed_fma` versions of the
biquad's `mixed` functions), `halfband` of its processing functions (`upsample_fma_f64`,
`upsample_step_fma_f64` and so on), `crossfade` fused versions of its functions (`linear_fma_f64`,
`linear_step_fma_f64` and the others), `interp2` a fused `process` (`process_fma_f64`,
`process_fma_f32`), `complex` a fused multiplication (`mul_fma_f64`, `mul_fma_f32`) and
`convolution` fused products of spectra (`process_fma_f64`, `process_crossfade_fma_f64`,
`process_two_stage_fma_f64` and the `_f32` ones); see [Fused
multiply-add](#fused-multiply-add-the-std-feature).

## How to use it

Add it from crates.io:

```toml
[dependencies]
conjure-dsp-lib = "0.1"
```

For example, a low-pass filter on one channel:

```rust
use conjure_dsp_lib::svf;

// A 1 kHz low-pass at 48 kHz, Q = 0.7071, in f32.
let coeffs = svf::CoeffsF32::low_pass(1_000.0, 48_000.0, 0.7071);
let mut state = svf::StateF32::default(); // one per channel, kept between blocks

let mut block = [0.0_f32; 64]; // your audio
svf::process_f32(&coeffs, &mut state, &mut block); // filters in place
```

The crate declares a minimum Rust version of 1.93 (`rust-version` in `Cargo.toml`); this
repository's own checks use exactly Rust 1.93.1 (`rust-toolchain.toml`). Its one dependency is
`libm`, pinned exactly to 0.2.16 with default features off.

For the fused multiply-add functions, turn on the `std` feature:

```toml
[dependencies]
conjure-dsp-lib = { version = "0.1", features = ["std"] }
```

The documentation of each module (`cargo doc --open`) gives exact behavior, including edge cases
such as empty blocks, an empty delay buffer and changing the delay between calls.

## Real-time use

Per-sample code does no memory allocation, takes no locks and makes no system calls.

- **Allocation and system calls** are ruled out by the build together with one property of the
  code: the crate is `no_std` and has no `extern crate alloc` or `extern crate std` (the compiler
  does not forbid adding them), and it forbids `unsafe` code when the crate itself is built (as
  `scripts/check.sh` does). `libm` is relied on to do the same.
- **Locks:** that it takes none is a property of the code (it uses no atomics or other
  synchronization), not enforced by the compiler.
- **Panics:** a panic would run the program's panic handler, which can allocate, lock and make
  system calls. That the functions never panic is proved of the translated code.
- None of this is otherwise proved in Lean.

With the `std` feature on, the crate is no longer `no_std`: it links Rust's standard library, so
the build no longer rules out allocation and system calls. The feature only adds the fused
functions, which call `f64::mul_add` and `f32::mul_add`; the source of every other function is
the same in both builds, since nothing else in the code depends on the feature (a property of the
code, not proved). With the feature off, the build is the `no_std` one described above. The
proofs are about the build with the feature on (Charon translates it with `--features std`),
which contains every function of the other build too.

On processors with a fused multiply-add instruction (64-bit Arm, Apple silicon included, and
x86-64 built with the `fma` target feature), each `mul_add` is expected to compile to that one
instruction; otherwise it is expected to be a call to the platform C library's `fma` routine
(expected, not measured).

## Fused multiply-add (the `std` feature)

The fused functions use `mul_add`, one rounding of `a·b + c`, in a fixed grouping, on every
processor:

- `one_pole::step_fma_*`: `y = a.mul_add(state, x)`.
- `smoother::step_coeff_fma_f64`: `y = c.mul_add(x - state, state)`; `smoother::step_fma_f64` the
  same with `c = 1.0 - a` (computed once per block by `process_fma_*`).
- `allpass1::step_fma_*`: `y = c.mul_add(x - y1, x1)`.
- `biquad::step_fma_*`: `y = b0.mul_add(x, s1)`, `s1 = b1.mul_add(x, -(a1·y)) + s2`,
  `s2 = b2.mul_add(x, -(a2·y))`.
- `biquad::step_df1_fma_*`:
  `y = (-a2).mul_add(y2, (-a1).mul_add(y1, b2.mul_add(x2, b1.mul_add(x1, b0·x))))`. This one is not
  checked against clang.
- `biquad::*_mixed_fma_f32`: the `f64` fused step of the same form, between the two conversions.
- `svf::step_fma_*`: `hp = ((-(k + g)).mul_add(s1, x) - s2)·d`, `bp = g.mul_add(hp, s1)`,
  `lp = g.mul_add(bp, s2)`, `s1 = g.mul_add(hp, bp)`, `s2 = g.mul_add(bp, lp)`,
  `y = m_lp.mul_add(lp, m_hp.mul_add(hp, m_bp·bp))`. The coefficients come from the same
  (unfused) `CoeffsF64::new` and design functions.
- `svf_smoothed::step_fma_*`: the filtering is `svf::step_fma_*`; the glides and the coefficients
  are those of the unfused functions.
- `halfband::*_fma_*`: each cell `t = a.mul_add(s - y1, x1)`. This one is not checked against
  clang, and no error bound is proved for it.
- `crossfade::linear_step_fma_*`: `y = f.mul_add(to, (1 - f)·from)`;
  `crossfade::equal_power_step_fma_*`: `y = w_to.mul_add(to, w_from·from)`. At `f = 0` and
  `f = 1` they return `from` and `to`, like the unfused ones. These are not checked against clang.
- `interp2::process_fma_*`: for the even outputs `acc = h[0]·x[m]`, then
  `acc = h[2n].mul_add(x[m - n], acc)` for `n = 1, 2, …`, and in the same way with `h[2n + 1]` for
  the odd ones (`h` the filter, `x` the input).
- `complex::mul_fma_*`: `re = a.mul_add(c, -(b·d))`, `im = a.mul_add(d, b·c)`, for
  `(a + ib)·(c + id)`. This one is not checked against clang, and no error bound is proved for
  it.
- `convolution::process_fma_*`, `convolution::process_crossfade_fma_*`,
  `convolution::process_two_stage_fma_*`: in the product of two spectra stored as in `fft_real`, for
  `0 < k < B`, `xr.mul_add(hr, -(xs·hs))` and `xr.mul_add(hs, xs·hr)`, with `xr`, `hr` the values
  stored at `k` and `xs`, `hs` those at `B + k`. Also not checked against clang, and with no error
  bound proved.

For `one_pole`, `smoother`, `allpass1`, `biquad::step_fma_*` and `svf`, this is how clang contracts
the unfused expressions with its default `-ffp-contract=on`, so on Apple silicon each of those fused
steps computes the same as the same step written in C or C++ and built with clang (worked out
outside Lean, not proved: checked against Apple clang 17, arm64, -O2). For the SVF that is the step
only: clang also fuses `1 + g·(g + k)` in the coefficient calculation, so a C or C++ SVF can get a
different `d` from this crate's unfused `CoeffsF64::new`, and the whole filter matches only if `d`
is computed unfused there too (worked out outside Lean, not proved).

The proofs show that each fused function computes exactly this grouping and never fails, and that
each fused filter except `halfband` meets the same whole-block error bounds (and, for the smoother,
the same settling bounds) as its unfused version, with the same constants. The `_of_inputs` and
settling theorems have exactly the unfused ones' conditions; the others replace the no-overflow
condition `NoOverflow_*` by `NoOverflowFma_*`, which is about the fused function's own intermediate
results. The fused linear crossfade meets the unfused one's error bound, under the same conditions,
and so does the fused `interp2`, when its own output is finite. Tighter bounds for the fused
versions are not proved.

Advice on speed (expected, not measured): where the build cannot assume a fused multiply-add
instruction (x86-64 without the `fma` target feature, which is Rust's default for x86-64), each
`mul_add` is expected to be a call to the C library's `fma`. Some C libraries (glibc on x86-64,
for example) use the hardware instruction at run time when the processor has it, so the cost may
be only the call; on a processor without the instruction, or with a C library that computes it in
software, it can be many times slower than a multiply and an add. Use the unfused functions there,
or build with `-C target-feature=+fma` for processors that have the instruction.

## What is proved, in brief

The theorems are about the Lean translation of the Rust code, under the assumptions in the next
section. "Never fails" means the translated function always returns normally: no panic, no
out-of-bounds index, no arithmetic overflow on indices, and it terminates. The exact statement and
every condition of each theorem are in [proofs/README.md](https://github.com/michaeljancsy/ConjureDSPLib/blob/v0.1.1/proofs/README.md); this summary is no
substitute for them.

| Module | What is proved, under the conditions in proofs/README.md |
|---|---|
| every module (†) | Never fails; computes exactly the stated operations, in the code's order |
| `gain` | Ramp: each gain within a stated bound of the ideal line; finite gains never move the wrong way |
| `one_pole` | Error bound for every output of a block of any length, against exact arithmetic |
| `smoother` | The same; and, for a steady input, how far from it the state can be after `n` steps |
| `linear_smoother` | After `set_target` with `n` steps, a block's step `n` and every later step return the target exactly (one step at a time or across several blocks, this follows from `linear_smoother.step_f64_spec` and `linear_smoother.process_f64_spec` with `linear_smoother.process_f64_lands`; no single theorem states it across blocks); each value before that is within a stated bound of the exact straight line |
| `crossfade` | At `f = 0` the output is `from` and at `f = 1` it is `to`, whatever the other signal holds, infinity and NaN included (bit for bit, except that a NaN is only known to stay NaN); after `linear_smoother::set_target` to 1 (or 0) with `n` steps, output sample `n - 1` (counting from 0) and every later one in the block are `to` (or `from`, within the shorter of the two lengths), and so on across blocks until the next `set_target` (applying `crossfade.linear_f64_lands` or `crossfade.equal_power_f64_lands` to each block in turn; no single theorem states it across blocks); splitting a block changes nothing when the first part's two slices have the same length; the linear weights add to exactly 1 for `1/2 ≤ f ≤ 1`, and to 1 within half the unit roundoff for `0 ≤ f < 1/2`; for `0 ≤ f ≤ 1` and finite inputs not too large, the linear output is within a stated bound of exact arithmetic; in exact arithmetic, the linear weights keep the power factor `w_from² + 2·w_from·w_to·r + w_to²` at 1 for correlation `r = 1`, and the equal-power weights for `r = 0`; no error bound for the equal-power curve (libm modeled, see below) |
| `bypass` | With `d` the smaller of the latency and the dry buffer's length less one (0 for an empty buffer), `n` the shorter of the two lengths and `f` the fade position (0 processed, 1 bypassed): where `f = 1` the output is the input `d` samples earlier, whatever the processed signal holds, infinity and NaN included, and where `f = 0` it is the processed signal (bit for bit, except that a NaN is only known to stay NaN); after `set_bypassed` with `fade_samples` samples, output sample `fade_samples - 1` (counting from 0) and every later one of the next block's first `n` are the delayed input (or the processed signal), and so on across blocks until the next `set_bypassed` (applying `bypass.process_f64_lands` to each block in turn; no single theorem states it across blocks); splitting a block changes nothing when the first part's two slices have the same length; when the processed signal is the input delayed by exactly the latency, the buffer is longer than the latency, the curve is linear, `f` starts at rest at a position from 0 to 1, each fade has at most 2^53 samples in `f64` (2^24 in `f32`) and the samples are finite and not too large, every output is within a stated bound of the delayed input, during a fade as well (libm modeled, see below) |
| `allpass1` | Error bound for every output of a block of any length, against exact arithmetic; in exact arithmetic, the outputs stay bounded when `\|c\| < 1`; the design function computes exactly the stated operations (libm modeled, see below) |
| `mid_side` | Decoding an encoded pair gives it back exactly (bit for bit, except that a zero may come back with the other sign) when the sum and difference are not rounded and are each 0 or at least `2^-1021` in size (`2^-125` in `f32`); encoding a decoded pair, when the sum and difference are not rounded and twice each input is at most the largest finite value. Both hold for whole multiples of `2^-52` (`2^-23` in `f32`) at most 1 in size. Not exact in general (an example is proved). For finite inputs not too large, each channel of either round trip is within a stated bound of the input. In exact arithmetic the two matrices are inverse to each other |
| `output_stage` | Computes exactly the stated operations (libm modeled, see below); the balance gains are exactly `(1, 1)` at the center and `(0, 1)`, `(1, 0)` from the ends outward, and for every position that is not NaN they are in `[0, 1]` and never move the wrong way; the constant-power gains are exact from the ends outward, for every position that is not NaN they are in `[0, 1]` (if libm's `sin` is, for every finite number from 0 to 2) and those at `-p` are those at `p` exchanged, bit for bit, and in exact arithmetic their squares add to 1; for every blend and position that are not NaN, the gains of a blend of the two laws are in `[0, 1]` too, under the same assumption; at rest with gain 1, polarity 1 and a centered balance, every sample comes out unchanged, bit for bit (a NaN is only known to stay NaN), and with polarity -1 exactly negated, within the shorter of the two lengths; once every glide has ended, the factors applied are exactly those of the values the controls end on; splitting a block changes nothing when the first part's two slices have the same length |
| `clip` | The computed cubic is exactly `±2.0 / 3.0` from `±1` outward; for every `v` that is not NaN its size is at most `2.0 / 3.0`; for every finite `v` it is within `(13/12)·2^-53` (`(13/12)·2^-24` in `f32`) of the exact curve. The computed cubic (except at the two zeros, which both give `+0`) and algebraic curve are odd, bit for bit (a NaN is only known to stay NaN). In exact arithmetic: all four curves are odd, continuous and never decrease, have slope 1 at 0, and are at most `2/3` (cubic) or below 1 (the others) in size; and for `\|A\| ≤ 1` the cubic turns `A·sin θ` into `(A - A³/4)·sin θ + (A³/12)·sin 3θ` |
| `biquad` | From a zero state (or one matching a given history), equals the textbook recurrence in exact arithmetic; whole-block error bound (*); the bilinear transform computes exactly the stated operations (libm modeled, see below), and in exact arithmetic (for `a0 ≠ 0` and `K ≠ 0`, `a0` the normalizing term and `K` the prewarping constant) its formula is the analog section's `H(s)` at `s = (1/K)·(1 - z⁻¹)/(1 + z⁻¹)` (`z` the digital frequency variable, where `H`'s denominator is nonzero), keeps the gains at DC, at Nyquist (the analog limit at infinity) and at the chosen frequency (each where the analog denominator there is nonzero), and gives `\|a2\| < 1` and `\|a1\| < 1 + a2` for `K > 0` and a stable analog second-order section; a first-order section (`n2` and `d2` zeros) gets `b2 = a2 = 0` and a stored `a1` with `\|a1\| ≤ 1` (for `d1`, `d0` and the computed `K` above 0 and no overflow), and a constant section (`n1` and `d1` zeros too) just the gain `n0/d0`; nothing about the stored coefficients' responses |
| `biquad` (`band_pass`) | Computes exactly the stated operations (libm modeled, see below), with `b1 = 0` and `b2 = -b0` for any arguments; in exact arithmetic, for `0 < ω0 < π` (`ω0` the center frequency in radians per sample) and `Q > 0`: response 1 at the center, gain at most 1 at every frequency, response 0 at DC and Nyquist, `\|a2\| < 1` and `\|a1\| < 1 + a2`, and the same coefficients as the bilinear transform of `(s/Q)/(s² + s/Q + 1)`; nothing about the stored coefficients' responses |
| `biquad` (`matched_*`) | Each function computes exactly the stated operations (libm modeled, see below); for all arguments, stored `a1` and `a2` that are not NaN are finite, with `\|a2\| < 1` and `\|a1\| < 1 + a2`; in exact arithmetic, for `0 < ω0 < π` (`ω0` the cutoff or center frequency in radians per sample), `Q > 0` and a linear gain `G > 0` at the center: `\|a2\| < 1` and `\|a1\| < 1 + a2`; at DC, gain 1 (low-pass, peaking EQ), a double zero (high-pass) or response 0 (band-pass); at `ω0`, gain `Q` (low-pass, high-pass), 1 (band-pass) or `G` (peaking EQ), the last two with zero slope; for the simpler fits, the DC conditions and the analog prototype's magnitude at Nyquist; nothing about the stored coefficients' gains, or about how close the exact response is to the analog one elsewhere |
| `biquad`, direct form I (`*_df1_*`) | Computes exactly the stated operations; the new state is the last two inputs and outputs, whatever the coefficients; with one set of coefficients per sample, every output is the step's formula applied to the actual previous inputs and outputs; two blocks in turn give the outputs and final state of one (with per-sample coefficients, when the first block has one set per sample); a cascade is its sections in turn; for one section with fixed coefficients, whole-block error bound against the textbook recurrence (*) |
| `biquad`, `f32` audio with `f64` inside (`*_mixed_*`, fused or not) | The outputs and final state are those of the `f64` functions on the samples converted to `f64`, each output rounded once to `f32` (for a cascade, after its last section only); for one section with fixed coefficients, whole-block error bound: the `f64` filter's bound plus that one rounding (*) |
| `svf` | Design functions compute exactly the stated operations (libm modeled, see below); whole-block error bound (*); in exact arithmetic, for a cutoff between 0 and half the sample rate and `Q > 0`, each of the eight designs is the bilinear transform of the Audio EQ Cookbook's analog section of its shape, and stable; a bound on how far the outputs, with the coefficients `design` computes, are from that exact filter's, assuming a stated accuracy of libm's `tan`, `pow` and `sqrt` and under further conditions |
| `svf_smoothed` | With `P` the control period (1 if it is 0): two blocks in turn, with the same sample rate and control period, give the outputs and final state of one; the coefficients are recomputed only at the sample that finds the countdown at 0, then every `P` samples; each run between two redesigns is exactly `svf::process` with that run's coefficients; from the first redesign at which every smoother has landed, the coefficients are those designed at the targets, bit for bit (a NaN is only known to stay NaN), when every smoother at rest at the start has its value equal to its target bit for bit; `ramp_steps` is at most `max_steps`. In exact arithmetic, without input, the sum of the squares of the filter's two state values never grows, however the coefficients change, when at every sample `g ≥ 0`, `k ≥ 0` and `d` is exact. No error bound across redesigns |
| `halfband` | Processing: error bound for every output of a block of any length, from a zero state, against exact arithmetic; with finite coefficients, when the state holds a constant `v` (finite, not `-0.0`), an input of `v` is kept exactly (down, also when `v + v` is finite). In exact arithmetic: the two chains are the polyphase form of the half-band filter `H`; the powers of the low and high bands add up to 1; `H` is 1 at 0 and 0 at half the higher sample rate; up then down is an all-pass filter; the poles are inside the unit circle for coefficients below 1 in size. The design functions compute exactly the stated operations (libm modeled, see below); in exact arithmetic, for a transition width between 0 and 1/2, their formulas give coefficients in `(0, 1)`, in increasing order, so the poles are inside the unit circle |
| `delay` | Exact outputs for any buffer, position and delay; splitting a block changes nothing; reading then writing one sample matches a one-sample block when the delay used is at least 1 (a delay of at least 1 and a buffer of at least 2 samples); the interpolated read computes exactly the stated formula, and at a whole-number delay from 2 to `L - 2` returns the value of the sample `read` returns (a buffer of at most 2^53 samples, the delay and every sample finite); the read from delay 0 returns the input at a delay of 0 or below, `-∞` or NaN (a buffer of at least 5 samples), and from delay 2 up returns exactly what the interpolated read returns (a finite delay of at least 2, or `+∞`) |
| `compressor` | Computes exactly the stated operations (libm modeled, see below); below the knee, the curve returns its input and the gain reduction is exactly 0, for every input level, `-∞` included; with an infinite ratio, above the knee, the curve returns exactly the threshold (a threshold other than `-0`, and a finite difference from it); with a ratio of at least 1, the gain reduction is never NaN or below 0, and it is 0 with a ratio of 1 (finite levels, sizes up to a stated limit); one step of either detector leaves a finite smoothed gain reduction, whatever the settings, state and input, NaN included, and keeps a state of at least 0 at least 0 (inputs of at least 0, coefficients in `[0, 1]`); over a run of any length, every value of the smoothed gain reduction is within a stated bound of the same detector in exact arithmetic (coefficients in `[0, 1)`, sizes up to a stated limit, and a condition that links the coefficients and the sizes). In exact arithmetic, for a ratio of at least 1 or infinite: the curve never decreases and is at most its input (a knee width of at least 0), and has a continuous slope when the knee width is above 0; one smoother reaches `1 - 1/e` of a step after its time constant; both detectors settle on a constant input; nothing about the accuracy of the decibel conversions or the gain |
| `limiter` | **No clipping:** no computed output is above the threshold `T` in size, exactly, for samples that are not NaN, a finite `T ≥ 0`, and any other settings and any state, so the settings may change at any sample; an infinite sample comes out as `T` or `-T`. The level and the detector's buffer stay finite, whatever the samples and settings, NaN included. With settings that belong together and a start from silence, the smoothed level has reached every sample when it comes out, up to a stated rounding factor (ranges for `a`, `a_release`, `β`, `N` and the inputs). Each output is made from the input `N` samples earlier, exactly that input when `T = +∞` (buffers not empty; a NaN is only known to stay NaN), and is never larger than it (finite samples and `T ≥ 0`); splitting a block changes nothing |
| `interp2` | Exact outputs, for any filter, history, position and block lengths; splitting a block changes nothing, when the first block's output is exactly twice as long as its input; for finite taps and a history of at least half as many samples as the filter has taps, rounded up, each output is the float that the whole filter gives, term by term, on the signal with a zero after every sample, or both are zeros; each finite output is within a stated bound of the exact sum, when it has fewer than `2^53` terms (`2^24` in `f32`) |
| `complex` | Addition and multiplication commute and conjugating twice gives the number back, bit for bit (a NaN part is only known to stay NaN); for a finite number, multiplying by one gives its value back; for finite parts and a finite result, each part of a product, and of a quotient (given a nonzero divisor, a finite computed denominator, a scaled denominator that is not tiny, and that libm's `scalbn` scales exactly), is within a stated bound of exact arithmetic; in exact arithmetic, the square root formula squares back to its argument and the quadratic's roots solve the equation (`a ≠ 0`); for real coefficients with the computed `b² - 4ac` at least 0 and no more than half the largest finite value, both computed roots have imaginary part `±0` (given no overflow, divisors that are not tiny, and hypotheses about libm); the computed `b² - 4ac` is within a stated bound of the exact one, `u` times itself plus a term of order `u²` (`u = 2⁻⁵³`), however much cancels, for scaled coefficients whose parts are 0 or of size `2⁻⁴⁸⁰` to `2⁴⁸⁰` |
| `analog` | In exact arithmetic, the formulas are `H(jω)` and `\|H(jω)\|²`, for one section and for a cascade (given no denominator zero at `s = jω`); for finite computed results, `power`'s numerator, denominator and quotient are each within a stated bound of exact arithmetic (the quotient when the denominator's bound is below the exact denominator; the numerator's bound relative apart from underflow terms when `n0·n2 ≤ 0`, the denominator's when `d0·d2 ≤ 0`); no error bound for `response` or the cascades |
| `analog` (`extrema`) | Each function computes exactly the stated operations (libm modeled, see below). In exact arithmetic, with `u = ω²`: `\|H(jω)\|²` is a ratio of quadratics in `u`, whose derivative, where the denominator is not zero, has the sign of a quadratic `P(u)` (written out in the module's documentation); when the denominator is positive for every `u > 0`, a positive root of `P` where `P` decreases is a strict local maximum of `\|H\|²`, and one where it increases a strict local minimum; the code's formulas give roots of `P` (when `P` has two distinct real roots, or is linear and not constant), and the sign of `P'` at each matches its peak-or-dip label; the Cookbook all-pass `(s² - s/Q + 1)/(s² + s/Q + 1)` has `P = 0`; the low-pass `1/(s² + s/Q + 1)` peaks at `u = 1 - 1/(2Q²)` with `\|H\|² = Q²/(1 - 1/(4Q²))` when `Q > 1/√2`. For every section of finite coefficients nothing overflows on the way to the roots (given hypotheses about libm's `ilogb` and `scalbn`), and with a NaN or infinite coefficient nothing is reported; no error bound for the computed frequencies |
| `analog` (`fractional_slope`) | When libm's `pow` returns exactly 1 for `r^(-α)` (`r` the spacing ratio of the poles), every section's numerator equals its denominator, bit for bit (a NaN is only known to stay NaN); in exact arithmetic, for a first pole `w_first > 0` and `r > 0`: gain 1 at DC, real negative poles and zeros, every section stable; for `r > 1` and `0 < \|α\| < 1`, the poles and zeros interleave; how close the slope is to `α` is measured, not proved |
| `analog` (`butterworth_low_shelf`) | Computes exactly the stated operations (libm modeled, see below) and leaves `out` unchanged when it is too short; when libm's `pow` returns exactly 1 (0 dB), every section's numerator equals its denominator, bit for bit (a NaN is only known to stay NaN). In exact arithmetic, for a gain `g > 0` and an order `M ≥ 1`: gain `g` at DC, tending to 1 as `\|s\| → ∞`, `\|H(jω)\|² = (ω^(2M) + g²)/(ω^(2M) + 1)`, and every section stable; no error bound for the computed sections |
| `analog` (transforms) | Each function computes exactly the stated operations (libm modeled, see below) and leaves `out` unchanged when it is too short. In exact arithmetic, with `H_in` the prototype section's `H` and `H_out` the output's, where the prototype's denominator at the substituted point is nonzero: the low-pass section has `H_out(s) = H_in(s/ω₀)` and the high-pass `H_out(s) = H_in(ω₀/s)` (`ω₀ ≠ 0`, and `s ≠ 0` for the high-pass); the band-pass section of a first-order section, and the product of the two of a second-order section (given exact roots of the quadratics the code solves and `d2 ≠ 0`), equal `H_in((s² + ω₀²)/(B·s))` (`B ≠ 0`, `s ≠ 0`), so at `s = jω` they equal `H_in(j·Q(ω/ω₀ - ω₀/ω))` (`ω`, `ω₀`, `Q` nonzero); from poles, the denominator of a pair with pole `p` is `(s - p)(s - conj p)` and its numerator with a zero `z` is `(s - jz)(s + jz)`; no error bound for the computed sections |
| `analog` (band edges) | Each function computes exactly the stated operations (libm modeled, see below). For finite `ω₀ > 0` and `Q > 0` without overflow, the computed edges are in order, lower edge ≤ `ω₀` ≤ upper edge (if libm's `sqrt` returns a finite value of at least 1 for every finite argument of at least 1), and each is within a stated bound of the exact edge (if libm's `sqrt` is correctly rounded). In exact arithmetic, for `ω₀ > 0` and `Q > 0`: the edges have product `ω₀²` and difference `ω₀/Q`; the bandwidth in octaves is `(2/ln 2)·asinh(1/(2Q))`; each conversion undoes the other (from a bandwidth other than 0, or from positive edges, lower below upper); the band-pass section made from a prototype has the prototype's response at `-1` and `+1` rad/s at the two edges (where that is defined, and for a second-order section given exact roots and `d2 ≠ 0`); and at the edges the Cookbook's band-passes have half their center power, and its peaking EQ half its center gain in decibels |
| `analog::cookbook` | Each function computes exactly the stated operations (libm modeled, see below); exact facts for the all-pass, the notch and the 0 dB peaking EQ (given an exact `pow`); in exact arithmetic (for `Q > 0` and `A > 0`), each section's value or level at `ω = 1`, the all-pass's level 1 at every `ω`, and the peaking EQ's and shelves' values at `ω = 0` and as `ω → ∞`; nothing about the stored coefficients' responses |
| `prototype` | Computes exactly the stated operations (libm modeled, see below); writes nothing and returns 0 for order 0 or a slice that is too short. In exact arithmetic, for order `n ≥ 1`, the Butterworth formula's poles lie on the unit circle, those of the pairs in the left half-plane with positive imaginary part, and are the published `e^(j(2k+n-1)π/(2n))` (`k` from 1), and with the stored layout they give `\|H(jω)\|² = 1/(1 + ω^(2n))`; the Chebyshev formulas' poles lie in the left half-plane, and with the stored layout they give, with `T_n` the Chebyshev polynomial of the first kind, `\|H(jω)\|² = 1/(1 + ε²·T_n(ω)²)` for type I and `T_n(1/ω)²/(T_n(1/ω)² + e²)` at `ω ≠ 0` for type II, where `ε = sqrt(10^(ripple_db/10) - 1)` and `e`, the same from `stop_db`, are above 0; of the elliptic filter, only the formula for a pole (where the offset's `cn` is not 0) is shown to follow from the addition theorem and imaginary transformation of the Jacobi functions; its response is a standard result, not proved in Lean; no error bound for the stored values |
| `fft_real` | Each function computes exactly the stated operations (libm's `cos` modeled, see below), and writes nothing when a size is not valid. In exact arithmetic, for every `n = 2^bits` and a table of exact cosines: the forward transform is the discrete Fourier transform `X[k] = Σ_{p=0}^{n-1} x[p]·e^(-j2πkp/n)` (`x` the block, `j` the imaginary unit), with `Re X[k]` stored at `k` for `0 ≤ k ≤ n/2` and `-Im X[k]` at `n/2 + k` for `1 ≤ k < n/2`, and the inverse of that is `n·x`. For `n = 2^bits` elements with `bits ≤ 30`, `rescale` divides a finite element by `n` exactly when the exact quotient is 0 or at least `2^-1022` in size (`2^-126` in `f32`). Negating the input of a transform negates its output (a zero may have either sign, and a NaN is only known to stay NaN). No error bound for the rounded transforms |
| `convolution` | Each function computes exactly the stated operations, and writes nothing when a size is not valid. In exact arithmetic, with exact FFTs: from silence, every output sample is `y[n] = Σ_{m=0}^{n} h[m]·x[n-m]` (`x` the input, `h` the filter, `n` the time of the sample's own input). After any number of blocks from `reset`, the stored spectra are exactly the computed transforms of the input buffers of the last blocks, and zeros before the first. Dividing the filter's spectra by the FFT size is exact when a value is finite and the exact quotient is 0 or at least `2^-1022` in size (`2^-126` in `f32`). For blocks of `B` samples (in `f32`, `B ≤ 2^24`), the crossfade's two weights are exact. Its last sample is the new filter's, whatever the old one's is (bit for bit, except that a NaN is only known to stay NaN). No error bound for the rounded output |
| `convolution`, two stages (`*_two_stage_*`) | Each function computes exactly the stated operations, and writes nothing when a size is not valid. After any number of blocks from `reset_two_stage`, with one filter, every output sample is the sum of the two stages' outputs for its own time. In exact arithmetic, with exact FFTs, that sum is the `y[n]` of the row above. No error bound for the rounded output |
| `fir_design` | Each function computes exactly the stated operations (libm's `cos` modeled, see below); when a size is not valid, `linear_phase` and `from_response` leave the kernel unchanged. In exact arithmetic, for every `n = 2^bits` with `bits ≥ 1` and a table of exact cosines, `linear_phase` with a target `a[k]`, `0 ≤ k ≤ n/2`: without a window (every weight 1), the DFT of the kernel's `n` taps at bin `k` is `(-1)^k·a[k]`; with the periodic Hann window it is `(-1)^k·(a[k]/2 + a[k-1]/4 + a[k+1]/4)`, with `a[1]` for `a[-1]` and `a[n/2-1]` for `a[n/2+1]`; for a window symmetric about `n/2` the taps are too, and if it is also 0 at index 0, the response at every `ω` (radians per sample) is `e^(-jωn/2)` times a real number, a delay of `n/2` samples. `from_response` with a target `re[k] + j·im[k]`, extended to every `k` as `H[k]` with `H[0] = re[0]`, `H[n/2] = re[n/2]`, `H[n-k]` the complex conjugate of `H[k]`, and period `n`: that DFT is `(-1)^k·H[k]` without a window, and `(-1)^k·(H[k]/2 + H[k-1]/4 + H[k+1]/4)` with the Hann window. For valid sizes, when `im[k]` is a zero for `1 ≤ k < n/2`, the computed taps of `from_response` are those of `linear_phase` with `a = re` and the same window (a zero may have either sign, and a NaN is only known to stay NaN). No error bound for the rounded designs |
| `kaiser` | Each function computes exactly the stated operations (libm modeled, see below); the order is its computed formula rounded up exactly (at least 0, at most the largest `usize`) when that formula is finite; for lengths up to `2^53`, the computed window and the computed filter are exactly symmetric, and the center tap of an odd length is the cutoff over `π` times the window's center, with no other operation but, in `f32`, one rounding from `f64`. In exact arithmetic, a filter with symmetric taps `h[0]` to `h[M]` has at every `ω` (radians per sample) the response `e^(-jωM/2)` times a real number (`j` the imaginary unit), a delay of `M/2` samples. On real numbers, Kaiser's `β ≥ 0`, continuous at 21 dB and not at 50 dB. That the filters reach the attenuation is not proved: the formulas are estimates |
| `stft` | Each function computes exactly the stated operations (libm's `sqrt` modeled, see below); when the buffer is not full or a size is not valid, `analyze` changes nothing. After `reset`, for valid sizes and any calls of `push` and `analyze`, successful analysis `m` (from 0) reads the samples `m·n/2` to `m·n/2 + n - 1` of those `push` took, however they were split among calls. In exact arithmetic, for `n = 2^bits` with `bits ≥ 2`, a table of exact cosines and the periodic Hann window, a sine `A·cos(2πci/n + φ)`, `c` whole with `2 ≤ c ≤ n/2 - 2`, reads `\|A\|` at bin `c`, `\|A\|/2` at bins `c ± 1` and 0 at the others. No error bound for the rounded magnitudes |
| `noise` | Each value is exactly `(r - 16384)/16384` for the generator's output `r`, the same `r` as the C standard's example; from a state below `2^31` (every state after `new` or one step), the state repeats after exactly `2^31` steps; exact mean and mean square over those steps; how often each low bit of the state repeats |
| `special` | `bessel_i0(±0.0)` is exactly 1, and `bessel_i0(-x)` gives the same bits as `bessel_i0(x)` (a NaN is only known to stay NaN); a finite result is at least 1; for a finite `x` with `\|x\| ≤ 713` (`91` in `f32`) the result is finite and within a relative error of `3.1e-13` (`2.7e-5`) of `I₀(x)`, the sum of the series |
| `special` (`agm`, `ellipk`) | Each function computes exactly the stated operations (libm modeled, see below). `agm(a, b)` and `agm(b, a)` give the same bits (a NaN is only known to stay NaN); `agm(a, a)` is `a` for a finite `a > 0`; `ellipk_kp(1)` is exactly `FRAC_PI_2`. If libm's `sqrt` is correctly rounded: `agm` is within a relative error of `7.8e-15` (`4.2e-6` in `f32`) of `M(a, b)`, for finite `a`, `b` above 0 and at most `2^1023` (`2^127`) with `a·b ≥ 2^-2041` (`2^-249`); `ellipk_kp` is within `8.0e-15` (`4.3e-6`) of `π/(2·M(1, k'))` for a finite `k'` above 0 and at most `2^1023` (`2^127`); `ellipk` is within `8.4e-15` (`4.5e-6`) of `π/(2·M(1, √(1 - k²)))` for a finite `k` with `\|k\| < 1` |
| `special` (`jacobi`) | Computes exactly the stated operations (libm modeled, see below): for `k' = 0`, `tanh(u)` and `1/cosh(u)`; otherwise at most 16 steps of the arithmetic-geometric mean, undone by the descending Landen transformation. For `k ≤ 2^-53` (`2^-24` in `f32`) and `k' ≠ 0`, `sn` and `cn` are exactly libm's `sin(u)` and `cos(u)`, and `dn` is 1. If libm's `sin` and `tanh` are odd and its `cos` and `cosh` are even: negating `u` keeps `cn` and `dn` and negates `sn`, bit for bit (a NaN is only known to stay NaN). In exact arithmetic, each step keeps `sn² + cn² = 1`, `dn² = 1 - k²·sn²` and the differential equations of the three functions. No error bound |
| fused `one_pole`, `smoother`, `allpass1`, `biquad`, `svf` (`std` feature) | Never fail; compute exactly the stated fused operations; the same whole-block error bounds (and, for the smoother, settling bounds) as the unfused version, with the same constants ((*) for the biquad and the SVF) |
| fused `svf_smoothed` (`std` feature) | The same as `svf_smoothed`, with the fused `svf` functions |
| fused `halfband` (`std` feature) | Never fail; compute exactly the stated fused operations; no error bound proved |
| fused `crossfade` (`std` feature) | Never fails; computes exactly the stated fused operations; the same exact ends, landing and joining of blocks as the unfused version, and for the linear curve the same error bound |
| fused `interp2` (`std` feature) | The same as `interp2`, with the whole filter fused in the same way and the same error bound |
| fused `complex` multiplication and `convolution` (`std` feature) | Never fail; compute exactly the stated fused operations; no error bound proved |

(†) Every public DSP function. For the SVF design functions, `svf_smoothed`, the bilinear transform
(`biquad::CoeffsF64::bilinear*`), `biquad::CoeffsF64::band_pass`,
`biquad::CoeffsF64::matched_*`, `allpass1::coeff_*`, `crossfade::equal_power_*`,
`compressor` (except its curve and detectors alone), `bypass::process_*`, the `tanh`, algebraic and
`arctan` functions of `clip`, `limiter::coeff_f64`, `output_stage`, `complex::sqrt_*`,
`complex::quad_roots_*`, `analog::extrema_*`, `analog::fractional_slope_*`,
`analog::butterworth_low_shelf_*`, `analog::lp_to_bp_*`, `analog::band_edges_*`,
`analog::q_from_edges_*`, `analog::octaves_from_q_*`, `analog::q_from_octaves_*`,
`analog::cookbook`, `prototype`, `fft_real::init_trig_*`, `fir_design::hann_periodic_*`, `kaiser`,
`stft::analyze_*`, `special::agm_*`, `special::ellipk*`, `special::jacobi_*` and the design
functions of `halfband`, "never fails" assumes libm's functions never panic.

(*) Given a contraction for the stored coefficients: a way of measuring the filter's two state
values under which each step, without input, multiplies the measure by at most a fixed factor
below 1, with constants linking the measure to the two values (`biquad.Contraction` and
`svf.Contraction`, both the structure `two_state.Contraction` in
`proofs/ConjureDSPLib/TwoState.lean`), and further conditions.
One is supplied for biquads whose poles are inside the unit circle (complex, distinct real or
repeated real), and for the SVF with complex poles, or for every `g > 0` and `k > 0` when
`d·(1 + g·(g + k)) = 1` exactly. A rounded `d` generally does not meet that; the bound from the
design to the output (`svf.design_process_f64_error`) allows for the rounding. Direct form I uses
the contraction of the transposed form with the same coefficients.

Things to know before relying on the error bounds:

- They compare the code with the same filter run in exact arithmetic on the stored floats:
  coefficients, starting state and inputs as already rounded. Rounding a decimal coefficient to a
  float is not covered. The exception is `svf.design_process_f64_error`, which compares with the
  exact design.
- For the smoother, the coefficient compared against is `1 - a` as computed in floating point. It
  is exactly `1 - a` when `a` is between 1/2 and 2 (`smoother.coeff_f64_exact`); outside that
  range, the effect of its rounding is not proved. `process_coeff` uses the coefficient as given,
  and its bounds are against that coefficient (`smoother.process_coeff_f64_block_error`).
- They are worst cases, and can be too large to be useful, or prove nothing. Take the stored `f32`
  coefficients of an RBJ-cookbook Butterworth low-pass at 48 kHz, finite inputs at most 1 in size,
  a start from zero, and `biquad.complexPolesContraction`. At 1 kHz each output is within 0.0542
  (−25.3 dB) of exact arithmetic (`biquad.lowPass1kHz_bounds_f32` with
  `biquad.process_f32_block_error_of_inputs`). At 100 Hz the bound is at
  least 17, larger than the inputs themselves, so of no practical use
  (`biquad.lowPass100Hz_bounds_f32`). At 82 Hz the bound's condition is false, so it says nothing
  (`biquad.lowPass82Hz_smallness_fails_f32`). That these stored values are the cookbook's
  coefficients is worked out outside Lean, not proved.
- Worked examples with numbers, for the one-pole, the smoother, the biquad and the SVF, are in
  [proofs/README.md](https://github.com/michaeljancsy/ConjureDSPLib/blob/v0.1.1/proofs/README.md).

<details>
<summary>Key theorems and definitions</summary>

In the namespace `conjure_dsp_lib`; each `_f64` theorem here has an `_f32` counterpart unless
noted.

- `gain`: `gain.apply_f64_eq`, `gain.ramp_f64_spec`, `gain.rampGain_f64_error`,
  `gain.rampGain_f64_mono`.
- `one_pole`: `one_pole.process_f64_spec`, `one_pole.process_f64_block_error`,
  `one_pole.process_f64_block_error_of_inputs`.
- `smoother`: `smoother.process_f64_spec`, `smoother.process_f64_block_error`,
  `smoother.process_f64_settle_of_inputs`; with the coefficient given directly,
  `smoother.process_coeff_f64_spec`, `smoother.process_coeff_f64_block_error`,
  `smoother.process_f64_eq_process_coeff`. For `f32` audio the block bounds are
  `smoother.process_f32_block_error_of_inputs` and
  `smoother.process_coeff_f32_block_error_of_inputs`.
- `linear_smoother`: `linear_smoother.process_f64_spec`,
  `linear_smoother.set_target_process_f64_lands`, `linear_smoother.valueAfter_set_target_f64`,
  `linear_smoother.rampValue_f64_error`.
- `crossfade`: `crossfade.linear_f64_spec`, `crossfade.linMix_f64_zero`,
  `crossfade.linMix_f64_one`, `crossfade.linear_f64_lands`,
  `crossfade.set_target_linear_f64_lands`, `crossfade.linear_f64_append` and the `equal_power` and
  `eqpMix` ones; `crossfade.linFrom_f64_exact`, `crossfade.linWeights_f64_sum`,
  `crossfade.linMix_f64_error`; in exact arithmetic, `crossfade.linear_real_mixPower`,
  `crossfade.equalPower_real_mixPower`.
- `bypass`: `bypass.set_bypassed_f64_spec`, `bypass.process_f64_spec`, `bypass.process_f64_delay`,
  `bypass.process_f64_ends`, `bypass.process_f64_at_rest`, `bypass.process_f64_lands`,
  `bypass.set_bypassed_process_f64_lands`, `bypass.process_f64_append`,
  `bypass.process_f64_no_shift`.
- `allpass1`: `allpass1.coeff_f64_eq`, `allpass1.process_f64_spec`,
  `allpass1.process_f64_block_error`, `allpass1.process_f64_block_error_of_inputs`; in exact
  arithmetic, `allpass1.filt_real_abs_le_outBound`.
- `mid_side`: `mid_side.encode_block_f64_spec`, `mid_side.decode_block_f64_spec`,
  `mid_side.decode_encode_f64_exact`, `mid_side.decode_encode_f64_fixed`,
  `mid_side.decode_encode_f64_not_exact`, `mid_side.decode_encode_f64_error` and the
  `encode_decode` ones; in exact arithmetic, `mid_side.decode_encode_real`,
  `mid_side.encode_decode_real`.
- `output_stage`: `output_stage.pan_gains_f64_eq`, `output_stage.process_f64_spec`,
  `output_stage.balance_f64_center`, `output_stage.balance_f64_right`,
  `output_stage.balance_f64_left`, `output_stage.balance_f64_range`,
  `output_stage.balance_f64_mono`, `output_stage.balance_f64_exact_right`,
  `output_stage.balance_f64_exact_left`, `output_stage.constantPower_f64_left`,
  `output_stage.constantPower_f64_right`, `output_stage.constantPower_f64_range`,
  `output_stage.constantPower_f64_neg`, `output_stage.blend_gains_f64_eq`,
  `output_stage.blendGains_f64_range`, `output_stage.process_f64_transparent`,
  `output_stage.process_f64_polarity`, `output_stage.process_f64_lands`,
  `output_stage.process_f64_append`; in exact arithmetic,
  `output_stage.constantPower_real_sq_add_sq`.
- `clip`: `clip.cubic_f64_eq`, `clip.process_cubic_f64_spec` (and one of each for the other
  curves), `clip.cubic_f64_of_one_le`, `clip.cubic_f64_of_le_neg_one`, `clip.abs_cubic_f64_le`,
  `clip.cubic_f64_error`, `clip.cubic_f64_neg`, `clip.algebraic_f64_neg`; in exact arithmetic,
  `clip.cubic_real_sin`,
  `clip.hasDerivAt_cubic_real`, `clip.abs_cubic_real_le`.
- `biquad`: `biquad.process_f64_spec`, `biquad.process_f64_block_error`; in exact arithmetic,
  `biquad.filt_real_eq_df1_real_zero` (the textbook recurrence) and
  `biquad.complexPolesContraction`; direct form I, `biquad.step_df1_f64_eq`,
  `biquad.step_df1_f64_state`, `biquad.process_df1_f64_spec`, `biquad.process_df1_cascade_f64_spec`,
  `biquad.process_df1_varying_f64_spec`, `biquad.process_df1_varying_f64_signal`,
  `biquad.process_df1_f64_append`, `biquad.process_df1_cascade_f64_append_sections`,
  `biquad.process_df1_f64_block_error_of_inputs`; `f32` audio with `f64` inside,
  `biquad.process_mixed_f32_spec`, `biquad.process_mixed_f32_block_error_of_inputs`,
  `biquad.process_df1_cascade_mixed_f32_spec`,
  `biquad.process_df1_mixed_f32_block_error_of_inputs`; the coefficient designs (`f64` only, from
  here to the end of this entry): bilinear transform, `biquad.CoeffsF64.bilinear_eq`,
  `biquad.CoeffsF64.bilinear1_eq`; in exact arithmetic,
  `biquad.bilinear_real_transfer`, `biquad.bilinear_real_dc`, `biquad.bilinear_real_nyquist`,
  `biquad.bilinear_real_match`, `biquad.bilinear_real_stable` (and the `bilinear1_real` ones);
  first-order sections, `biquad.bilinear_first_order_f64`, `biquad.bilinear1_stable_f64`,
  `biquad.bilinear_constant_f64`;
  band-pass, `biquad.CoeffsF64.band_pass_eq`, `biquad.CoeffsF64.band_pass_num`; in exact arithmetic,
  `biquad.bandPass_real_center`, `biquad.bandPass_real_norm_le_one`, `biquad.bandPass_real_dc`,
  `biquad.bandPass_real_nyquist`, `biquad.bandPass_real_stable`, `biquad.bandPass_real_eq_bilinear`;
  matched designs, `biquad.CoeffsF64.matched_low_pass_eq` and
  `biquad.CoeffsF64.matched_low_pass_stable` (and one of each for each other design); in exact
  arithmetic, `biquad.matchedLowPassCode_real_eq` (and one for each other section-4 design: the
  code's formulas are the paper's, where `1 + a1 + a2` and `1 - a1 + a2` are at least `2^-52`),
  `biquad.norm_zTransfer_real_sq`, `biquad.matched_real_stable`, `biquad.matchedNum_real_inverts`,
  `biquad.matchedNum_real_minPhase_iff`, `biquad.matchedLowPassB1_real_nonneg`,
  `biquad.matchedBandPass_real_nonneg`, `biquad.matchedPeak_real_nonneg`,
  `biquad.matchedLowPass_real_dc`, `biquad.matchedLowPass_real_cutoff`,
  `biquad.matchedHighPass_real_dc`, `biquad.matchedHighPass_real_cutoff`,
  `biquad.matchedBandPass_real_dc`, `biquad.matchedBandPass_real_center`,
  `biquad.matchedPeak_real_match`, `biquad.matchedPeak_real_flat`,
  `biquad.matchedLowPassSimple_real_match`, `biquad.matchedHighPassSimple_real_match`,
  `biquad.matchedBandPassSimple_real_match`.
- `svf`: `svf.process_f64_spec`, `svf.CoeffsF64.low_pass_eq` (and one for each other shape),
  `svf.CoeffsF64.design_eq`, `svf.process_f64_block_error`, `svf.design_close_f64`,
  `svf.process_f64_design_error`, `svf.design_process_f64_error`; in exact arithmetic,
  `svf.filt_real_eq_biquad`, `svf.design_real_filt`, `svf.design_real_transfer`,
  `svf.design_real_cutoff`, `svf.design_real_stable`, `svf.uniformContraction`,
  `svf.complexPolesContraction`, `svf.svfStep_real_sumSq`,
  `svf.df1RunVarying_svfStep_real_sumSq_le`.
- `svf_smoothed`: `svf_smoothed.process_f64_spec`, `svf_smoothed.process_f64_append`,
  `svf_smoothed.process_f64_varying`, `svf_smoothed.redesignsAt_f64_iff`,
  `svf_smoothed.coeffsAt_f64_of_redesign`, `svf_smoothed.coeffsAt_f64_eq_of_not_redesign`,
  `svf_smoothed.coeffsAt_f64_landed`, `svf_smoothed.process_f64_eq_svf`,
  `svf_smoothed.process_f64_eq_svf_of_redesign`, `svf_smoothed.ramp_steps_f64_eq`,
  `svf_smoothed.ramp_steps_f64_le`, `svf_smoothed.ramp_steps_f64_nan`.
- `halfband`: `halfband.upsample_f64_spec`, `halfband.downsample_f64_spec`,
  `halfband.downsample_split_f64_spec`, `halfband.upsample_step_f64_const`,
  `halfband.downsample_step_f64_const`, `halfband.upsample_f64_block_error`,
  `halfband.downsample_f64_block_error`, `halfband.design_f64_spec` and
  `halfband.design_for_count_f64_spec` (`f64` only); in exact arithmetic,
  `halfband.upsample_real_polyphase`, `halfband.downsample_split_real_polyphase`,
  `halfband.round_trip_real`, `halfband.power_complementary_real`, `halfband.transfer_real_dc`,
  `halfband.transfer_real_nyquist`, `halfband.normSq_transfer_real_quarter`,
  `halfband.pole_real_norm_lt_one`, `halfband.coeff_real_mem_Ioo`,
  `halfband.coeff_real_strictMonoOn`, `halfband.design_real_pole_norm_lt_one`,
  `halfband.logNome_real_eq_hiir`, `halfband.logNome_real_neg`,
  `halfband.modulusLogNome_real_landen`, `halfband.descend_real_landen`,
  `halfband.coeffOf_real_eq`.
- `delay`: `delay.process_f64_ok`, `delay.process_f64_spec`, `delay.process_f64_append`;
  one sample at a time, `delay.read_f64_spec`, `delay.write_f64_spec`,
  `delay.read_write_f64_eq_process`; between samples, `delay.read_interp_f64_ok`,
  `delay.read_interp_f64_spec`, `delay.read_interp_f64_frac`,
  `delay.read_interp_f64_whole_eq_read`; from delay 0, `delay.read_interp_with_input_f64_spec`,
  `delay.read_interp_with_input_f64_eq_read_interp`,
  `delay.read_interp_with_input_f64_whole_eq_read`; in exact arithmetic,
  `delay.interpIn_real_cubic`, `delay.interpIn_real_continuous`.
- `compressor`: `compressor.process_f64_spec`, `compressor.process_sidechain_f64_spec`,
  `compressor.gainReduction_f64_below`, `compressor.gainReduction_f64_silence`,
  `compressor.gainReduction_f64_nonneg`, `compressor.gainReduction_f64_ratio_one`,
  `compressor.gainComputer_f64_limiter`, `compressor.coeffOut_f64_zero`,
  `compressor.process_f64_state_finite`, `compressor.process_sidechain_f64_state_finite`,
  `compressor.detectorStep_f64_finite`, `compressor.branchingStep_f64_finite`,
  `compressor.detectorStep_f64_nonneg`, `compressor.branchingStep_f64_nonneg`,
  `compressor.detectorRun_f64_error`; in exact arithmetic,
  `compressor.gainComputer_real_mono`, `compressor.gainComputer_real_le`,
  `compressor.sub_gainComputer_real_one_div`,
  `compressor.gainComputer_real_hasDerivAt`, `compressor.curveSlope_real_continuous`,
  `compressor.stepResponse_real_time_constant`, `compressor.detectorStep_real_tendsto`,
  `compressor.branchingStep_real_tendsto`. For `f32` audio, whose detector is the `f64` one, the
  theorems about the detector and its coefficients are the `f64` ones, and
  `compressor.levelRun_f32_error` adds the rounding to `f32`.
- `limiter`: `limiter.process_f64_no_clipping`, `limiter.process_f64_no_clipping_each`,
  `limiter.process_f64_state_finite`, `limiter.process_f64_level_ge`,
  `limiter.stepMem_f64_not_finite`, `limiter.limitOut_f64_abs_le`,
  `limiter.limitOut_f64_inf_sample`, `limiter.limitOut_f64_nan`, `limiter.coeff_f64_eq`,
  `limiter.beta_f64_eq`, `limiter.betaPow_f64_ge`, `limiter.step_f64_spec`,
  `limiter.process_f64_spec`, `limiter.process_f64_history`, `limiter.process_f64_inf_threshold`,
  `limiter.process_f64_append`, `limiter.levelStep_f64_nonneg`; in exact arithmetic,
  `limiter.out_real_abs_le`, `limiter.out_real_eq_paper`, `limiter.clip_real_le`,
  `limiter.coeff_real_overshoot`. For `f32` audio the detector and its coefficients are the `f64`
  ones (`limiter.runMem_f32_widen`).
- `interp2`: `interp2.process_f64_ok`, `interp2.process_f64_eq`, `interp2.process_f64_append`,
  `interp2.process_f64_eq_zero_stuffed`, `interp2.process_f64_error`.
- `complex`: `complex.mul_f64_eq`, `complex.div_f64_eq`, `complex.cconj_cconj_f64`,
  `complex.cadd_comm_f64`, `complex.cmul_comm_f64`, `complex.cmul_one_f64`,
  `complex.cnormSqr_f64_nonneg`, `complex.cmul_f64_re_error`, `complex.cdiv_f64_re_error`,
  `complex.cdivUnscaled_f64_re_error` and the `_im_error` ones; `complex.sqrt_f64_eq`,
  `complex.quad_roots_f64_eq`, `complex.cquadRoots_f64_real_im_zero`,
  `complex.discr_f64_re_error`, `complex.two_prod_f64_exact`, `complex.two_sum_f64_exact`; in exact
  arithmetic, `complex.quadRoots_scaled`,
  `complex.mul_real_eq`, `complex.div_real_eq`, `complex.csqrt_real_sq`,
  `complex.normSq_le_quadT_real`, `complex.quadX1_real_root`, `complex.quadX2_real_root`.
- `analog`: `analog.response_f64_eq`, `analog.power_f64_eq`, `analog.cascade_response_f64_spec`,
  `analog.cascade_power_f64_spec`, `analog.magSq_f64_error`,
  `analog.magSqSize_real_eq_of_no_cancel`, `analog.power_f64_error`; in exact
  arithmetic, `analog.response_real_eq`, `analog.power_real_eq`,
  `analog.cascadeResponse_real_eq`, `analog.cascadePower_real_eq_normSq`; peaks and dips,
  `analog.extrema_f64_spec`, `analog.extrema_f64_disc_finite`,
  `analog.extrema_f64_of_not_finite`; in exact arithmetic, `analog.normSq_transfer_real_eq_poly`,
  `analog.statPoly_scaled`,
  `analog.deriv_num_eq_statPoly`, `analog.statPoly_root_strictLocalMax`,
  `analog.statPoly_root_strictLocalMin`, `analog.statDeriv_quadRoot1_neg_iff`,
  `analog.allPass_statPoly_eq_zero`, `analog.lowPass_peak_power`; constant slope,
  `analog.fractional_slope_f64_spec`, `analog.fractional_slope_slope_f64_eq`,
  `analog.fractional_slope_f64_flat`, `analog.poleAt_f64_pos`; in exact arithmetic,
  `analog.slopeSections_real_dc`, `analog.slopeSection_real_stable`,
  `analog.slope_real_interleave_falling`, `analog.slope_real_interleave_rising`; Butterworth
  shelves, `analog.shelf_sections_needed_spec`, `analog.butterworth_low_shelf_f64_spec`,
  `analog.butterworth_low_shelf_f64_flat`; in exact arithmetic, `analog.shelfSections_real_dc`,
  `analog.shelfSections_real_tendsto`, `analog.shelfSections_real_power`,
  `analog.shelfSections_real_power_corner`, `analog.shelfSection_real_stable`; transforms,
  `analog.lp_to_lp_f64_spec`, `analog.lp_to_hp_f64_spec`, `analog.bp_sections_needed_f64_spec`,
  `analog.lp_to_bp_f64_spec`, `analog.sections_from_poles_f64_spec`; in exact arithmetic,
  `analog.lpSection_real_transfer`, `analog.hpSection_real_transfer`,
  `analog.bpFirst_real_transfer`, `analog.bpSecond_real_transfer`, `analog.bpFirst_real_axis`,
  `analog.bpSecond_real_axis`, `analog.poleSection_real_pair_den`,
  `analog.poleSection_real_zero_num`, `analog.poleSection_real_real_den`,
  `analog.gainNum_real_transfer`; band edges, `analog.band_edges_f64_eq`,
  `analog.q_from_edges_f64_eq`, `analog.octaves_from_q_f64_eq`, `analog.q_from_octaves_f64_eq`,
  `analog.band_edges_f64_order`, `analog.band_edges_f64_error`; in exact arithmetic,
  `analog.bandEdges_real_mul`, `analog.bandEdges_real_sub`, `analog.bandEdges_real_octaves`,
  `analog.qFromEdges_bandEdges_real`, `analog.bpFirst_real_at_edges`,
  `analog.cookbook.peaking_real_db_at_edges`.
- `analog::cookbook`: `analog.cookbook.low_pass_f64_eq` (and one for each other function),
  `analog.cookbook.all_pass_f64_num_eq_den`, `analog.cookbook.notch_f64_num`,
  `analog.cookbook.peaking_f64_num_eq_den`; in exact arithmetic,
  `analog.cookbook.peaking_real_normSq_at_j`, `analog.cookbook.lowShelf_real_normSq_at_j`,
  `analog.cookbook.highShelf_real_normSq_at_j`, `analog.cookbook.notch_real_at_j`,
  `analog.cookbook.allPass_real_norm`, `analog.cookbook.tendsto_transfer_real_atTop`.
- `prototype`: `prototype.butterworth_f64_spec` (in `f32`, `prototype.butterworth_f32_spec` and the
  others, with `castToFloat_real` and, for values within `f32`'s range, `castToFloat32_real`); in
  exact arithmetic, `prototype.norm_butterworthPole_real`, `prototype.butterworthPole_real_re_neg`,
  `prototype.butterworthPole_real_im_pos`, `prototype.butterworthPole_real_eq_exp`,
  `prototype.butterworth_real_transfer_mul_neg`, `prototype.butterworth_real_power`;
  `prototype.chebyshev1_f64_spec`, `prototype.chebyshev2_f64_spec`; in exact arithmetic,
  `prototype.chebyshev1Pole_real_re_neg`, `prototype.chebyshev1Gain_real_eq`,
  `prototype.chebyshev1_real_power`, `prototype.chebyshev2Pole_real_re_neg`,
  `prototype.chebyshev2_real_power`; `prototype.elliptic_f64_spec`,
  `prototype.elliptic_selectivity_f64_spec`, `prototype.thetaSteps_f64_le`,
  `prototype.landenSteps_f64_le`; in exact arithmetic, `prototype.landenTan_real_eq`,
  `prototype.ellipticPole_real_eq_sn`.
- `fft_real`: `fft_real.forward_f64_eq`, `fft_real.inverse_f64_eq`, `fft_real.init_trig_f64_eq`,
  `fft_real.rescale_f64_eq` (and the `_ok` ones, and `_invalid` for the first three),
  `fft_real.rescale_f64_exact`, `fft_real.forward_f64_neg`, `fft_real.inverse_f64_neg`; in exact
  arithmetic, `fft_real.forward_real_eq_dft`, `fft_real.inverse_real_dft`,
  `fft_real.inverse_real_forward`, `fft_real.forward_real_inverse`.
- `convolution`: `convolution.set_filter_f64_eq`, `convolution.reset_f64_eq`,
  `convolution.process_f64_eq`, `convolution.process_crossfade_f64_eq` (and the `_ok` ones, and
  `_invalid` for all but `reset`), `convolution.process_f64_calls`,
  `convolution.process_crossfade_f64_eq_process`, `convolution.set_filter_f64_exact`,
  `convolution.fadeGain_f64_exact`, `convolution.fadeGain_f64_last`; in exact arithmetic,
  `convolution.filterOut_real_eq_convolution`. In two stages (names in `convolution.two_stage`):
  `set_filter_two_stage_f64_eq`, `reset_two_stage_f64_eq`, `process_two_stage_f64_eq` (and the
  `_ok` ones, and `_invalid` for all but `reset`), `process_two_stage_f64_calls`,
  `two_stage_sizes_eq`, `two_stage_sizes_invalid`; in exact arithmetic,
  `output_real_eq_convolution`.
- `fir_design`: `fir_design.linear_phase_f64_eq`, `fir_design.from_response_f64_eq`,
  `fir_design.hann_periodic_f64_eq` (and the `_ok` ones), `fir_design.linear_phase_f64_invalid`,
  `fir_design.from_response_f64_invalid`, `fir_design.linear_phase_f64_eq_from_response`,
  `fir_design.mul_inv_n_f64_exact`; in exact arithmetic, `fir_design.linearPhase_real_dft`,
  `fir_design.linearPhase_real_dft_hann`, `fir_design.linearPhase_real_symm`,
  `fir_design.linearPhase_real_response`, `fir_design.fromResponse_real_dft`,
  `fir_design.fromResponse_real_dft_all`, `fir_design.fromResponse_real_dft_hann`,
  `fir_design.hann_real_symm`.
- `kaiser`: `kaiser.beta_f64_eq`, `kaiser.order_f64_eq`, `kaiser.window_f64_eq`,
  `kaiser.low_pass_f64_eq`, `kaiser.order_f64_ceil`, `kaiser.window_f64_symm`,
  `kaiser.low_pass_f64_symm`, `kaiser.sqrtArg_f64_mem`, `kaiser.low_pass_f64_center`,
  `kaiser.windowEntry_f64_center`, `kaiser.windowEntry_f64_first`; in exact arithmetic,
  `kaiser.shape_real_nonneg`, `kaiser.shape_real_continuousAt_21`, `kaiser.shape_real_step_50`,
  `kaiser.symm_response_real`.
- `stft`: `stft.reset_f64_eq`, `stft.push_f64_eq`, `stft.analyze_f64_eq` (and the `_ok` ones),
  `stft.analyze_f64_invalid`, `stft.run_f64_frames`, `stft.edge_f64_exact`,
  `stft.inner_f64_exact`, `stft.mul_edge_f64_exact`, `stft.mul_inner_f64_exact`,
  `stft.abs_f64_exact`; in exact arithmetic, `stft.frameMag_real_eq`, `stft.frameMag_real_sine`,
  `stft.frameMag_real_const`, `stft.frameMag_real_alternating`.
- `noise`: `noise.next_u15_eq`, `noise.next_f64_exact`, `noise.fill_f64_spec`,
  `noise.add_f64_spec`, `noise.add_f64_zero_level`; on natural and real numbers,
  `noise.cRand_eq_lcg_32`, `noise.lcgStep_period`, `noise.bit_minimalPeriod`, `noise.noise_mean`,
  `noise.noise_meanSquare`.
- `special`: `special.bessel_i0_f64_eq`, `special.bessel_i0_f64_zero`, `special.bessel_i0_f64_neg`,
  `special.one_le_real_i0_f64`, `special.i0_f64_error`, `special.i0_f64_error_le`; on real numbers,
  `special.summable_besselI0_real`, `special.besselI0_real_sub_sum_le`,
  `special.abs_sub_besselI0_le`; the mean and `K`, `special.agm_f64_eq`, `special.agm_f64_comm`,
  `special.agm_f64_self`, `special.agm_f64_error`, `special.ellipk_kp_f64_eq`,
  `special.ellipk_kp_f64_one`, `special.ellipk_kp_f64_error`, `special.ellipk_f64_eq`,
  `special.ellipk_f64_error` (and `special.agm_f64_error_le` and the others ending `_error_le` for
  the bounds in numbers); on real numbers, `special.agmSeq_real_bounds`,
  `special.agmSeq_real_sub_le`, `special.tendsto_agmSeq_real`; the Jacobi functions,
  `special.jacobi_f64_eq`, `special.jacobiSteps_f64_le`, `special.jacobi_f64_of_le`,
  `special.jacobi_f64_zero`, `special.jacobi_f64_neg`, and on real numbers `special.landen_real_sq`,
  `special.landen_real_hasDerivAt`.
- Fused functions: `real_fma_f64` and `abs_real_fma_sub_le_f64` (one fused multiply-add rounds
  once), `one_pole.process_fma_f64_spec`, `one_pole.process_fma_f64_block_error_of_inputs`,
  `smoother.process_fma_f64_spec`, `smoother.process_coeff_fma_f64_spec`,
  `smoother.process_fma_f64_settle_of_inputs`, `smoother.process_coeff_fma_f64_settle_of_inputs`,
  `allpass1.process_fma_f64_spec`, `allpass1.process_fma_f64_block_error_of_inputs`,
  `biquad.process_fma_f64_spec`, `biquad.process_fma_f64_block_error_of_inputs`,
  `biquad.process_df1_fma_f64_spec`, `biquad.process_df1_fma_f64_block_error_of_inputs`,
  `biquad.process_mixed_fma_f32_spec`, `biquad.process_mixed_fma_f32_block_error_of_inputs`,
  `svf.process_fma_f64_spec`, `svf.process_fma_f64_block_error_of_inputs`,
  `svf_smoothed.process_fma_f64_spec`, `svf_smoothed.process_fma_f64_append`,
  `svf_smoothed.process_fma_f64_varying`, `svf_smoothed.process_fma_f64_eq_svf`,
  `svf_smoothed.process_fma_f64_eq_svf_of_redesign`,
  `halfband.upsample_fma_f64_spec`, `halfband.downsample_fma_f64_spec`,
  `halfband.downsample_split_fma_f64_spec`,
  `crossfade.linear_fma_f64_spec`, `crossfade.equal_power_fma_f64_spec`,
  `crossfade.linMixFma_f64_error`, `interp2.process_fma_f64_eq`,
  `interp2.process_fma_f64_append`, `interp2.process_fma_f64_eq_zero_stuffed`,
  `interp2.process_fma_f64_error`, `complex.mul_fma_f64_eq`.

</details>

## What is assumed, not proved

In brief; the full list is in
["What is assumed, not proved"](https://github.com/michaeljancsy/ConjureDSPLib/blob/v0.1.1/proofs/README.md#what-is-assumed-not-proved).

- **Translation.** Charon and Aeneas translate the Rust code into Lean faithfully. The Aeneas used
  is a fork: the `conjure` branch of
  [michaeljancsy/aeneas](https://github.com/michaeljancsy/aeneas), at the commit pinned in
  `proofs/PINS`. Its float model has a single NaN; no theorem here states anything about NaN bit
  patterns or NaN signs.
- **Rounding.** Rust's `f32`/`f64` operations are the same IEEE 754 round-to-nearest operations
  as Lean's `Float32`/`Float`. The processor runs in its default mode: round to nearest, subnormal
  results kept (no flush-to-zero) and subnormal inputs read as they are (no denormals-are-zero), in
  IEEE single and double precision (not x87 extended precision). Hosts and plug-ins often turn on
  flush-to-zero; the error bounds are not proved for that mode.
- **Fused multiply-add only where the code asks for it.** In the unfused functions every multiply
  and add is rounded separately: Rust does not fuse them unless the code asks for `mul_add`, and
  those functions do not. The fused functions (`*_fma_*`, the `std` feature) ask for it, and the
  proofs assume that Rust's `mul_add` rounds `a·b + c` once, as IEEE 754's fused multiply-add,
  like Lean's `Float.fma` / `Float32.fma`: done by the processor's instruction or by the
  platform's software routine.
- **libm.** The one dependency, `libm` 0.2.16, is not translated. Its `tan`, `pow`, `sqrt`, `hypot`,
  `ilogb`, `scalbn`, `cos`, `sin`, `ceil`, `expm1`, `asinh`, `sinh`, `cosh`, `tanh`, `atan`, `exp`,
  `log10` and `exp10` (and `tanf`, `powf`, `sqrtf`, `hypotf`, `ilogbf`, `scalbnf`, `cosf`, `sinf`,
  `ceilf`, `asinhf`, `sinhf`, `coshf`, `tanhf`, `atanf`, `log10f`, `exp10f`) are modeled as
  unknown functions that always return, and return the same float for the same arguments. The proofs
  hold whatever values these functions return, so they don't depend on `libm`'s accuracy; that
  accuracy is not proved here either. The exceptions, each stated as a hypothesis of the theorems
  that need it: the error bounds of complex division take that `scalbn` scales exactly where the
  division calls it, and the theorem that real coefficients give roots with imaginary part `±0`
  takes that `sqrt` is correctly rounded, that `hypot(x, ±0)` is `|x|`, that `scalbn` keeps zeros,
  and that `scalbn` scales exactly where the division calls it (`ScalesExactly`); the error bounds
  of the arithmetic-geometric mean and of `K` take that `sqrt` is correctly rounded; for
  `special::jacobi_*`, the theorems about `-u` take that `sin` and `tanh` are odd and that `cos` and
  `cosh` are even; that the constant-power gains of `output_stage`, and those of a blend, are in
  `[0, 1]` takes that `sin` is finite and in `[0, 1]` for every finite number from 0 to 2; the
  values of the Kaiser window at its center and ends take that `sqrt` gives 1 for 1 and 0 for 0; the
  theorems on the order and the error of `analog::band_edges_*` take, for the order, that `sqrt`
  returns a finite value of at least 1 for every finite argument of at least 1, and for the error,
  that it is correctly rounded; the theorem that the compressor does not reduce silence takes that
  `log10` returns `-∞` for it; and the accuracy of the SVF design functions' coefficients takes that
  `tan` and `pow` are within a stated number of roundings of the exact values and that `sqrt` is
  correctly rounded. That libm gives the same results on every platform is not
  proved.
- **Filter design.** For the SVF design functions, the accuracy of libm's `tan`, `pow` and `sqrt`
  is assumed, and that the conditions of the error bound hold at every cutoff is not proved. It is
  not proved that `allpass1::coeff_*` gives a 90° phase shift at the corner frequency, nor that its
  coefficients are stable or meet the error bounds' conditions at every cutoff. The low-pass
  examples in `proofs/README.md` are proved for stated coefficient values; that the design functions
  store those values is worked out outside Lean, not proved.
- **Changing coefficients.** For `biquad::process_df1_varying_*`, neither stability nor an error
  bound is proved. A direct form can be unstable while its coefficients change, even if every set
  of coefficients is stable (a standard result, not proved in Lean; see the `biquad`
  documentation). No whole-block error bound is proved for `biquad::process_df1_cascade_*`.
  For `svf_smoothed::process_*`, no error bound is proved across a change of coefficients, nor that
  the filter's state dies away once the input stops while its coefficients change, which holds in
  exact arithmetic when `g` and `k` each stay between two fixed positive bounds (a standard result,
  not proved in Lean: A. Wishnick, "Time-Varying Filters for Musical Applications", DAFx-14, 2014,
  section 5). Nor is it proved that a glide avoids clicks and zipper noise. For one sine (252 Hz, at
  48 kHz) through a low-pass with `Q` 0.75 whose cutoff goes from 200 Hz to 4 kHz, the largest step
  between output samples is smaller with a glide of 4096 samples than with a jump, and the energy
  from 3 to 12 kHz during that glide is smaller when redesigning every 32 samples than every 512
  (measured, not proved).
- **Bilinear transform.** The properties of `biquad::CoeffsF64::bilinear*` are proved for the
  formulas in exact arithmetic, not for the stored coefficients, which depend on libm's `tan` and on
  rounding; that rounding keeps the stability conditions is not proved for a second-order section.
  That `|a2| < 1` and `|a1| < 1 + a2` put complex poles inside the unit circle is a standard result,
  not proved in Lean.
- **Band-pass.** The properties of `biquad::CoeffsF64::band_pass` are proved for the formula in
  exact arithmetic, not for the stored coefficients, which depend on libm's `sin` and `cos` and on
  rounding.
- **Magnitude-matched designs.** Of the stored coefficients of `biquad::CoeffsF64::matched_*`,
  only the stability conditions are proved. The other properties are proved for the
  formulas in exact arithmetic; the stored coefficients depend on libm and on rounding. How close
  the response is to the analog prototype's away from the matching frequencies is not proved.
- **Half-band filters.** That the formulas of `halfband::design_*` give the attenuation and the
  transition width asked for is a standard result, not proved in Lean. That the stored coefficients
  do, apart from rounding, and that they lie in `(0, 1)`, is measured, not proved; the module's
  documentation gives the grid and the size of the rounding. The error bound is from a zero state,
  for the unfused `upsample_*` and `downsample_*`; none is proved for the high band.
- **Interpolated delay read.** What `delay::read_interp_*` and `delay::read_interp_with_input_*`
  compute is proved exactly, and the size of the formula in exact arithmetic; no bound on the
  rounded result is proved.
- **Compressor.** Nothing is proved that depends on the accuracy of libm's `exp`, `log10` and
  `exp10`: the attack and release coefficients, the decibel conversions and the gain. No error bound
  is proved for the static curve, or for the branching detector. The time constant is the time in
  which the smoother alone covers `1 - 1/e` of a step, not a 10 % to 90 % time or the time to come
  within 1 dB; what the times mean for the whole compressor is not proved.
- **Interpolation to twice the rate.** Nothing is proved about the frequency response of the filter
  given to `interp2::process_*`: that it suppresses the images above the original band is a property
  of the caller's filter.
- **Crossfade.** Not proved: an error bound for the equal-power curve, and that its computed
  weights' squares add to 1 (both depend on libm's accuracy); that a fade makes no audible click;
  that a NaN fade position gives NaN (for the linear curve this follows from IEEE 754 rounding, not
  proved; for the equal-power curve it is a property of the code, not proved). That the power factor
  in the table above is the power of a mix of two zero-mean signals of the same power is a standard
  result, not proved in Lean.
- **Bypass.** Not proved: that a toggle makes no audible click, and anything about a `latency` that
  is not the processor's.
- **Limiter.** How close `limiter::coeff_f64` comes to the exact coefficient is not proved. That the
  smoothed level is there in time is proved only for a `beta` that belongs to `a` and `N`,
  `a_release <= a`, and settings that stay the same; otherwise the output is still held at the
  threshold, but sample by sample, without the smoothing.
- **Mid/side.** That multiplying by `0.5` gives the same float as dividing by 2 is worked out
  outside Lean, not proved. A round trip of a zero input can return the other zero (for example
  `left = -0.0`, `right = +0.0` comes back as `(+0.0, +0.0)`; follows from IEEE 754 rounding, not
  proved). Nothing about NaN or infinite inputs is proved.
- **Output stage.** How close the squares of the computed constant-power gains come to adding to 1
  is not proved (it depends on libm's `sin`; at the 20,001 positions `k/10000`, within
  `4e-16` in `f64` and `3e-7` in `f32`: measured, not proved), nor anything about the perceived
  position or loudness, or about clicks.
- **Soft clippers.** Nothing about the values of the computed `tanh` and `arctan` curves is proved,
  and of the computed algebraic curve only that it is odd: they depend on libm's `tanh`, `atan` and
  `sqrt`. From one number to the next, rounding can make the computed `tanh` and
  algebraic curves decrease, and in `f32` the `arctan` curve too (measured, not proved); that the
  computed cubic never decreases is not proved. The harmonics the `tanh`, algebraic
  and `arctan` curves give a sine (M. Vicanek, "Waveshaper Harmonics", 2021) are a standard result,
  not proved in Lean. The clippers do not limit aliasing (a property of the code, not proved).
- **Complex numbers.** The normwise error bounds of the product published by Brent, Percival
  and Zimmermann (2007), and of the fused product by Jeannerod, Kornerup, Louvet and Muller
  (2017), are not proved (each a standard result, not proved in Lean). With an infinite or NaN
  part, or a zero divisor, the result can be NaN (follows from IEEE 754 rounding, not proved;
  checked by the tests) where the C standard's Annex G recovery blocks, left out here, give an
  infinity or a zero (worked out outside Lean, not proved). No error bound is proved for the roots
  of `complex::quad_roots_*`, only for the discriminant; their accuracy in the tests is measured,
  not proved.
- **Analog sections.** No error bound is proved for `analog::response_*` or the cascade
  functions. When the computed `d0 - d2·ω²` and `d1·ω` are both zero (for example at a pole on
  the axis whose frequency is exactly representable), `response_*` returns NaN in both parts, and
  when the computed denominator of `power_*` is zero it returns `+∞` or NaN (follows from IEEE 754
  rounding, not proved; checked by the tests).
- **Peaks and dips.** No error bound is proved for the frequencies and levels `analog::extrema_*`
  computes; their accuracy in the tests is measured, not proved. That a double root of `P` (in
  the table above) is not an extremum, and that rounding can still report it as a nearly equal
  peak and dip, is worked out outside Lean, not proved.
- **Constant-slope filters.** How close the slope of `analog::fractional_slope_*` is to `α` is
  measured, not proved. That `fractional_slope_slope_*` is the derivative of `ln|H(jω)|` with
  respect to `ln ω` is §V eq. (7) of J. O. Smith, H. F. Smith, "Closed Form Fractional
  Integration and Differentiation via Real Exponentially Spaced Pole-Zero Pairs",
  arXiv:1606.06154 [cs.CE], 7 June 2016 (a standard result, not proved in Lean). The
  high-frequency gain, `r^(α·N)` for `N` poles spaced by the ratio `r`, is worked out outside
  Lean, not proved. No error bound is proved for the computed sections against the exact ones.
  With `|α| > 1` each zero passes the neighboring pole (at `|α| = 1` it lands on it), so the
  poles and zeros no longer interleave (worked out outside Lean, not proved).
- **Butterworth shelves.** The magnitude of `analog::butterworth_low_shelf_*` is proved in exact
  arithmetic, not for the stored coefficients, which depend on libm's `pow` and `sin`; that it is
  close at the frequencies tested is measured, not proved. The magnitudes of the low, high and band
  shelves made with the transforms are worked out outside Lean, not proved.
- **Frequency transforms.** No error bound is proved for the sections `analog::lp_to_lp_*`,
  `lp_to_hp_*`, `lp_to_bp_*` and `sections_from_poles_*` compute; the band-pass sections depend
  on computed roots, for which none is proved. Their accuracy in the tests is measured, not
  proved. Where each prototype pole goes under the band-pass substitution is worked out outside
  Lean, not proved.
- **Band edges.** No error bound is proved for `analog::q_from_edges_*`, `octaves_from_q_*` and
  `q_from_octaves_*`; their accuracy in the tests is measured, not proved. The relations are for
  analog sections: a bilinear transform moves the edges (a standard result, not proved in Lean).
- **Cookbook sections.** The responses of `analog::cookbook`'s formulas are proved in exact
  arithmetic, not those of the stored coefficients, which depend on libm's `pow` and `sqrt`; that
  they are close at the frequencies tested is measured, not proved.
- **Prototypes.** The properties of `prototype::butterworth_*`'s poles are proved of the formula in
  exact arithmetic, not of the stored poles, which depend on libm's `sin` and `cos`. For orders 1
  to 64, each stored pole's magnitude is within `4e-16` of 1 (`2e-7` in `f32`) (measured, not
  proved). The properties of the Chebyshev filters are likewise proved of the formulas, not of the
  poles, zeros and gain `prototype::chebyshev1_*` and `chebyshev2_*` store, which also depend on
  libm's `expm1`, `sqrt`, `asinh`, `sinh` and `cosh`. For orders 1 to 12 in `f64`, `|H|²` at 1 rad/s
  from the stored values is within a relative `1e-12` (type I, ripples 0.01, 0.5 and 3 dB) or
  `1e-10` (type II, 20, 60 and 120 dB) of the formula's (measured, not proved). That
  `prototype::elliptic_*` gives the elliptic response is a standard result, not proved in Lean. Its
  response at the band edges is accurate only when the transition band is not too narrow (measured,
  not proved); the module's documentation gives the measured errors and how to check a design.
- **FFT.** No bound on the rounding error of `fft_real::forward_*` and `inverse_*` is proved. That
  a radix-2 FFT's, relative to the output in root mean square, is at most about `log2(n)` times a
  small multiple of the unit roundoff and the table's error is a standard result, not proved in
  Lean (N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., 2002, ch. 24).
  Its size in the tests is measured, not proved.
- **Convolution.** No bound on the rounding error of `convolution::process_*` is proved. Its size
  in the tests is measured, not proved.
- **FIR design.** No bound on the rounding error of `fir_design::linear_phase_*` and
  `from_response_*` is proved, nor that the computed Hann window and the kernel of `linear_phase_*`
  are symmetric; how close they are in the tests is measured, not proved. That sampling the target
  makes the impulse response wrap around (time aliasing) is worked out outside Lean, not proved.
- **Kaiser design.** That a filter designed by `kaiser::*` reaches the attenuation asked for is a
  standard result, not proved in Lean, and only approximate: the formulas are empirical. For
  attenuations of 40, 60, 80 and 100 dB and cutoffs of 0.5, 1, `π/2`, 2 and 2.6 radians per sample,
  the ripple was at worst 1.1 dB above the target for transition widths of 0.1 and 0.2, and 5.5 dB
  for 0.8 (measured, not proved). No bound on the rounding error of the window or the taps is
  proved.
- **Short-time analysis.** No bound on the rounding error of the magnitudes of `stft::analyze_*` is
  proved. How close a sine at the center of a bin reads to its amplitude in the tests is measured,
  not proved.
- **Noise.** Nothing about the statistical quality of `noise`'s output, such as the
  independence of successive values or a flat spectrum, is proved or measured.
- **Bessel function.** That the series is the Bessel function of the other definitions in the NIST
  Digital Library of Mathematical Functions (its differential equation, or its integral) is a
  standard result, not proved in Lean. Not proved: that `bessel_i0_*` never decreases as `|x|`
  grows. Outside `|x| ≤ 713` (`91` in `f32`), that the result is finite or not NaN is not proved; an
  infinite `x` or an overflow gives `+∞` and a NaN gives NaN (follows from IEEE 754 rounding, not
  proved; checked by the tests).
- **Elliptic integral.** That `K = π/(2·M(1, k'))` is a standard result, not proved in Lean.
- **Jacobi elliptic functions.** That `special::jacobi_*` computes `sn`, `cn` and `dn` is a
  standard result, not proved in Lean; its accuracy, and that the cap of 16 steps is not reached for
  `0 < k' ≤ 1`, are measured, not proved.
- **Trusted base.** Lean's kernel, Mathlib, FloatLib (which relates Lean's floats to real numbers)
  and Aeneas's Lean library. Every theorem depends only on the axioms `propext`,
  `Classical.choice` and `Quot.sound`, with no `sorry`. Every declaration in the `ConjureDSPLib`
  modules is replayed through Lean's kernel by `leanchecker`; Mathlib, FloatLib and Aeneas's
  library are trusted as compiled, not replayed.

## Scope

- Not a plug-in framework: nothing about plug-in formats, hosts, threads, parameters, saved state
  or user interfaces.
- Not a complete DSP library: no resampling except to twice the rate (`interp2`, `halfband`) and to
  half of it (`halfband`), no SIMD.
- No performance claims.
- Not checked for every input: apart from buffer sizes, where a function's documentation says so,
  nothing is validated at run time. For example, the SVF design functions are meant for
  `0 < cutoff_hz < sample_rate_hz / 2`, `q > 0` and a finite `gain_db`, and outside those ranges
  their results may be infinite or NaN; `allpass1::coeff_*` is meant for
  `0 < corner_hz < sample_rate_hz / 2`, `biquad::CoeffsF64::bilinear*` for
  `0 < freq_hz < sample_rate_hz / 2`, `biquad::CoeffsF64::band_pass` for
  `0 < center_hz < sample_rate_hz / 2` and a finite `q > 0`, and `biquad::CoeffsF64::matched_*` for
  `0 < freq_hz < sample_rate_hz / 2`, a finite `q > 0` and a finite `gain_db`; the design functions
  of `halfband` are meant for a transition width between 0 and 1/2 and an attenuation above 0.
- The proofs cover the translated code under the assumptions above. They say nothing about the
  machine code a compiler produces.

## Checking the proofs yourself

`scripts/check.sh` runs everything: a check of the Rust version, `cargo fmt --check`,
`cargo clippy`, `cargo test`, `cargo doc`, then `scripts/prove.sh`. That script runs Charon and
Aeneas, checks that the generated Lean matches the committed copy, runs `lake build` in `proofs/`,
an axiom check (only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`; no public theorem
statement outside the generated code names Lean's NaN constants or Aeneas's NaN-bits helpers
directly) and a `leanchecker` kernel replay. It needs `bash`, `git` (run it from a git checkout)
and `python3`.

GitHub Actions also runs the whole of `scripts/check.sh` weekly and on demand (`proofs.yml`), and
the Rust checks on every pull request (`rust.yml`).

`scripts/check.sh` and `scripts/prove.sh` refuse to run with tool versions other than those in
`proofs/PINS` (Rust is checked by `check.sh`, the rest by `prove.sh`):

| Tool | Version |
|---|---|
| Aeneas | `conjure` branch of [michaeljancsy/aeneas](https://github.com/michaeljancsy/aeneas), commit `5433b097…` |
| Charon | commit `de8736f7…` (the commit Aeneas's `charon-pin` names) |
| Lean | v4.35.0 (`proofs/lean-toolchain`) |
| Mathlib | v4.35.0 |
| FloatLib | [lean-dojo/FloatLib](https://github.com/lean-dojo/FloatLib), commit `acba2057…` |
| Rust | 1.93.1 |

`proofs/PINS` has the full commit hashes. To set up:

1. Install Rust with `rustup` (it picks up `rust-toolchain.toml`) and Lean with `elan` (it picks up
   `proofs/lean-toolchain`).
2. Clone the Aeneas fork, check out the commit in `proofs/PINS`, and build Aeneas (which needs
   OCaml and opam) with Charon in its `charon/` folder at the pinned Charon commit, as the Aeneas
   repository's own instructions describe. The script checks that the Aeneas checkout has no
   changes to tracked files, that the Aeneas binary reports the pinned commit and was not built
   from a modified tree, and that Charon reports the pinned commit named in Aeneas's `charon-pin`.
3. Set `AENEAS_DIR` to that checkout; it is required, because the script's built-in default will
   not exist on your machine. `CHARON_BIN` defaults to `$AENEAS_DIR/charon/bin/charon`.
4. Optionally set `LAKE_PACKAGES` to a folder of already-built Lake packages (Mathlib, FloatLib
   and their dependencies) at the revisions in `proofs/lake-manifest.json`, so nothing is
   downloaded or rebuilt; the script refuses a folder at other revisions. Without it, Lake fetches
   and builds them.
5. Run:

```sh
AENEAS_DIR=/path/to/aeneas scripts/check.sh
```

Run `scripts/prove.sh` once before running `lake build` by hand in `proofs/`: it makes the link to
Aeneas that the Lean project needs.

The Lean translation of the crate, `proofs/ConjureDSPLib/Code/`, is generated and committed, and
the script fails if it no longer matches. Its comments include source positions, so any edit to
the Rust that moves source lines or columns, even in a comment, means regenerating it
(`ALLOW_REGENERATED=1 scripts/prove.sh`) and committing it. One file there,
`Code/FunsExternal.lean`, is written by hand: the models of the `libm` functions.

## License

Licensed under the [Apache License, Version 2.0](https://github.com/michaeljancsy/ConjureDSPLib/blob/v0.1.1/LICENSE-APACHE). The
[NOTICE](https://github.com/michaeljancsy/ConjureDSPLib/blob/v0.1.1/NOTICE) file holds the attribution notices that section 4(d) of
the license says must be passed on with works you distribute, in one of the places that section
lists.

## Status

Version 0.1.1. The API may change.
