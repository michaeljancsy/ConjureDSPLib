//! Audio DSP building blocks with Lean proofs about the code.
//!
//! Functions here take numbers and buffers and return numbers or fill buffers. Per-sample code
//! does no memory allocation, takes no locks and makes no system calls. Allocation and system
//! calls are ruled out by the build together with one property of the code: the crate is `no_std`
//! and has no `extern crate alloc` or `extern crate std` (the compiler does not forbid adding
//! them), so it links no allocator and no operating-system interface; and it forbids `unsafe` code
//! (`unsafe_code = "forbid"` in `Cargo.toml`), so it cannot call foreign code or use inline
//! assembly; `libm` is relied on to do the same. That it takes no locks is a property of the code
//! (it uses no atomics or other synchronization); the compiler does not enforce it. A panic would
//! run the program's panic handler, which can allocate, lock and make system calls; that the
//! functions never panic is proved of the translated code (`proofs/README.md`). None of this is
//! otherwise proved in Lean. The crate's one dependency is `libm` (pinned exactly, default
//! features off), for math functions such as `tan` and `pow`.
//!
//! The optional `std` feature adds fused multiply-add versions of the one-pole, smoother,
//! first-order all-pass, biquad, SVF and smoothed SVF (`step_fma_f64`, `process_fma_f64` and the
//! `f32` ones, for the smoother `step_coeff_fma_f64` and `process_coeff_fma_*` and no `f32`
//! steps, for the direct form I biquad `step_df1_fma_*`, `process_df1_fma_*`,
//! `process_df1_cascade_fma_*` and `process_df1_varying_fma_*`, and for the biquad's `mixed`
//! functions the `mixed_fma` ones), of the half-band filters (`halfband::upsample_fma_*` and the
//! others), of the crossfade (`crossfade::linear_fma_*` and the others), of `interp2`
//! (`process_fma_*`), of complex multiplication (`complex::mul_fma_*`) and of partitioned
//! convolution (`convolution::process_fma_*`, `convolution::process_crossfade_fma_*` and
//! `convolution::process_two_stage_fma_*`), which call `f64::mul_add` and `f32::mul_add`; those are
//! in `std`, not `core`, on stable Rust. With it on, the crate is not `no_std` and links the
//! standard library, so the build no longer rules out allocation and system calls as above; every
//! other function's source is the same (a property of the code, not proved).
//!
//!
//! The code is written so that Aeneas can translate it to Lean (see `proofs/`): plain loops with
//! an index rather than iterators, and no trait objects or closures in proved functions.
//!
//! Naming: each function comes in `_f32` and `_f64` versions, and is called through its module,
//! which names the algorithm: `gain::apply_f32`, `one_pole::process_f64`. Function names inside a
//! module are short (`step`, `process`, `apply`) and repeat across modules.
//! Types carry the precision as a capitalized suffix: `biquad::CoeffsF32`. The exceptions are
//! `noise::LcgState`, `noise::next_u15`, `analog::shelf_sections_needed` and `fft_real::trig_len`,
//! integer code shared by both precisions; the design functions of `halfband` and `biquad`, which
//! are `f64` only; the `mixed` functions of `biquad`, which filter `f32` audio with `f64`
//! coefficients and state; and `smoother`, `compressor` and `limiter`, whose `f32` functions keep
//! their level and its coefficients in `f64`, so the coefficient functions, the smoother's steps
//! and the compressor's detector steps are `f64` only.

#![cfg_attr(not(feature = "std"), no_std)]

pub mod allpass1;
pub mod analog;
pub mod biquad;
pub mod bypass;
pub mod clip;
pub mod complex;
pub mod compressor;
pub mod convolution;
pub mod crossfade;
pub mod delay;
pub mod fft_real;
pub mod fir_design;
pub mod gain;
pub mod halfband;
pub mod interp2;
pub mod kaiser;
pub mod limiter;
pub mod linear_smoother;
pub mod mid_side;
pub mod noise;
pub mod one_pole;
pub mod output_stage;
pub mod prototype;
pub mod smoother;
pub mod special;
pub mod stft;
pub mod svf;
pub mod svf_smoothed;
