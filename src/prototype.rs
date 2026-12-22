//! Poles, zeros and gains of normalized analog low-pass filters (prototypes): Butterworth
//! ([`butterworth_f64`]), Chebyshev type I ([`chebyshev1_f64`]) and type II ([`chebyshev2_f64`]),
//! and elliptic ([`elliptic_f64`]). They are the starting point for low-, high- and band-pass
//! filters: make sections of them with
//! [`analog::sections_from_poles_f64`](crate::analog::sections_from_poles_f64), move these to a
//! frequency with the transforms of [`analog`](crate::analog), and make them digital with
//! [`biquad::CoeffsF64::bilinear`](crate::biquad::CoeffsF64::bilinear), or
//! [`bilinear1`](crate::biquad::CoeffsF64::bilinear1) for the first-order section of an odd order.
//!
//! **Layout.** A filter of order `n` has `n / 2` conjugate pairs of poles and, when `n` is odd, a
//! real pole. The caller passes a slice `poles` of at least `n / 2 + n % 2` entries:
//!
//! - entry `i < n / 2` is the pole of pair `i` with positive imaginary part, standing for the
//!   pair. Pair 0 is the one nearest the imaginary axis;
//! - for odd `n`, entry `n / 2` is the real pole, with `im` exactly `0.0`;
//! - later entries are not touched.
//!
//! A filter with zeros also has a slice `zeros` of at least `n / 2` entries: entry `i < n / 2` is a
//! real `w`, standing for the zeros `±j·w` (`j` the imaginary unit) that belong with pole pair `i`;
//! later entries are not touched.
//!
//! The return value is the gain. With `s` the Laplace variable, `p` a pole, `conj(p)` its
//! conjugate and `r` the real pole, the filter is
//!
//! ```text
//! H(s) = gain / (∏ over pairs of (s - p)·(s - conj(p)) · (s - r) for odd n)
//! ```
//!
//! with, for a filter with zeros, `gain` multiplied by `s² + w²` for each pair.
//!
//! When `n` is 0 or a slice is too short, nothing is written and the return value is `0.0`.
//!
//! **Butterworth.** The low-pass with `|H(jω)|² = 1/(1 + ω^(2n))` (`ω` the frequency in radians per
//! second), so `|H|² = 1/2`, about -3 dB, at 1 rad/s: the maximally flat low-pass (a standard
//! result, not proved in Lean) of S. Butterworth, "On the Theory of Filter Amplifiers",
//! *Experimental Wireless and the Wireless Engineer*, vol. 7, pp. 536–541, October 1930, eqs. (1),
//! (4) and (5). Its poles lie on the unit circle, at `e^(j·(2k + n - 1)·π/(2n))`
//! for `k = 1, …, n` ("Butterworth filter", Wikipedia, section "Transfer function",
//! <https://en.wikipedia.org/wiki/Butterworth_filter>). With `k = i + 1` and
//! `θ_i = (2i + 1)·π/(2n)`, that is `-sin(θ_i) + j·cos(θ_i)`.
//!
//! [`butterworth_f64`] computes, each operation rounded in `f64`, in this order and grouping,
//! with `nf = n as f64` and `PI = core::f64::consts::PI`, for each `i < n / 2`:
//!
//! ```text
//! theta    = PI * ((2 * i + 1) as f64) / (2.0 * nf)
//! poles[i] = (-libm::sin(theta), libm::cos(theta))
//! ```
//!
//! For odd `n` the real pole is written as exactly `(-1.0, 0.0)`. The gain is `1.0`. The `f32`
//! function is the same in `f32`, with `sinf` and `cosf`. Meant for `1 <= n <= 64`.
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Prototype/`), under the assumptions in
//! `proofs/README.md`; each `_f64` theorem named here has an `_f32` version:
//!
//! - **Never panics, and computes exactly the operations above**, for any arguments: the first
//!   `n / 2 + n % 2` entries are the stated poles, the others are unchanged, and the result is
//!   `1.0`; when `n` is 0 or `poles` is too short, `poles` is unchanged and the result is `0.0`
//!   (`prototype.butterworth_f64_spec`). libm's `sin` and `cos` are modeled as unknown functions
//!   that always return.
//! - **Exact arithmetic**, for the formula with the real `sin` and `cos`: for `i < n / 2`, the pole
//!   has magnitude 1, a negative real part and a positive imaginary part
//!   (`prototype.norm_butterworthPole_real`, `prototype.butterworthPole_real_re_neg`,
//!   `prototype.butterworthPole_real_im_pos`), and the real part decreases as `i` grows, so pair 0
//!   is nearest the axis (`prototype.butterworthPole_real_re_lt`). For `n >= 1`, it is Wikipedia's
//!   pole above with `k = i + 1` (`prototype.butterworthPole_real_eq_exp`), and for odd `n` the
//!   formula at `i = n / 2` gives -1 (`prototype.butterworthPole_real_middle`). For `n >= 1`, with
//!   the poles in the layout above and a gain of 1, `H(s)·H(-s) = 1/(1 + (-s²)^n)` for every
//!   complex `s` (`prototype.butterworth_real_transfer_mul_neg`; where a denominator is zero,
//!   Lean's division gives zero on both sides) and `|H(jω)|² = 1/(1 + ω^(2n))` for every real `ω`
//!   (`prototype.butterworth_real_power`).
//!
//! Not proved: how close the stored poles are to the exact ones, which rests on the accuracy of
//! libm's `sin` and `cos`. For `n` from 1 to 64, each stored pole's magnitude is within `4e-16` of
//! 1 in `f64`, and within `2e-7` in `f32` (measured, not proved).
//!
//! **Chebyshev.** With `T_n` the Chebyshev polynomial of the first kind and
//! `ε = sqrt(10^(db/10) - 1)` the ripple factor of `db` decibels, so that `1/(1 + ε²)` is a level
//! of `-db` dB:
//!
//! - **Type I** ripples in the pass band. `|H(jω)|² = 1/(1 + ε²·T_n(ω)²)`, with `ε` of `ripple_db`:
//!   between `-ripple_db` and 0 dB for `|ω| <= 1`, and `-ripple_db` at 1 rad/s, the end of the pass
//!   band. At `ω = 0` it is 0 dB for odd `n` and `-ripple_db` for even `n`.
//! - **Type II** (inverse Chebyshev) ripples in the stop band. With `e` the ripple factor of
//!   `stop_db`, `|H(jω)|² = T_n(1/ω)²/(T_n(1/ω)² + e²)` for `ω ≠ 0`, and 1 at `ω = 0`:
//!   `-stop_db` at 1 rad/s, the start of the stop band, and at or below it for `|ω| >= 1`.
//!
//! The poles are those of D. Rowell, *2.161 Signal Processing: Continuous and Discrete*, Lecture 7
//! notes, MIT OpenCourseWare, Fall 2008, section 2 (eqs. (7)–(11), "Design Procedure" and section
//! 2.2;
//! <https://ocw.mit.edu/courses/2-161-signal-processing-continuous-and-discrete-fall-2008/4dc3c856841a896bbcb8726c3dd4b41b_lecture_07.pdf>),
//! and of "Chebyshev filter", Wikipedia, sections "Poles and zeroes"
//! (<https://en.wikipedia.org/wiki/Chebyshev_filter>). With `θ_i` as above and
//! `p'_i = -sinh(a)·sin(θ_i) + j·cosh(a)·cos(θ_i)`, the type I pole of pair `i` is `p'_i`, with
//! `a = asinh(1/ε)/n`; the type II one is `p'_i/|p'_i|²`, the conjugate of `1/p'_i`, with
//! `a = asinh(e)/n`, and its zeros are `±j/cos(θ_i)`. For odd `n` the real pole is `-sinh(a)`
//! (type I) or `-1/sinh(a)` (type II).
//!
//! [`chebyshev1_f64`] computes, each operation rounded in `f64`, in this order and grouping, with
//! `LN_10 = core::f64::consts::LN_10` and `theta` and `nf` as above:
//!
//! ```text
//! eps  = libm::sqrt(libm::expm1(ripple_db * LN_10 / 10.0))
//! a    = libm::asinh(1.0 / eps) / nf
//! sh   = libm::sinh(a),  ch = libm::cosh(a)
//! gain = 1.0 for odd n,  1.0 / libm::sqrt(1.0 + eps * eps) for even n
//! for each i < n / 2, in order:
//!     re       = -(sh * libm::sin(theta)),  im = ch * libm::cos(theta)
//!     poles[i] = (re, im)
//!     gain     = gain * (re * re + im * im)
//! for odd n:
//!     poles[n / 2] = (-sh, 0.0)
//!     gain         = gain * -(-sh)
//! ```
//!
//! and [`chebyshev2_f64`]:
//!
//! ```text
//! es   = libm::sqrt(libm::expm1(stop_db * LN_10 / 10.0))
//! a    = libm::asinh(es) / nf
//! sh   = libm::sinh(a),  ch = libm::cosh(a)
//! gain = 1.0
//! for each i < n / 2, in order:
//!     c        = libm::cos(theta)
//!     pr       = -(sh * libm::sin(theta)),  pi = ch * c,  m = pr * pr + pi * pi
//!     re       = pr / m,  im = pi / m,  w = 1.0 / c
//!     poles[i] = (re, im),  zeros[i] = w
//!     gain     = gain * ((re * re + im * im) / (w * w))
//! for odd n:
//!     poles[n / 2] = (-(1.0 / sh), 0.0)
//!     gain         = gain * -(-(1.0 / sh))
//! ```
//!
//! The `f32` functions are the same in `f32`, with `sqrtf`, `expm1f`, `asinhf`, `sinhf`, `coshf`,
//! `sinf` and `cosf`. Meant for `1 <= n <= 64` and `ripple_db` or `stop_db` finite and above 0.
//! Far outside the typical levels (above about 3082 dB, or 385 dB in `f32`, where `expm1`
//! overflows, or so close to 0 that it rounds to 0), and for other values, the results may be 0,
//! infinite or NaN (measured, not proved).
//!
//! Proved in Lean, as above:
//!
//! - **Never panics, and computes exactly the operations above**, for any arguments, and leaves the
//!   other entries unchanged; when `n` is 0 or a slice is too short, every slice is unchanged and
//!   the result is `0.0` (`prototype.chebyshev1_f64_spec`, `prototype.chebyshev2_f64_spec`). libm's
//!   functions are modeled as unknown functions that always return.
//! - **Exact arithmetic**, for the formulas with real functions, `n >= 1`, `ε > 0` and `e > 0`: the
//!   responses above, for every real `ω` (`prototype.chebyshev1_real_power`,
//!   `prototype.chebyshev2_real_power`, `prototype.chebyshev2_real_at_zero`; `T_n(0)²` is 0 for odd
//!   `n` and 1 for even `n`, `prototype.chebyshevT_real_zero_sq`), with their bounds in the pass
//!   band or stop band and their values at 1 rad/s (`prototype.chebyshev1_real_pass_band`,
//!   `prototype.chebyshev1_real_edge`, `prototype.chebyshev2_real_stop_band`,
//!   `prototype.chebyshev2_real_edge`); `1/(1 + ε²) = 10^(-db/10)` for `db >= 0`
//!   (`prototype.rippleFactor_real_power`); the type I gain is `1/(2^(n-1)·ε)`
//!   (`prototype.chebyshev1Gain_real_eq`); the type II poles of the pairs are the conjugates of
//!   `1/p'_i`, and for odd `n` the formulas at `i = n / 2` give the real poles above
//!   (`prototype.chebyshev2Pole_real_eq`, `prototype.chebyshevPole_real_middle`,
//!   `prototype.chebyshev2Pole_real_middle`); the poles have negative real parts, those of the
//!   pairs positive imaginary parts, and pair 0 is nearest the axis
//!   (`prototype.chebyshev1Pole_real_re_neg`, `prototype.chebyshevPole_real_im_pos`,
//!   `prototype.chebyshevPole_real_re_lt`, `prototype.chebyshev2Pole_real_re_neg`,
//!   `prototype.chebyshev2Pole_real_im_pos`, `prototype.chebyshev2Pole_real_re_lt`); and `H` is 0
//!   at the type II zeros, which are above 1 rad/s (`prototype.chebyshev2_real_zero`,
//!   `prototype.one_lt_chebyshev2Zero_real`).
//!
//! Not proved: how close the stored values are to the exact ones, which rests on the accuracy of
//! libm's functions. For `n` from 1 to 12, `|H(j)|²` evaluated in `f64` from the stored `f64`
//! values is within a relative `1e-12` of `1/(1 + ε²)` for ripples of 0.01, 0.5 and 3 dB, and
//! within `1e-10` of `1/(1 + e²)` for attenuations of 20, 60 and 120 dB (measured, not proved).
//!
//! **Elliptic** (Cauer). The low-pass that ripples in both bands. With `ε_p` and `ε_s` the ripple
//! factors of `ripple_db` and `stop_db`, `|H(jω)|² = 1/(1 + ε_p²·R_n(ω)²)`, with `R_n` the elliptic
//! rational function, `R_n(cd(u·K, k)) = cd(n·u·K₁, k₁)` in the notation below: between
//! `-ripple_db` and 0 dB for `|ω| <= 1`, and at or below `-stop_db` for `|ω| >= 1/k`. The
//! selectivity `k` follows from the order and the two levels; [`elliptic_selectivity_f64`] returns
//! it. For its order and these levels it has the narrowest transition band. At `ω = 0` the level is
//! 0 dB for odd `n` and `-ripple_db` for even `n`. These are standard results, not proved in Lean.
//!
//! The method is W. Cauer's (*Synthesis of Linear Communication Networks*, McGraw-Hill, 1958). See
//! S. J. Orfanidis, *Lecture Notes on Elliptic Filter Design*, Rutgers University, 2006
//! (<http://web.archive.org/web/20220626012950/https://www.ece.rutgers.edu/~orfanidi/ece521/notes.pdf>),
//! "Elliptic filter", Wikipedia (<https://en.wikipedia.org/wiki/Elliptic_filter>), for the response
//! (introduction) and the poles (section "Poles and zeroes"), and "Elliptic rational functions",
//! Wikipedia (<https://en.wikipedia.org/wiki/Elliptic_rational_functions>), for `R_n`
//! (introduction) and its poles, the zeros of `H` (section "Poles and zeroes"). Below, DLMF is the
//! *NIST Digital Library of Mathematical Functions* (<https://dlmf.nist.gov/>), and A&S is M.
//! Abramowitz and I. A. Stegun (eds.), *Handbook of Mathematical Functions*, 1964. `K(k)` is the
//! complete elliptic integral and `sn`, `cn`, `dn` the Jacobi functions of
//! [`special`](crate::special); `k' = √(1 - k²)`, `cd = cn/dn`, `K = K(k)`, `k₁ = ε_p/ε_s`, `K₁ =
//! K(k₁)` and `K₁' = K(k₁')`.
//!
//! [`elliptic_f64`] computes, each operation rounded in `f64`, in this order and grouping, with
//! `nf` as above, `PI`, `LN_10` and `FRAC_PI_2` from `core::f64::consts`, `EPSILON = f64::EPSILON`,
//! `ellipk_kp` and `jacobi` the `f64` functions of [`special`](crate::special), and
//! `jacobi(u, k, kp)` returning `(sn, cn, dn)`:
//!
//! ```text
//! 1. ep = libm::sqrt(libm::expm1(ripple_db * LN_10 / 10.0)),  es = the same of stop_db
//!    k1 = ep / es,  k1p = libm::sqrt((1.0 - k1) * (1.0 + k1))
//! 2. kk1 = ellipk_kp(k1p),  q = libm::exp(-(PI * (ellipk_kp(k1) / (nf * kk1))))
//!    s2 = 1.0,  s3 = s4 = 0.0,  p2 = p3 = r2 = 1.0,  r3 = q,  q2 = q * q
//!    for m from 1, while m <= 32 and p3 != 0.0:
//!        r2 = r2 * q2,  p2 = p2 * r2,  p3 = p3 * r3,  r3 = r3 * q2
//!        s2 = s2 + p2,  s3 = s3 + p3,  s4 = s4 - p3 for odd m, s4 + p3 for even m
//!    th3 = 1.0 + 2.0 * s3,  th4 = 1.0 + 2.0 * s4,  r = s2 / th3,  t = th4 / th3
//!    k = (4.0 * libm::sqrt(q)) * (r * r),  kp = t * t,  kk = FRAC_PI_2 * (th3 * th3)
//! 3. t = 1.0 / ep,  f = 1.0,  m = k1p,  mp = k1
//!    at most 16 times, while not (mp * t) * (mp * t) <= 0.5 * EPSILON:
//!        r = mp * t,  t = ((1.0 + m) * t) / (1.0 + libm::sqrt(1.0 + r * r))
//!        f = f * (2.0 / (1.0 + m))
//!        r = mp / (1.0 + m),  mp = r * r,  m = (2.0 * libm::sqrt(m)) / (1.0 + m)
//!    y = (f * libm::asinh(t)) * (kk / (nf * kk1))
//! 4. (s1, c1, d1) = jacobi(y, kp, k)
//!    gain = 1.0 for odd n,  1.0 / libm::sqrt(1.0 + ep * ep) for even n
//! 5. for each i < n / 2, in order:
//!        x = (kk * ((n - (2 * i + 1)) as f64)) / nf,  (s, c, d) = jacobi(x, k, kp)
//!        b = (k * s) * s1,  den = c1 * c1 + b * b
//!        re = -(((c * d) * (s1 * c1)) / den),  im = (s * d1) / den,  w = 1.0 / (k * s)
//!        poles[i] = (re, im),  zeros[i] = w
//!        gain = gain * ((re * re + im * im) / (w * w))
//! 6. for odd n:
//!        poles[n / 2] = (-(s1 / c1), 0.0),  gain = gain * -(-(s1 / c1))
//! ```
//!
//! Where the steps come from (standard results, not proved in Lean): step 2 solves the degree
//! equation `K(k')/K(k) = K₁'/(n·K₁)` for `k` by the nome `q = exp(-π·K(k')/K(k))` and the theta
//! series (DLMF eqs. 22.2.1, 22.2.2 and 20.2.2 to 20.2.4). It takes `k'` from its own series, since
//! `√(1 - k²)` loses accuracy near `k = 1`. Step 3 is the incomplete elliptic integral
//! `F(arctan(1/ε_p), k₁')` by the ascending Landen transformation (DLMF eqs. 19.8.16, 19.8.17 and
//! 19.6.8; A&S eqs. 17.5.11 to 17.5.16), scaled by `K/(n·K₁)`; `t` is the tangent of the angle. The
//! zeros are at `±j/(k·cd(u_i·K, k))` with `u_i = (2i + 1)/n`, and the poles at
//! `j·cd(u_i·K - j·y, k)`. The code takes both from `cd(u) = sn(K - u)` (DLMF Table 22.4.3, and
//! `cd` is even), with the addition theorem for `sn` (DLMF eq. 22.8.1) and Jacobi's imaginary
//! transformation (DLMF Table 22.6.1), which avoids dividing by a `cn` near 0.
//!
//! The `f32` functions are the same in `f32`, with the `f32` functions of `libm` and of
//! [`special`](crate::special) and `f32::EPSILON`.
//!
//! **Intended arguments:** `1 <= n <= 32`, `0 < ripple_db < stop_db`, `ripple_db` from about 0.001
//! and `stop_db` up to about 200, and a nome `q` of at most 0.5 (0.2 in `f32`). To check a design,
//! `q` is `exp(-PI * ellipk_kp_f64(k1) / (nf * ellipk_f64(k1)))`, with `k1` as in step 1. It grows
//! with `n` and `ripple_db` and falls as `stop_db` grows (worked out outside Lean, not proved). Or
//! check `k`: `elliptic_selectivity_f64(..) <= 0.999994` (`0.982` in `f32`) keeps `q` within this
//! limit: the stop band must start at least about 6e-6 (1.8 % in `f32`) above the pass band
//! (measured, not proved; for `n` from 1 to 32, 36 ripples from 0.001 to 3 dB, ten per decade, and
//! attenuations from 4 to 200 dB in steps of 2).
//!
//! As `q` grows the transition band narrows, and the rounding of the stored values changes the
//! response at its edges more. For `n` from 1 to 32, ripples of 0.001, 0.01, 0.1, 0.5, 1 and 3 dB
//! and attenuations of 20, 40, 60, 80, 100, 120, 150 and 200 dB, `|H(j)|²` and `|H(j/k)|²`,
//! evaluated in `f64` from the stored values, are within a relative `4e-12` of `1/(1 + ε_p²)` and
//! `1/(1 + ε_s²)` when `q <= 0.2`, and within `2e-9` when `q <= 0.5`; from the stored `f32` values,
//! within `4e-3` when `q <= 0.2` (measured, not proved). For `q` above about 0.7 (0.45 in `f32`)
//! the response at the edges can be wrong altogether (measured, not proved). The limit comes from
//! the storage format: the exact design rounded to `f64` or `f32` is about as far off (measured,
//! not proved).
//!
//! `jacobi` is given `kp` and, in step 4, `k` as complementary moduli. `kp` is above 0 for `q` up
//! to 0.93 (0.86 in `f32`), and can be 0 beyond. `k` is above 0 for `n` from 1 to 32, the ripples
//! above and attenuations of 3.5, 20, 200 and 3082 dB (385 instead of 3082 in `f32`), with `q` up
//! to 0.93 (0.86 in `f32`) (measured, not proved).
//!
//! Proved in Lean, as above:
//!
//! - **Never panics, and computes exactly the operations above**, for any arguments, and leaves the
//!   other entries unchanged; when `n` is 0 or a slice is too short, every slice is unchanged and
//!   the result is `0.0` (`prototype.elliptic_f64_spec`). libm's functions are modeled as unknown
//!   functions that always return.
//! - [`elliptic_selectivity_f64`] returns the same `k`, bit for bit, that [`elliptic_f64`] uses,
//!   and `0.0` when `n` is 0 (`prototype.elliptic_selectivity_f64_spec`).
//! - The loop of step 2 runs at most 32 times and that of step 3 at most 16
//!   (`prototype.thetaSteps_f64_le`, `prototype.landenSteps_f64_le`).
//! - **Exact arithmetic**, for step 3 on real numbers: for an angle `φ` between `-π/2` and `π/2`
//!   and `0 <= m <= 1`, with `m² + m'² = 1` and `t = tan(φ)`, the new `t` is the tangent of the
//!   Landen step's new angle, `(φ + arcsin(m·sin(φ)))/2` (`prototype.landenTan_real_eq`).
//! - **Exact arithmetic**, for step 5 on real numbers: when `c1` is not 0, the formula for the pole
//!   is `j` times what the addition theorem and the imaginary transformation give for `sn(x + j·y)`
//!   (`prototype.ellipticPole_real_eq_sn`), and at `s = 0`, `c = d = 1`, the values at `x = 0`, it
//!   is `-s1/c1`, the real pole of step 6 (`prototype.ellipticPole_real_middle`). Its real part is
//!   negative when `c`, `d`, `s1` and `c1` are above 0, and its imaginary part positive when `s`,
//!   `c1` and `d1` are (`prototype.ellipticPole_real_re_neg`,
//!   `prototype.ellipticPole_real_im_pos`).
//!
//! Not proved: that these poles, zeros and gain give the elliptic response, and how close the
//! stored values are to the exact ones. For the orders and levels of the accuracy figures above,
//! with `q <= 0.5` (0.2 in `f32`), the real parts are negative, the imaginary parts of the pairs
//! positive, and pair 0 is nearest the axis (measured, not proved).
//!
//! ```
//! use conjure_dsp_lib::{analog, complex::ComplexF64, prototype};
//!
//! // A fifth-order Butterworth low-pass at 1 rad/s: two pairs and a real pole.
//! let n = 5;
//! let mut poles = [ComplexF64::default(); 3];
//! let gain = prototype::butterworth_f64(n, &mut poles);
//!
//! let mut sections = [analog::SectionF64::default(); 3];
//! analog::sections_from_poles_f64(&poles, &[], gain, n % 2 == 1, &mut sections);
//! let half = analog::cascade_power_f64(&sections, 1.0);
//! assert!((half - 0.5).abs() < 1e-14);
//! ```
//!
//! Call these through the module, as `prototype::butterworth_f64`.

mod butterworth;
pub use butterworth::{butterworth_f32, butterworth_f64};

mod chebyshev;
pub use chebyshev::{chebyshev1_f32, chebyshev1_f64, chebyshev2_f32, chebyshev2_f64};

mod elliptic;
pub use elliptic::{
    elliptic_f32, elliptic_f64, elliptic_selectivity_f32, elliptic_selectivity_f64,
};

/// The number of entries of `poles` a filter of order `n` needs: `n / 2 + n % 2`, which cannot
/// overflow.
fn pole_count(n: usize) -> usize {
    n / 2 + n % 2
}

/// The angle `θ_i` of pair `i` of a filter of order `n`, in `f64`:
/// `PI * ((2 * i + 1) as f64) / (2.0 * (n as f64))`. For `i < n / 2`, `2 * i + 1` cannot overflow.
fn pair_angle_f64(n: usize, i: usize) -> f64 {
    core::f64::consts::PI * ((2 * i + 1) as f64) / (2.0 * (n as f64))
}

/// The angle `θ_i` of pair `i` of a filter of order `n`, in `f32`: the same as
/// [`pair_angle_f64`].
fn pair_angle_f32(n: usize, i: usize) -> f32 {
    core::f32::consts::PI * ((2 * i + 1) as f32) / (2.0 * (n as f32))
}

/// The ripple factor of `db` decibels, `sqrt(10^(db/10) - 1)`, in `f64`:
/// `libm::sqrt(libm::expm1(db * LN_10 / 10.0))`, multiplication first
/// (`prototype.ripple_factor_f64_eq`).
fn ripple_factor_f64(db: f64) -> f64 {
    libm::sqrt(libm::expm1(db * core::f64::consts::LN_10 / 10.0))
}

/// The ripple factor of `db` decibels, in `f32`: the same as [`ripple_factor_f64`] in `f32`, with
/// `sqrtf` and `expm1f` (`prototype.ripple_factor_f32_eq`).
fn ripple_factor_f32(db: f32) -> f32 {
    libm::sqrtf(libm::expm1f(db * core::f32::consts::LN_10 / 10.0))
}
