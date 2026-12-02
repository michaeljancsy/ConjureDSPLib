//! Complex numbers, [`ComplexF64`] and [`ComplexF32`]: addition, subtraction, negation,
//! conjugate, scaling by a real number, squared magnitude, multiplication and division.
//!
//! This is the crate's complex-number type, for filter design: frequency responses `H(jω)` and
//! the poles and zeros of analog prototypes are complex numbers. The operations are plain
//! functions, not operators (`mul_f64(z, w)`, not `z * w`), so that every operation and its order
//! is visible in the code that uses them.
//!
//! **What each function computes.** With `z = a + ib` and `w = c + id`, each operation rounded
//! in `f64`, in this order and grouping:
//!
//! ```text
//! add_f64(z, w)      = (a + c, b + d)          neg_f64(z)      = (-a, -b)
//! sub_f64(z, w)      = (a - c, b - d)          conj_f64(z)     = (a, -b)
//! scale_f64(z, r)    = (a * r, b * r)          norm_sqr_f64(z) = a * a + b * b
//! mul_f64(z, w)      = (a * c - b * d, a * d + b * c)
//! ```
//!
//! [`mul_f64`] rounds the four products, then the two sums, with no fused operations. It is the
//! reference code of the C standard's Annex G (ISO/IEC 9899:1999, Annex G "IEC 60559-compatible
//! complex arithmetic", §G.5.1, EXAMPLE 1, `_Cmultd`; the same text is in the free committee
//! draft WG14 N1256 of 7 September 2007), without the block at its end that recovers infinities
//! when the result is NaN in both parts.
//!
//! [`div_f64`] is Annex G's EXAMPLE 2 (`_Cdivd`), likewise without its recovery block. When `c`
//! and `d` are finite and not both zero, it scales the divisor by a power of two so that
//! `c² + d²` neither overflows nor underflows needlessly:
//!
//! ```text
//! m  = max(|c|, |d|)
//! nk = 0.wrapping_sub(ilogb(m))                       (libm)
//! c' = scalbn(c, nk),  d' = scalbn(d, nk)             (libm)
//! denom = c' * c' + d' * d'
//! re = scalbn((a * c' + b * d') / denom, nk)
//! im = scalbn((b * c' - a * d') / denom, nk)
//! ```
//!
//! Otherwise (a part of `w` infinite or NaN, or `w` zero) it computes the same without scaling:
//! `denom = c * c + d * d`, `re = (a * c + b * d) / denom`, `im = (b * c - a * d) / denom`.
//! `scalbn(x, n)` is `x·2^n`, rounded only when that overflows or falls below the normal range,
//! and `ilogb(m)` is the exponent of `m`, so `max(|c'|, |d'|)` is between 1 and 2 (each a
//! standard result, not proved in Lean; libm is not translated, see below). `0.wrapping_sub(k)`
//! is `-k` for every `k` except `i32::MIN`, which libm's `ilogb` returns only for zero and NaN,
//! never for the finite nonzero `m` here (worked out outside Lean, not proved: read from libm
//! 0.2.16's `ilogb`).
//!
//! The `f32` functions are the same in `f32`, with `ilogbf` and `scalbnf`. Every function
//! computes exactly the operations above and never panics, for any arguments
//! (`complex.add_f64_eq`, `complex.sub_f64_eq`, `complex.neg_f64_eq`, `complex.conj_f64_eq`,
//! `complex.scale_f64_eq`, `complex.norm_sqr_f64_eq`, `complex.mul_f64_eq`,
//! `complex.div_f64_eq`, `complex.ComplexF64.new_eq` and the `_f32` ones), assuming that libm's
//! `ilogb` and `scalbn` never panic; the proofs model them as unknown functions that always
//! return, and depend on what they return only where a theorem states it as a hypothesis.
//!
//! **Differences from Annex G.** Deliberate, and documented here:
//!
//! - The blocks that recover infinities and zeros when Annex G's result would otherwise be NaN in
//!   both parts are left out: filter design never relies on them, and they would make the code
//!   and proofs much larger. So with an infinite or NaN part in an argument, or a zero divisor,
//!   the result can be NaN where Annex G gives an infinity or a zero. For example `(1 + i)/0`
//!   and `(1 + i)/(∞ + 0i)` give NaN in both parts here (follows from IEEE 754 rounding, not
//!   proved; checked by the tests), where Annex G gives `∞ + i∞` and `0 + 0i` (worked out
//!   outside Lean, not proved). An infinite part can also give NaN in the other part, as in
//!   Annex G: `(∞ + 0i)·(1 + 0i)` and `(∞ + 0i)/(1 + 0i)` give `∞` in the real part and NaN in
//!   the imaginary part (follows from IEEE 754 rounding, not proved; checked by the tests).
//! - Annex G decides whether to scale by testing `logb(max(|c|, |d|))` for being finite; this
//!   code tests that `c` and `d` are finite and not both zero. The two tests differ only when one
//!   part of `w` is NaN and the other finite and nonzero, and then both give NaN in both parts
//!   (worked out outside Lean, not proved). Annex G also calls `scalbn(·, 0)` on the quotient
//!   when it does not scale; this code leaves the call out, since `scalbn(x, 0)` is `x` (a
//!   standard result, not proved in Lean).
//! - `libm` has no `logb`; for finite nonzero arguments `ilogb` gives the same exponent, as an
//!   integer (a standard result, not proved in Lean).
//!
//! Proved in Lean (`proofs/ConjureDSPLib/Complex/`), under the assumptions in `proofs/README.md`,
//! with `A`, `B`, `C`, `D` the values of `a`, `b`, `c`, `d`, `u = 2^-53` and `η = 2^-1075` in
//! `f64` (`u = 2^-24`, `η = 2^-150` in `f32`). The theorems are about the formulas the code
//! computes (`complex.cmul_f64` and the others in `Complex/SpecF64.lean`):
//!
//! - **Exact identities, bit for bit, for every argument** (infinities and signed zeros
//!   included; NaN bit patterns are not modelled, so a NaN part is only known to stay NaN): the
//!   conjugate of the conjugate is the number itself
//!   (`complex.cconj_cconj_f64`); addition and multiplication commute
//!   (`complex.cadd_comm_f64`, `complex.cmul_comm_f64`).
//! - **Multiplying by one.** For finite `a` and `b`, both parts of `z · (1 + 0i)` are finite with
//!   exactly the values of `a` and `b`, and each is the same float, bit for bit, when its value
//!   is not zero (`complex.cmul_one_f64`). A zero part can come back with the other sign: a real
//!   part `-0` comes back `+0` when `b` is negative or `-0`, and an imaginary part `-0` comes
//!   back `+0` when `a` is positive or `+0` (follows from IEEE 754 rounding, not proved; checked
//!   by the tests).
//! - **Squared magnitude.** For finite `a` and `b`, a finite `norm_sqr` is at least 0
//!   (`complex.cnormSqr_f64_nonneg`). Otherwise it is `+∞` (an overflow, or an infinite part),
//!   or NaN when a part is NaN, never negative (follows from IEEE 754 rounding, not proved).
//! - **Error of a product.** For finite `a`, `b`, `c`, `d` and a finite real part, the real part
//!   is within `(2u + u²)·(|A·C| + |B·D|) + 4η` of `A·C - B·D` (`complex.cmul_f64_re_error`);
//!   likewise the imaginary part, when finite, within `(2u + u²)·(|A·D| + |B·C|) + 4η` of
//!   `A·D + B·C` (`complex.cmul_f64_im_error`). `2u + u²` is at most `2u/(1 - 2u)`
//!   (`complex.twoU_add_sq_le_gamma2_f64`). The normwise bound of R. P. Brent, C. Percival and
//!   P. Zimmermann ("Error bounds on complex floating-point multiplication", Mathematics of
//!   Computation 76(259), 1469–1481, 2007), that the product is within `√5·u·|z·w|` of the exact
//!   product without underflow or overflow, is a standard result, not proved in Lean.
//! - **Error of a quotient.** For finite `a`, `b`, `c`, `d` with `c` and `d` not both zero,
//!   `div_f64` scales by `nk` (`complex.cdiv_f64_eq_scaled`). Suppose each of its four `scalbn`
//!   calls gives a finite result whose value is exactly its argument's times `2^nk` (stated as a
//!   hypothesis, `complex.ScalesExactly_f64`, since `scalbn` is modelled as an unknown
//!   function), the computed
//!   `denom` and the part of `(a * c' + b * d') / denom` (or `(b * c' - a * d') / denom`) are
//!   finite, and `4η <= u²·Q'`, with `Q' = C'² + D'²` the exact value of the scaled
//!   denominator. Then the real part is finite and within
//!   `6u·(|A·C| + |B·D|)/(C² + D²) + 2^nk·(5η/Q' + η)` of `(A·C + B·D)/(C² + D²)`
//!   (`complex.cdiv_f64_re_error`), and the imaginary part within
//!   `6u·(|B·C| + |A·D|)/(C² + D²) + 2^nk·(5η/Q' + η)` of `(B·C - A·D)/(C² + D²)`
//!   (`complex.cdiv_f64_im_error`). The division without scaling, for finite `a`, `b`, `c`, `d`,
//!   a finite `denom` and part, and `4η <= u²·(C² + D²)`, meets the same bound with `2^nk = 1`
//!   (`complex.cdivUnscaled_f64_re_error`, `complex.cdivUnscaled_f64_im_error`; this is the
//!   formula, `div_unscaled_f64`; `div_f64` itself is covered by `complex.cdiv_f64_re_error` and
//!   `complex.cdiv_f64_im_error`).
//! - **Exact arithmetic.** On real numbers the formulas of `mul` and `div` are Mathlib's complex
//!   multiplication and division (division for `w ≠ 0`), and scaling the divisor by any nonzero
//!   factor and the quotient by it again changes nothing (`complex.mul_real_eq`,
//!   `complex.div_real_eq`, `complex.div_real_scaled`).
//!
//! With the `std` feature, `mul_fma_f64` and `mul_fma_f32` compute
//! `re = a.mul_add(c, -(b * d))` and `im = a.mul_add(d, b * c)`, each `mul_add` rounded once
//! (`complex.mul_fma_f64_eq`). No error bound is proved for them. That their normwise error is at
//! most `2u·|z·w|` (C.-P. Jeannerod, P. Kornerup, N. Louvet and J.-M. Muller, "Error bounds on
//! complex floating-point multiplication with an FMA", Mathematics of Computation 86(304),
//! 881–898, 2017) is a standard result, not proved in Lean.
//!
//! Nothing is checked at run time (a property of the code, not proved).
//!
//! Call these through the module, as `complex::mul_f32`.

/// A complex number `re + i·im`, in `f64`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ComplexF64 {
    /// The real part.
    pub re: f64,
    /// The imaginary part.
    pub im: f64,
}

/// A complex number `re + i·im`, in `f32`.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ComplexF32 {
    /// The real part.
    pub re: f32,
    /// The imaginary part.
    pub im: f32,
}

impl ComplexF64 {
    /// The complex number `re + i·im` (`complex.ComplexF64.new_eq`).
    #[inline]
    pub const fn new(re: f64, im: f64) -> Self {
        ComplexF64 { re, im }
    }
}

impl ComplexF32 {
    /// The complex number `re + i·im` (`complex.ComplexF32.new_eq`).
    #[inline]
    pub const fn new(re: f32, im: f32) -> Self {
        ComplexF32 { re, im }
    }
}

/// `z + w`, in `f64`: `(a + c, b + d)` with `z = a + ib`, `w = c + id`
/// (`complex.add_f64_eq`).
#[inline]
pub fn add_f64(z: ComplexF64, w: ComplexF64) -> ComplexF64 {
    ComplexF64 {
        re: z.re + w.re,
        im: z.im + w.im,
    }
}

/// `z - w`, in `f64`: `(a - c, b - d)` (`complex.sub_f64_eq`).
#[inline]
pub fn sub_f64(z: ComplexF64, w: ComplexF64) -> ComplexF64 {
    ComplexF64 {
        re: z.re - w.re,
        im: z.im - w.im,
    }
}

/// `-z`, in `f64`: `(-a, -b)` (`complex.neg_f64_eq`).
#[inline]
pub fn neg_f64(z: ComplexF64) -> ComplexF64 {
    ComplexF64 {
        re: -z.re,
        im: -z.im,
    }
}

/// The conjugate of `z`, in `f64`: `(a, -b)` (`complex.conj_f64_eq`).
#[inline]
pub fn conj_f64(z: ComplexF64) -> ComplexF64 {
    ComplexF64 {
        re: z.re,
        im: -z.im,
    }
}

/// `z` times the real number `r`, in `f64`: `(a * r, b * r)` (`complex.scale_f64_eq`).
#[inline]
pub fn scale_f64(z: ComplexF64, r: f64) -> ComplexF64 {
    ComplexF64 {
        re: z.re * r,
        im: z.im * r,
    }
}

/// The squared magnitude `|z|²`, in `f64`: `a * a + b * b` (`complex.norm_sqr_f64_eq`).
#[inline]
pub fn norm_sqr_f64(z: ComplexF64) -> f64 {
    z.re * z.re + z.im * z.im
}

/// `z · w`, in `f64`: `re = a * c - b * d`, `im = a * d + b * c`, each product rounded, then
/// each sum (`complex.mul_f64_eq`).
#[inline]
pub fn mul_f64(z: ComplexF64, w: ComplexF64) -> ComplexF64 {
    let ac = z.re * w.re;
    let bd = z.im * w.im;
    let ad = z.re * w.im;
    let bc = z.im * w.re;
    ComplexF64 {
        re: ac - bd,
        im: ad + bc,
    }
}

/// `z · w`, in `f64`, with fused multiply-adds: `re = a.mul_add(c, -(b * d))`,
/// `im = a.mul_add(d, b * c)` (`complex.mul_fma_f64_eq`). Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn mul_fma_f64(z: ComplexF64, w: ComplexF64) -> ComplexF64 {
    ComplexF64 {
        re: z.re.mul_add(w.re, -(z.im * w.im)),
        im: z.re.mul_add(w.im, z.im * w.re),
    }
}

/// The division without scaling, in `f64`: `denom = c * c + d * d`,
/// `re = (a * c + b * d) / denom`, `im = (b * c - a * d) / denom`.
#[inline]
fn div_unscaled_f64(a: f64, b: f64, c: f64, d: f64) -> ComplexF64 {
    let denom = c * c + d * d;
    ComplexF64 {
        re: (a * c + b * d) / denom,
        im: (b * c - a * d) / denom,
    }
}

/// `z / w`, in `f64`: when `w.re` and `w.im` are finite and not both zero, with the divisor
/// scaled by a power of two from libm's `ilogb` and `scalbn`; otherwise without scaling. The
/// exact operations, and what infinite and NaN parts and a zero divisor give, are in the module
/// documentation (`complex.div_f64_eq`).
pub fn div_f64(z: ComplexF64, w: ComplexF64) -> ComplexF64 {
    if w.re.is_finite() && w.im.is_finite() && (w.re != 0.0 || w.im != 0.0) {
        let m = w.re.abs().max(w.im.abs());
        let nk = 0i32.wrapping_sub(libm::ilogb(m));
        let c = libm::scalbn(w.re, nk);
        let d = libm::scalbn(w.im, nk);
        let q = div_unscaled_f64(z.re, z.im, c, d);
        ComplexF64 {
            re: libm::scalbn(q.re, nk),
            im: libm::scalbn(q.im, nk),
        }
    } else {
        div_unscaled_f64(z.re, z.im, w.re, w.im)
    }
}

/// `z + w`, in `f32`: the same as [`add_f64`] (`complex.add_f32_eq`).
#[inline]
pub fn add_f32(z: ComplexF32, w: ComplexF32) -> ComplexF32 {
    ComplexF32 {
        re: z.re + w.re,
        im: z.im + w.im,
    }
}

/// `z - w`, in `f32`: the same as [`sub_f64`] (`complex.sub_f32_eq`).
#[inline]
pub fn sub_f32(z: ComplexF32, w: ComplexF32) -> ComplexF32 {
    ComplexF32 {
        re: z.re - w.re,
        im: z.im - w.im,
    }
}

/// `-z`, in `f32`: the same as [`neg_f64`] (`complex.neg_f32_eq`).
#[inline]
pub fn neg_f32(z: ComplexF32) -> ComplexF32 {
    ComplexF32 {
        re: -z.re,
        im: -z.im,
    }
}

/// The conjugate of `z`, in `f32`: the same as [`conj_f64`] (`complex.conj_f32_eq`).
#[inline]
pub fn conj_f32(z: ComplexF32) -> ComplexF32 {
    ComplexF32 {
        re: z.re,
        im: -z.im,
    }
}

/// `z` times the real number `r`, in `f32`: the same as [`scale_f64`] (`complex.scale_f32_eq`).
#[inline]
pub fn scale_f32(z: ComplexF32, r: f32) -> ComplexF32 {
    ComplexF32 {
        re: z.re * r,
        im: z.im * r,
    }
}

/// The squared magnitude `|z|²`, in `f32`: the same as [`norm_sqr_f64`]
/// (`complex.norm_sqr_f32_eq`).
#[inline]
pub fn norm_sqr_f32(z: ComplexF32) -> f32 {
    z.re * z.re + z.im * z.im
}

/// `z · w`, in `f32`: the same as [`mul_f64`] (`complex.mul_f32_eq`).
#[inline]
pub fn mul_f32(z: ComplexF32, w: ComplexF32) -> ComplexF32 {
    let ac = z.re * w.re;
    let bd = z.im * w.im;
    let ad = z.re * w.im;
    let bc = z.im * w.re;
    ComplexF32 {
        re: ac - bd,
        im: ad + bc,
    }
}

/// `z · w`, in `f32`, with fused multiply-adds: the same as [`mul_fma_f64`]
/// (`complex.mul_fma_f32_eq`). Needs the `std` feature.
#[cfg(feature = "std")]
#[inline]
pub fn mul_fma_f32(z: ComplexF32, w: ComplexF32) -> ComplexF32 {
    ComplexF32 {
        re: z.re.mul_add(w.re, -(z.im * w.im)),
        im: z.re.mul_add(w.im, z.im * w.re),
    }
}

/// The division without scaling, in `f32`.
#[inline]
fn div_unscaled_f32(a: f32, b: f32, c: f32, d: f32) -> ComplexF32 {
    let denom = c * c + d * d;
    ComplexF32 {
        re: (a * c + b * d) / denom,
        im: (b * c - a * d) / denom,
    }
}

/// `z / w`, in `f32`: the same as [`div_f64`], with libm's `ilogbf` and `scalbnf`
/// (`complex.div_f32_eq`).
pub fn div_f32(z: ComplexF32, w: ComplexF32) -> ComplexF32 {
    if w.re.is_finite() && w.im.is_finite() && (w.re != 0.0 || w.im != 0.0) {
        let m = w.re.abs().max(w.im.abs());
        let nk = 0i32.wrapping_sub(libm::ilogbf(m));
        let c = libm::scalbnf(w.re, nk);
        let d = libm::scalbnf(w.im, nk);
        let q = div_unscaled_f32(z.re, z.im, c, d);
        ComplexF32 {
            re: libm::scalbnf(q.re, nk),
            im: libm::scalbnf(q.im, nk),
        }
    } else {
        div_unscaled_f32(z.re, z.im, w.re, w.im)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A small deterministic generator (xorshift64), so the "random" inputs are the same on
    /// every run and need no dependency.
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

        /// A finite `f64` of random sign, mantissa and exponent, with the exponent between
        /// `-e` and `e`.
        fn finite_f64(&mut self, e: i32) -> f64 {
            let m = (self.next() >> 11) as f64 / (1u64 << 53) as f64; // in [0, 1)
            let k = (self.next() % (2 * e as u64 + 1)) as i32 - e;
            let s = if self.next() & 1 == 0 { 1.0 } else { -1.0 };
            s * (1.0 + m) * pow2_f64(k)
        }

        /// A whole number `k` with `|k| < 2^bits`.
        fn int(&mut self, bits: u32) -> i64 {
            let k = (self.next() >> (64 - bits)) as i64;
            if self.next() & 1 == 0 {
                k
            } else {
                -k
            }
        }
    }

    fn pow2_f64(k: i32) -> f64 {
        f64::from_bits(((1023 + k) as u64) << 52)
    }

    fn pow2_f32(k: i32) -> f32 {
        f32::from_bits(((127 + k) as u32) << 23)
    }

    fn c64(re: f64, im: f64) -> ComplexF64 {
        ComplexF64::new(re, im)
    }

    fn c32(re: f32, im: f32) -> ComplexF32 {
        ComplexF32::new(re, im)
    }

    #[test]
    fn closed_form_values() {
        assert_eq!(mul_f64(c64(1.0, 2.0), c64(3.0, 4.0)), c64(-5.0, 10.0));
        assert_eq!(div_f64(c64(-5.0, 10.0), c64(3.0, 4.0)), c64(1.0, 2.0));
        assert_eq!(mul_f64(c64(0.0, 1.0), c64(0.0, 1.0)), c64(-1.0, 0.0));
        assert_eq!(mul_f32(c32(1.0, 2.0), c32(3.0, 4.0)), c32(-5.0, 10.0));
        assert_eq!(div_f32(c32(-5.0, 10.0), c32(3.0, 4.0)), c32(1.0, 2.0));
        assert_eq!(mul_f32(c32(0.0, 1.0), c32(0.0, 1.0)), c32(-1.0, 0.0));

        assert_eq!(add_f64(c64(1.0, 2.0), c64(3.0, 4.0)), c64(4.0, 6.0));
        assert_eq!(sub_f64(c64(1.0, 2.0), c64(3.0, 5.0)), c64(-2.0, -3.0));
        assert_eq!(neg_f64(c64(1.0, -2.0)), c64(-1.0, 2.0));
        assert_eq!(conj_f64(c64(1.0, 2.0)), c64(1.0, -2.0));
        assert_eq!(scale_f64(c64(1.0, 2.0), 3.0), c64(3.0, 6.0));
        assert_eq!(norm_sqr_f64(c64(3.0, 4.0)), 25.0);
        assert_eq!(add_f32(c32(1.0, 2.0), c32(3.0, 4.0)), c32(4.0, 6.0));
        assert_eq!(sub_f32(c32(1.0, 2.0), c32(3.0, 5.0)), c32(-2.0, -3.0));
        assert_eq!(neg_f32(c32(1.0, -2.0)), c32(-1.0, 2.0));
        assert_eq!(conj_f32(c32(1.0, 2.0)), c32(1.0, -2.0));
        assert_eq!(scale_f32(c32(1.0, 2.0), 3.0), c32(3.0, 6.0));
        assert_eq!(norm_sqr_f32(c32(3.0, 4.0)), 25.0);
    }

    #[test]
    fn division_scales_large_and_small_divisors() {
        // Unscaled, c² + d² would overflow (or underflow to 0).
        let big = pow2_f64(1000);
        assert!((big * big).is_infinite());
        assert_eq!(
            div_f64(c64(1.0, 1.0), c64(big, big)),
            c64(pow2_f64(-1000), 0.0)
        );
        let small = pow2_f64(-1000);
        assert_eq!(small * small, 0.0);
        assert_eq!(
            div_f64(c64(1.0, 1.0), c64(small, small)),
            c64(pow2_f64(1000), 0.0)
        );

        let big = pow2_f32(100);
        assert!((big * big).is_infinite());
        assert_eq!(
            div_f32(c32(1.0, 1.0), c32(big, big)),
            c32(pow2_f32(-100), 0.0)
        );
        let small = pow2_f32(-100);
        assert_eq!(small * small, 0.0);
        assert_eq!(
            div_f32(c32(1.0, 1.0), c32(small, small)),
            c32(pow2_f32(100), 0.0)
        );
    }

    #[test]
    fn dividing_a_product_gives_the_number_back() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let (mut worst64, mut worst32) = (0.0f64, 0.0f64);
        for _ in 0..200_000 {
            let z = c64(rng.finite_f64(60), rng.finite_f64(60));
            let w = c64(rng.finite_f64(60), rng.finite_f64(60));
            let q = div_f64(mul_f64(z, w), w);
            let size = z.re.abs() + z.im.abs();
            let err = (q.re - z.re).abs().max((q.im - z.im).abs()) / size;
            worst64 = worst64.max(err / f64::EPSILON);

            let z = c32(rng.finite_f64(20) as f32, rng.finite_f64(20) as f32);
            let w = c32(rng.finite_f64(20) as f32, rng.finite_f64(20) as f32);
            let q = div_f32(mul_f32(z, w), w);
            let size = (z.re.abs() + z.im.abs()) as f64;
            let err = ((q.re - z.re).abs() as f64).max((q.im - z.im).abs() as f64) / size;
            worst32 = worst32.max(err / f32::EPSILON as f64);
        }
        // Within a few units in the last place, relative to |re| + |im|.
        assert!(worst64 < 8.0, "{worst64}");
        assert!(worst32 < 8.0, "{worst32}");
    }

    #[test]
    fn mul_f32_matches_f64_within_the_proved_bound() {
        let mut rng = Rng(42);
        let u = pow2_f64(-24);
        for _ in 0..200_000 {
            let [a, b, c, d] = [0; 4].map(|_| rng.finite_f64(30) as f32);
            let p = mul_f32(c32(a, b), c32(c, d));
            let (a, b, c, d) = (a as f64, b as f64, c as f64, d as f64);
            // Products of two f32 values are exact in f64; each sum is rounded once.
            let (re, im) = (a * c - b * d, a * d + b * c);
            let tol_re = (2.0 * u + u * u) * ((a * c).abs() + (b * d).abs()) * (1.0 + 1e-9);
            let tol_im = (2.0 * u + u * u) * ((a * d).abs() + (b * c).abs()) * (1.0 + 1e-9);
            assert!((p.re as f64 - re).abs() <= tol_re, "{a} {b} {c} {d}");
            assert!((p.im as f64 - im).abs() <= tol_im, "{a} {b} {c} {d}");
        }
    }

    #[test]
    fn mul_f64_matches_exact_integers_within_the_proved_bound() {
        let mut rng = Rng(7);
        let u = pow2_f64(-53);
        for _ in 0..200_000 {
            let [a, b, c, d] = [0; 4].map(|_| rng.int(40));
            let p = mul_f64(c64(a as f64, b as f64), c64(c as f64, d as f64));
            let (a, b, c, d) = (a as i128, b as i128, c as i128, d as i128);
            for (got, x, y, sign) in [(p.re, a * c, b * d, -1), (p.im, a * d, b * c, 1)] {
                let exact = x + sign * y;
                let err = (got as i128 - exact).abs() as f64;
                let tol = (2.0 * u + u * u) * (x.abs() + y.abs()) as f64 * (1.0 + 1e-9);
                assert!(err <= tol, "{a} {b} {c} {d}");
            }
        }
    }

    #[test]
    fn exact_identities() {
        let mut rng = Rng(99);
        let special = [
            0.0,
            -0.0,
            1.0,
            -1.5,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            f64::MAX,
            f64::MIN_POSITIVE,
            pow2_f64(-1060),
        ];
        let bits = |z: ComplexF64| (z.re.to_bits(), z.im.to_bits());
        let same = |x: ComplexF64, y: ComplexF64| {
            // The model has one NaN, so NaNs are compared as NaN, not by their bits.
            let eq = |p: f64, q: f64| (p.is_nan() && q.is_nan()) || p.to_bits() == q.to_bits();
            eq(x.re, y.re) && eq(x.im, y.im)
        };
        for i in 0..20_000 {
            let pick = |rng: &mut Rng| {
                if i < 10_000 {
                    special[(rng.next() % special.len() as u64) as usize]
                } else {
                    rng.finite_f64(300)
                }
            };
            let z = c64(pick(&mut rng), pick(&mut rng));
            let w = c64(pick(&mut rng), pick(&mut rng));
            assert!(same(conj_f64(conj_f64(z)), z));
            assert!(same(add_f64(z, w), add_f64(w, z)));
            assert!(same(mul_f64(z, w), mul_f64(w, z)));
            if !z.re.is_nan() && !z.im.is_nan() {
                assert_eq!(bits(conj_f64(conj_f64(z))), bits(z));
            }
            let z = c32(z.re as f32, z.im as f32);
            let w = c32(w.re as f32, w.im as f32);
            let same32 = |x: ComplexF32, y: ComplexF32| {
                let eq = |p: f32, q: f32| (p.is_nan() && q.is_nan()) || p.to_bits() == q.to_bits();
                eq(x.re, y.re) && eq(x.im, y.im)
            };
            assert!(same32(conj_f32(conj_f32(z)), z));
            assert!(same32(add_f32(z, w), add_f32(w, z)));
            assert!(same32(mul_f32(z, w), mul_f32(w, z)));
        }
    }

    #[test]
    fn multiplying_by_one() {
        let one = c64(1.0, 0.0);
        let mut rng = Rng(5);
        for _ in 0..10_000 {
            let z = c64(rng.finite_f64(300), rng.finite_f64(300));
            let p = mul_f64(z, one);
            assert_eq!(
                (p.re.to_bits(), p.im.to_bits()),
                (z.re.to_bits(), z.im.to_bits())
            );
        }
        // Zeros: a real part -0 comes back +0 when b is negative or -0 ...
        let p = mul_f64(c64(-0.0, -1.0), one);
        assert_eq!(p.re.to_bits(), 0.0f64.to_bits());
        let p = mul_f64(c64(-0.0, -0.0), one);
        assert_eq!(p.re.to_bits(), 0.0f64.to_bits());
        // ... and stays -0 when b is positive or +0.
        let p = mul_f64(c64(-0.0, 1.0), one);
        assert_eq!(p.re.to_bits(), (-0.0f64).to_bits());
        // An imaginary part -0 comes back +0 when a is positive or +0 ...
        let p = mul_f64(c64(1.0, -0.0), one);
        assert_eq!(p.im.to_bits(), 0.0f64.to_bits());
        let p = mul_f64(c64(0.0, -0.0), one);
        assert_eq!(p.im.to_bits(), 0.0f64.to_bits());
        // ... and stays -0 when a is negative or -0.
        let p = mul_f64(c64(-1.0, -0.0), one);
        assert_eq!(p.im.to_bits(), (-0.0f64).to_bits());
        let p = mul_f32(c32(-0.0, -1.0), c32(1.0, 0.0));
        assert_eq!(p.re.to_bits(), 0.0f32.to_bits());
        let p = mul_f32(c32(1.0, -0.0), c32(1.0, 0.0));
        assert_eq!(p.im.to_bits(), 0.0f32.to_bits());
    }

    #[test]
    fn squared_magnitude_is_never_negative() {
        let mut rng = Rng(11);
        for _ in 0..100_000 {
            let z = c64(rng.finite_f64(1000), rng.finite_f64(1000));
            let n = norm_sqr_f64(z);
            assert!(n >= 0.0);
            let n = norm_sqr_f32(c32(z.re as f32, z.im as f32));
            assert!(n >= 0.0);
        }
        assert_eq!(norm_sqr_f64(c64(1e200, 0.0)), f64::INFINITY);
        assert_eq!(norm_sqr_f64(c64(f64::NEG_INFINITY, 1.0)), f64::INFINITY);
        assert!(norm_sqr_f64(c64(f64::NAN, 1.0)).is_nan());
        assert_eq!(norm_sqr_f32(c32(1e30, 0.0)), f32::INFINITY);
        assert!(norm_sqr_f32(c32(f32::NAN, 1.0)).is_nan());
    }

    #[test]
    fn documented_nan_cases() {
        let both_nan = |z: ComplexF64| z.re.is_nan() && z.im.is_nan();
        let inf = f64::INFINITY;
        assert!(both_nan(div_f64(c64(1.0, 1.0), c64(0.0, 0.0))));
        assert!(both_nan(div_f64(c64(1.0, 1.0), c64(inf, 0.0))));
        let p = mul_f64(c64(inf, 0.0), c64(1.0, 0.0));
        assert!(p.re == inf && p.im.is_nan());
        let q = div_f64(c64(inf, 0.0), c64(1.0, 0.0));
        assert!(q.re == inf && q.im.is_nan());

        let both_nan = |z: ComplexF32| z.re.is_nan() && z.im.is_nan();
        let inf = f32::INFINITY;
        assert!(both_nan(div_f32(c32(1.0, 1.0), c32(0.0, 0.0))));
        assert!(both_nan(div_f32(c32(1.0, 1.0), c32(inf, 0.0))));
        let p = mul_f32(c32(inf, 0.0), c32(1.0, 0.0));
        assert!(p.re == inf && p.im.is_nan());
        let q = div_f32(c32(inf, 0.0), c32(1.0, 0.0));
        assert!(q.re == inf && q.im.is_nan());
    }

    #[test]
    fn never_panics_on_special_values() {
        let special = [
            0.0,
            -0.0,
            1.0,
            -3.0,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            f64::MAX,
            f64::MIN_POSITIVE,
            pow2_f64(-1074),
        ];
        for &a in &special {
            for &b in &special {
                for &c in &special {
                    for &d in &special {
                        let (z, w) = (c64(a, b), c64(c, d));
                        let _ = (add_f64(z, w), sub_f64(z, w), mul_f64(z, w), div_f64(z, w));
                        let _ = (neg_f64(z), conj_f64(z), scale_f64(z, c), norm_sqr_f64(z));
                        let (z, w) = (c32(a as f32, b as f32), c32(c as f32, d as f32));
                        let _ = (add_f32(z, w), sub_f32(z, w), mul_f32(z, w), div_f32(z, w));
                        let _ = (
                            neg_f32(z),
                            conj_f32(z),
                            scale_f32(z, c as f32),
                            norm_sqr_f32(z),
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn division_by_a_scaled_divisor_matches_the_unscaled_one_when_neither_overflows() {
        // Scaling by a power of two changes no rounding here, so both give the same bits.
        let mut rng = Rng(3);
        for _ in 0..100_000 {
            let [a, b, c, d] = [0; 4].map(|_| rng.finite_f64(100));
            let q = div_f64(c64(a, b), c64(c, d));
            let r = div_unscaled_f64(a, b, c, d);
            assert_eq!((q.re, q.im), (r.re, r.im), "{a} {b} {c} {d}");
        }
    }

    #[cfg(feature = "std")]
    #[test]
    fn fused_multiplication() {
        assert_eq!(mul_fma_f64(c64(1.0, 2.0), c64(3.0, 4.0)), c64(-5.0, 10.0));
        assert_eq!(mul_fma_f32(c32(1.0, 2.0), c32(3.0, 4.0)), c32(-5.0, 10.0));
        let mut rng = Rng(13);
        for _ in 0..10_000 {
            let [a, b, c, d] = [0; 4].map(|_| rng.finite_f64(100));
            let p = mul_fma_f64(c64(a, b), c64(c, d));
            assert_eq!(p.re, a.mul_add(c, -(b * d)));
            assert_eq!(p.im, a.mul_add(d, b * c));
        }
    }
}
