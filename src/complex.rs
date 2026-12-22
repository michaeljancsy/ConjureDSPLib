//! Complex numbers, [`ComplexF64`] and [`ComplexF32`]: addition, subtraction, negation,
//! conjugate, scaling by a real number, squared magnitude, multiplication, division, the square
//! root, and the roots of a quadratic `a·x² + b·x + c` with complex coefficients.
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
//! The `f32` functions of these are the same in `f32`, with `ilogbf` and `scalbnf`. Every function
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
//!   included; NaN bit patterns are not modeled, so a NaN part is only known to stay NaN): the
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
//!   hypothesis, `complex.ScalesExactly_f64`, since `scalbn` is modeled as an unknown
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
//! **Square root.** [`sqrt_f64`] returns the principal square root of `w = x + iy`, the root
//! with real part at least 0: `√((|w| + x)/2) + i·sgn(y)·√((|w| - x)/2)` (P. Friedland,
//! "Algorithm 312: Absolute value and square root of a complex number", Communications of the
//! ACM 10(10):665, 1967). One of those two square roots cancels when `|x|` is much larger than
//! `|y|`, so the code computes the larger part and gets the other from `re·im = y/2`, each
//! operation rounded in `f64`:
//!
//! ```text
//! if x == 0 && y == 0 { (0, y) }                     keeps the sign of a zero y
//! t = sqrt((|x| + hypot(x, y)) / 2)                  (libm sqrt and hypot)
//! if x >= 0 { (t, y / (2 * t)) }
//! else      { (|y| / (2 * t), s) }
//!   with s = -t if y < 0 || (y == 0 && y.is_sign_negative()), else t
//! ```
//!
//! `|x|` and `|y|` are Rust's `abs`; the comparisons are IEEE, so `-0 == 0`. A NaN `y` gives `+t`:
//! the result never depends on a NaN's sign bit. Intended range: finite `x` and `y` with
//! `|x| + hypot(x, y)` finite (about `|w| < f64::MAX / 2`). Near or below `f64::MIN_POSITIVE`
//! the result can lose most of its digits (follows from IEEE 754 rounding, not proved). With an
//! infinite or NaN part: `+∞ + iy` gives `+∞ ± i0` and `-∞ + iy` gives `0 ± i∞` for finite `y`;
//! `-∞ + i·NaN` gives `NaN + i∞`; an infinite `y` with finite `x` gives NaN in one part; a NaN
//! part with the other part finite gives NaN in both parts (a property of the code, not proved;
//! checked by the tests).
//!
//! **Roots of a quadratic.** [`quad_roots_f64`] returns the roots of `a·x² + b·x + c = 0` for
//! complex `a`, `b`, `c`, in the form that avoids cancellation (W. H. Press, S. A. Teukolsky,
//! W. T. Vetterling, B. P. Flannery, *Numerical Recipes in C*, 2nd ed., Cambridge University
//! Press, 1992, §5.6, eqs. 5.6.4–5.6.5), of coefficients scaled by powers of two, with the
//! discriminant computed more precisely than `f64` (W. Kahan, "On the Cost of Floating-Point
//! Computation Without Extra-Precise Arithmetic", 2004). With `e(z)` the exponent
//! `ilogb(max(|z.re|, |z.im|))`, or -100000 when both parts are zero and 0 when one is infinite or
//! NaN, and `z·2^n` meaning `scalbn` of both parts:
//!
//! ```text
//! a == 0 (both parts):  b == 0 (both parts): count 0
//!                       otherwise:           count 1,
//!                                            x1 = div(neg(c·2^-e(c)), b·2^-e(b))·2^(e(c)-e(b))
//! otherwise, count 2:
//!   ea = e(a),  ec = e(c),  t = max(e(b), (ea + ec) / 2 rounded down)
//!   a' = a·2^-ea,  b' = b·2^-t,  c' = c·2^-ec
//!   d  = disc(a·2^(ec-2t), b', c')                      (b² - 4ac)·2^(-2t)
//!   r  = sqrt(d)
//!   s  = b'.re * r.re + b'.im * r.im                    Re(conj(b')·r)
//!   v  = if s >= 0 { add(b', r) } else { sub(b', r) }
//!   q  = scale(v, -0.5)                                 -(b' ± r)/2
//!   x1 = div(q, a')·2^(t-ea)
//!   x2 = if q == 0 (both parts) { (0, 0) } else { div(c', q)·2^(ec-t) }
//! ```
//!
//! `disc(a, b, c)` adds up the products of `b² - 4ac`, keeping the rounding error of every product
//! and sum and adding them at the end (T. Ogita, S. M. Rump and S. Oishi, "Accurate sum and dot
//! product", SIAM Journal on Scientific Computing 26(6), 1955–1988, 2005; the products by T. J.
//! Dekker, "A floating-point technique for extending the available precision", Numerische
//! Mathematik 18, 224–242, 1971):
//!
//! ```text
//! split(x)        = (h, x - h)         with g = 134217729.0 * x,  h = g - (g - x)
//! two_prod(x, y)  = (p, xl * yl - (((p - xh * yh) - xl * yh) - xh * yl))    with p = x * y
//! two_sum(x, y)   = (s, y - (s - x))   if |x| >= |y|, else (s, x - (s - y)),  with s = x + y
//! add(t, x, y)    = (s, t.1 + (e + f)) with (p, e) = two_prod(x, y),  (s, f) = two_sum(t.0, p)
//!
//! ar = -4.0 * a.re,  ai = 4.0 * a.im
//! re: two_prod(b.re, b.re), then add (-b.im, b.im), (ar, c.re), (ai, c.im)
//! im: two_prod(2.0 * b.re, b.im), then add (ar, c.im), (-ai, c.re)
//! sum = im.0 + im.1,  plain = 2.0 * b.re * b.im - (a.re * c.im + a.im * c.re)
//! disc = (re.0 + re.1, if sum == 0.0 && plain == 0.0 { plain } else { sum })
//! ```
//!
//! `plain` only gives a zero its sign, which decides which root of a conjugate pair is `x1`.
//!
//! Roots that are not set are `(0, 0)`. The tests for zero are IEEE comparisons, so a part that is
//! NaN counts as nonzero. The sign rule: `|b + r|² - |b - r|² = 4·Re(conj(b)·r)`, so the chosen `v`
//! has `|v|² ≥ |b|² + |r|²`: `b ± r` does not cancel. In exact arithmetic `|v| ≥ |b|`, so
//! `|q| ≥ |b|/2` (`complex.norm_le_quadT_real`). For real `b` and `r` it picks the sign of `b`
//! (worked out outside Lean, not proved). The second root uses `x1·x2 = c/a`. Real coefficients are
//! passed as `ComplexF64 { re, im: 0.0 }`.
//!
//! [`quad_roots_f32`] converts the coefficients to `f64`, calls [`quad_roots_f64`] and rounds each
//! part of the roots to `f32` (`complex.quad_roots_f32_eq`). With an infinite or NaN part in a
//! coefficient, roots can be infinite or NaN (a property of the code, not proved).
//!
//! Proved in Lean, under the assumptions in `proofs/README.md`:
//!
//! - **The operations.** [`sqrt_f64`] and [`quad_roots_f64`] compute exactly the operations above
//!   and never panic, for any arguments (`complex.sqrt_f64_eq`, `complex.quad_roots_f64_eq`,
//!   `complex.disc_f64_eq` and the `_f32` ones of the first two), assuming that libm's `sqrt`,
//!   `hypot`, `ilogb` and `scalbn` never panic.
//! - **Exact arithmetic.** With an exact square root and `hypot(x, y) = √(x² + y²)`, the square
//!   root formula gives `ρ` with `ρ² = w` and `Re ρ ≥ 0`, and `Im ρ` has the sign of `y` when
//!   `y ≠ 0` (`complex.csqrt_real_sq`, `complex.csqrt_real_re_nonneg`,
//!   `complex.csqrt_real_im_pos`, `complex.csqrt_real_im_neg`). The sign rule above
//!   (`complex.normSq_add_sub_normSq_sub`, `complex.normSq_le_quadT_real`,
//!   `complex.norm_le_quadT_real`). For `a ≠ 0` and any `r` with `r² = b² - 4ac`: `x1` and `x2`
//!   solve `a·x² + b·x + c = 0`, `x1 + x2 = -b/a` and `x1·x2 = c/a`; in exact arithmetic `q = 0`
//!   only when `b = c = 0` (`complex.quadX1_real_root`, `complex.quadX2_real_root`,
//!   `complex.quadRoots_real_sum`, `complex.quadRoots_real_prod`,
//!   `complex.quadQ_real_eq_zero`).
//! - **The scaling** changes no root: in exact arithmetic the roots of the scaled coefficients,
//!   scaled back, are `x1` and `x2` (`complex.quadRoots_scaled`).
//! - **The discriminant is accurate however much cancels.** When every part of `a`, `b` and `c` is
//!   finite, and 0 or of size from `2^-480` to `2^480`, both parts of `disc(a, b, c)` are finite;
//!   the real part is within `u·|D| + 58·u²·M` of `D = b₁² - b₂² - 4a₁c₁ + 4a₂c₂`, with
//!   `M = b₁² + b₂² + 4|a₁c₁| + 4|a₂c₂|`, and the imaginary part within `u·|D| + 34·u²·M` of
//!   `D = 2b₁b₂ - 4a₁c₂ - 4a₂c₁`, with `M = 2|b₁b₂| + 4|a₁c₂| + 4|a₂c₁|` (`₁` marks a real part,
//!   `₂` an imaginary part, and `u = 2^-53`; `complex.discr_f64_re_error`,
//!   `complex.discr_f64_im_error`). They rest on three exact steps, each with its conditions on the
//!   sizes of its arguments in the theorem: `h + l = x` with halves of at most 26 bits,
//!   `p + e = x·y` and `s + e = x + y` (`complex.split_f64_exact`, `complex.two_prod_f64_exact`,
//!   `complex.two_sum_f64_exact`).
//! - **Real coefficients give real roots.** Suppose `a`, `b`, `c` have imaginary parts `+0` or `-0`
//!   and `a.re` is finite and not 0. Suppose also that the real parts of `b'`, `a·2^(ec-2t)` and
//!   `c'` are finite and at most `2^980` in size; `a'.re` is finite and not 0; the computed `d` has
//!   a finite real part `D` with `0 ≤ D ≤ f64::MAX / 2`; and the computed `q` has a finite real
//!   part. Then `count` is 2 and both roots have imaginary part `+0` or `-0`, so
//!   `x.im == 0.0` (`complex.cquadRoots_f64_real_im_zero`); the `f32` roots then do too
//!   (`complex.cquadRoots_f32_im_zero`).
//!   The theorem also takes as hypotheses that libm's `sqrt` is correctly rounded on finite
//!   arguments of at least 0, that `hypot(x, ±0)` is `|x|`, that `scalbn` of a zero is a zero,
//!   and that `div`'s scaling of the divisor (`a'`, and `q` when `q.re ≠ 0`) is exact with a
//!   finite scaled denominator that is not tiny (`complex.SqrtRounded_f64`,
//!   `complex.HypotOfZero_f64`, `complex.ScalbnKeepsZero_f64`, `complex.DividesExactly_f64`).
//!
//! No error bound is proved for the roots. The tests use pseudo-random coefficient parts of size
//! about `2⁻³⁰` to `2³¹` in `f64` (`2⁻¹⁰` to `2¹¹` in `f32`). In them, each root `x` has
//! `|a·x² + b·x + c| / (|a||x|² + |b||x| + |c|)` below `8ε`, `x1·x2` is within `8ε` of `c/a`
//! relatively (`ε` the machine epsilon); and roots with whole-number parts below `2²⁰` (`2¹⁰` in
//! `f32`), at least `(|x1| + |x2|)/4` apart, are computed within `8ε·|x|`; and
//! `quad_roots_f64` computes the roots `m` and `m + 1` within `4ε` relatively for whole `m` up to
//! `2²²` and a whole `a` up to 256 (measured, not proved).
//!
//! [`sqrt_f32`] is the same in `f32`, with libm's `sqrtf` and `hypotf`, and `f32::MIN_POSITIVE` in
//! place of `f64::MIN_POSITIVE`.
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

/// The two roots of `a·x² + b·x + c = 0`, in `f64`, from [`quad_roots_f64`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct QuadRootsF64 {
    /// How many roots are set: 2 (`a ≠ 0`), 1 (`a = 0`, `b ≠ 0`: only `x1`) or 0 (`a = b = 0`).
    pub count: usize,
    /// The first root, or `(0, 0)` when `count` is 0.
    pub x1: ComplexF64,
    /// The second root, or `(0, 0)` when `count` is below 2.
    pub x2: ComplexF64,
}

/// The principal square root of `w = x + iy`, in `f64` (`complex.sqrt_f64_eq`): `(0, y)` when
/// `x == 0` and `y == 0`; otherwise, with `t = sqrt((|x| + hypot(x, y)) / 2)`, `(t, y / (2 * t))`
/// when `x >= 0` and `(|y| / (2 * t), ±t)`, with the sign of `y`, when not (`+t` for a NaN `y`).
/// See the module documentation.
pub fn sqrt_f64(w: ComplexF64) -> ComplexF64 {
    let x = w.re;
    let y = w.im;
    if x == 0.0 && y == 0.0 {
        ComplexF64 { re: 0.0, im: y }
    } else {
        let t = libm::sqrt((x.abs() + libm::hypot(x, y)) / 2.0);
        if x >= 0.0 {
            ComplexF64 {
                re: t,
                im: y / (2.0 * t),
            }
        } else {
            ComplexF64 {
                re: y.abs() / (2.0 * t),
                im: if y < 0.0 || (y == 0.0 && y.is_sign_negative()) {
                    -t
                } else {
                    t
                },
            }
        }
    }
}

/// The exponent that stands for a zero in [`exponent_f64`]: far below that of any `f64`, and far
/// from the limits of `i32`.
pub(crate) const ZERO_EXPONENT: i32 = -100_000;

/// `2^27 + 1`, which splits an `f64` into two halves ([`split_f64`]).
const SPLITTER_F64: f64 = 134_217_729.0;

/// The exponent of the larger part of `z`, `ilogb(max(|re|, |im|))`; [`ZERO_EXPONENT`] when both
/// parts are zero, and 0 when a part is infinite or NaN (`complex.exponent_f64_eq`).
fn exponent_f64(z: ComplexF64) -> i32 {
    if z.re.is_finite() && z.im.is_finite() {
        if z.re == 0.0 && z.im == 0.0 {
            ZERO_EXPONENT
        } else {
            libm::ilogb(z.re.abs().max(z.im.abs()))
        }
    } else {
        0
    }
}

/// Both parts of `z` times `2^n`, by libm's `scalbn` (`complex.scale_exponent_f64_eq`).
fn scale_exponent_f64(z: ComplexF64, n: i32) -> ComplexF64 {
    ComplexF64 {
        re: libm::scalbn(z.re, n),
        im: libm::scalbn(z.im, n),
    }
}

/// `x` as `h + l`, exactly, each with at most 26 significant bits (`complex.split_f64_exact`).
fn split_f64(x: f64) -> (f64, f64) {
    let g = SPLITTER_F64 * x;
    let h = g - (g - x);
    (h, x - h)
}

/// The rounded product `p = x * y` and its rounding error `e`: `x·y = p + e` exactly, barring
/// overflow and underflow (`complex.two_prod_f64_exact`).
fn two_prod_f64(x: f64, y: f64) -> (f64, f64) {
    let p = x * y;
    let (xh, xl) = split_f64(x);
    let (yh, yl) = split_f64(y);
    let e = xl * yl - (((p - xh * yh) - xl * yh) - xh * yl);
    (p, e)
}

/// The rounded sum `s = x + y` and its rounding error `e`: `x + y = s + e` exactly, barring
/// overflow (`complex.two_sum_f64_exact`).
fn two_sum_f64(x: f64, y: f64) -> (f64, f64) {
    let s = x + y;
    if x.abs() >= y.abs() {
        (s, y - (s - x))
    } else {
        (s, x - (s - y))
    }
}

/// Adds the product `x·y` to the sum `t.0`, and the rounding errors of the product and of the sum
/// to `t.1` (`complex.add_product_f64_eq`).
fn add_product_f64(t: (f64, f64), x: f64, y: f64) -> (f64, f64) {
    let (p, e) = two_prod_f64(x, y);
    let (s, f) = two_sum_f64(t.0, p);
    (s, t.1 + (e + f))
}

/// `b² - 4ac`, with the rounding error of each product and sum added back (`complex.disc_f64_eq`).
/// A zero imaginary part gets the sign that the plain formula gives it: it decides which root of a
/// conjugate pair comes first. The exact operations are in the module documentation.
fn disc_f64(a: ComplexF64, b: ComplexF64, c: ComplexF64) -> ComplexF64 {
    let (ar, ai) = (-4.0 * a.re, 4.0 * a.im);
    let re = two_prod_f64(b.re, b.re);
    let re = add_product_f64(re, -b.im, b.im);
    let re = add_product_f64(re, ar, c.re);
    let re = add_product_f64(re, ai, c.im);
    let im = two_prod_f64(2.0 * b.re, b.im);
    let im = add_product_f64(im, ar, c.im);
    let im = add_product_f64(im, -ai, c.re);
    let sum = im.0 + im.1;
    let plain = 2.0 * b.re * b.im - (a.re * c.im + a.im * c.re);
    ComplexF64 {
        re: re.0 + re.1,
        im: if sum == 0.0 && plain == 0.0 {
            plain
        } else {
            sum
        },
    }
}

/// The roots of `a·x² + b·x + c = 0`, in `f64` (`complex.quad_roots_f64_eq`). For `a ≠ 0`: with
/// `d = b² - 4ac` and `r = sqrt(d)`, `q = -(b ± r)/2` with the sign that avoids cancellation,
/// `x1 = q/a` and `x2 = c/q` (`0` when `q == 0`). For `a = 0`: `-c/b`, or no root when `b = 0`.
/// The coefficients are first scaled by powers of two, and `d` is computed with the rounding errors
/// added back. The exact operations are in the module documentation.
pub fn quad_roots_f64(a: ComplexF64, b: ComplexF64, c: ComplexF64) -> QuadRootsF64 {
    let zero = ComplexF64 { re: 0.0, im: 0.0 };
    let eb = exponent_f64(b);
    let ec = exponent_f64(c);
    let cm = scale_exponent_f64(c, 0i32.wrapping_sub(ec));
    if a.re == 0.0 && a.im == 0.0 {
        if b.re == 0.0 && b.im == 0.0 {
            QuadRootsF64 {
                count: 0,
                x1: zero,
                x2: zero,
            }
        } else {
            let bm = scale_exponent_f64(b, 0i32.wrapping_sub(eb));
            QuadRootsF64 {
                count: 1,
                x1: scale_exponent_f64(div_f64(neg_f64(cm), bm), ec.wrapping_sub(eb)),
                x2: zero,
            }
        }
    } else {
        let ea = exponent_f64(a);
        let g = ea.wrapping_add(ec) >> 1;
        let t = if eb >= g { eb } else { g };
        let ad = scale_exponent_f64(a, ec.wrapping_sub(t).wrapping_sub(t));
        let am = scale_exponent_f64(a, 0i32.wrapping_sub(ea));
        let b1 = scale_exponent_f64(b, 0i32.wrapping_sub(t));
        let d = disc_f64(ad, b1, cm);
        let r = sqrt_f64(d);
        let s = b1.re * r.re + b1.im * r.im;
        let u = if s >= 0.0 {
            add_f64(b1, r)
        } else {
            sub_f64(b1, r)
        };
        let q = scale_f64(u, -0.5);
        let x1 = scale_exponent_f64(div_f64(q, am), t.wrapping_sub(ea));
        let x2 = if q.re == 0.0 && q.im == 0.0 {
            zero
        } else {
            scale_exponent_f64(div_f64(cm, q), ec.wrapping_sub(t))
        };
        QuadRootsF64 { count: 2, x1, x2 }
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

/// The two roots of `a·x² + b·x + c = 0`, in `f32`, from [`quad_roots_f32`].
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct QuadRootsF32 {
    /// How many roots are set: 2 (`a ≠ 0`), 1 (`a = 0`, `b ≠ 0`: only `x1`) or 0 (`a = b = 0`).
    pub count: usize,
    /// The first root, or `(0, 0)` when `count` is 0.
    pub x1: ComplexF32,
    /// The second root, or `(0, 0)` when `count` is below 2.
    pub x2: ComplexF32,
}

/// The principal square root of `w = x + iy`, in `f32` (`complex.sqrt_f32_eq`): `(0, y)` when
/// `x == 0` and `y == 0`; otherwise, with `t = sqrt((|x| + hypot(x, y)) / 2)`, `(t, y / (2 * t))`
/// when `x >= 0` and `(|y| / (2 * t), ±t)`, with the sign of `y`, when not (`+t` for a NaN `y`).
/// See the module documentation.
pub fn sqrt_f32(w: ComplexF32) -> ComplexF32 {
    let x = w.re;
    let y = w.im;
    if x == 0.0 && y == 0.0 {
        ComplexF32 { re: 0.0, im: y }
    } else {
        let t = libm::sqrtf((x.abs() + libm::hypotf(x, y)) / 2.0);
        if x >= 0.0 {
            ComplexF32 {
                re: t,
                im: y / (2.0 * t),
            }
        } else {
            ComplexF32 {
                re: y.abs() / (2.0 * t),
                im: if y < 0.0 || (y == 0.0 && y.is_sign_negative()) {
                    -t
                } else {
                    t
                },
            }
        }
    }
}

/// The roots of `a·x² + b·x + c = 0`, in `f32`: the coefficients converted to `f64` (exactly),
/// [`quad_roots_f64`], and each part of the roots rounded to `f32`
/// (`complex.quad_roots_f32_eq`).
pub fn quad_roots_f32(a: ComplexF32, b: ComplexF32, c: ComplexF32) -> QuadRootsF32 {
    let r = quad_roots_f64(widen(a), widen(b), widen(c));
    QuadRootsF32 {
        count: r.count,
        x1: narrow(r.x1),
        x2: narrow(r.x2),
    }
}

/// `z` with each part converted to `f64` (`complex.widen_eq`).
pub(crate) fn widen(z: ComplexF32) -> ComplexF64 {
    ComplexF64 {
        re: z.re as f64,
        im: z.im as f64,
    }
}

/// `z` with each part rounded to `f32` (`complex.narrow_eq`).
pub(crate) fn narrow(z: ComplexF64) -> ComplexF32 {
    ComplexF32 {
        re: z.re as f32,
        im: z.im as f32,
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

    fn close64(z: ComplexF64, re: f64, im: f64, ulps: f64) -> bool {
        let size = re.abs().max(im.abs()).max(f64::MIN_POSITIVE);
        (z.re - re).abs() <= ulps * f64::EPSILON * size
            && (z.im - im).abs() <= ulps * f64::EPSILON * size
    }

    fn close32(z: ComplexF32, re: f32, im: f32, ulps: f32) -> bool {
        let size = re.abs().max(im.abs()).max(f32::MIN_POSITIVE);
        (z.re - re).abs() <= ulps * f32::EPSILON * size
            && (z.im - im).abs() <= ulps * f32::EPSILON * size
    }

    /// The two roots in either order.
    fn roots_are64(r: QuadRootsF64, a: (f64, f64), b: (f64, f64)) -> bool {
        r.count == 2
            && ((close64(r.x1, a.0, a.1, 4.0) && close64(r.x2, b.0, b.1, 4.0))
                || (close64(r.x1, b.0, b.1, 4.0) && close64(r.x2, a.0, a.1, 4.0)))
    }

    fn roots_are32(r: QuadRootsF32, a: (f32, f32), b: (f32, f32)) -> bool {
        r.count == 2
            && ((close32(r.x1, a.0, a.1, 4.0) && close32(r.x2, b.0, b.1, 4.0))
                || (close32(r.x1, b.0, b.1, 4.0) && close32(r.x2, a.0, a.1, 4.0)))
    }

    #[test]
    fn square_root_closed_forms() {
        assert_eq!(sqrt_f64(c64(-4.0, 0.0)), c64(0.0, 2.0));
        assert_eq!(sqrt_f64(c64(3.0, 4.0)), c64(2.0, 1.0));
        let h = core::f64::consts::FRAC_1_SQRT_2;
        assert!(close64(sqrt_f64(c64(0.0, 1.0)), h, h, 2.0));
        assert!(close64(sqrt_f64(c64(0.0, -1.0)), h, -h, 2.0));
        assert!(close64(sqrt_f64(c64(-3.0, -4.0)), 1.0, -2.0, 2.0));
        // The sign of a zero imaginary part is kept.
        let r = sqrt_f64(c64(-1.0, -0.0));
        assert_eq!((r.re, r.im), (0.0, -1.0));
        assert_eq!(r.re.to_bits(), 0.0f64.to_bits());
        let r = sqrt_f64(c64(0.0, -0.0));
        assert_eq!((r.re.to_bits(), r.im.to_bits()), (0, (-0.0f64).to_bits()));
        let r = sqrt_f64(c64(4.0, -0.0));
        assert_eq!((r.re, r.im.to_bits()), (2.0, (-0.0f64).to_bits()));
        // Cancellation case: the imaginary part 1/(2·√1e300) = 0.5e-150.
        let r = sqrt_f64(c64(1e300, 1.0));
        assert!(close64(r, 1e150, 0.0, 2.0));
        assert!((r.im - 0.5e-150).abs() <= 2.0 * f64::EPSILON * 0.5e-150);

        assert_eq!(sqrt_f32(c32(-4.0, 0.0)), c32(0.0, 2.0));
        assert_eq!(sqrt_f32(c32(3.0, 4.0)), c32(2.0, 1.0));
        let h = core::f32::consts::FRAC_1_SQRT_2;
        assert!(close32(sqrt_f32(c32(0.0, 1.0)), h, h, 2.0));
        let r = sqrt_f32(c32(-1.0, -0.0));
        assert_eq!((r.re, r.im), (0.0, -1.0));
        let r = sqrt_f32(c32(1e30, 1.0));
        assert!((r.im - 0.5e-15).abs() <= 2.0 * f32::EPSILON * 0.5e-15);
    }

    #[test]
    fn square_root_squares_back() {
        let mut rng = Rng(21);
        let (mut worst64, mut worst32) = (0.0f64, 0.0f64);
        for _ in 0..200_000 {
            let w = c64(rng.finite_f64(300), rng.finite_f64(300));
            let r = sqrt_f64(w);
            assert!(r.re >= 0.0);
            assert_eq!(r.im.is_sign_negative(), w.im.is_sign_negative());
            let s = mul_f64(r, r);
            let size = w.re.abs().max(w.im.abs());
            worst64 = worst64.max((s.re - w.re).abs().max((s.im - w.im).abs()) / size);

            let w = c32(rng.finite_f64(60) as f32, rng.finite_f64(60) as f32);
            let r = sqrt_f32(w);
            assert!(r.re >= 0.0);
            assert_eq!(r.im.is_sign_negative(), w.im.is_sign_negative());
            let (re, im) = (r.re as f64, r.im as f64);
            let (sre, sim) = (re * re - im * im, 2.0 * re * im);
            let size = (w.re.abs().max(w.im.abs())) as f64;
            let err = (sre - w.re as f64).abs().max((sim - w.im as f64).abs()) / size;
            worst32 = worst32.max(err);
        }
        assert!(worst64 < 8.0 * f64::EPSILON, "{worst64}");
        assert!(worst32 < 8.0 * f32::EPSILON as f64, "{worst32}");
    }

    #[test]
    fn square_root_of_infinities_and_nan() {
        let inf = f64::INFINITY;
        let r = sqrt_f64(c64(inf, 1.0));
        assert_eq!((r.re, r.im), (inf, 0.0));
        let r = sqrt_f64(c64(-inf, -1.0));
        assert_eq!((r.re, r.im), (0.0, -inf));
        let r = sqrt_f64(c64(1.0, inf));
        assert!(r.re == inf && r.im.is_nan());
        let r = sqrt_f64(c64(-1.0, inf));
        assert!(r.re.is_nan() && r.im == inf);
        for w in [c64(f64::NAN, 1.0), c64(1.0, f64::NAN), c64(-1.0, f64::NAN)] {
            let r = sqrt_f64(w);
            assert!(r.re.is_nan() && r.im.is_nan());
        }
        let r = sqrt_f32(c32(f32::INFINITY, 1.0));
        assert_eq!((r.re, r.im), (f32::INFINITY, 0.0));
        let r = sqrt_f32(c32(f32::NAN, 1.0));
        assert!(r.re.is_nan() && r.im.is_nan());
        // -∞ + i·NaN: the sign of the imaginary part does not depend on the NaN's sign bit.
        for nan in [f64::NAN, -f64::NAN] {
            let r = sqrt_f64(c64(-inf, nan));
            assert!(r.re.is_nan() && r.im == inf);
        }
        for nan in [f32::NAN, -f32::NAN] {
            let r = sqrt_f32(c32(f32::NEG_INFINITY, nan));
            assert!(r.re.is_nan() && r.im == f32::INFINITY);
        }
    }

    #[test]
    fn quadratic_closed_forms() {
        let q = |a: (f64, f64), b: (f64, f64), c: (f64, f64)| {
            quad_roots_f64(c64(a.0, a.1), c64(b.0, b.1), c64(c.0, c.1))
        };
        let r = q((1.0, 0.0), (-3.0, 0.0), (2.0, 0.0));
        assert!(roots_are64(r, (1.0, 0.0), (2.0, 0.0)));
        assert_eq!((r.x1.im, r.x2.im), (0.0, 0.0));
        assert!(roots_are64(
            q((1.0, 0.0), (0.0, 0.0), (1.0, 0.0)),
            (0.0, 1.0),
            (0.0, -1.0)
        ));
        assert!(roots_are64(
            q((1.0, 0.0), (-1.0, -1.0), (0.0, 1.0)),
            (1.0, 0.0),
            (0.0, 1.0)
        ));
        let r = q((1.0, 0.0), (2.0, 0.0), (1.0, 0.0));
        assert_eq!((r.count, r.x1, r.x2), (2, c64(-1.0, 0.0), c64(-1.0, 0.0)));
        // b = c = 0: q = 0, both roots 0.
        let r = q((2.0, 0.0), (0.0, 0.0), (0.0, 0.0));
        assert_eq!((r.count, r.x1, r.x2), (2, c64(0.0, 0.0), c64(0.0, 0.0)));

        let q = |a: (f32, f32), b: (f32, f32), c: (f32, f32)| {
            quad_roots_f32(c32(a.0, a.1), c32(b.0, b.1), c32(c.0, c.1))
        };
        assert!(roots_are32(
            q((1.0, 0.0), (-3.0, 0.0), (2.0, 0.0)),
            (1.0, 0.0),
            (2.0, 0.0)
        ));
        assert!(roots_are32(
            q((1.0, 0.0), (0.0, 0.0), (1.0, 0.0)),
            (0.0, 1.0),
            (0.0, -1.0)
        ));
        assert!(roots_are32(
            q((1.0, 0.0), (-1.0, -1.0), (0.0, 1.0)),
            (1.0, 0.0),
            (0.0, 1.0)
        ));
        let r = q((1.0, 0.0), (2.0, 0.0), (1.0, 0.0));
        assert_eq!((r.count, r.x1, r.x2), (2, c32(-1.0, 0.0), c32(-1.0, 0.0)));
    }

    #[test]
    fn quadratic_without_cancellation() {
        // x² - 1e8·x + 1: the small root is 1/(1e8 - 1e-8) to well within an ulp.
        let r = quad_roots_f64(c64(1.0, 0.0), c64(-1e8, 0.0), c64(1.0, 0.0));
        let small = 1.0 / (1e8 - 1e-8);
        let got = if r.x1.re.abs() < r.x2.re.abs() {
            r.x1
        } else {
            r.x2
        };
        assert!(
            (got.re - small).abs() <= 2.0 * f64::EPSILON * small,
            "{}",
            got.re
        );
        // The naive formula (-b - √(b² - 4ac))/2a loses most digits here.
        let naive = (1e8 - (1e16f64 - 4.0).sqrt()) / 2.0;
        assert!((naive - small).abs() > 1e-3 * small);

        let r = quad_roots_f32(c32(1.0, 0.0), c32(-1e8, 0.0), c32(1.0, 0.0));
        let small = 1.0 / (1e8f64 - 1e-8);
        let got = if r.x1.re.abs() < r.x2.re.abs() {
            r.x1
        } else {
            r.x2
        };
        assert!((got.re as f64 - small).abs() <= 2.0 * f32::EPSILON as f64 * small);
    }

    #[test]
    fn quadratic_counts() {
        let z = c64(0.0, 0.0);
        let r = quad_roots_f64(z, c64(2.0, 0.0), c64(-4.0, 2.0));
        assert_eq!((r.count, r.x1, r.x2), (1, c64(2.0, -1.0), z));
        let r = quad_roots_f64(c64(-0.0, 0.0), z, c64(1.0, 0.0));
        assert_eq!((r.count, r.x1, r.x2), (0, z, z));
        let z = c32(0.0, 0.0);
        let r = quad_roots_f32(z, c32(2.0, 0.0), c32(-4.0, 2.0));
        assert_eq!((r.count, r.x1, r.x2), (1, c32(2.0, -1.0), z));
        let r = quad_roots_f32(z, z, c32(1.0, 0.0));
        assert_eq!((r.count, r.x1, r.x2), (0, z, z));
    }

    /// Real coefficients.
    fn real_roots_f64(a: f64, b: f64, c: f64) -> QuadRootsF64 {
        quad_roots_f64(c64(a, 0.0), c64(b, 0.0), c64(c, 0.0))
    }

    /// The roots of a conjugate pair come in the order that the plain formula `b*b - 4*(a*c)`
    /// gives, for every sign of the coefficients and of their zero imaginary parts.
    #[test]
    fn order_of_conjugate_pairs() {
        fn plain(a: ComplexF64, b: ComplexF64, c: ComplexF64) -> (ComplexF64, ComplexF64) {
            let d = sub_f64(mul_f64(b, b), scale_f64(mul_f64(a, c), 4.0));
            let r = sqrt_f64(d);
            let s = b.re * r.re + b.im * r.im;
            let t = if s >= 0.0 {
                add_f64(b, r)
            } else {
                sub_f64(b, r)
            };
            let q = scale_f64(t, -0.5);
            (div_f64(q, a), div_f64(c, q))
        }
        let mut pairs = 0;
        for a in [0.7, 1.0, 3.3, 1e3] {
            for c in [0.4, 1.0, 7.1, 2e-3] {
                for p in [0.0, 0.1, 0.5, 0.9] {
                    let b = p * libm::sqrt(4.0 * a * c);
                    for signs in 0..32 {
                        let sign = |bit: i32| if signs >> bit & 1 == 0 { 1.0 } else { -1.0 };
                        let a = ComplexF64::new(sign(0) * a, sign(1) * 0.0);
                        let b = ComplexF64::new(sign(2) * b, sign(3) * 0.0);
                        let c = ComplexF64::new(sign(0) * c, sign(4) * 0.0);
                        let (y1, y2) = plain(a, b, c);
                        let r = quad_roots_f64(a, b, c);
                        assert!(y1.im != 0.0 && y1.im * y2.im < 0.0);
                        assert!(
                            r.x1.im * y1.im > 0.0 && r.x2.im * y2.im > 0.0,
                            "{a:?} {b:?} {c:?}"
                        );
                        let r = quad_roots_f32(narrow(a), narrow(b), narrow(c));
                        assert!(r.x1.im as f64 * y1.im > 0.0 && r.x2.im as f64 * y2.im > 0.0);
                        pairs += 1;
                    }
                }
            }
        }
        assert_eq!(pairs, 2048);
    }

    /// W. Kahan's example, *On the Cost of Floating-Point Computation Without Extra-Precise
    /// Arithmetic*, 2004: the roots are 1.000000028975958… and 1. And the same shape in `f32`.
    #[test]
    fn nearly_equal_roots() {
        let r = real_roots_f64(94906265.625, -2.0 * 94906267.0, 94906268.375);
        assert!(roots_are64(r, (1.000000028975958, 0.0), (1.0, 0.0)));

        let (a, b, c) = (4097.3f32, -8199.0f32, 4101.7f32);
        let (x, y, z) = (a as f64, b as f64, c as f64);
        let d = libm::sqrt(y * y - 4.0 * x * z);
        let r = quad_roots_f32(c32(a, 0.0), c32(b, 0.0), c32(c, 0.0));
        let near = |p: ComplexF32, x: f64| (p.re as f64 - x).abs() <= f32::EPSILON as f64;
        assert!(near(r.x1, (d - y) / (2.0 * x)) && near(r.x2, (-d - y) / (2.0 * x)));
    }

    /// Whole-number roots `m`, `m + 1` times a whole number `a`, with exact coefficients of at
    /// most 53 bits: both roots within `4·ε`.
    #[test]
    fn neighboring_whole_roots() {
        let mut rng = Rng(63);
        for _ in 0..50_000 {
            let m = (rng.next() >> 42) as f64 + 1.0;
            let a = (rng.next() >> 56) as f64 + 1.0;
            let r = real_roots_f64(a, -a * (2.0 * m + 1.0), a * (m * (m + 1.0)));
            assert!(roots_are64(r, (m, 0.0), (m + 1.0, 0.0)), "{a} {m}");
        }
    }

    /// Scaling the coefficients, or the unknown, far outside the range where `b²` and `4ac` are
    /// finite and nonzero.
    #[test]
    fn very_large_and_small_coefficients() {
        for s in [1e200, 1e-200, 1e300, 1e-290] {
            let r = real_roots_f64(s, 0.0, s);
            assert!(roots_are64(r, (0.0, 1.0), (0.0, -1.0)));
            let r = real_roots_f64(s, -3.0 * s, 2.0 * s);
            assert!(roots_are64(r, (1.0, 0.0), (2.0, 0.0)));
        }
        // x² - 3e150·x + 2e300 and 1e300·x² - 3e150·x + 2.
        let r = real_roots_f64(1.0, -3e150, 2e300);
        assert!(roots_are64(r, (1e150, 0.0), (2e150, 0.0)));
        let r = real_roots_f64(1e300, -3e150, 2.0);
        assert!(roots_are64(r, (1e-150, 0.0), (2e-150, 0.0)));
        for s in [1e30f32, 1e-30] {
            let r = quad_roots_f32(c32(s, 0.0), c32(-3.0 * s, 0.0), c32(2.0 * s, 0.0));
            assert!(roots_are32(r, (1.0, 0.0), (2.0, 0.0)));
        }
    }

    /// `|a·x² + b·x + c| / (|a||x|² + |b||x| + |c|)`, in f64 (exact enough for f32 roots).
    fn residual(a: (f64, f64), b: (f64, f64), c: (f64, f64), x: (f64, f64)) -> f64 {
        let m = |p: (f64, f64), q: (f64, f64)| (p.0 * q.0 - p.1 * q.1, p.0 * q.1 + p.1 * q.0);
        let n = |p: (f64, f64)| p.0.hypot(p.1);
        let x2 = m(x, x);
        let (t1, t2) = (m(a, x2), m(b, x));
        let v = (t1.0 + t2.0 + c.0, t1.1 + t2.1 + c.1);
        n(v) / (n(a) * n(x2) + n(b) * n(x) + n(c))
    }

    #[test]
    fn quadratic_residuals_and_products() {
        let mut rng = Rng(77);
        let (mut res64, mut prod64, mut res32, mut prod32) = (0.0f64, 0.0f64, 0.0f64, 0.0f64);
        for _ in 0..100_000 {
            let [ar, ai, br, bi, cr, ci] = [0; 6].map(|_| rng.finite_f64(30));
            let r = quad_roots_f64(c64(ar, ai), c64(br, bi), c64(cr, ci));
            assert_eq!(r.count, 2);
            for x in [r.x1, r.x2] {
                let e = residual((ar, ai), (br, bi), (cr, ci), (x.re, x.im));
                res64 = res64.max(e / f64::EPSILON);
            }
            let p = mul_f64(r.x1, r.x2);
            let ca = div_f64(c64(cr, ci), c64(ar, ai));
            let e = (p.re - ca.re).hypot(p.im - ca.im) / ca.re.hypot(ca.im);
            prod64 = prod64.max(e / f64::EPSILON);

            let [ar, ai, br, bi, cr, ci] = [0; 6].map(|_| rng.finite_f64(10) as f32);
            let r = quad_roots_f32(c32(ar, ai), c32(br, bi), c32(cr, ci));
            let f = |v: f32| v as f64;
            for x in [r.x1, r.x2] {
                let e = residual(
                    (f(ar), f(ai)),
                    (f(br), f(bi)),
                    (f(cr), f(ci)),
                    (f(x.re), f(x.im)),
                );
                res32 = res32.max(e / f32::EPSILON as f64);
            }
            let (pr, pi) = (
                f(r.x1.re) * f(r.x2.re) - f(r.x1.im) * f(r.x2.im),
                f(r.x1.re) * f(r.x2.im) + f(r.x1.im) * f(r.x2.re),
            );
            let den = f(ar) * f(ar) + f(ai) * f(ai);
            let car = (f(cr) * f(ar) + f(ci) * f(ai)) / den;
            let cai = (f(ci) * f(ar) - f(cr) * f(ai)) / den;
            let e = (pr - car).hypot(pi - cai) / car.hypot(cai);
            prod32 = prod32.max(e / f32::EPSILON as f64);
        }
        assert!(res64 < 8.0, "{res64}");
        assert!(prod64 < 8.0, "{prod64}");
        assert!(res32 < 8.0, "{res32}");
        assert!(prod32 < 8.0, "{prod32}");
    }

    #[test]
    fn well_separated_roots_are_accurate() {
        // Roots m + in with whole-number parts, so b = -(x1 + x2) and c = x1·x2 are exact.
        let mut rng = Rng(31);
        let (mut worst64, mut worst32) = (0.0f64, 0.0f64);
        let mut tried = 0;
        while tried < 50_000 {
            let [m1, n1, m2, n2] = [0; 4].map(|_| rng.int(20) as f64);
            let (s1, s2) = (m1.hypot(n1), m2.hypot(n2));
            let sep = (m1 - m2).hypot(n1 - n2);
            if s1 == 0.0 || s2 == 0.0 || sep < (s1 + s2) / 4.0 {
                continue;
            }
            tried += 1;
            let b = c64(-(m1 + m2), -(n1 + n2));
            let c = c64(m1 * m2 - n1 * n2, m1 * n2 + n1 * m2);
            let r = quad_roots_f64(c64(1.0, 0.0), b, c);
            let err = |x: ComplexF64, m: f64, n: f64| (x.re - m).hypot(x.im - n) / m.hypot(n);
            let e = (err(r.x1, m1, n1).max(err(r.x2, m2, n2)))
                .min(err(r.x1, m2, n2).max(err(r.x2, m1, n1)));
            worst64 = worst64.max(e / f64::EPSILON);

            let [m1, n1, m2, n2] = [m1, n1, m2, n2].map(|v| (v / 1024.0).trunc() as f32);
            let (s1, s2) = (m1.hypot(n1), m2.hypot(n2));
            if s1 == 0.0 || s2 == 0.0 || (m1 - m2).hypot(n1 - n2) < (s1 + s2) / 4.0 {
                continue;
            }
            let b = c32(-(m1 + m2), -(n1 + n2));
            let c = c32(m1 * m2 - n1 * n2, m1 * n2 + n1 * m2);
            let r = quad_roots_f32(c32(1.0, 0.0), b, c);
            let err = |x: ComplexF32, m: f32, n: f32| {
                ((x.re - m) as f64).hypot((x.im - n) as f64) / (m as f64).hypot(n as f64)
            };
            let e = (err(r.x1, m1, n1).max(err(r.x2, m2, n2)))
                .min(err(r.x1, m2, n2).max(err(r.x2, m1, n1)));
            worst32 = worst32.max(e / f32::EPSILON as f64);
        }
        assert!(worst64 < 8.0, "{worst64}");
        assert!(worst32 < 8.0, "{worst32}");
    }

    #[test]
    fn real_coefficients_give_real_roots() {
        let mut rng = Rng(55);
        let mut checked = 0;
        while checked < 100_000 {
            let [a, b, c] = [0; 3].map(|_| rng.finite_f64(40));
            if b * b < 4.0 * a * c {
                continue;
            }
            checked += 1;
            let r = quad_roots_f64(c64(a, 0.0), c64(b, 0.0), c64(c, 0.0));
            assert!(
                r.count == 2 && r.x1.im == 0.0 && r.x2.im == 0.0,
                "{a} {b} {c}"
            );
            let [a, b, c] = [a, b, c].map(|v| v as f32);
            if b * b >= 4.0 * a * c {
                let r = quad_roots_f32(c32(a, 0.0), c32(b, 0.0), c32(c, 0.0));
                assert!(
                    r.count == 2 && r.x1.im == 0.0 && r.x2.im == 0.0,
                    "{a} {b} {c}"
                );
            }
        }
    }

    #[test]
    fn roots_never_panic_on_special_values() {
        let special = [
            0.0,
            -0.0,
            1.0,
            -3.0,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
            f64::MAX,
            pow2_f64(-1074),
        ];
        for &p in &special {
            for &q in &special {
                let w = c64(p, q);
                let _ = sqrt_f64(w);
                let _ = sqrt_f32(c32(p as f32, q as f32));
                for &s in &special {
                    let _ = quad_roots_f64(w, c64(q, s), c64(s, p));
                    let _ = quad_roots_f32(
                        c32(p as f32, q as f32),
                        c32(q as f32, s as f32),
                        c32(s as f32, p as f32),
                    );
                }
            }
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
