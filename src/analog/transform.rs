//! Frequency transformations of a normalized analog low-pass prototype into a low-pass,
//! high-pass or band-pass at a chosen frequency, and the prototype's sections from its poles.
//! See [`lp_to_lp_f64`].

use super::{SectionF32, SectionF64};
use crate::complex::{self, ComplexF32, ComplexF64};

/// The low-pass section at `w0`, in `f64`: `(n2, n1 * w0, n0 * w0 * w0)` over
/// `(d2, d1 * w0, d0 * w0 * w0)`.
fn lp_section_f64(s: &SectionF64, w0: f64) -> SectionF64 {
    SectionF64 {
        n2: s.n2,
        n1: s.n1 * w0,
        n0: s.n0 * w0 * w0,
        d2: s.d2,
        d1: s.d1 * w0,
        d0: s.d0 * w0 * w0,
    }
}

/// The high-pass section at `w0`, in `f64`: `(0, n0, n1 * w0) / (0, d0, d1 * w0)` for a
/// first-order section (`n2 == 0 && d2 == 0`), otherwise
/// `(n0, n1 * w0, n2 * w0 * w0) / (d0, d1 * w0, d2 * w0 * w0)`.
fn hp_section_f64(s: &SectionF64, w0: f64) -> SectionF64 {
    if s.n2 == 0.0 && s.d2 == 0.0 {
        SectionF64 {
            n2: 0.0,
            n1: s.n0,
            n0: s.n1 * w0,
            d2: 0.0,
            d1: s.d0,
            d0: s.d1 * w0,
        }
    } else {
        SectionF64 {
            n2: s.n0,
            n1: s.n1 * w0,
            n0: s.n2 * w0 * w0,
            d2: s.d0,
            d1: s.d1 * w0,
            d0: s.d2 * w0 * w0,
        }
    }
}

/// The band-pass section of a first-order section, in `f64`, with `b = w0 / q`:
/// `(n1, n0 * b, n1 * w0 * w0) / (d1, d0 * b, d1 * w0 * w0)`.
fn bp_first_f64(s: &SectionF64, w0: f64, b: f64) -> SectionF64 {
    SectionF64 {
        n2: s.n1,
        n1: s.n0 * b,
        n0: s.n1 * w0 * w0,
        d2: s.d1,
        d1: s.d0 * b,
        d0: s.d1 * w0 * w0,
    }
}

/// The two quadratics `s² + e1·s + e0` and `s² + f1·s + f0` that a band-pass transform makes of
/// the roots of one quadratic of the prototype.
struct FactorsF64 {
    e1: f64,
    e0: f64,
    f1: f64,
    f0: f64,
}

/// The factors of `c2·x² + c1·x + c0` at `x = (s² + w2)/(b·s)`, divided by `c2`, in `f64`.
fn bp_factors_f64(c2: f64, c1: f64, c0: f64, b: f64, w2: f64) -> FactorsF64 {
    let roots = complex::quad_roots_f64(
        ComplexF64 { re: c2, im: 0.0 },
        ComplexF64 { re: c1, im: 0.0 },
        ComplexF64 { re: c0, im: 0.0 },
    );
    let r1 = roots.x1;
    if r1.im == 0.0 {
        FactorsF64 {
            e1: -(r1.re * b),
            e0: w2,
            f1: -(roots.x2.re * b),
            f0: w2,
        }
    } else {
        let rho = complex::quad_roots_f64(
            ComplexF64 { re: 1.0, im: 0.0 },
            complex::neg_f64(complex::scale_f64(r1, b)),
            ComplexF64 { re: w2, im: 0.0 },
        );
        FactorsF64 {
            e1: -2.0 * rho.x1.re,
            e0: complex::norm_sqr_f64(rho.x1),
            f1: -2.0 * rho.x2.re,
            f0: complex::norm_sqr_f64(rho.x2),
        }
    }
}

/// The two band-pass sections of a second-order section, in `f64`, with `b = w0 / q` and
/// `w2 = w0 * w0`.
fn bp_second_f64(s: &SectionF64, b: f64, w2: f64) -> (SectionF64, SectionF64) {
    let den = bp_factors_f64(s.d2, s.d1, s.d0, b, w2);
    if s.n2 != 0.0 {
        let num = bp_factors_f64(s.n2, s.n1, s.n0, b, w2);
        (
            SectionF64 {
                n2: s.n2,
                n1: s.n2 * num.e1,
                n0: s.n2 * num.e0,
                d2: s.d2,
                d1: s.d2 * den.e1,
                d0: s.d2 * den.e0,
            },
            SectionF64 {
                n2: 1.0,
                n1: num.f1,
                n0: num.f0,
                d2: 1.0,
                d1: den.f1,
                d0: den.f0,
            },
        )
    } else if s.n1 != 0.0 {
        (
            SectionF64 {
                n2: s.n1,
                n1: s.n0 * b,
                n0: s.n1 * w2,
                d2: s.d2,
                d1: s.d2 * den.e1,
                d0: s.d2 * den.e0,
            },
            SectionF64 {
                n2: 0.0,
                n1: b,
                n0: 0.0,
                d2: 1.0,
                d1: den.f1,
                d0: den.f0,
            },
        )
    } else {
        (
            SectionF64 {
                n2: 0.0,
                n1: s.n0 * b,
                n0: 0.0,
                d2: s.d2,
                d1: s.d2 * den.e1,
                d0: s.d2 * den.e0,
            },
            SectionF64 {
                n2: 0.0,
                n1: b,
                n0: 0.0,
                d2: 1.0,
                d1: den.f1,
                d0: den.f0,
            },
        )
    }
}

/// Low-pass prototype to low-pass at `w0`, in `f64`: `s → s/w0`. Writes one section per
/// prototype section to the start of `out` and returns `proto.len()`; writes nothing when `out`
/// is shorter than that. Section `i` becomes
/// `(n2, n1 * w0, n0 * w0 * w0) / (d2, d1 * w0, d0 * w0 * w0)`, each product rounded in `f64`
/// from the left (`analog.lp_to_lp_f64_spec`). See the [module documentation](super).
pub fn lp_to_lp_f64(proto: &[SectionF64], w0: f64, out: &mut [SectionF64]) -> usize {
    let n = proto.len();
    if out.len() < n {
        return n;
    }
    let mut i = 0;
    while i < n {
        out[i] = lp_section_f64(&proto[i], w0);
        i += 1;
    }
    n
}

/// Low-pass prototype to high-pass at `w0`, in `f64`: `s → w0/s`. Writes one section per
/// prototype section to the start of `out` and returns `proto.len()`; writes nothing when `out`
/// is shorter than that. A first-order section (`n2 == 0.0 && d2 == 0.0`) becomes
/// `(0, n0, n1 * w0) / (0, d0, d1 * w0)`; any other section
/// `(n0, n1 * w0, n2 * w0 * w0) / (d0, d1 * w0, d2 * w0 * w0)` (`analog.lp_to_hp_f64_spec`).
/// See the [module documentation](super).
pub fn lp_to_hp_f64(proto: &[SectionF64], w0: f64, out: &mut [SectionF64]) -> usize {
    let n = proto.len();
    if out.len() < n {
        return n;
    }
    let mut i = 0;
    while i < n {
        out[i] = hp_section_f64(&proto[i], w0);
        i += 1;
    }
    n
}

/// The number of sections [`lp_to_bp_f64`] writes for `proto`, in `f64`: 1 for each first-order
/// section (`n2 == 0.0 && d2 == 0.0`) and 2 for each other section; `usize::MAX` when
/// `proto.len() > usize::MAX / 2` (`analog.bp_sections_needed_f64_spec`).
pub fn bp_sections_needed_f64(proto: &[SectionF64]) -> usize {
    let n = proto.len();
    if n > usize::MAX / 2 {
        return usize::MAX;
    }
    let mut count = 0;
    let mut i = 0;
    while i < n {
        if proto[i].n2 == 0.0 && proto[i].d2 == 0.0 {
            count += 1;
        } else {
            count += 2;
        }
        i += 1;
    }
    count
}

/// Low-pass prototype to band-pass centered on `w0` with quality factor `q`, in `f64`:
/// `s → (s² + w0²)/(B·s)` with `B = w0/q`. Writes the sections to the start of `out` and returns
/// [`bp_sections_needed_f64`] of `proto`; writes nothing when `out` is shorter than that or
/// `proto.len() > usize::MAX / 2`. A first-order section becomes one section and any other
/// section two, in the order of `proto` (`analog.lp_to_bp_f64_spec`). See the
/// [module documentation](super) for the exact operations.
pub fn lp_to_bp_f64(proto: &[SectionF64], w0: f64, q: f64, out: &mut [SectionF64]) -> usize {
    let needed = bp_sections_needed_f64(proto);
    let n = proto.len();
    if out.len() < needed || n > usize::MAX / 2 {
        return needed;
    }
    let b = w0 / q;
    let w2 = w0 * w0;
    let mut i = 0;
    let mut j = 0;
    while i < n {
        let s = proto[i];
        if s.n2 == 0.0 && s.d2 == 0.0 {
            out[j] = bp_first_f64(&s, w0, b);
            j += 1;
        } else {
            let (x, y) = bp_second_f64(&s, b, w2);
            out[j] = x;
            out[j + 1] = y;
            j += 2;
        }
        i += 1;
    }
    needed
}

/// The section of one prototype pole, in `f64`, before the gain: a pair (`is_pair`) gives
/// `(1, 0, z * z)` with a zero `z` (`has_zero`) or `(0, 0, 1)` without, over
/// `(1, -2.0 * p.re, p.re * p.re + p.im * p.im)`; the real pole gives `(0, 0, 1) / (0, 1, -p.re)`.
fn pole_section_f64(p: ComplexF64, is_pair: bool, has_zero: bool, z: f64) -> SectionF64 {
    if is_pair {
        let d1 = -2.0 * p.re;
        let d0 = p.re * p.re + p.im * p.im;
        if has_zero {
            SectionF64 {
                n2: 1.0,
                n1: 0.0,
                n0: z * z,
                d2: 1.0,
                d1,
                d0,
            }
        } else {
            SectionF64 {
                n2: 0.0,
                n1: 0.0,
                n0: 1.0,
                d2: 1.0,
                d1,
                d0,
            }
        }
    } else {
        SectionF64 {
            n2: 0.0,
            n1: 0.0,
            n0: 1.0,
            d2: 0.0,
            d1: 1.0,
            d0: -p.re,
        }
    }
}

/// A low-pass prototype's sections from its poles, in `f64`: one section per entry of `poles`,
/// written to the start of `out`; returns `poles.len()` and writes nothing when `out` is shorter
/// than that. Each entry of `poles` is one pole of a conjugate pair, except the last when
/// `real_pole_last` is true, which is the real pole of an odd order (only its real part is used).
/// `zeros[i]`, when present, puts zeros at `±j·zeros[i]` in pair `i`'s section; `zeros` may be
/// shorter than the number of pairs, or empty, and entries beyond them are not used. `gain`
/// multiplies the first section's numerator (`analog.sections_from_poles_f64_spec`). See the
/// [module documentation](super) for the exact operations.
pub fn sections_from_poles_f64(
    poles: &[ComplexF64],
    zeros: &[f64],
    gain: f64,
    real_pole_last: bool,
    out: &mut [SectionF64],
) -> usize {
    let n = poles.len();
    if out.len() < n {
        return n;
    }
    let pairs = if real_pole_last && n > 0 { n - 1 } else { n };
    let mut i = 0;
    while i < n {
        let has_zero = i < zeros.len();
        let z = if has_zero { zeros[i] } else { 0.0 };
        let s = pole_section_f64(poles[i], i < pairs, has_zero, z);
        out[i] = if i == 0 {
            SectionF64 {
                n2: s.n2 * gain,
                n1: s.n1 * gain,
                n0: s.n0 * gain,
                d2: s.d2,
                d1: s.d1,
                d0: s.d0,
            }
        } else {
            s
        };
        i += 1;
    }
    n
}

/// The low-pass section at `w0`, in `f32`: the same as [`lp_section_f64`].
fn lp_section_f32(s: &SectionF32, w0: f32) -> SectionF32 {
    SectionF32 {
        n2: s.n2,
        n1: s.n1 * w0,
        n0: s.n0 * w0 * w0,
        d2: s.d2,
        d1: s.d1 * w0,
        d0: s.d0 * w0 * w0,
    }
}

/// The high-pass section at `w0`, in `f32`: the same as [`hp_section_f64`].
fn hp_section_f32(s: &SectionF32, w0: f32) -> SectionF32 {
    if s.n2 == 0.0 && s.d2 == 0.0 {
        SectionF32 {
            n2: 0.0,
            n1: s.n0,
            n0: s.n1 * w0,
            d2: 0.0,
            d1: s.d0,
            d0: s.d1 * w0,
        }
    } else {
        SectionF32 {
            n2: s.n0,
            n1: s.n1 * w0,
            n0: s.n2 * w0 * w0,
            d2: s.d0,
            d1: s.d1 * w0,
            d0: s.d2 * w0 * w0,
        }
    }
}

/// The band-pass section of a first-order section, in `f32`: the same as [`bp_first_f64`].
fn bp_first_f32(s: &SectionF32, w0: f32, b: f32) -> SectionF32 {
    SectionF32 {
        n2: s.n1,
        n1: s.n0 * b,
        n0: s.n1 * w0 * w0,
        d2: s.d1,
        d1: s.d0 * b,
        d0: s.d1 * w0 * w0,
    }
}

/// The two quadratics of [`FactorsF64`], in `f32`.
struct FactorsF32 {
    e1: f32,
    e0: f32,
    f1: f32,
    f0: f32,
}

/// The factors of `c2·x² + c1·x + c0`, in `f32`: the same as [`bp_factors_f64`].
fn bp_factors_f32(c2: f32, c1: f32, c0: f32, b: f32, w2: f32) -> FactorsF32 {
    let roots = complex::quad_roots_f32(
        ComplexF32 { re: c2, im: 0.0 },
        ComplexF32 { re: c1, im: 0.0 },
        ComplexF32 { re: c0, im: 0.0 },
    );
    let r1 = roots.x1;
    if r1.im == 0.0 {
        FactorsF32 {
            e1: -(r1.re * b),
            e0: w2,
            f1: -(roots.x2.re * b),
            f0: w2,
        }
    } else {
        let rho = complex::quad_roots_f32(
            ComplexF32 { re: 1.0, im: 0.0 },
            complex::neg_f32(complex::scale_f32(r1, b)),
            ComplexF32 { re: w2, im: 0.0 },
        );
        FactorsF32 {
            e1: -2.0 * rho.x1.re,
            e0: complex::norm_sqr_f32(rho.x1),
            f1: -2.0 * rho.x2.re,
            f0: complex::norm_sqr_f32(rho.x2),
        }
    }
}

/// The two band-pass sections of a second-order section, in `f32`: the same as
/// [`bp_second_f64`].
fn bp_second_f32(s: &SectionF32, b: f32, w2: f32) -> (SectionF32, SectionF32) {
    let den = bp_factors_f32(s.d2, s.d1, s.d0, b, w2);
    if s.n2 != 0.0 {
        let num = bp_factors_f32(s.n2, s.n1, s.n0, b, w2);
        (
            SectionF32 {
                n2: s.n2,
                n1: s.n2 * num.e1,
                n0: s.n2 * num.e0,
                d2: s.d2,
                d1: s.d2 * den.e1,
                d0: s.d2 * den.e0,
            },
            SectionF32 {
                n2: 1.0,
                n1: num.f1,
                n0: num.f0,
                d2: 1.0,
                d1: den.f1,
                d0: den.f0,
            },
        )
    } else if s.n1 != 0.0 {
        (
            SectionF32 {
                n2: s.n1,
                n1: s.n0 * b,
                n0: s.n1 * w2,
                d2: s.d2,
                d1: s.d2 * den.e1,
                d0: s.d2 * den.e0,
            },
            SectionF32 {
                n2: 0.0,
                n1: b,
                n0: 0.0,
                d2: 1.0,
                d1: den.f1,
                d0: den.f0,
            },
        )
    } else {
        (
            SectionF32 {
                n2: 0.0,
                n1: s.n0 * b,
                n0: 0.0,
                d2: s.d2,
                d1: s.d2 * den.e1,
                d0: s.d2 * den.e0,
            },
            SectionF32 {
                n2: 0.0,
                n1: b,
                n0: 0.0,
                d2: 1.0,
                d1: den.f1,
                d0: den.f0,
            },
        )
    }
}

/// Low-pass prototype to low-pass at `w0`, in `f32`: the same as [`lp_to_lp_f64`].
pub fn lp_to_lp_f32(proto: &[SectionF32], w0: f32, out: &mut [SectionF32]) -> usize {
    let n = proto.len();
    if out.len() < n {
        return n;
    }
    let mut i = 0;
    while i < n {
        out[i] = lp_section_f32(&proto[i], w0);
        i += 1;
    }
    n
}

/// Low-pass prototype to high-pass at `w0`, in `f32`: the same as [`lp_to_hp_f64`].
pub fn lp_to_hp_f32(proto: &[SectionF32], w0: f32, out: &mut [SectionF32]) -> usize {
    let n = proto.len();
    if out.len() < n {
        return n;
    }
    let mut i = 0;
    while i < n {
        out[i] = hp_section_f32(&proto[i], w0);
        i += 1;
    }
    n
}

/// The number of sections [`lp_to_bp_f32`] writes for `proto`: the same as
/// [`bp_sections_needed_f64`].
pub fn bp_sections_needed_f32(proto: &[SectionF32]) -> usize {
    let n = proto.len();
    if n > usize::MAX / 2 {
        return usize::MAX;
    }
    let mut count = 0;
    let mut i = 0;
    while i < n {
        if proto[i].n2 == 0.0 && proto[i].d2 == 0.0 {
            count += 1;
        } else {
            count += 2;
        }
        i += 1;
    }
    count
}

/// Low-pass prototype to band-pass, in `f32`: the same as [`lp_to_bp_f64`], with
/// `complex::quad_roots_f32`.
pub fn lp_to_bp_f32(proto: &[SectionF32], w0: f32, q: f32, out: &mut [SectionF32]) -> usize {
    let needed = bp_sections_needed_f32(proto);
    let n = proto.len();
    if out.len() < needed || n > usize::MAX / 2 {
        return needed;
    }
    let b = w0 / q;
    let w2 = w0 * w0;
    let mut i = 0;
    let mut j = 0;
    while i < n {
        let s = proto[i];
        if s.n2 == 0.0 && s.d2 == 0.0 {
            out[j] = bp_first_f32(&s, w0, b);
            j += 1;
        } else {
            let (x, y) = bp_second_f32(&s, b, w2);
            out[j] = x;
            out[j + 1] = y;
            j += 2;
        }
        i += 1;
    }
    needed
}

/// The section of one prototype pole, in `f32`: the same as [`pole_section_f64`].
fn pole_section_f32(p: ComplexF32, is_pair: bool, has_zero: bool, z: f32) -> SectionF32 {
    if is_pair {
        let d1 = -2.0 * p.re;
        let d0 = p.re * p.re + p.im * p.im;
        if has_zero {
            SectionF32 {
                n2: 1.0,
                n1: 0.0,
                n0: z * z,
                d2: 1.0,
                d1,
                d0,
            }
        } else {
            SectionF32 {
                n2: 0.0,
                n1: 0.0,
                n0: 1.0,
                d2: 1.0,
                d1,
                d0,
            }
        }
    } else {
        SectionF32 {
            n2: 0.0,
            n1: 0.0,
            n0: 1.0,
            d2: 0.0,
            d1: 1.0,
            d0: -p.re,
        }
    }
}

/// A low-pass prototype's sections from its poles, in `f32`: the same as
/// [`sections_from_poles_f64`].
pub fn sections_from_poles_f32(
    poles: &[ComplexF32],
    zeros: &[f32],
    gain: f32,
    real_pole_last: bool,
    out: &mut [SectionF32],
) -> usize {
    let n = poles.len();
    if out.len() < n {
        return n;
    }
    let pairs = if real_pole_last && n > 0 { n - 1 } else { n };
    let mut i = 0;
    while i < n {
        let has_zero = i < zeros.len();
        let z = if has_zero { zeros[i] } else { 0.0 };
        let s = pole_section_f32(poles[i], i < pairs, has_zero, z);
        out[i] = if i == 0 {
            SectionF32 {
                n2: s.n2 * gain,
                n1: s.n1 * gain,
                n0: s.n0 * gain,
                d2: s.d2,
                d1: s.d1,
                d0: s.d0,
            }
        } else {
            s
        };
        i += 1;
    }
    n
}

#[cfg(test)]
mod tests {
    use super::super::{cascade_power_f32, cascade_power_f64, power_f64, response_f64};
    use super::*;

    const SQRT2: f64 = core::f64::consts::SQRT_2;

    fn sec(n: [f64; 3], d: [f64; 3]) -> SectionF64 {
        SectionF64 {
            n2: n[0],
            n1: n[1],
            n0: n[2],
            d2: d[0],
            d1: d[1],
            d0: d[2],
        }
    }

    fn to32(s: &SectionF64) -> SectionF32 {
        SectionF32 {
            n2: s.n2 as f32,
            n1: s.n1 as f32,
            n0: s.n0 as f32,
            d2: s.d2 as f32,
            d1: s.d1 as f32,
            d0: s.d0 as f32,
        }
    }

    /// The test prototypes: second-order Butterworth, first-order, a real-pole second-order
    /// section, a type II style section with zeros at ±2j, a section with one finite zero and a
    /// high-pass style section with a double zero at 0.
    fn prototypes() -> [SectionF64; 6] {
        [
            sec([0.0, 0.0, 1.0], [1.0, SQRT2, 1.0]),
            sec([0.0, 0.0, 1.0], [0.0, 1.0, 1.0]),
            sec([0.0, 0.0, 1.0], [1.0, 3.0, 2.0]),
            sec([0.25, 0.0, 1.0], [1.0, 0.7, 1.3]),
            sec([0.0, 0.5, 2.0], [1.0, 0.4, 0.9]),
            sec([1.0, 0.0, 0.0], [1.0, 1.1, 0.6]),
        ]
    }

    /// `|x - y| / |y|`.
    fn rel(x: f64, y: f64) -> f64 {
        (x - y).abs() / y.abs()
    }

    /// The larger of `worst` and `r`, with a NaN `r` counted as a failure (`f64::max` skips NaN).
    fn worse(worst: f64, r: f64) -> f64 {
        if r.is_nan() {
            f64::INFINITY
        } else {
            worst.max(r)
        }
    }

    /// Frequencies from `lo` to `hi`, 2% apart.
    fn sweep(lo: f64, hi: f64) -> impl Iterator<Item = f64> {
        let mut w = lo;
        core::iter::from_fn(move || {
            let x = w;
            w *= 1.02;
            if x <= hi {
                Some(x)
            } else {
                None
            }
        })
    }

    #[test]
    fn low_pass_follows_the_prototype() {
        let protos = prototypes();
        let mut worst = 0.0f64;
        for w0 in [0.37, 1.0, 3.0, 6283.0] {
            let mut out = [SectionF64::default(); 6];
            assert_eq!(lp_to_lp_f64(&protos, w0, &mut out), 6);
            for (p, o) in protos.iter().zip(out.iter()) {
                for w in sweep(w0 / 1000.0, w0 * 1000.0) {
                    let want = power_f64(p, w / w0);
                    worst = worse(worst, rel(power_f64(o, w), want));
                }
            }
        }
        assert!(worst < 1e-13, "{worst}");
    }

    #[test]
    fn high_pass_follows_the_prototype() {
        let protos = prototypes();
        let mut worst = 0.0f64;
        for w0 in [0.37, 1.0, 3.0, 6283.0] {
            let mut out = [SectionF64::default(); 6];
            assert_eq!(lp_to_hp_f64(&protos, w0, &mut out), 6);
            // A first-order section stays first-order.
            assert_eq!((out[1].n2, out[1].d2), (0.0, 0.0));
            for w in sweep(w0 / 1000.0, w0 * 1000.0) {
                let x = w0 / w;
                // Closed forms: Butterworth 1/(1 + x⁴), first-order 1/(1 + x²).
                worst = worse(
                    worst,
                    rel(power_f64(&out[0], w), 1.0 / (1.0 + x * x * x * x)),
                );
                worst = worse(worst, rel(power_f64(&out[1], w), 1.0 / (1.0 + x * x)));
                for (p, o) in protos.iter().zip(out.iter()).skip(2) {
                    worst = worse(worst, rel(power_f64(o, w), power_f64(p, x)));
                }
            }
        }
        assert!(worst < 1e-13, "{worst}");
    }

    /// `|H(jω)|²` of the Butterworth prototype's band-pass, in closed form, and the worst
    /// relative distance of every prototype's band-pass from `|H_in(j·Q(ω/ω₀ - ω₀/ω))|²`.
    fn band_pass_worst(w0: f64, q: f64) -> f64 {
        let protos = prototypes();
        let mut worst = 0.0f64;
        for p in &protos {
            let mut out = [SectionF64::default(); 2];
            let m = lp_to_bp_f64(core::slice::from_ref(p), w0, q, &mut out);
            assert_eq!(m, bp_sections_needed_f64(core::slice::from_ref(p)));
            for w in sweep(w0 / 100.0, w0 * 100.0) {
                let x = q * (w / w0 - w0 / w);
                worst = worse(worst, rel(cascade_power_f64(&out[..m], w), power_f64(p, x)));
            }
        }
        worst
    }

    #[test]
    fn band_pass_follows_the_prototype() {
        for w0 in [0.37, 1.0, 3.0, 6283.0] {
            for q in [0.3, 0.75, 1.0, 4.0, 20.0] {
                let worst = band_pass_worst(w0, q);
                assert!(worst < 1e-12, "{w0} {q}: {worst}");
            }
        }
    }

    #[test]
    fn band_pass_center_and_band_edges() {
        let proto = [sec([0.0, 0.0, 1.0], [1.0, SQRT2, 1.0])];
        for (w0, q) in [(1.0, 1.0), (3.0, 0.5), (6283.0, 10.0)] {
            let mut out = [SectionF64::default(); 2];
            assert_eq!(lp_to_bp_f64(&proto, w0, q, &mut out), 2);
            // The gain at ω₀ is the prototype's gain at DC.
            let g0 = cascade_power_f64(&proto, 0.0);
            assert!(rel(cascade_power_f64(&out, w0), g0) < 1e-14);
            // ω₁ < ω₀ < ω₂ where the gain is the prototype's gain at 1 rad/s.
            let g1 = cascade_power_f64(&proto, 1.0);
            let edge = |mut lo: f64, mut hi: f64, rising: bool| {
                for _ in 0..200 {
                    let mid = 0.5 * (lo + hi);
                    let above = cascade_power_f64(&out, mid) > g1;
                    if above == rising {
                        hi = mid;
                    } else {
                        lo = mid;
                    }
                }
                0.5 * (lo + hi)
            };
            let w1 = edge(w0 / 1e3, w0, true);
            let w2 = edge(w0, w0 * 1e3, false);
            assert!(rel(w2 - w1, w0 / q) < 1e-12, "{w0} {q}");
            assert!(rel(w1 * w2, w0 * w0) < 1e-12, "{w0} {q}");
        }
    }

    #[test]
    fn band_pass_poles_of_the_butterworth_prototype() {
        let proto = [sec([0.0, 0.0, 1.0], [1.0, SQRT2, 1.0])];
        for (w0, q) in [(1.0, 1.0), (3.0, 0.5), (6283.0, 10.0)] {
            let b = w0 / q;
            let mut out = [SectionF64::default(); 2];
            assert_eq!(lp_to_bp_f64(&proto, w0, q, &mut out), 2);
            // The roots of the two denominators.
            let mut got = [ComplexF64::default(); 4];
            for (k, s) in out.iter().enumerate() {
                let r = complex::quad_roots_f64(
                    ComplexF64::new(s.d2, 0.0),
                    ComplexF64::new(s.d1, 0.0),
                    ComplexF64::new(s.d0, 0.0),
                );
                got[2 * k] = r.x1;
                got[2 * k + 1] = r.x2;
            }
            // Each prototype pole p maps to p·B/2 ± √((p·B/2)² - ω₀²).
            for im in [1.0, -1.0] {
                let p = ComplexF64::new(-1.0 / SQRT2, im / SQRT2);
                let h = complex::scale_f64(p, b / 2.0);
                let root = complex::sqrt_f64(complex::sub_f64(
                    complex::mul_f64(h, h),
                    ComplexF64::new(w0 * w0, 0.0),
                ));
                for want in [complex::add_f64(h, root), complex::sub_f64(h, root)] {
                    let dist = got
                        .iter()
                        .map(|g| libm::hypot(g.re - want.re, g.im - want.im))
                        .fold(f64::INFINITY, f64::min);
                    let size = libm::hypot(want.re, want.im);
                    assert!(dist <= 1e-14 * size, "{w0} {q}: {dist}");
                }
            }
        }
    }

    #[test]
    fn band_pass_branches_and_pairing() {
        let w0 = 2.0;
        let q = 1.5;
        let b = w0 / q;
        // Real roots: (0,0,1)/(1,3,2) has prototype poles -1 and -2.
        let mut out = [SectionF64::default(); 2];
        lp_to_bp_f64(&[sec([0.0, 0.0, 1.0], [1.0, 3.0, 2.0])], w0, q, &mut out);
        let r = complex::quad_roots_f64(
            ComplexF64::new(1.0, 0.0),
            ComplexF64::new(3.0, 0.0),
            ComplexF64::new(2.0, 0.0),
        );
        assert_eq!(
            (out[0].d2, out[0].d1, out[0].d0),
            (1.0, -(r.x1.re * b), w0 * w0)
        );
        assert_eq!(
            (out[1].d2, out[1].d1, out[1].d0),
            (1.0, -(r.x2.re * b), w0 * w0)
        );
        // Both zeros at infinity: (0, n0·B, 0) and (0, B, 0).
        assert_eq!((out[0].n2, out[0].n1, out[0].n0), (0.0, b, 0.0));
        assert_eq!((out[1].n2, out[1].n1, out[1].n0), (0.0, b, 0.0));
        // One finite zero: (n1, n0·B, n1·ω₀²) and (0, B, 0); d2 multiplies the first.
        lp_to_bp_f64(&[sec([0.0, 0.5, 2.0], [3.0, 1.2, 2.7])], w0, q, &mut out);
        assert_eq!(
            (out[0].n2, out[0].n1, out[0].n0),
            (0.5, 2.0 * b, 0.5 * (w0 * w0))
        );
        assert_eq!((out[1].n2, out[1].n1, out[1].n0), (0.0, b, 0.0));
        assert_eq!((out[0].d2, out[1].d2), (3.0, 1.0));
        // First-order: one section.
        let mut one = [SectionF64::default(); 1];
        assert_eq!(
            lp_to_bp_f64(&[sec([0.0, 0.0, 1.0], [0.0, 1.0, 1.0])], w0, q, &mut one),
            1
        );
        assert_eq!(one[0], sec([0.0, b, 0.0], [1.0, b, w0 * w0]));
    }

    #[test]
    fn counts_and_short_output() {
        let protos = prototypes();
        assert_eq!(bp_sections_needed_f64(&protos), 11);
        assert_eq!(bp_sections_needed_f64(&[]), 0);
        let fill = sec([7.0, 7.0, 7.0], [7.0, 7.0, 7.0]);
        let mut out = [fill; 10];
        assert_eq!(lp_to_bp_f64(&protos, 1.0, 1.0, &mut out), 11);
        assert_eq!(out, [fill; 10]);
        let mut out = [fill; 5];
        assert_eq!(lp_to_lp_f64(&protos, 2.0, &mut out), 6);
        assert_eq!(lp_to_hp_f64(&protos, 2.0, &mut out), 6);
        assert_eq!(out, [fill; 5]);
        let poles = [ComplexF64::new(-0.5, 0.8), ComplexF64::new(-1.0, 0.0)];
        let mut short = [fill; 1];
        assert_eq!(
            sections_from_poles_f64(&poles, &[], 1.0, true, &mut short),
            2
        );
        assert_eq!(short, [fill; 1]);
        // A longer `out` keeps its tail.
        let mut out = [fill; 12];
        assert_eq!(lp_to_bp_f64(&protos, 1.0, 1.0, &mut out), 11);
        assert_eq!(out[11], fill);
        let mut out32 = [to32(&fill); 10];
        let protos32 = protos.map(|s| to32(&s));
        assert_eq!(bp_sections_needed_f32(&protos32), 11);
        assert_eq!(lp_to_bp_f32(&protos32, 1.0, 1.0, &mut out32), 11);
        assert_eq!(out32, [to32(&fill); 10]);
    }

    #[test]
    fn sections_from_butterworth_and_type_ii_poles() {
        // Third-order Butterworth: poles e^(±j2π/3) and -1; |H(jω)|² = 1/(1 + ω⁶).
        let c = libm::cos(2.0 * core::f64::consts::PI / 3.0);
        let s = libm::sin(2.0 * core::f64::consts::PI / 3.0);
        let poles = [ComplexF64::new(c, s), ComplexF64::new(-1.0, 0.0)];
        let mut out = [SectionF64::default(); 2];
        assert_eq!(sections_from_poles_f64(&poles, &[], 2.0, true, &mut out), 2);
        assert_eq!(out[0], sec([0.0, 0.0, 2.0], [1.0, -2.0 * c, c * c + s * s]));
        assert_eq!(out[1], sec([0.0, 0.0, 1.0], [0.0, 1.0, 1.0]));
        for w in sweep(0.01, 100.0) {
            let want = 4.0 / (1.0 + w * w * w * w * w * w);
            assert!(rel(cascade_power_f64(&out, w), want) < 1e-13, "{w}");
        }
        // Without the real pole, with a zero at ±2j on the pair.
        assert_eq!(
            sections_from_poles_f64(&poles[..1], &[2.0, 9.0], 0.5, false, &mut out),
            1
        );
        assert_eq!(out[0].n2, 0.5);
        assert_eq!((out[0].n1, out[0].n0), (0.0, 2.0));
        assert_eq!(power_f64(&out[0], 2.0), 0.0);
        // Two pairs, a zero only on the first; the real pole is not given.
        let poles = [ComplexF64::new(-0.3, 0.9), ComplexF64::new(-0.8, 0.4)];
        assert_eq!(
            sections_from_poles_f64(&poles, &[1.5], 1.0, false, &mut out),
            2
        );
        assert_eq!(
            out[1],
            sec([0.0, 0.0, 1.0], [1.0, 1.6, -0.8 * -0.8 + 0.4 * 0.4])
        );
        // An empty list of poles.
        assert_eq!(sections_from_poles_f64(&[], &[], 1.0, true, &mut out), 0);
    }

    #[test]
    fn leading_zero_denominator_with_a_quadratic_numerator() {
        // d2 = 0 with n2 ≠ 0 is treated as second-order: the first band-pass section's d2 is 0
        // and its d1, d0 are each zero or NaN; here, with finite inputs, all three are zero, so
        // its response is not finite.
        let mut out = [SectionF64::default(); 2];
        let proto = [sec([1.0, 0.0, 1.0], [0.0, 1.0, 1.0])];
        assert_eq!(lp_to_bp_f64(&proto, 1.0, 1.0, &mut out), 2);
        assert_eq!((out[0].d2, out[0].d1, out[0].d0), (0.0, 0.0, 0.0));
        let h = response_f64(&out[0], 0.5);
        assert!(!(h.re.is_finite() && h.im.is_finite()));
    }

    #[test]
    fn f32_follows_the_prototype() {
        let protos = prototypes().map(|s| to32(&s));
        let (w0, q) = (3.0f32, 2.0f32);
        let mut lp = [SectionF32::default(); 6];
        let mut hp = [SectionF32::default(); 6];
        lp_to_lp_f32(&protos, w0, &mut lp);
        lp_to_hp_f32(&protos, w0, &mut hp);
        let mut worst = 0.0f64;
        for (k, p) in protos.iter().enumerate() {
            let mut bp = [SectionF32::default(); 2];
            let m = lp_to_bp_f32(core::slice::from_ref(p), w0, q, &mut bp);
            for w in sweep(0.03, 300.0) {
                let wf = w as f32;
                let at = |x: f32| cascade_power_f32(core::slice::from_ref(p), x) as f64;
                worst = worse(
                    worst,
                    rel(cascade_power_f32(&lp[k..k + 1], wf) as f64, at(wf / w0)),
                );
                worst = worse(
                    worst,
                    rel(cascade_power_f32(&hp[k..k + 1], wf) as f64, at(w0 / wf)),
                );
                let x = q * (wf / w0 - w0 / wf);
                worst = worse(worst, rel(cascade_power_f32(&bp[..m], wf) as f64, at(x)));
            }
        }
        assert!(worst < 1e-4, "{worst}");
        let poles = [ComplexF32::new(-0.5, 0.75), ComplexF32::new(-1.0, 0.0)];
        let mut out = [SectionF32::default(); 2];
        assert_eq!(
            sections_from_poles_f32(&poles, &[3.0], 2.0, true, &mut out),
            2
        );
        assert_eq!(
            (out[0].n2, out[0].n0, out[0].d1, out[0].d0),
            (2.0, 18.0, 1.0, 0.8125)
        );
        assert_eq!(out[1].d0, 1.0);
    }
}
