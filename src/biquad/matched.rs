//! Biquad coefficients with the analog prototype's magnitude at chosen frequencies, after
//! M. Vicanek, "Matched Second Order Digital Filters"; the parent module documents the formulas
//! and what is proved.

use super::{CoeffsF32, CoeffsF64};
use core::f64::consts::PI;

/// `(a1, a2)` with `a2` kept in `[0, 1 - 2^-53]` and then `a1` in `[-l, l]`, where `l` is the
/// rounded `1 + a2` less `2^-52`. Unless they are NaN, the results satisfy `|a2| < 1` and
/// `|a1| < 1 + a2` (`biquad.matched.keep_stable_stable`).
fn keep_stable(a1: f64, a2: f64) -> (f64, f64) {
    let a2 = if a2 >= 1.0 {
        1.0 - 0.5 * f64::EPSILON
    } else if a2 < 0.0 {
        0.0
    } else {
        a2
    };
    let l = (1.0 + a2) - f64::EPSILON;
    let a1 = if a1 < -l {
        -l
    } else if a1 > l {
        l
    } else {
        a1
    };
    (a1, a2)
}

/// [`keep_stable`] in `f32`, with `2^-24` and `2^-23` (`biquad.matched.keep_stable_f32_stable`).
fn keep_stable_f32(a1: f32, a2: f32) -> (f32, f32) {
    let a2 = if a2 >= 1.0 {
        1.0 - 0.5 * f32::EPSILON
    } else if a2 < 0.0 {
        0.0
    } else {
        a2
    };
    let l = (1.0 + a2) - f32::EPSILON;
    let a1 = if a1 < -l {
        -l
    } else if a1 > l {
        l
    } else {
        a1
    };
    (a1, a2)
}

/// `(a1, a2, s0, e, d)` for poles at the exponentials of the analog ones (eq. (12)), for the
/// damping ratio `zeta` (Vicanek's `q`): `s0 = 1 + a1 + a2`, `e = e^(-zeta·w0) = √a2` and
/// `d = 1 - a2`, each computed without cancellation, and `a1` and `a2` by [`keep_stable`].
fn poles(w0: f64, zeta: f64) -> (f64, f64, f64, f64, f64) {
    let e = libm::exp(-zeta * w0);
    let a2 = libm::exp(-2.0 * zeta * w0);
    let d = -libm::expm1(-2.0 * zeta * w0);
    let s0 = if zeta <= 1.0 {
        let m = libm::expm1(-zeta * w0);
        let s = libm::sin(0.5 * (libm::sqrt(1.0 - zeta * zeta) * w0));
        m * m + 4.0 * e * (s * s)
    } else {
        let rho = zeta + libm::sqrt(zeta * zeta - 1.0);
        libm::expm1(-w0 / rho) * libm::expm1(-rho * w0)
    };
    let (a1, a2) = keep_stable(s0 - (1.0 + a2), a2);
    (a1, a2, s0, e, d)
}

/// `(phi0, phi1, s)` at `w0` (eq. (26)): `cos²(w0/2)`, `sin²(w0/2)` and `s = sin(w0/2)`.
fn phis(w0: f64) -> (f64, f64, f64) {
    let s = libm::sin(0.5 * w0);
    let c = libm::cos(0.5 * w0);
    (c * c, s * s, s)
}

/// `m = (1 - e)²`.
fn one_minus_e_squared(w0: f64, zeta: f64) -> f64 {
    let m = libm::expm1(-zeta * w0);
    m * m
}

/// `D = s0 - 4·e·phi1`, with `m = (1 - e)²`.
fn excess(w0: f64, zeta: f64, s0: f64, e: f64, m: f64, phi1: f64) -> f64 {
    if zeta <= 1.0 {
        let k = 1.0 + libm::sqrt(1.0 - zeta * zeta);
        let x = libm::sin(0.5 * (k * w0));
        let y = libm::sin(0.5 * (zeta * zeta / k * w0));
        m - 4.0 * e * (x * y)
    } else {
        s0 - 4.0 * e * phi1
    }
}

/// The real part of the denominator at `w0`, turned by `w0`: `D - 2·m·phi1`, which is
/// `s0 - 2·(1 + a2)·phi1`.
fn real_part(dd: f64, m: f64, phi1: f64) -> f64 {
    dd - 2.0 * m * phi1
}

/// `(B1, B2)` of the band-pass (eq. (40)), from `δ = D/(2·phi1)` kept in `[0, m]`.
fn band_squares(dd: f64, e: f64, m: f64, phi0: f64, phi1: f64) -> (f64, f64) {
    let delta = dd / (2.0 * phi1);
    let delta = if delta < 0.0 {
        0.0
    } else if delta > m {
        m
    } else {
        delta
    };
    let g = m - delta;
    (
        4.0 * g * (phi0 * (m + delta + 4.0 * e) + phi1 * g),
        delta * (delta + 4.0 * e),
    )
}

/// `B1` of the low-pass (eq. (32)), with `t = 2·q·d·s`, kept at 0 or above.
fn low_pass_square(q: f64, t: f64, s0: f64, r: f64, phi0: f64, phi1: f64) -> f64 {
    let bb1 = (phi0 * ((t - s0) * (t + s0)) + (q * r) * (q * r)) / phi1;
    if bb1 < 0.0 {
        0.0
    } else {
        bb1
    }
}

/// `sqrt((1 - f0²)² + f0²/Q²)`, with `f0` the frequency as a fraction of Nyquist (section 5).
fn nyquist_root(f0: f64, q: f64) -> f64 {
    let f2 = f0 * f0;
    let t = 1.0 - f2;
    libm::sqrt(t * t + f2 / (q * q))
}

/// Each coefficient rounded to `f32`, and then `a1` and `a2` by [`keep_stable_f32`].
fn round_f32(c: CoeffsF64) -> CoeffsF32 {
    let (a1, a2) = keep_stable_f32(c.a1 as f32, c.a2 as f32);
    CoeffsF32 {
        b0: c.b0 as f32,
        b1: c.b1 as f32,
        b2: c.b2 as f32,
        a1,
        a2,
    }
}

impl CoeffsF64 {
    /// Matched low-pass (Vicanek, section 4.1): in exact arithmetic, gain 1 at DC and gain `q` at
    /// `freq_hz`. See the module documentation for the method, the intended arguments and what is
    /// proved. Computed, each operation in `f64` and left to right where no parentheses are shown,
    /// as
    ///
    /// ```text
    /// w0 = 2.0 * PI * freq_hz / sample_rate_hz        zeta = 1.0 / (2.0 * q)
    ///
    /// e = exp(-zeta * w0)    a2 = exp(-2.0 * zeta * w0)    d = -expm1(-2.0 * zeta * w0)
    /// if zeta <= 1.0:
    ///     n = expm1(-zeta * w0)    u = sin(0.5 * (sqrt(1.0 - zeta * zeta) * w0))
    ///     s0 = n * n + 4.0 * e * (u * u)
    /// otherwise:
    ///     rho = zeta + sqrt(zeta * zeta - 1.0)
    ///     s0 = expm1(-w0 / rho) * expm1(-rho * w0)
    /// a1 = s0 - (1.0 + a2)
    /// a2 = 1.0 - 0.5 * EPSILON if a2 >= 1.0, 0.0 if a2 < 0.0
    /// l = (1.0 + a2) - EPSILON
    /// a1 = -l if a1 < -l, l if a1 > l
    ///
    /// s = sin(0.5 * w0)    c = cos(0.5 * w0)    phi1 = s * s    phi0 = c * c
    /// m = expm1(-zeta * w0) * expm1(-zeta * w0)
    /// if zeta <= 1.0:
    ///     k = 1.0 + sqrt(1.0 - zeta * zeta)
    ///     D = m - 4.0 * e * (sin(0.5 * (k * w0)) * sin(0.5 * (zeta * zeta / k * w0)))
    /// otherwise:
    ///     D = s0 - 4.0 * e * phi1
    /// r = D - 2.0 * m * phi1
    ///
    /// t = 2.0 * q * d * s
    /// B1 = (phi0 * ((t - s0) * (t + s0)) + (q * r) * (q * r)) / phi1, or 0.0 if that is below 0.0
    /// b0 = 0.5 * ((1.0 + a1 + a2) + sqrt(B1))    b1 = (1.0 + a1 + a2) - b0    b2 = 0.0
    /// ```
    ///
    /// with `PI` and `EPSILON` (`2^-52`) from `core::f64`, and `exp`, `expm1`, `sqrt`, `sin` and
    /// `cos` from libm (`biquad.CoeffsF64.matched_low_pass_eq`,
    /// `biquad.CoeffsF64.matched_low_pass_stable`).
    pub fn matched_low_pass(freq_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let zeta = 1.0 / (2.0 * q);
        let (a1, a2, s0, e, d) = poles(w0, zeta);
        let (phi0, phi1, s) = phis(w0);
        let m = one_minus_e_squared(w0, zeta);
        let dd = excess(w0, zeta, s0, e, m, phi1);
        let r = real_part(dd, m, phi1);
        let t = 2.0 * q * d * s;
        let bb1 = low_pass_square(q, t, s0, r, phi0, phi1);
        let r0 = 1.0 + a1 + a2;
        let b0 = 0.5 * (r0 + libm::sqrt(bb1));
        Self {
            b0,
            b1: r0 - b0,
            b2: 0.0,
            a1,
            a2,
        }
    }

    /// Matched high-pass (Vicanek, section 4.2): in exact arithmetic, a double zero at DC and
    /// gain `q` at `freq_hz`. With `w0`, `a1`, `a2`, `d`, `phi0`, `phi1` and `r` computed as in
    /// [`Self::matched_low_pass`]: `P = r * r + 4.0 * (d * d) * (phi0 * phi1)`,
    /// `b0 = q * sqrt(P) / (4.0 * phi1)`, `b1 = -2.0 * b0`, `b2 = b0`
    /// (`biquad.CoeffsF64.matched_high_pass_eq`,
    /// `biquad.CoeffsF64.matched_high_pass_stable`).
    pub fn matched_high_pass(freq_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let zeta = 1.0 / (2.0 * q);
        let (a1, a2, s0, e, d) = poles(w0, zeta);
        let (phi0, phi1, _) = phis(w0);
        let m = one_minus_e_squared(w0, zeta);
        let dd = excess(w0, zeta, s0, e, m, phi1);
        let r = real_part(dd, m, phi1);
        let p = r * r + 4.0 * (d * d) * (phi0 * phi1);
        let b0 = q * libm::sqrt(p) / (4.0 * phi1);
        Self {
            b0,
            b1: -2.0 * b0,
            b2: b0,
            a1,
            a2,
        }
    }

    /// Matched band-pass (Vicanek, section 4.3): in exact arithmetic, a zero at DC, and gain 1 with
    /// zero slope at `freq_hz`. With `w0`, `a1`, `a2`, `e`, `m`, `D`, `phi0` and `phi1` computed as
    /// in [`Self::matched_low_pass`]:
    ///
    /// ```text
    /// delta = D / (2.0 * phi1), or 0.0 if that is below 0.0, or m if it is above m
    /// g = m - delta
    /// B1 = 4.0 * g * (phi0 * (m + delta + 4.0 * e) + phi1 * g)
    /// B2 = delta * (delta + 4.0 * e)
    /// b1 = -0.5 * sqrt(B1)
    /// b0 = 0.5 * (sqrt(B2 + b1 * b1) - b1)    b2 = -b0 - b1
    /// ```
    ///
    /// (`biquad.CoeffsF64.matched_band_pass_eq`,
    /// `biquad.CoeffsF64.matched_band_pass_stable`).
    pub fn matched_band_pass(freq_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let zeta = 1.0 / (2.0 * q);
        let (a1, a2, s0, e, _) = poles(w0, zeta);
        let (phi0, phi1, _) = phis(w0);
        let m = one_minus_e_squared(w0, zeta);
        let dd = excess(w0, zeta, s0, e, m, phi1);
        let (bb1, bb2) = band_squares(dd, e, m, phi0, phi1);
        let b1 = -0.5 * libm::sqrt(bb1);
        let b0 = 0.5 * (libm::sqrt(bb2 + b1 * b1) - b1);
        Self {
            b0,
            b1,
            b2: -b0 - b1,
            a1,
            a2,
        }
    }

    /// Matched peaking EQ (Vicanek, section 4.4): in exact arithmetic, gain 1 at DC, and gain
    /// `G = 10^(gain_db/20)` with zero slope at `freq_hz`. With `G = pow(10.0, gain_db / 20.0)` and
    /// `zeta = 1.0 / (2.0 * sqrt(G) * q)`, and `w0`, `a1`, `a2`, `s0`, `phi0`, `phi1`, `B1` and
    /// `B2` computed from `zeta` as in [`Self::matched_low_pass`] and
    /// [`Self::matched_band_pass`]:
    ///
    /// ```text
    /// h = s0 / (2.0 * phi1)    k = 2.0 * phi0 * h
    /// C1 = G * G * B1    C2 = G * G * B2    r1 = sqrt(C1 + k * k)
    /// W = 0.5 * (s0 + r1)    V = 0.5 * (C1 / (r1 + k))
    /// b0 = 0.5 * (W + sqrt(V * (W + h) + C2))
    /// b1 = 0.5 * (s0 - r1)    b2 = -(C2 - h * h) / (4.0 * b0)
    /// ```
    ///
    /// with libm's `pow` and `sqrt` (`biquad.CoeffsF64.matched_peak_eq`,
    /// `biquad.CoeffsF64.matched_peak_stable`).
    pub fn matched_peak(freq_hz: f64, sample_rate_hz: f64, q: f64, gain_db: f64) -> Self {
        let g = libm::pow(10.0, gain_db / 20.0);
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let zeta = 1.0 / (2.0 * libm::sqrt(g) * q);
        let (a1, a2, s0, e, _) = poles(w0, zeta);
        let (phi0, phi1, _) = phis(w0);
        let m = one_minus_e_squared(w0, zeta);
        let dd = excess(w0, zeta, s0, e, m, phi1);
        let (beta1, beta2) = band_squares(dd, e, m, phi0, phi1);
        let h = s0 / (2.0 * phi1);
        let k = 2.0 * phi0 * h;
        let c1 = g * g * beta1;
        let c2 = g * g * beta2;
        let r1 = libm::sqrt(c1 + k * k);
        let w = 0.5 * (s0 + r1);
        let v = 0.5 * (c1 / (r1 + k));
        let b0 = 0.5 * (w + libm::sqrt(v * (w + h) + c2));
        let b1 = 0.5 * (s0 - r1);
        let b2 = -(c2 - h * h) / (4.0 * b0);
        Self { b0, b1, b2, a1, a2 }
    }

    /// Simpler low-pass fit (Vicanek, section 5.1): in exact arithmetic, gain 1 at DC and the
    /// analog low-pass's gain at Nyquist. With `w0`, `a1` and `a2` computed as in
    /// [`Self::matched_low_pass`]:
    ///
    /// ```text
    /// f0 = w0 / PI    D = sqrt((1.0 - f0 * f0) * (1.0 - f0 * f0) + f0 * f0 / (q * q))
    /// r0 = 1.0 + a1 + a2    r1 = (1.0 - a1 + a2) * (f0 * f0) / D
    /// b0 = 0.5 * (r0 + r1)    b1 = r0 - b0    b2 = 0.0
    /// ```
    ///
    /// (`biquad.CoeffsF64.matched_low_pass_simple_eq`,
    /// `biquad.CoeffsF64.matched_low_pass_simple_stable`).
    pub fn matched_low_pass_simple(freq_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let (a1, a2, _, _, _) = poles(w0, 1.0 / (2.0 * q));
        let f0 = w0 / PI;
        let r0 = 1.0 + a1 + a2;
        let r1 = (1.0 - a1 + a2) * (f0 * f0) / nyquist_root(f0, q);
        let b0 = 0.5 * (r0 + r1);
        Self {
            b0,
            b1: r0 - b0,
            b2: 0.0,
            a1,
            a2,
        }
    }

    /// Simpler high-pass fit (Vicanek, section 5.2): in exact arithmetic, a double zero at DC and
    /// the analog high-pass's gain at Nyquist. With `a1`, `a2` and `D` computed as in
    /// [`Self::matched_low_pass_simple`]: `r1 = (1.0 - a1 + a2) / D`, `b0 = 0.25 * r1`,
    /// `b1 = -2.0 * b0`, `b2 = b0` (`biquad.CoeffsF64.matched_high_pass_simple_eq`,
    /// `biquad.CoeffsF64.matched_high_pass_simple_stable`).
    pub fn matched_high_pass_simple(freq_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let (a1, a2, _, _, _) = poles(w0, 1.0 / (2.0 * q));
        let b0 = 0.25 * ((1.0 - a1 + a2) / nyquist_root(w0 / PI, q));
        Self {
            b0,
            b1: -2.0 * b0,
            b2: b0,
            a1,
            a2,
        }
    }

    /// Simpler band-pass fit (Vicanek, section 5.3): in exact arithmetic, a zero at DC with the
    /// analog band-pass's slope there, and its gain at Nyquist. With `a1`, `a2`, `f0` and `D`
    /// computed as in [`Self::matched_low_pass_simple`]:
    ///
    /// ```text
    /// r0 = (1.0 + a1 + a2) / (PI * f0 * q)    r1 = (1.0 - a1 + a2) * (f0 / q) / D
    /// b1 = -0.5 * r1    b0 = 0.5 * (r0 - b1)    b2 = -b0 - b1
    /// ```
    ///
    /// (`biquad.CoeffsF64.matched_band_pass_simple_eq`,
    /// `biquad.CoeffsF64.matched_band_pass_simple_stable`).
    pub fn matched_band_pass_simple(freq_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let (a1, a2, _, _, _) = poles(w0, 1.0 / (2.0 * q));
        let f0 = w0 / PI;
        let r0 = (1.0 + a1 + a2) / (PI * f0 * q);
        let r1 = (1.0 - a1 + a2) * (f0 / q) / nyquist_root(f0, q);
        let b1 = -0.5 * r1;
        let b0 = 0.5 * (r0 - b1);
        Self {
            b0,
            b1,
            b2: -b0 - b1,
            a1,
            a2,
        }
    }
}

impl CoeffsF32 {
    /// [`CoeffsF64::matched_low_pass`] of the arguments converted to `f64`, each coefficient then
    /// rounded to `f32` and `a1` and `a2` kept in the stable range
    /// (`biquad.CoeffsF32.matched_low_pass_eq`, `biquad.CoeffsF32.matched_low_pass_stable`). See
    /// the module documentation for the gain's accuracy at low cutoffs.
    pub fn matched_low_pass(freq_hz: f32, sample_rate_hz: f32, q: f32) -> Self {
        round_f32(CoeffsF64::matched_low_pass(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
        ))
    }

    /// [`CoeffsF64::matched_high_pass`] of the arguments converted to `f64`, each coefficient then
    /// rounded to `f32` and `a1` and `a2` kept in the stable range
    /// (`biquad.CoeffsF32.matched_high_pass_eq`, `biquad.CoeffsF32.matched_high_pass_stable`). See
    /// the module documentation for the gain's accuracy at low cutoffs.
    pub fn matched_high_pass(freq_hz: f32, sample_rate_hz: f32, q: f32) -> Self {
        round_f32(CoeffsF64::matched_high_pass(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
        ))
    }

    /// [`CoeffsF64::matched_band_pass`] of the arguments converted to `f64`, each coefficient then
    /// rounded to `f32` and `a1` and `a2` kept in the stable range
    /// (`biquad.CoeffsF32.matched_band_pass_eq`, `biquad.CoeffsF32.matched_band_pass_stable`). See
    /// the module documentation for the gain's accuracy at low cutoffs.
    pub fn matched_band_pass(freq_hz: f32, sample_rate_hz: f32, q: f32) -> Self {
        round_f32(CoeffsF64::matched_band_pass(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
        ))
    }

    /// [`CoeffsF64::matched_peak`] of the arguments converted to `f64`, each coefficient then
    /// rounded to `f32` and `a1` and `a2` kept in the stable range
    /// (`biquad.CoeffsF32.matched_peak_eq`, `biquad.CoeffsF32.matched_peak_stable`). See the module
    /// documentation for the gain's accuracy at low cutoffs.
    pub fn matched_peak(freq_hz: f32, sample_rate_hz: f32, q: f32, gain_db: f32) -> Self {
        round_f32(CoeffsF64::matched_peak(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
            gain_db as f64,
        ))
    }

    /// [`CoeffsF64::matched_low_pass_simple`] of the arguments converted to `f64`, each coefficient
    /// then rounded to `f32` and `a1` and `a2` kept in the stable range
    /// (`biquad.CoeffsF32.matched_low_pass_simple_eq`,
    /// `biquad.CoeffsF32.matched_low_pass_simple_stable`). See the module documentation for the
    /// gain's accuracy at low cutoffs.
    pub fn matched_low_pass_simple(freq_hz: f32, sample_rate_hz: f32, q: f32) -> Self {
        round_f32(CoeffsF64::matched_low_pass_simple(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
        ))
    }

    /// [`CoeffsF64::matched_high_pass_simple`] of the arguments converted to `f64`, each
    /// coefficient then rounded to `f32` and `a1` and `a2` kept in the stable range
    /// (`biquad.CoeffsF32.matched_high_pass_simple_eq`,
    /// `biquad.CoeffsF32.matched_high_pass_simple_stable`). See the module documentation for the
    /// gain's accuracy at low cutoffs.
    pub fn matched_high_pass_simple(freq_hz: f32, sample_rate_hz: f32, q: f32) -> Self {
        round_f32(CoeffsF64::matched_high_pass_simple(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
        ))
    }

    /// [`CoeffsF64::matched_band_pass_simple`] of the arguments converted to `f64`, each
    /// coefficient then rounded to `f32` and `a1` and `a2` kept in the stable range
    /// (`biquad.CoeffsF32.matched_band_pass_simple_eq`,
    /// `biquad.CoeffsF32.matched_band_pass_simple_stable`). See the module documentation for the
    /// gain's accuracy at low cutoffs.
    pub fn matched_band_pass_simple(freq_hz: f32, sample_rate_hz: f32, q: f32) -> Self {
        round_f32(CoeffsF64::matched_band_pass_simple(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{process_f32, process_f64, StateF32, StateF64};
    use super::*;
    use crate::analog::{cookbook, SectionF64};

    /// Cutoffs of Vicanek's figures 2 to 7, as fractions of Nyquist.
    const F0S: [f64; 4] = [0.0512, 0.128, 0.32, 0.8];
    /// With this rate, a frequency in hertz is a fraction of Nyquist.
    const FS: f64 = 2.0;

    type Design = fn(f64, f64, f64) -> CoeffsF64;
    type DesignF32 = fn(f32, f32, f32) -> CoeffsF32;

    fn arr64(c: CoeffsF64) -> [f64; 5] {
        [c.b0, c.b1, c.b2, c.a1, c.a2]
    }

    /// `f32` coefficients widened to `f64` (exactly).
    fn arr32(c: CoeffsF32) -> [f64; 5] {
        [c.b0, c.b1, c.b2, c.a1, c.a2].map(f64::from)
    }

    /// `|H(e^{jw})|` of coefficients `[b0, b1, b2, a1, a2]`, evaluated in `f64` so that little
    /// cancels at low `w`.
    fn magnitude(c: [f64; 5], w: f64) -> f64 {
        let [b0, b1, b2, a1, a2] = c;
        let s = libm::sin(0.5 * w);
        let part = |x: f64, y: f64, z: f64| {
            let re = (x + y + z) - 2.0 * (x + z) * (s * s);
            libm::hypot(re, (x - z) * libm::sin(w))
        };
        part(b0, b1, b2) / part(1.0, a1, a2)
    }

    /// `|H(jx)|` of an analog section, `x = 1` its cutoff or center.
    fn analog(s: &SectionF64, x: f64) -> f64 {
        let n = libm::hypot(s.n0 - s.n2 * x * x, s.n1 * x);
        n / libm::hypot(s.d0 - s.d2 * x * x, s.d1 * x)
    }

    /// `|H(e^{jw})|` from an impulse response `h`, as `|Σ h[n]·e^{-jwn}|`.
    fn measured(h: impl Iterator<Item = f64>, w: f64) -> f64 {
        let (mut re, mut im) = (0.0, 0.0);
        for (n, x) in h.enumerate() {
            re += x * libm::cos(w * n as f64);
            im -= x * libm::sin(w * n as f64);
        }
        libm::hypot(re, im)
    }

    fn matched_peak_20db_cut(f: f64, fs: f64, q: f64) -> CoeffsF64 {
        CoeffsF64::matched_peak(f, fs, q, -20.0)
    }

    fn matched_peak_20db_cut_f32(f: f32, fs: f32, q: f32) -> CoeffsF32 {
        CoeffsF32::matched_peak(f, fs, q, -20.0)
    }

    /// The section-4 designs at the settings of figures 2 to 5: design, `Q`, analog prototype,
    /// gain at DC and gain at the cutoff or center.
    fn section_4() -> [(Design, DesignF32, f64, SectionF64, f64, f64); 4] {
        [
            (
                CoeffsF64::matched_low_pass,
                CoeffsF32::matched_low_pass,
                3.0,
                cookbook::low_pass_f64(3.0),
                1.0,
                3.0,
            ),
            (
                CoeffsF64::matched_high_pass,
                CoeffsF32::matched_high_pass,
                3.0,
                cookbook::high_pass_f64(3.0),
                0.0,
                3.0,
            ),
            (
                CoeffsF64::matched_band_pass,
                CoeffsF32::matched_band_pass,
                3.0,
                cookbook::band_pass_peak_f64(3.0),
                0.0,
                1.0,
            ),
            (
                matched_peak_20db_cut,
                matched_peak_20db_cut_f32,
                1.0,
                cookbook::peaking_f64(1.0, -20.0),
                1.0,
                0.1,
            ),
        ]
    }

    /// The section-5 fits at the settings of figures 6 and 7, with their analog prototypes.
    fn section_5() -> [(Design, SectionF64); 3] {
        [
            (
                CoeffsF64::matched_low_pass_simple,
                cookbook::low_pass_f64(3.0),
            ),
            (
                CoeffsF64::matched_high_pass_simple,
                cookbook::high_pass_f64(3.0),
            ),
            (
                CoeffsF64::matched_band_pass_simple,
                cookbook::band_pass_peak_f64(3.0),
            ),
        ]
    }

    /// Every design at the precision of `CoeffsF64` that takes a frequency, a rate and `Q`.
    const ALL: [Design; 7] = [
        CoeffsF64::matched_low_pass,
        CoeffsF64::matched_high_pass,
        CoeffsF64::matched_band_pass,
        matched_peak_20db_cut,
        CoeffsF64::matched_low_pass_simple,
        CoeffsF64::matched_high_pass_simple,
        CoeffsF64::matched_band_pass_simple,
    ];

    /// The same in `f32`.
    const ALL_F32: [DesignF32; 7] = [
        CoeffsF32::matched_low_pass,
        CoeffsF32::matched_high_pass,
        CoeffsF32::matched_band_pass,
        matched_peak_20db_cut_f32,
        CoeffsF32::matched_low_pass_simple,
        CoeffsF32::matched_high_pass_simple,
        CoeffsF32::matched_band_pass_simple,
    ];

    /// `|a2| < 1` and `|a1| < 1 + a2`, with sums that do not round where the sides are close.
    fn stable(c: [f64; 5]) -> bool {
        c[4].abs() < 1.0 && 1.0 + c[3] + c[4] > 0.0 && 1.0 - c[3] + c[4] > 0.0
    }

    /// Vicanek's conditions for the section-4 designs, evaluated at `z = e^{jw}`: the gain at DC,
    /// and the gain at the cutoff or center, within `1e-12` in `f64` and `1e-5` in `f32`; and for
    /// the band-pass and the peaking EQ, zero slope there (a central difference).
    #[test]
    fn section_4_conditions() {
        for (k, (design, design32, q, _, dc, gain)) in section_4().into_iter().enumerate() {
            for f0 in F0S {
                let w0 = PI * f0;
                let c = arr64(design(f0, FS, q));
                let c32 = arr32(design32(f0 as f32, FS as f32, q as f32));
                for (c, tol) in [(c, 1e-12), (c32, 1e-5)] {
                    let g = magnitude(c, 0.0);
                    assert!((g - dc).abs() <= tol, "{k} {f0} {g}");
                    let g = magnitude(c, w0);
                    assert!((g - gain).abs() <= tol, "{k} {f0} {g}");
                }
                if k >= 2 {
                    let h = 1e-5;
                    let slope = (magnitude(c, w0 + h) - magnitude(c, w0 - h)) / (2.0 * h);
                    assert!(slope.abs() <= 1e-6, "{k} {f0} {slope}");
                }
            }
        }
    }

    /// The same gains measured from 4096 samples of the impulse response, within `1e-11` in
    /// `f64` and `1e-4` in `f32`.
    #[test]
    fn section_4_impulse_responses() {
        for (k, (design, design32, q, _, dc, gain)) in section_4().into_iter().enumerate() {
            for f0 in F0S {
                let mut h = [0.0f64; 4096];
                h[0] = 1.0;
                process_f64(&design(f0, FS, q), &mut StateF64::default(), &mut h);
                let mut h32 = [0.0f32; 4096];
                h32[0] = 1.0;
                let c32 = design32(f0 as f32, FS as f32, q as f32);
                process_f32(&c32, &mut StateF32::default(), &mut h32);
                for (w, expected) in [(0.0, dc), (PI * f0, gain)] {
                    let g = measured(h.iter().copied(), w);
                    assert!((g - expected).abs() <= 1e-11, "{k} {f0} {w} {g}");
                    let g = measured(h32.iter().map(|&x| f64::from(x)), w);
                    assert!((g - expected).abs() <= 1e-4, "{k} {f0} {w} {g}");
                }
            }
        }
    }

    /// The simpler fits have the analog prototype's gain at DC and at Nyquist, and the band-pass
    /// its slope at DC, `1/(w0·Q)` per radian.
    #[test]
    fn section_5_conditions() {
        for (k, (design, prototype)) in section_5().into_iter().enumerate() {
            for f0 in F0S {
                let c = arr64(design(f0, FS, 3.0));
                for (w, x) in [(0.0, 0.0), (PI, 1.0 / f0)] {
                    let (g, expected) = (magnitude(c, w), analog(&prototype, x));
                    assert!((g - expected).abs() <= 1e-12, "{k} {f0} {w} {g}");
                }
                if k == 2 {
                    let slope = magnitude(c, 1e-6) / 1e-6 * (PI * f0 * 3.0);
                    assert!((slope - 1.0).abs() <= 1e-6, "{f0} {slope}");
                }
            }
        }
    }

    /// Largest distance in decibels between the digital magnitude and the analog prototype's, at
    /// 1000 frequencies evenly spaced up to Nyquist (infinite where the digital one is 0).
    fn worst_db(c: [f64; 5], prototype: &SectionF64, f0: f64) -> f64 {
        let mut worst = 0.0f64;
        for i in 1..=1000 {
            let f = i as f64 / 1000.0;
            let ratio = magnitude(c, PI * f) / analog(prototype, f / f0);
            let db = 20.0 * libm::log10(ratio);
            assert!(!db.is_nan(), "{f0} {f}");
            worst = worst.max(db.abs());
        }
        worst
    }

    /// Up to Nyquist, the section-4 designs stay within 3.2 dB (low-pass), 2.5 dB (high-pass), 2.3
    /// dB (band-pass) and 4.0 dB (peaking EQ) of the analog magnitude, and the simpler fits within
    /// 1.5, 5.0 and 1.9 dB. The bilinear transform of the same prototypes is at least 1.5 times as
    /// far away as the section-4 designs, and its low-pass and band-pass are more than 18 dB away
    /// at 0.95 of Nyquist.
    #[test]
    fn close_to_the_analog_magnitude() {
        let limits = [3.2, 2.5, 2.3, 4.0];
        for (k, (design, _, q, prototype, _, _)) in section_4().into_iter().enumerate() {
            for f0 in F0S {
                let d = worst_db(arr64(design(f0, FS, q)), &prototype, f0);
                assert!(d <= limits[k], "{k} {f0} {d}");
                let b = arr64(CoeffsF64::bilinear(&prototype, f0, FS));
                assert!(worst_db(b, &prototype, f0) > 1.5 * d, "{k} {f0}");
                if k == 0 || k == 2 {
                    let ratio = magnitude(b, 0.95 * PI) / analog(&prototype, 0.95 / f0);
                    assert!(20.0 * libm::log10(ratio) < -18.0, "{k} {f0} {ratio}");
                }
            }
        }
        let limits = [1.5, 5.0, 1.9];
        for (k, (design, prototype)) in section_5().into_iter().enumerate() {
            for f0 in F0S {
                let d = worst_db(arr64(design(f0, FS, 3.0)), &prototype, f0);
                assert!(d <= limits[k], "{k} {f0} {d}");
            }
        }
    }

    /// `ω0` from 1e-9 to just under `π`, `Q` from 0.03 to 10,000 and gains from -60 to 60 dB: every
    /// `f64` coefficient is finite and the poles are inside the unit circle, for every design. The
    /// gain at the cutoff or center is within 2e-3 of the exact one, relative to it, at cutoffs of
    /// at least 1e-6 of the sample rate (1e-5 for the peaking EQ). The gain at DC is 1 within 1e-15
    /// for the low-pass, and within 1e-4 for the peaking EQ at centers of at least 1e-6 of the
    /// rate.
    #[test]
    fn finite_stable_and_accurate_on_a_grid() {
        const DB: [f64; 9] = [-60.0, -20.0, -6.0, -0.1, 0.0, 0.1, 6.0, 20.0, 60.0];
        let low = (0..=950).map(|i| 1e-9 * libm::pow(10.0, i as f64 / 100.0));
        let high = (0..=90).map(|i| PI * (1.0 - libm::pow(10.0, -(i as f64) / 10.0)));
        for w in low.chain(high).filter(|w| (1e-9..PI).contains(w)) {
            // With a rate of `π`, the design's `w0` is `2·f`.
            let (f, x) = (0.5 * w, w / (2.0 * PI));
            for j in 0..=40 {
                let q = 0.03 * libm::pow(1e4 / 0.03, j as f64 / 40.0);
                let check = |k: usize, c: [f64; 5], gain: f64| {
                    assert!(c.iter().all(|x| x.is_finite()), "{k} {w} {q}");
                    assert!(stable(c), "{k} {w} {q}");
                    if (k < 3 && x >= 1e-6) || (k == 3 && x >= 1e-5) {
                        let g = magnitude(c, w) / gain;
                        assert!((g - 1.0).abs() <= 2e-3, "{k} {w} {q} {gain} {g}");
                    }
                };
                for (k, gain) in [q, q, 1.0, 0.1, 1.0, 1.0, 1.0].into_iter().enumerate() {
                    let c = arr64(ALL[k](f, PI, q));
                    check(k, c, gain);
                    if k == 0 {
                        assert!((magnitude(c, 0.0) - 1.0).abs() <= 1e-15, "{w} {q}");
                    }
                }
                for db in DB {
                    let c = arr64(CoeffsF64::matched_peak(f, PI, q, db));
                    check(3, c, libm::pow(10.0, db / 20.0));
                    if x >= 1e-6 {
                        assert!((magnitude(c, 0.0) - 1.0).abs() <= 1e-4, "{w} {q} {db}");
                    }
                }
            }
        }
    }

    /// Cutoffs from 1e-6 to 0.4999 of a 48 kHz rate, dense below 1e-4, `Q` from 0.03 to 10,000 and
    /// gains from -60 to 60 dB: the `f32` coefficients are finite and the poles are inside the unit
    /// circle, for every design.
    #[test]
    fn f32_finite_and_stable_on_a_grid() {
        const FS: f32 = 48000.0;
        const DB: [f32; 9] = [-60.0, -20.0, -6.0, -0.1, 0.0, 0.1, 6.0, 20.0, 60.0];
        let coarse = (0..=400).map(|i| 1e-6 * libm::pow(499_900.0, i as f64 / 400.0));
        let dense = (0..=2000).map(|i| 1e-6 * libm::pow(100.0, i as f64 / 2000.0));
        for x in coarse.chain(dense) {
            let f = (x * f64::from(FS)) as f32;
            for j in 0..=40 {
                let q = (0.03 * libm::pow(1e4 / 0.03, j as f64 / 40.0)) as f32;
                let check = |k: usize, c: CoeffsF32| {
                    let c = arr32(c);
                    assert!(c.iter().all(|x| x.is_finite()), "{k} {x} {q}");
                    assert!(stable(c), "{k} {x} {q}");
                };
                for (k, design) in ALL_F32.into_iter().enumerate() {
                    check(k, design(f, FS, q));
                }
                for db in DB {
                    check(3, CoeffsF32::matched_peak(f, FS, q, db));
                }
            }
        }
    }

    /// `b0`, `b1` and `b2` of the section-4 designs at 48 kHz, at low and high cutoffs and `Q`s,
    /// within `1e-14 + 5e-16/ω0²`, and within 0.25, of the largest of the three, relative to it.
    /// The expected values are the paper's expressions evaluated with 80 digits.
    #[test]
    #[allow(clippy::excessive_precision)]
    fn accurate_at_extreme_settings() {
        let cases: [(usize, f64, f64, f64, [f64; 3]); 17] = [
            (
                0,
                0.5,
                10.0,
                0.0,
                [3.3784227878488167779e-9, 9.0524565808511055212e-10, 0.0],
            ),
            (
                0,
                1.0,
                0.05,
                0.0,
                [1.3496062191779863018e-8, 3.616257898307255151e-9, 0.0],
            ),
            (
                0,
                1000.0,
                10000.0,
                0.0,
                [0.013489420904344575149, 0.0036207443620205566625, 0.0],
            ),
            (
                0,
                23000.0,
                0.03,
                0.0,
                [0.071781637910316890031, 0.0146547080929940593, 0.0],
            ),
            (
                1,
                0.01,
                100.0,
                0.0,
                [
                    0.99999999345487254416,
                    -1.9999999869097450883,
                    0.99999999345487254416,
                ],
            ),
            (
                1,
                23999.9,
                10000.0,
                0.0,
                [
                    0.00006252581300550098397,
                    -0.00012505162601100196794,
                    0.00006252581300550098397,
                ],
            ),
            (
                2,
                0.05892319483347103,
                100.0,
                0.0,
                [
                    7.005344377031268658e-8,
                    -6.2976608842684236673e-8,
                    -7.076834927628449907e-9,
                ],
            ),
            (
                2,
                0.6752673849697409,
                1000.0,
                0.0,
                [
                    8.0282146294704843416e-8,
                    -7.2172002560655238386e-8,
                    -8.1101437340496050297e-9,
                ],
            ),
            (
                2,
                0.0001,
                10000.0,
                0.0,
                [
                    1.188894232064538807e-12,
                    -1.0687915251341871936e-12,
                    -1.2010270693035161337e-13,
                ],
            ),
            (
                2,
                23990.0,
                10000.0,
                0.0,
                [
                    0.00011105820232197247708,
                    -1.4586191537731390534e-7,
                    -0.00011091234040659516317,
                ],
            ),
            (
                2,
                1000.0,
                0.03,
                0.0,
                [
                    0.94545250921935754897,
                    -0.90474008542096936981,
                    -0.04071242379838817916,
                ],
            ),
            (
                2,
                12000.0,
                1.0,
                0.0,
                [
                    0.56909873389844892272,
                    -0.4796735104964417626,
                    -0.089425223402007160112,
                ],
            ),
            (
                3,
                0.05,
                1.0,
                20.0,
                [
                    1.0000093137022012487,
                    -1.9999979303240970394,
                    0.99998861666473257106,
                ],
            ),
            (
                3,
                0.05,
                10000.0,
                -60.0,
                [
                    0.99999998966181915719,
                    -1.9999999792601044315,
                    0.99999998964112209852,
                ],
            ),
            (
                3,
                1.0,
                10000.0,
                60.0,
                [
                    1.000000206763632518,
                    -1.9999999824513575452,
                    0.99999979282245486218,
                ],
            ),
            (
                3,
                3000.0,
                0.03,
                -60.0,
                [
                    0.0030087342967993434442,
                    -0.0046258028915572774525,
                    0.0019895466028543242175,
                ],
            ),
            (
                3,
                23999.0,
                30.0,
                12.0,
                [
                    1.0554315211406558446,
                    1.947200605281978943,
                    0.89443979039827163934,
                ],
            ),
        ];
        for (k, f, q, db, expected) in cases {
            let c = if k == 3 {
                CoeffsF64::matched_peak(f, 48000.0, q, db)
            } else {
                ALL[k](f, 48000.0, q)
            };
            let w0 = 2.0 * PI * f / 48000.0;
            let largest = expected.iter().fold(0.0f64, |m, x| m.max(x.abs()));
            for (x, y) in [c.b0, c.b1, c.b2].into_iter().zip(expected) {
                assert!(
                    (x - y).abs() <= (1e-14 + 5e-16 / (w0 * w0)).min(0.25) * largest,
                    "{k} {f} {q} {db} {x} {y}"
                );
            }
        }
    }

    /// `keep_stable` and its `f32` version at and next to every limit, at subnormal, zero and
    /// infinite arguments and at a million pseudo-random ones: the results are stable, and
    /// arguments well inside the limits come back unchanged.
    #[test]
    fn kept_stable() {
        let near = |x: f64| {
            let b = x.to_bits();
            [x, f64::from_bits(b + 1), f64::from_bits(b.max(1) - 1)]
        };
        let near32 = |x: f32| {
            let b = x.to_bits();
            [x, f32::from_bits(b + 1), f32::from_bits(b.max(1) - 1)]
        };
        let check = |a1: f64, a2: f64| {
            if a1.is_nan() || a2.is_nan() {
                return;
            }
            let (b1, b2) = keep_stable(a1, a2);
            assert!(
                stable([0.0, 0.0, 0.0, b1, b2]),
                "{a1:e} {a2:e} {b1:e} {b2:e}"
            );
            if (0.0..1.0).contains(&a2) && a1.abs() < 1.0 + a2 - 1e-15 {
                assert_eq!((a1, a2), (b1, b2));
            }
        };
        let check32 = |a1: f32, a2: f32| {
            if a1.is_nan() || a2.is_nan() {
                return;
            }
            let (b1, b2) = keep_stable_f32(a1, a2);
            let c = arr32(CoeffsF32 {
                b0: 0.0,
                b1: 0.0,
                b2: 0.0,
                a1: b1,
                a2: b2,
            });
            assert!(stable(c), "{a1:e} {a2:e} {b1:e} {b2:e}");
            if (0.0..1.0).contains(&a2) && a1.abs() < 1.0 + a2 - 1e-6 {
                assert_eq!((a1, a2), (b1, b2));
            }
        };
        let (e, e32) = (f64::EPSILON, f32::EPSILON);
        for x in [
            0.0,
            5e-324,
            1e-310,
            0.5 * e,
            e,
            0.25,
            0.5,
            1.0 - e,
            1.0,
            2.0,
            1e300,
        ] {
            for a2 in near(x).into_iter().chain([-x, f64::INFINITY]) {
                for y in [0.0, 5e-324, 1.0, (1.0 + a2).abs(), 2.0, 1e300, f64::MAX] {
                    for a1 in near(y).into_iter().chain([f64::INFINITY]) {
                        check(a1, a2);
                        check(-a1, a2);
                    }
                }
            }
        }
        for x in [
            0.0,
            1e-45,
            1e-40,
            0.5 * e32,
            e32,
            0.25,
            0.5,
            1.0 - e32,
            1.0,
            2.0,
            1e30,
        ] {
            for a2 in near32(x).into_iter().chain([-x, f32::INFINITY]) {
                for y in [0.0, 1e-45, 1.0, (1.0 + a2).abs(), 2.0, 1e30, f32::MAX] {
                    for a1 in near32(y).into_iter().chain([f32::INFINITY]) {
                        check32(a1, a2);
                        check32(-a1, a2);
                    }
                }
            }
        }
        let mut z = 1u64;
        let mut random = || {
            z = z
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (z >> 11) as f64 / (1u64 << 53) as f64
        };
        for _ in 0..1_000_000 {
            // Most `a2` close to 1, and `a1` within a few units of the limit.
            let a2 = 1.0 - libm::pow(2.0, -60.0 * random());
            let a1 = -(1.0 + a2) + (8.0 * random() - 4.0) * e;
            check(a1, a2);
            check(-a1, a2);
            let a1 = -(1.0 + a2) + (8.0 * random() - 4.0) * f64::from(e32);
            check32(a1 as f32, a2 as f32);
            check32(-a1 as f32, a2 as f32);
        }
    }

    /// The cost of rounding to `f32` at 48 kHz: at 10 Hz with `Q = 10`, the gain at the cutoff is
    /// 0.28 dB too low for the low-pass and 4.6 dB too low for a 20 dB peaking EQ.
    #[test]
    fn f32_at_low_cutoffs() {
        let w = 2.0 * PI * 10.0 / 48000.0;
        let c = arr32(CoeffsF32::matched_low_pass(10.0, 48000.0, 10.0));
        let db = 20.0 * libm::log10(magnitude(c, w) / 10.0);
        assert!((db + 0.28).abs() <= 0.005, "{db}");
        let c = arr32(CoeffsF32::matched_peak(10.0, 48000.0, 10.0, 20.0));
        let db = 20.0 * libm::log10(magnitude(c, w) / 10.0);
        assert!((db + 4.6).abs() <= 0.05, "{db}");
    }

    /// `f32` coefficients are the `f64` ones of the same arguments, rounded.
    #[test]
    fn f32_is_f64_rounded() {
        for f in [100.0f32, 1000.0, 15000.0] {
            for (design, design32) in ALL.into_iter().zip(ALL_F32) {
                let c = arr64(design(f64::from(f), 44100.0, f64::from(0.8f32)));
                let c32 = arr32(design32(f, 44100.0, 0.8));
                for (x, y) in c.into_iter().zip(c32) {
                    assert_eq!(x as f32 as f64, y);
                }
            }
        }
    }

    #[test]
    fn outside_the_intended_ranges() {
        // A NaN argument makes every coefficient NaN, but the low-passes' `b2 = 0`.
        let nan = f64::NAN;
        for (k, design) in ALL.into_iter().enumerate() {
            for (f, fs, q) in [(nan, 2.0, 1.0), (0.5, nan, 1.0), (0.5, 2.0, nan)] {
                let c = arr64(design(f, fs, q));
                for (i, x) in c.into_iter().enumerate() {
                    if i == 2 && (k == 0 || k == 4) {
                        assert_eq!(x.to_bits(), 0);
                    } else {
                        assert!(x.is_nan(), "{k} {i}");
                    }
                }
            }
        }
        // At 0 Hz the exact poles are both at z = 1, and the section-4 numerators divide by 0.
        for (k, design) in ALL.into_iter().enumerate() {
            let c = design(0.0, 48000.0, 1.0);
            let e = f64::EPSILON;
            assert_eq!((c.a1, c.a2), (-2.0 + e, 1.0 - 0.5 * e));
            assert!(k >= 4 || c.b0.is_nan());
        }
    }

    /// Ordinary and extreme arguments: no panic.
    #[test]
    fn extreme_arguments_do_not_panic() {
        const ODD: [f64; 10] = [
            0.0,
            -0.0,
            -1.0,
            1.0,
            48000.0,
            1e-300,
            1e300,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ];
        for f in ODD {
            for fs in ODD {
                for q in ODD {
                    for k in 0..7 {
                        let _ = ALL[k](f, fs, q);
                        let _ = ALL_F32[k](f as f32, fs as f32, q as f32);
                    }
                    for db in ODD {
                        let _ = CoeffsF64::matched_peak(f, fs, q, db);
                        let _ = CoeffsF32::matched_peak(f as f32, fs as f32, q as f32, db as f32);
                    }
                }
            }
        }
    }
}
