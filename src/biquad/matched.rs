//! Biquad coefficients with the analog prototype's magnitude at chosen frequencies, after
//! M. Vicanek, "Matched Second Order Digital Filters"; the parent module documents the formulas
//! and what is proved.

use super::{CoeffsF32, CoeffsF64};
use core::f64::consts::PI;

/// `(a1, a2)` for poles at the exponentials of the analog ones (eq. (12)), for the damping ratio
/// `zeta` (Vicanek's `q`).
fn poles(w0: f64, zeta: f64) -> (f64, f64) {
    let e = libm::exp(-zeta * w0);
    let c = if zeta <= 1.0 {
        libm::cos(libm::sqrt(1.0 - zeta * zeta) * w0)
    } else {
        libm::cosh(libm::sqrt(zeta * zeta - 1.0) * w0)
    };
    (-2.0 * e * c, libm::exp(-2.0 * zeta * w0))
}

/// `(phi0, phi1, phi2)` at `w0` (eq. (26)).
fn phis(w0: f64) -> (f64, f64, f64) {
    let s = libm::sin(0.5 * w0);
    let phi1 = s * s;
    let phi0 = 1.0 - phi1;
    (phi0, phi1, 4.0 * phi0 * phi1)
}

/// `(A0, A1, A2)` (eq. (27)).
fn squares(a1: f64, a2: f64) -> (f64, f64, f64) {
    let s0 = 1.0 + a1 + a2;
    let s1 = 1.0 - a1 + a2;
    (s0 * s0, s1 * s1, -4.0 * a2)
}

/// `A0·phi0 + A1·phi1 + A2·phi2`, the squared magnitude of the denominator (eq. (25)).
fn power(a: (f64, f64, f64), phi: (f64, f64, f64)) -> f64 {
    a.0 * phi.0 + a.1 * phi.1 + a.2 * phi.2
}

/// `-A0 + A1 + 4·(phi0 - phi1)·A2`, the derivative of [`power`] in `phi1`.
fn power_slope(a: (f64, f64, f64), phi: (f64, f64, f64)) -> f64 {
    -a.0 + a.1 + 4.0 * (phi.0 - phi.1) * a.2
}

/// `(b0, b1, b2)` from `(B0, B1, B2)` (eq. (29)).
fn numerator(bb0: f64, bb1: f64, bb2: f64) -> (f64, f64, f64) {
    let r0 = libm::sqrt(bb0);
    let r1 = libm::sqrt(bb1);
    let w = 0.5 * (r0 + r1);
    let b0 = 0.5 * (w + libm::sqrt(w * w + bb2));
    (b0, 0.5 * (r0 - r1), -bb2 / (4.0 * b0))
}

/// `sqrt((1 - f0²)² + f0²/Q²)`, with `f0` the frequency as a fraction of Nyquist (section 5).
fn nyquist_root(f0: f64, q: f64) -> f64 {
    let f2 = f0 * f0;
    let t = 1.0 - f2;
    libm::sqrt(t * t + f2 / (q * q))
}

/// Each coefficient rounded to `f32`.
fn round_f32(c: CoeffsF64) -> CoeffsF32 {
    CoeffsF32 {
        b0: c.b0 as f32,
        b1: c.b1 as f32,
        b2: c.b2 as f32,
        a1: c.a1 as f32,
        a2: c.a2 as f32,
    }
}

impl CoeffsF64 {
    /// Matched low-pass (Vicanek, section 4.1): in exact arithmetic, gain 1 at DC and `q` at
    /// `freq_hz`. See the module documentation for the method, the intended arguments and what is
    /// proved. Computed, each operation in `f64` and left to right where no parentheses are
    /// shown, as
    ///
    /// ```text
    /// w0 = 2.0 * PI * freq_hz / sample_rate_hz        zeta = 1.0 / (2.0 * q)
    ///
    /// a1 = -2.0 * exp(-zeta * w0) * cos(sqrt(1.0 - zeta * zeta) * w0)      if zeta <= 1.0
    /// a1 = -2.0 * exp(-zeta * w0) * cosh(sqrt(zeta * zeta - 1.0) * w0)     otherwise
    /// a2 = exp(-2.0 * zeta * w0)
    ///
    /// s = sin(0.5 * w0)    phi1 = s * s    phi0 = 1.0 - phi1    phi2 = 4.0 * phi0 * phi1
    /// A0 = (1.0 + a1 + a2) * (1.0 + a1 + a2)
    /// A1 = (1.0 - a1 + a2) * (1.0 - a1 + a2)          A2 = -4.0 * a2
    /// P = A0 * phi0 + A1 * phi1 + A2 * phi2
    ///
    /// R1 = P * (q * q)
    /// B1 = (R1 - A0 * phi0) / phi1
    /// b0 = 0.5 * ((1.0 + a1 + a2) + sqrt(B1))    b1 = (1.0 + a1 + a2) - b0    b2 = 0.0
    /// ```
    ///
    /// with `PI` from `core::f64::consts` and `exp`, `cos`, `cosh`, `sqrt` and `sin` from libm
    /// (`biquad.CoeffsF64.matched_low_pass_eq`).
    pub fn matched_low_pass(freq_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let (a1, a2) = poles(w0, 1.0 / (2.0 * q));
        let phi = phis(w0);
        let a = squares(a1, a2);
        let r1 = power(a, phi) * (q * q);
        let r0 = 1.0 + a1 + a2;
        let b0 = 0.5 * (r0 + libm::sqrt((r1 - a.0 * phi.0) / phi.1));
        Self {
            b0,
            b1: r0 - b0,
            b2: 0.0,
            a1,
            a2,
        }
    }

    /// Matched high-pass (Vicanek, section 4.2): in exact arithmetic, a double zero at DC and
    /// gain `q` at `freq_hz`. With `w0`, `a1`, `a2`, `phi1` and `P` computed as in
    /// [`Self::matched_low_pass`]: `b0 = q * sqrt(P) / (4.0 * phi1)`, `b1 = -2.0 * b0`, `b2 = b0`
    /// (`biquad.CoeffsF64.matched_high_pass_eq`).
    pub fn matched_high_pass(freq_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let (a1, a2) = poles(w0, 1.0 / (2.0 * q));
        let phi = phis(w0);
        let b0 = q * libm::sqrt(power(squares(a1, a2), phi)) / (4.0 * phi.1);
        Self {
            b0,
            b1: -2.0 * b0,
            b2: b0,
            a1,
            a2,
        }
    }

    /// Matched band-pass (Vicanek, section 4.3): in exact arithmetic, a zero at DC, and gain 1
    /// with zero slope at `freq_hz`. With `w0`, `a1`, `a2`, `phi0`, `phi1`, `A0`, `A1`, `A2` and
    /// `P` computed as in [`Self::matched_low_pass`]:
    ///
    /// ```text
    /// R2 = -A0 + A1 + 4.0 * (phi0 - phi1) * A2
    /// B2 = (P - R2 * phi1) / (4.0 * (phi1 * phi1))
    /// B1 = R2 + 4.0 * (phi1 - phi0) * B2
    /// b1 = -0.5 * sqrt(B1)
    /// b0 = 0.5 * (sqrt(B2 + b1 * b1) - b1)    b2 = -b0 - b1
    /// ```
    ///
    /// (`biquad.CoeffsF64.matched_band_pass_eq`).
    pub fn matched_band_pass(freq_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let (a1, a2) = poles(w0, 1.0 / (2.0 * q));
        let phi = phis(w0);
        let a = squares(a1, a2);
        let r1 = power(a, phi);
        let r2 = power_slope(a, phi);
        let bb2 = (r1 - r2 * phi.1) / (4.0 * (phi.1 * phi.1));
        let bb1 = r2 + 4.0 * (phi.1 - phi.0) * bb2;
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
    /// `G = 10^(gain_db/20)` with zero slope at `freq_hz`. With `G = pow(10.0, gain_db / 20.0)`
    /// and `zeta = 1.0 / (2.0 * sqrt(G) * q)`, and `w0`, `a1`, `a2`, `phi0`, `phi1`, `A0`, `A1`,
    /// `A2` and `P` computed from `zeta` as in [`Self::matched_low_pass`]:
    ///
    /// ```text
    /// R1 = P * (G * G)
    /// R2 = (-A0 + A1 + 4.0 * (phi0 - phi1) * A2) * (G * G)
    /// B2 = (R1 - R2 * phi1 - A0) / (4.0 * (phi1 * phi1))
    /// B1 = R2 + A0 + 4.0 * (phi1 - phi0) * B2
    /// W = 0.5 * (sqrt(A0) + sqrt(B1))
    /// b0 = 0.5 * (W + sqrt(W * W + B2))
    /// b1 = 0.5 * (sqrt(A0) - sqrt(B1))
    /// b2 = -B2 / (4.0 * b0)
    /// ```
    ///
    /// with libm's `pow` and `sqrt` (`biquad.CoeffsF64.matched_peak_eq`).
    pub fn matched_peak(freq_hz: f64, sample_rate_hz: f64, q: f64, gain_db: f64) -> Self {
        let g = libm::pow(10.0, gain_db / 20.0);
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let (a1, a2) = poles(w0, 1.0 / (2.0 * libm::sqrt(g) * q));
        let phi = phis(w0);
        let a = squares(a1, a2);
        let r1 = power(a, phi) * (g * g);
        let r2 = power_slope(a, phi) * (g * g);
        let bb2 = (r1 - r2 * phi.1 - a.0) / (4.0 * (phi.1 * phi.1));
        let bb1 = r2 + a.0 + 4.0 * (phi.1 - phi.0) * bb2;
        let (b0, b1, b2) = numerator(a.0, bb1, bb2);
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
    /// (`biquad.CoeffsF64.matched_low_pass_simple_eq`).
    pub fn matched_low_pass_simple(freq_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let (a1, a2) = poles(w0, 1.0 / (2.0 * q));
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
    /// `b1 = -2.0 * b0`, `b2 = b0` (`biquad.CoeffsF64.matched_high_pass_simple_eq`).
    pub fn matched_high_pass_simple(freq_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let (a1, a2) = poles(w0, 1.0 / (2.0 * q));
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
    /// (`biquad.CoeffsF64.matched_band_pass_simple_eq`).
    pub fn matched_band_pass_simple(freq_hz: f64, sample_rate_hz: f64, q: f64) -> Self {
        let w0 = 2.0 * PI * freq_hz / sample_rate_hz;
        let (a1, a2) = poles(w0, 1.0 / (2.0 * q));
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

/// The `matched_*` functions take `f32` arguments, compute in `f64`, and round each finished
/// coefficient to `f32`.
impl CoeffsF32 {
    /// [`CoeffsF64::matched_low_pass`] of the arguments converted to `f64`, each coefficient then
    /// rounded to `f32` (`biquad.CoeffsF32.matched_low_pass_eq`).
    pub fn matched_low_pass(freq_hz: f32, sample_rate_hz: f32, q: f32) -> Self {
        round_f32(CoeffsF64::matched_low_pass(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
        ))
    }

    /// [`CoeffsF64::matched_high_pass`] of the arguments converted to `f64`, each coefficient
    /// then rounded to `f32` (`biquad.CoeffsF32.matched_high_pass_eq`).
    pub fn matched_high_pass(freq_hz: f32, sample_rate_hz: f32, q: f32) -> Self {
        round_f32(CoeffsF64::matched_high_pass(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
        ))
    }

    /// [`CoeffsF64::matched_band_pass`] of the arguments converted to `f64`, each coefficient
    /// then rounded to `f32` (`biquad.CoeffsF32.matched_band_pass_eq`).
    pub fn matched_band_pass(freq_hz: f32, sample_rate_hz: f32, q: f32) -> Self {
        round_f32(CoeffsF64::matched_band_pass(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
        ))
    }

    /// [`CoeffsF64::matched_peak`] of the arguments converted to `f64`, each coefficient then
    /// rounded to `f32` (`biquad.CoeffsF32.matched_peak_eq`).
    pub fn matched_peak(freq_hz: f32, sample_rate_hz: f32, q: f32, gain_db: f32) -> Self {
        round_f32(CoeffsF64::matched_peak(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
            gain_db as f64,
        ))
    }

    /// [`CoeffsF64::matched_low_pass_simple`] of the arguments converted to `f64`, each
    /// coefficient then rounded to `f32` (`biquad.CoeffsF32.matched_low_pass_simple_eq`).
    pub fn matched_low_pass_simple(freq_hz: f32, sample_rate_hz: f32, q: f32) -> Self {
        round_f32(CoeffsF64::matched_low_pass_simple(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
        ))
    }

    /// [`CoeffsF64::matched_high_pass_simple`] of the arguments converted to `f64`, each
    /// coefficient then rounded to `f32` (`biquad.CoeffsF32.matched_high_pass_simple_eq`).
    pub fn matched_high_pass_simple(freq_hz: f32, sample_rate_hz: f32, q: f32) -> Self {
        round_f32(CoeffsF64::matched_high_pass_simple(
            freq_hz as f64,
            sample_rate_hz as f64,
            q as f64,
        ))
    }

    /// [`CoeffsF64::matched_band_pass_simple`] of the arguments converted to `f64`, each
    /// coefficient then rounded to `f32` (`biquad.CoeffsF32.matched_band_pass_simple_eq`).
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

    /// `|H(e^{jw})|` of coefficients `[b0, b1, b2, a1, a2]`, evaluated in `f64`.
    fn magnitude(c: [f64; 5], w: f64) -> f64 {
        let [b0, b1, b2, a1, a2] = c;
        let (c1, s1) = (libm::cos(w), libm::sin(w));
        let (c2, s2) = (libm::cos(2.0 * w), libm::sin(2.0 * w));
        let n = libm::hypot(b0 + b1 * c1 + b2 * c2, b1 * s1 + b2 * s2);
        n / libm::hypot(1.0 + a1 * c1 + a2 * c2, a1 * s1 + a2 * s2)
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

    fn stable(c: [f64; 5]) -> bool {
        c[4].abs() < 1.0 && c[3].abs() < 1.0 + c[4]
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

    /// Up to Nyquist, the section-4 designs stay within 3.2 dB (low-pass), 2.5 dB (high-pass),
    /// 2.3 dB (band-pass) and 4.0 dB (peaking EQ) of the analog magnitude, and the simpler fits
    /// within 1.5, 5.0 and 1.9 dB. The bilinear transform of the same prototypes is at least
    /// 1.5 times as far away as the section-4 designs, and its low-pass and band-pass are more than 18 dB away at
    /// 0.95 of Nyquist.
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

    /// Over a grid of cutoffs from 0.001 to 0.999 of Nyquist and `Q` from 0.1 to 50, and for the
    /// peaking EQ gains from -60 to 60 dB, every coefficient is finite (no square root got a
    /// negative argument) and the stored `f64` and `f32` poles are inside the unit circle.
    #[test]
    fn finite_and_stable_on_a_grid() {
        let mut i = 0;
        while i <= 100 {
            let f0 = 0.001 * libm::pow(999.0, i as f64 / 100.0);
            let mut j = 0;
            while j <= 50 {
                let q = 0.1 * libm::pow(500.0, j as f64 / 50.0);
                let (f32s, qs) = (f0 as f32, q as f32);
                for k in 0..7 {
                    let c = arr64(ALL[k](f0, FS, q));
                    assert!(c.iter().all(|x| x.is_finite()) && stable(c), "{k} {f0} {q}");
                    let c = arr32(ALL_F32[k](f32s, FS as f32, qs));
                    assert!(c.iter().all(|x| x.is_finite()) && stable(c), "{k} {f0} {q}");
                }
                for db in [-60.0, -40.0, -6.0, -0.1, 0.0, 0.1, 6.0, 40.0, 60.0] {
                    let c = arr64(CoeffsF64::matched_peak(f0, FS, q, db));
                    assert!(
                        c.iter().all(|x| x.is_finite()) && stable(c),
                        "{f0} {q} {db}"
                    );
                    let c = arr32(CoeffsF32::matched_peak(f32s, FS as f32, qs, db as f32));
                    assert!(
                        c.iter().all(|x| x.is_finite()) && stable(c),
                        "{f0} {q} {db}"
                    );
                }
                j += 1;
            }
            i += 1;
        }
    }

    /// At 1 Hz and 48 kHz, rounding makes a square root's argument negative in the matched
    /// low-pass, and puts the `f32` poles on the unit circle.
    #[test]
    fn very_low_cutoffs_can_fail() {
        for q in [0.5, core::f32::consts::FRAC_1_SQRT_2, 2.0, 10.0] {
            let c = CoeffsF64::matched_low_pass(1.0, 48000.0, f64::from(q));
            assert!(c.b0.is_nan(), "{q}");
            for design in &ALL_F32[..3] {
                assert!(!stable(arr32(design(1.0, 48000.0, q))), "{q}");
            }
        }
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
        // At 0 Hz both poles are at z = 1, and the section-4 numerators divide by 0.
        for (k, design) in ALL.into_iter().enumerate() {
            let c = design(0.0, 48000.0, 1.0);
            assert_eq!((c.a1, c.a2), (-2.0, 1.0));
            assert!(k >= 4 || c.b0.is_nan());
        }
        // A tiny `q` overflows `cosh`.
        for design in ALL {
            assert!(!design(1000.0, 48000.0, 1e-5).a1.is_finite());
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
