//! The corrected survival series `S(x)` and the printed (typo) series `b(x)`.
//!
//! Lean source: `EJP/P25_EJP1465/Series.lean`.
//!
//! ```text
//! sTerm x j = (-1)^j / (2j+1) * exp(-(pi^2/2) * (2j+1)^2 * x)
//! S x       = (4/pi) * sum_j sTerm x j
//! bTerm x j = (-1)^j / (2j+1) * exp(-(pi^2/2) * (j+1)^2 * x)
//! b x       = (4/pi) * sum_j bTerm x j
//! ```
//!
//! Both series are alternating with terms decaying super-exponentially for `x > 0`,
//! so a direct f64 summation is accurate to ~1e-15 for the `x` used by the simulator.

use std::f64::consts::PI;

/// The `j`-th signed term of `S(x)` (without the `4/pi` prefactor).
#[inline]
pub fn s_term(x: f64, j: usize) -> f64 {
    let k = (2 * j + 1) as f64;
    let sign = if j.is_multiple_of(2) { 1.0 } else { -1.0 };
    sign / k * (-(PI * PI / 2.0) * k * k * x).exp()
}

/// The `j`-th signed term of the printed series `b(x)` (without the `4/pi` prefactor).
#[inline]
#[cfg_attr(not(test), allow(dead_code))]
pub fn b_term(x: f64, j: usize) -> f64 {
    let k = (2 * j + 1) as f64;
    let sign = if j.is_multiple_of(2) { 1.0 } else { -1.0 };
    sign / k * (-(PI * PI / 2.0) * (j as f64 + 1.0) * (j as f64 + 1.0) * x).exp()
}

fn tsum(term: impl Fn(usize) -> f64) -> f64 {
    let mut sum = 0.0;
    let mut j = 0usize;
    let mut prev_abs = f64::INFINITY;
    loop {
        let t = term(j);
        sum += t;
        let a = t.abs();
        // Stop once the terms have collapsed; the alternating-series remainder is
        // bounded by the first omitted term.
        if (a < 1e-18 && a <= prev_abs) || a == 0.0 || j >= 2_000_000 {
            break;
        }
        prev_abs = a;
        j += 1;
    }
    sum
}

/// Corrected survival function `S(x) = (4/pi) * sum_j sTerm x j`.
/// `S(0) = 1` and `S(x) -> 0` as `x -> infinity`.
pub fn s_value(x: f64) -> f64 {
    if x <= 0.0 {
        return 1.0;
    }
    (4.0 / PI) * tsum(|j| s_term(x, j))
}

/// Printed (typo) series `b(x) = (4/pi) * sum_j bTerm x j`.
#[cfg_attr(not(test), allow(dead_code))]
pub fn b_value(x: f64) -> f64 {
    if x <= 0.0 {
        return 1.0;
    }
    (4.0 / PI) * tsum(|j| b_term(x, j))
}

#[cfg(test)]
mod tests {
    use super::*;

    // Reference values computed with mpmath at 40 decimal digits.
    const S_HALF: f64 = 0.107_977_044_444_109_01;
    const B_HALF: f64 = 0.107_955_092_596_154_72;
    const S_HUNDREDTH: f64 = 0.999_998_853_393_712_5;

    #[test]
    fn s_half_matches_reference() {
        assert!(
            (s_value(0.5) - S_HALF).abs() < 1e-14,
            "S(1/2) = {}",
            s_value(0.5)
        );
    }

    #[test]
    fn s_half_exceeds_b_half() {
        let gap = s_value(0.5) - b_value(0.5);
        // mpmath: S(1/2) - b(1/2) = 2.195184795429767e-5
        assert!(
            (gap - 2.195_184_795_429_767e-5).abs() < 1e-15,
            "gap = {gap}"
        );
        assert!(gap > 0.0);
    }

    #[test]
    fn s_tends_to_one_at_zero() {
        // S(1e-3) is 1 - 1.1e-41, i.e. exactly 1 in f64.
        assert!((s_value(1e-3) - 1.0).abs() < 1e-12);
        // S(1e-2) = 1 - 1.1466063e-6 (mpmath).
        assert!((s_value(1e-2) - S_HUNDREDTH).abs() < 1e-13);
        assert!(s_value(1e-2) <= 1.0);
    }

    #[test]
    fn s_tends_to_zero_at_infinity() {
        // S(10) = 4.71e-22 (mpmath).
        assert!(s_value(10.0) < 1e-12);
        assert!(s_value(10.0) > 0.0);
    }

    #[test]
    fn s_is_decreasing() {
        let xs = [1e-3, 1e-2, 0.05, 0.1, 0.25, 0.5, 1.0, 2.0, 5.0];
        for w in xs.windows(2) {
            assert!(s_value(w[1]) < s_value(w[0]), "S not decreasing at {:?}", w);
        }
    }

    #[test]
    fn b_matches_reference_at_half() {
        assert!(
            (b_value(0.5) - B_HALF).abs() < 1e-14,
            "b(1/2) = {}",
            b_value(0.5)
        );
    }
}
