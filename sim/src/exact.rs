//! Exact absorption probabilities for small `N` by dynamic programming over edge sets.
//!
//! Edge deletions are monotone, so condition on the surviving edge set `E`. The only
//! moves that keep `E` are opinion flips; for fixed `E` they form a small Markov chain
//! on the `2^N` opinion masks, whose absorption probabilities solve a linear system.
//! Deletion moves go to `E \ {e}`, which has one fewer edge, so edge sets are processed
//! in increasing popcount (numeric) order.
//!
//! This is a direct transcription of the Lean transition `stepPMF` and of the event
//! definitions `EventA`/`EventB`/`EventC`, used to validate the Monte Carlo simulator.

#[derive(Clone, Copy, Debug)]
pub struct ExactResult {
    pub p_a: f64,
    pub p_b: f64,
    pub p_c: f64,
}

fn is_connected(n: usize, edges: &[(usize, usize)], em: usize) -> bool {
    let mut seen = vec![false; n];
    let mut stack = vec![0usize];
    seen[0] = true;
    let mut count = 0usize;
    while let Some(u) = stack.pop() {
        count += 1;
        for (ei, &(a, b)) in edges.iter().enumerate() {
            if em & (1usize << ei) == 0 {
                continue;
            }
            let v = if a == u {
                Some(b)
            } else if b == u {
                Some(a)
            } else {
                None
            };
            if let Some(v) = v {
                if !seen[v] {
                    seen[v] = true;
                    stack.push(v);
                }
            }
        }
    }
    count == n
}

/// Gaussian elimination with partial pivoting on an `n x w` augmented matrix
/// (`w = n + nrhs`); the solution columns are written back in place.
fn gauss(a: &mut [f64], n: usize, w: usize) {
    for col in 0..n {
        let mut piv = col;
        let mut best = a[col * w + col].abs();
        for r in (col + 1)..n {
            let v = a[r * w + col].abs();
            if v > best {
                best = v;
                piv = r;
            }
        }
        if best < 1e-300 {
            continue;
        }
        if piv != col {
            for k in col..w {
                a.swap(col * w + k, piv * w + k);
            }
        }
        let d = a[col * w + col];
        for r in (col + 1)..n {
            let f = a[r * w + col] / d;
            if f != 0.0 {
                a[r * w + col] = 0.0;
                for k in (col + 1)..w {
                    a[r * w + k] -= f * a[col * w + k];
                }
            }
        }
    }
    for rhs in 0..(w - n) {
        for i in (0..n).rev() {
            let mut s = a[i * w + n + rhs];
            for j in (i + 1)..n {
                s -= a[i * w + j] * a[j * w + n + rhs];
            }
            a[i * w + n + rhs] = s / a[i * w + i];
        }
    }
}

/// Exact probabilities of `A_N`, `B_N`, `C_N` starting from `balancedInit N`.
///
/// Supports `N <= 8` (the `2^N * 2^(N choose 2)` state space grows quickly); `N = 6`
/// is the largest case used in the test suite.
pub fn exact_absorption(n: usize, q: f64) -> ExactResult {
    assert!((2..=8).contains(&n), "exact solver supports 2 <= N <= 8");
    let edges: Vec<(usize, usize)> = (0..n)
        .flat_map(|u| ((u + 1)..n).map(move |v| (u, v)))
        .collect();
    let m = edges.len();
    let nz = 1usize << n;
    let ne = 1usize << m;
    let bits: Vec<usize> = (0..m).map(|i| 1usize << i).collect();
    let ones: Vec<usize> = (0..nz).map(|z| z.count_ones() as usize).collect();
    let conn: Vec<bool> = (0..ne).map(|e| is_connected(n, &edges, e)).collect();

    let w = nz + 2;
    let mut mat = vec![0.0f64; nz * w];
    let mut fa = vec![0.0f64; ne * nz];
    let mut fb = vec![0.0f64; ne * nz];

    for (em, &is_conn) in conn.iter().enumerate() {
        mat.fill(0.0);
        let base = em * nz;
        for z in 0..nz {
            let row = z * w;
            let mut d = 0usize;
            let mut rhs_a = 0.0f64;
            let mut rhs_b = 0.0f64;
            for (ei, &(u, v)) in edges.iter().enumerate() {
                if em & bits[ei] == 0 {
                    continue;
                }
                let bu = (z >> u) & 1;
                let bv = (z >> v) & 1;
                if bu == bv {
                    continue;
                }
                d += 1;
                mat[row + (z ^ (1usize << u))] -= q * 0.5;
                mat[row + (z ^ (1usize << v))] -= q * 0.5;
                let prev = em ^ bits[ei];
                rhs_a += fa[prev * nz + z];
                rhs_b += fb[prev * nz + z];
            }
            if d == 0 {
                mat[row + z] = 1.0;
                let zmin = ones[z].min(n - ones[z]);
                let connected = is_conn;
                mat[row + nz] = if zmin > 0 && !connected { 1.0 } else { 0.0 };
                mat[row + nz + 1] = if zmin == 0 && !connected { 1.0 } else { 0.0 };
            } else {
                mat[row + z] += d as f64;
                mat[row + nz] += (1.0 - q) * rhs_a;
                mat[row + nz + 1] += (1.0 - q) * rhs_b;
            }
        }
        gauss(&mut mat, nz, w);
        for z in 0..nz {
            fa[base + z] = mat[z * w + nz];
            fb[base + z] = mat[z * w + nz + 1];
        }
    }

    let z0 = (1usize << (n / 2)) - 1;
    let em0 = ne - 1;
    let p_a = fa[em0 * nz + z0];
    let p_b = fb[em0 * nz + z0];
    ExactResult {
        p_a,
        p_b,
        p_c: 1.0 - p_a - p_b,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sim::{trial_seed, Event, Sim};

    fn monte_carlo(n: usize, q: f64, trials: usize, seed: u64) -> (f64, f64, f64, f64, f64, f64) {
        let mut a = 0usize;
        let mut b = 0usize;
        let mut c = 0usize;
        for t in 0..trials {
            let mut s = Sim::new(n);
            s.reset(q, trial_seed(seed, n, q, t));
            match s.run().event {
                Event::A => a += 1,
                Event::B => b += 1,
                Event::C => c += 1,
            }
        }
        let n = trials as f64;
        let (pa, pb, pc) = (a as f64 / n, b as f64 / n, c as f64 / n);
        let se = |p: f64| (p * (1.0 - p) / n).sqrt();
        (pa, pb, pc, se(pa), se(pb), se(pc))
    }

    // Independent reference: dense state enumeration + numpy.linalg.solve in Python.
    #[test]
    fn n4_matches_independent_reference() {
        let r = exact_absorption(4, 0.5);
        assert!(
            (r.p_a - 0.478_104_954_046_581).abs() < 1e-12,
            "pA = {}",
            r.p_a
        );
        assert!(
            (r.p_b - 0.001_428_816_498_563).abs() < 1e-12,
            "pB = {}",
            r.p_b
        );
        assert!(
            (r.p_c - 0.520_466_229_454_856).abs() < 1e-12,
            "pC = {}",
            r.p_c
        );
        assert!((r.p_a + r.p_b + r.p_c - 1.0).abs() < 1e-15);
    }

    #[test]
    fn n4_matches_monte_carlo() {
        let q = 0.5;
        let trials = 50_000usize;
        let exact = exact_absorption(4, q);
        let (pa, pb, pc, sea, seb, sec) = monte_carlo(4, q, trials, 2025);
        assert!(
            (pa - exact.p_a).abs() <= 3.0 * sea + 1e-12,
            "A: mc {pa}, exact {}",
            exact.p_a
        );
        assert!(
            (pb - exact.p_b).abs() <= 3.0 * seb + 1e-12,
            "B: mc {pb}, exact {}",
            exact.p_b
        );
        assert!(
            (pc - exact.p_c).abs() <= 3.0 * sec + 1e-12,
            "C: mc {pc}, exact {}",
            exact.p_c
        );
    }

    #[test]
    fn n6_matches_monte_carlo() {
        let q = 0.5;
        let trials = 50_000usize;
        let exact = exact_absorption(6, q);
        let (pa, pb, pc, sea, seb, sec) = monte_carlo(6, q, trials, 777);
        assert!(
            (pa - exact.p_a).abs() <= 3.0 * sea + 1e-12,
            "A: mc {pa}, exact {}",
            exact.p_a
        );
        assert!(
            (pb - exact.p_b).abs() <= 3.0 * seb + 1e-12,
            "B: mc {pb}, exact {}",
            exact.p_b
        );
        assert!(
            (pc - exact.p_c).abs() <= 3.0 * sec + 1e-12,
            "C: mc {pc}, exact {}",
            exact.p_c
        );
    }
}
