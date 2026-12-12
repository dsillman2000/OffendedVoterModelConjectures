//! Fast Monte Carlo simulation of the offended voter model on the complete graph `K_N`.
//!
//! Model (Lean: `EJP/P25_EJP1465/State.lean`, `Dynamics.lean`):
//! * state `(Z, E)`: opinion-1 set `Z`, surviving edge set `E`;
//! * initial state `balancedInit N`: `K_N` with `floor(N/2)` opinion-1 vertices;
//! * one step: pick a surviving **discordant** edge uniformly at random; with
//!   probability `q/2` the opinion-0 endpoint adopts 1, with probability `q/2` the
//!   opinion-1 endpoint adopts 0, with probability `1-q` the edge is deleted;
//! * absorbed when no discordant edge remains;
//! * `A_N`: absorbed, `zMin > 0` (segregation); `B_N`: absorbed, `zMin = 0`, graph
//!   disconnected; `C_N`: absorbed, `zMin = 0`, graph connected.
//!
//! Data structures (all O(1) per edge insertion/removal):
//! * `discordant: Vec<(u16, u16)>` with a flat `disc_pos: Vec<u32>` position table;
//! * per-vertex adjacency `adj: Vec<Vec<u16>>` with a flat `adj_pos: Vec<u32>` table;
//! * a flip of `u` touches only `deg(u)` neighbours and toggles each incident edge's
//!   discordance status, updating both tables in O(1) per neighbour;
//! * BFS scratch buffers are reused across trials (per rayon worker, via `map_init`).

use rand::rngs::SmallRng;
use rand::{Rng, SeedableRng};

pub const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    A,
    B,
    C,
}

/// Diagnostics recorded when the deletion count first reaches 25/50/75/90% of the
/// initial edge count, while the chain is still unabsorbed.
#[derive(Clone, Copy, Debug, Default)]
pub struct Checkpoint {
    /// Minimum degree / (N-1).
    pub min_deg: f64,
    /// Maximum degree / (N-1).
    pub max_deg: f64,
    /// `actual discordant edges / expected discordant edges` under a uniform random
    /// surviving graph with the same `|E|` and `zMin`; `NaN` when undefined.
    pub cut_ratio: f64,
    /// Minimum over unordered pairs of `codeg(u,v) / ((N-2) p^2)`.
    pub codeg_min: f64,
    /// Maximum over unordered pairs of `codeg(u,v) / ((N-2) p^2)`.
    pub codeg_max: f64,
    /// Mean normalized codegree over same-opinion pairs.
    pub codeg_same_mean: f64,
    /// Maximum normalized codegree over same-opinion pairs.
    pub codeg_same_max: f64,
    /// Mean normalized codegree over opposite-opinion pairs.
    pub codeg_opp_mean: f64,
    /// Maximum normalized codegree over opposite-opinion pairs.
    pub codeg_opp_max: f64,
    /// Fraction of unordered pairs with zero common neighbors.
    pub codeg_zero_frac: f64,
    /// Number of connected components of the surviving graph.
    pub components: u32,
}

#[derive(Clone, Copy, Debug, Default)]
struct CodegreeStats {
    min: f64,
    max: f64,
    same_mean: f64,
    same_max: f64,
    opp_mean: f64,
    opp_max: f64,
    zero_frac: f64,
}

#[derive(Clone, Debug)]
pub struct TrialOutcome {
    pub event: Event,
    pub steps: u64,
    pub deletions: u64,
    pub components: u32,
    /// Second-largest connected component (the largest component excluding the giant).
    pub second_largest: u32,
    pub live_edges: u64,
    pub z_min: u32,
    pub checkpoints: [Option<Checkpoint>; 4],
}

/// Deterministic per-trial seeding (SplitMix64 mixing of seed, N, q bits and trial index).
pub fn trial_seed(base: u64, n: usize, q: f64, trial: usize) -> u64 {
    let mut h = base;
    h = splitmix64(h ^ (n as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
    h = splitmix64(h ^ q.to_bits().wrapping_mul(0xBF58_476D_1CE4_E5B9));
    splitmix64(h ^ (trial as u64).wrapping_mul(0x94D0_49BB_1331_11EB))
}

#[inline]
fn splitmix64(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9E37_79B9_7F4A_7C15);
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// One reusable simulation workspace. `reset` rebuilds the complete graph; `run`
/// simulates one trial to absorption.
pub struct Sim {
    pub n: usize,
    nn: usize,
    pub q: f64,
    opinions: Vec<bool>,
    z: usize,
    adj: Vec<Vec<u16>>,
    adj_pos: Vec<u32>,
    discordant: Vec<(u16, u16)>,
    disc_pos: Vec<u32>,
    live_edges: u64,
    total_edges: u64,
    deletions: u64,
    // BFS scratch
    visited: Vec<u32>,
    queue: Vec<u16>,
    comp_sizes: Vec<u32>,
    stamp: u32,
    // checkpoints
    next_cp: usize,
    cp_at: [u64; 4],
    checkpoints: [Option<Checkpoint>; 4],
    // codegree diagnostics (bitset adjacency, built only at checkpoints)
    codeg_words: usize,
    codeg_bits: Vec<u64>,
    /// Skip codegree diagnostics above this `N` (they are quadratic in `N`).
    pub codegree_max_n: usize,
    rng: SmallRng,
}

impl Sim {
    pub fn new(n: usize) -> Self {
        assert!(n >= 2 && n <= u16::MAX as usize, "N must be in 2..=65535");
        Self {
            n,
            nn: n * n,
            q: 0.0,
            opinions: Vec::with_capacity(n),
            z: 0,
            adj: Vec::with_capacity(n),
            adj_pos: Vec::with_capacity(n * n),
            discordant: Vec::new(),
            disc_pos: Vec::with_capacity(n * n),
            live_edges: 0,
            total_edges: 0,
            deletions: 0,
            visited: vec![0; n],
            queue: Vec::with_capacity(n),
            comp_sizes: Vec::with_capacity(n),
            stamp: 0,
            next_cp: 0,
            cp_at: [0; 4],
            checkpoints: [None; 4],
            codeg_words: (n + 63) / 64,
            codeg_bits: vec![0u64; n * ((n + 63) / 64)],
            codegree_max_n: 2048,
            rng: SmallRng::seed_from_u64(0),
        }
    }

    pub fn reset(&mut self, q: f64, seed: u64) {
        assert!((0.0..=1.0).contains(&q));
        let n = self.n;
        self.q = q;
        self.rng = SmallRng::seed_from_u64(seed);
        self.z = n / 2;
        self.opinions.clear();
        self.opinions.resize(n, false);
        for o in self.opinions.iter_mut().take(n / 2) {
            *o = true;
        }

        // Complete graph adjacency (both directions) and its position table.
        self.adj.clear();
        self.adj.resize_with(n, Vec::new);
        for u in 0..n {
            self.adj[u].clear();
            self.adj[u].reserve(n.saturating_sub(1));
        }
        self.adj_pos.clear();
        self.adj_pos.resize(self.nn, NONE);
        for u in 0..n {
            for v in 0..n {
                if u != v {
                    self.adj_pos[u * n + v] = self.adj[u].len() as u32;
                    self.adj[u].push(v as u16);
                }
            }
        }

        self.total_edges = (n as u64) * ((n - 1) as u64) / 2;
        self.live_edges = self.total_edges;
        self.deletions = 0;

        // Initially discordant edges (u < v).
        self.discordant.clear();
        self.disc_pos.clear();
        self.disc_pos.resize(self.nn, NONE);
        for u in 0..n {
            for v in (u + 1)..n {
                if self.opinions[u] != self.opinions[v] {
                    self.push_discordant(u, v);
                }
            }
        }

        self.visited.iter_mut().for_each(|x| *x = 0);
        self.stamp = 0;
        self.queue.clear();
        self.comp_sizes.clear();

        // Thresholds: first deletion count reaching 25/50/75/90% of the edges.
        let m = self.total_edges as f64;
        self.cp_at = [
            (0.25 * m).round() as u64,
            (0.50 * m).round() as u64,
            (0.75 * m).round() as u64,
            (0.90 * m).round() as u64,
        ];
        self.next_cp = 0;
        self.checkpoints = [None; 4];
    }

    #[inline]
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn absorbed(&self) -> bool {
        self.discordant.is_empty()
    }

    #[cfg_attr(not(test), allow(dead_code))]
    pub fn discordant_count(&self) -> usize {
        self.discordant.len()
    }

    #[cfg_attr(not(test), allow(dead_code))]
    pub fn live_edges(&self) -> u64 {
        self.live_edges
    }

    #[cfg_attr(not(test), allow(dead_code))]
    pub fn total_edges(&self) -> u64 {
        self.total_edges
    }

    #[cfg_attr(not(test), allow(dead_code))]
    pub fn z_count(&self) -> usize {
        self.z
    }

    pub fn z_min(&self) -> usize {
        self.z.min(self.n - self.z)
    }

    #[cfg_attr(not(test), allow(dead_code))]
    pub fn opinions(&self) -> &[bool] {
        &self.opinions
    }

    #[cfg_attr(not(test), allow(dead_code))]
    pub fn edge_present(&self, u: usize, v: usize) -> bool {
        self.adj_pos[u * self.n + v] != NONE
    }

    #[inline]
    fn push_discordant(&mut self, u: usize, v: usize) {
        let (a, b) = if u < v { (u, v) } else { (v, u) };
        let key = a * self.n + b;
        debug_assert_eq!(self.disc_pos[key], NONE);
        self.disc_pos[key] = self.discordant.len() as u32;
        self.discordant.push((a as u16, b as u16));
    }

    #[inline]
    fn remove_discordant(&mut self, u: usize, v: usize) {
        let (a, b) = if u < v { (u, v) } else { (v, u) };
        let key = a * self.n + b;
        let pos = self.disc_pos[key];
        if pos == NONE {
            return;
        }
        let last = self.discordant.len() - 1;
        if pos as usize != last {
            let moved = self.discordant[last];
            self.discordant[pos as usize] = moved;
            let mkey = moved.0 as usize * self.n + moved.1 as usize;
            self.disc_pos[mkey] = pos;
        }
        self.discordant.pop();
        self.disc_pos[key] = NONE;
    }

    #[inline]
    fn remove_adj(&mut self, u: usize, v: usize) {
        let key = u * self.n + v;
        let pos = self.adj_pos[key];
        if pos == NONE {
            return;
        }
        let last = self.adj[u].len() - 1;
        if pos as usize != last {
            let w = self.adj[u][last] as usize;
            self.adj[u][pos as usize] = w as u16;
            self.adj_pos[u * self.n + w] = pos;
        }
        self.adj[u].pop();
        self.adj_pos[key] = NONE;
    }

    #[inline]
    fn delete_edge(&mut self, u: usize, v: usize) {
        self.remove_discordant(u, v);
        self.remove_adj(u, v);
        self.remove_adj(v, u);
        self.live_edges -= 1;
        self.deletions += 1;
        while self.next_cp < 4 && self.deletions >= self.cp_at[self.next_cp] {
            if !self.discordant.is_empty() {
                let cp = self.checkpoint();
                self.checkpoints[self.next_cp] = Some(cp);
            }
            self.next_cp += 1;
        }
    }

    /// Flip `u` to the opposite opinion. Every incident surviving edge toggles its
    /// discordance status, so only `adj[u]` is touched.
    fn flip(&mut self, u: usize) {
        let new = !self.opinions[u];
        self.opinions[u] = new;
        let deg = self.adj[u].len();
        for i in 0..deg {
            let v = self.adj[u][i] as usize;
            if self.opinions[v] == new {
                // Was discordant, now concordant.
                self.remove_discordant(u, v);
            } else {
                // Was concordant, now discordant.
                self.push_discordant(u, v);
            }
        }
        if new {
            self.z += 1;
        } else {
            self.z -= 1;
        }
    }

    fn checkpoint(&mut self) -> Checkpoint {
        let n = self.n;
        let (components, _) = self.component_stats();
        let mut min_deg = usize::MAX;
        let mut max_deg = 0usize;
        for u in 0..n {
            let d = self.adj[u].len();
            min_deg = min_deg.min(d);
            max_deg = max_deg.max(d);
        }
        let denom = (n.saturating_sub(1)).max(1) as f64;
        let p = self.live_edges as f64 / self.total_edges as f64;
        let zmin = self.z_min();
        let expected = p * (zmin * (n - zmin)) as f64;
        let cut_ratio = if expected > 0.0 {
            self.discordant.len() as f64 / expected
        } else {
            f64::NAN
        };
        let codeg = self.codegree_stats(p);
        Checkpoint {
            min_deg: min_deg as f64 / denom,
            max_deg: max_deg as f64 / denom,
            cut_ratio,
            codeg_min: codeg.map_or(f64::NAN, |c| c.min),
            codeg_max: codeg.map_or(f64::NAN, |c| c.max),
            codeg_same_mean: codeg.map_or(f64::NAN, |c| c.same_mean),
            codeg_same_max: codeg.map_or(f64::NAN, |c| c.same_max),
            codeg_opp_mean: codeg.map_or(f64::NAN, |c| c.opp_mean),
            codeg_opp_max: codeg.map_or(f64::NAN, |c| c.opp_max),
            codeg_zero_frac: codeg.map_or(f64::NAN, |c| c.zero_frac),
            components,
        }
    }

    /// Normalized common-neighbor statistics at a checkpoint. Codegrees are
    /// computed from a bitset copy of the surviving adjacency matrix, so this is
    /// `O(N^2 * ceil(N/64))` and is only called at the four deletion checkpoints.
    fn codegree_stats(&mut self, p: f64) -> Option<CodegreeStats> {
        let n = self.n;
        if n < 3 || n > self.codegree_max_n || !(p > 0.0) {
            return None;
        }
        let words = self.codeg_words;
        self.codeg_bits.fill(0);
        for u in 0..n {
            let row = &mut self.codeg_bits[u * words..(u + 1) * words];
            for &v in &self.adj[u] {
                let v = v as usize;
                row[v >> 6] |= 1u64 << (v & 63);
            }
        }

        let denom = (n - 2) as f64 * p * p;
        let mut min = f64::INFINITY;
        let mut max = f64::NEG_INFINITY;
        let mut same_sum = 0.0f64;
        let mut same_max = f64::NEG_INFINITY;
        let mut same_n = 0usize;
        let mut opp_sum = 0.0f64;
        let mut opp_max = f64::NEG_INFINITY;
        let mut opp_n = 0usize;
        let mut zero = 0usize;
        let mut total = 0usize;

        for u in 0..n {
            let row_u = &self.codeg_bits[u * words..(u + 1) * words];
            let same_u = self.opinions[u];
            for v in (u + 1)..n {
                let row_v = &self.codeg_bits[v * words..(v + 1) * words];
                let mut common = 0u32;
                for w in 0..words {
                    common += (row_u[w] & row_v[w]).count_ones();
                }
                total += 1;
                if common == 0 {
                    zero += 1;
                }
                let value = common as f64 / denom;
                min = min.min(value);
                max = max.max(value);
                if self.opinions[v] == same_u {
                    same_sum += value;
                    same_max = same_max.max(value);
                    same_n += 1;
                } else {
                    opp_sum += value;
                    opp_max = opp_max.max(value);
                    opp_n += 1;
                }
            }
        }

        Some(CodegreeStats {
            min,
            max,
            same_mean: if same_n > 0 {
                same_sum / same_n as f64
            } else {
                f64::NAN
            },
            same_max: if same_n > 0 { same_max } else { f64::NAN },
            opp_mean: if opp_n > 0 {
                opp_sum / opp_n as f64
            } else {
                f64::NAN
            },
            opp_max: if opp_n > 0 { opp_max } else { f64::NAN },
            zero_frac: if total > 0 {
                zero as f64 / total as f64
            } else {
                f64::NAN
            },
        })
    }

    /// One step of the chain. Precondition: not absorbed.
    #[inline]
    pub fn step(&mut self) {
        debug_assert!(!self.discordant.is_empty());
        let i = self.rng.gen_range(0..self.discordant.len());
        let (u, v) = self.discordant[i];
        let (u, v) = (u as usize, v as usize);
        let q = self.q;
        let r: f64 = self.rng.gen();
        let half = q * 0.5;
        if r < half {
            // adoptOne: the opinion-0 endpoint adopts 1.
            let w = if self.opinions[u] { v } else { u };
            self.flip(w);
        } else if r < q {
            // adoptZero: the opinion-1 endpoint adopts 0.
            let w = if self.opinions[u] { u } else { v };
            self.flip(w);
        } else {
            self.delete_edge(u, v);
        }
    }

    /// Connected components of the surviving graph: `(count, second_largest)`.
    fn component_stats(&mut self) -> (u32, u32) {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.visited.iter_mut().for_each(|x| *x = 0);
            self.stamp = 1;
        }
        self.comp_sizes.clear();
        let n = self.n;
        for s in 0..n {
            if self.visited[s] == self.stamp {
                continue;
            }
            self.queue.clear();
            self.queue.push(s as u16);
            self.visited[s] = self.stamp;
            let mut head = 0usize;
            while head < self.queue.len() {
                let u = self.queue[head] as usize;
                head += 1;
                let deg = self.adj[u].len();
                for i in 0..deg {
                    let v = self.adj[u][i] as usize;
                    if self.visited[v] != self.stamp {
                        self.visited[v] = self.stamp;
                        self.queue.push(v as u16);
                    }
                }
            }
            self.comp_sizes.push(self.queue.len() as u32);
        }
        let mut largest = 0u32;
        let mut second = 0u32;
        for &s in &self.comp_sizes {
            if s > largest {
                second = largest;
                largest = s;
            } else if s > second {
                second = s;
            }
        }
        (self.comp_sizes.len() as u32, second)
    }

    /// Classify an absorbed state.
    pub fn classify(&mut self) -> (Event, u32, u32) {
        debug_assert!(self.discordant.is_empty());
        let (components, second) = self.component_stats();
        let zmin = self.z_min();
        let event = if zmin == 0 {
            if components == 1 {
                Event::C
            } else {
                Event::B
            }
        } else {
            Event::A
        };
        (event, components, second)
    }

    /// Simulate one trial to absorption.
    pub fn run(&mut self) -> TrialOutcome {
        let mut steps = 0u64;
        while !self.discordant.is_empty() {
            self.step();
            steps += 1;
        }
        let (event, components, second_largest) = self.classify();
        TrialOutcome {
            event,
            steps,
            deletions: self.deletions,
            components,
            second_largest,
            live_edges: self.live_edges,
            z_min: self.z_min() as u32,
            checkpoints: self.checkpoints,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;

    #[test]
    fn invariants_hold_on_every_trial() {
        for &n in &[2usize, 4, 6, 11, 20] {
            for &q in &[0.05f64, 0.5, 0.9] {
                for seed in 0..40u64 {
                    let mut sim = Sim::new(n);
                    sim.reset(q, trial_seed(12345, n, q, seed as usize));
                    let out = sim.run();
                    assert!(sim.absorbed(), "not absorbed");
                    assert_eq!(out.deletions + out.live_edges, sim.total_edges());
                    assert_eq!(out.components, sim.classify().1);
                    match out.event {
                        Event::A => {
                            assert!(out.z_min > 0, "A with zMin = 0");
                            assert!(out.components > 1, "A with connected graph");
                        }
                        Event::B => {
                            assert_eq!(out.z_min, 0);
                            assert!(out.components > 1);
                        }
                        Event::C => {
                            assert_eq!(out.z_min, 0);
                            assert_eq!(out.components, 1);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn codegree_normalization_on_complete_graph() {
        // On K_N every pair has N-2 common neighbors and p = 1, so the normalized
        // codegree is exactly 1, for both same- and opposite-opinion pairs.
        let n = 6usize;
        let mut sim = Sim::new(n);
        sim.reset(0.0, 1);
        let cp = sim.checkpoint();
        assert!((cp.codeg_min - 1.0).abs() < 1e-12, "min = {}", cp.codeg_min);
        assert!((cp.codeg_max - 1.0).abs() < 1e-12, "max = {}", cp.codeg_max);
        assert!((cp.codeg_same_mean - 1.0).abs() < 1e-12);
        assert!((cp.codeg_same_max - 1.0).abs() < 1e-12);
        assert!((cp.codeg_opp_mean - 1.0).abs() < 1e-12);
        assert!((cp.codeg_opp_max - 1.0).abs() < 1e-12);
    }

    #[test]
    fn codegree_bitset_matches_adjacency_intersection() {
        let n = 20usize;
        let mut sim = Sim::new(n);
        sim.reset(0.35, 7);
        for _ in 0..60 {
            if sim.absorbed() {
                break;
            }
            sim.step();
        }
        if sim.absorbed() {
            return;
        }
        let cp = sim.checkpoint();
        let p = sim.live_edges as f64 / sim.total_edges as f64;
        let denom = (n - 2) as f64 * p * p;
        let mut min = f64::INFINITY;
        let mut max = f64::NEG_INFINITY;
        for u in 0..n {
            for v in (u + 1)..n {
                let mut common = 0usize;
                for &w in &sim.adj[u] {
                    let w = w as usize;
                    if w != v && sim.edge_present(v, w) {
                        common += 1;
                    }
                }
                let value = common as f64 / denom;
                min = min.min(value);
                max = max.max(value);
            }
        }
        assert!(
            (cp.codeg_min - min).abs() < 1e-12,
            "{} vs {}",
            cp.codeg_min,
            min
        );
        assert!(
            (cp.codeg_max - max).abs() < 1e-12,
            "{} vs {}",
            cp.codeg_max,
            max
        );
    }

    #[test]
    fn codegree_skipped_below_three_vertices() {
        let mut sim = Sim::new(2);
        sim.reset(0.5, 0);
        let cp = sim.checkpoint();
        assert!(cp.codeg_min.is_nan());
        assert!(cp.codeg_max.is_nan());
    }

    #[test]
    fn one_step_distribution_matches_enumeration() {
        // N = 4, balanced complete graph, q = 0.5: enumerate the exact one-step law
        // and compare with 200_000 samples from the optimized step routine.
        let n = 4usize;
        let q = 0.5f64;
        let mut sim = Sim::new(n);
        sim.reset(q, 0);

        // Enumerate discordant edges of the initial state.
        let mut disc = Vec::new();
        for u in 0..n {
            for v in (u + 1)..n {
                if sim.opinions[u] != sim.opinions[v] && sim.edge_present(u, v) {
                    disc.push((u, v));
                }
            }
        }
        assert_eq!(disc.len(), 4);

        // (opinion mask, edge mask) -> probability
        let mut expected: HashMap<(u32, u64), f64> = HashMap::new();
        let edge_index = |u: usize, v: usize| -> usize {
            let mut k = 0;
            for a in 0..n {
                for b in (a + 1)..n {
                    if a == u && b == v {
                        return k;
                    }
                    k += 1;
                }
            }
            unreachable!()
        };
        let full_edges: u64 = (1u64 << (n * (n - 1) / 2)) - 1;
        for &(u, v) in &disc {
            let zu = |o: &[bool], w: usize| {
                let mut m = 0u32;
                for (i, &b) in o.iter().enumerate() {
                    if b {
                        m |= 1 << i;
                    }
                }
                m ^ (1 << w)
            };
            for &(w, p) in &[(u, q / 2.0), (v, q / 2.0)] {
                let m = zu(sim.opinions(), w);
                *expected.entry((m, full_edges)).or_insert(0.0) += p / disc.len() as f64;
            }
            let em = full_edges & !(1u64 << edge_index(u, v));
            let m = sim
                .opinions()
                .iter()
                .enumerate()
                .fold(0u32, |acc, (i, &b)| if b { acc | (1 << i) } else { acc });
            *expected.entry((m, em)).or_insert(0.0) += (1.0 - q) / disc.len() as f64;
        }

        let trials = 200_000usize;
        let mut counts: HashMap<(u32, u64), usize> = HashMap::new();
        for t in 0..trials {
            let mut s = Sim::new(n);
            s.reset(q, t as u64 * 2 + 1);
            s.step();
            let m =
                s.opinions().iter().enumerate().fold(
                    0u32,
                    |acc, (i, &b)| {
                        if b {
                            acc | (1 << i)
                        } else {
                            acc
                        }
                    },
                );
            let mut em = 0u64;
            let mut k = 0;
            for a in 0..n {
                for b in (a + 1)..n {
                    if s.edge_present(a, b) {
                        em |= 1 << k;
                    }
                    k += 1;
                }
            }
            *counts.entry((m, em)).or_insert(0) += 1;
        }

        for (state, p) in &expected {
            let c = counts.get(state).copied().unwrap_or(0) as f64;
            let mean = p * trials as f64;
            let sd = (trials as f64 * p * (1.0 - p)).sqrt();
            assert!(
                (c - mean).abs() <= 5.0 * sd + 1e-9,
                "state {state:?}: got {c}, expected {mean} (sd {sd})"
            );
        }
        // No unexpected states.
        for (state, c) in &counts {
            assert!(
                expected.contains_key(state),
                "unexpected state {state:?} ({c})"
            );
        }
    }

    #[test]
    fn cut_ratio_formula_is_unbiased() {
        // For a uniform random graph with M edges and z opinion-1 vertices, the
        // expected discordant count is M * z*(N-z)/C(N,2) = p * z*(N-z), p = M/C(N,2).
        // The checkpoint formula uses p * zMin*(N-zMin); this test checks there is no
        // factor-of-2 error (which would make a uniform graph report 0.5).
        let n = 60usize;
        let z = 30usize;
        let p = 0.3f64;
        let trials = 5000usize;
        let mut rng = SmallRng::seed_from_u64(12345);
        let mut sum = 0.0f64;
        for _ in 0..trials {
            let mut d = 0usize;
            for u in 0..n {
                for v in (u + 1)..n {
                    if rng.gen::<f64>() < p && (u < z) != (v < z) {
                        d += 1;
                    }
                }
            }
            sum += d as f64;
        }
        let expected = p * (z * (n - z)) as f64;
        let se = (p * (1.0 - p) * (z * (n - z)) as f64 / trials as f64).sqrt();
        let mean = sum / trials as f64;
        assert!(
            (mean - expected).abs() < 5.0 * se + 1e-9,
            "cut expectation biased: mean {mean}, expected {expected}"
        );
    }

    #[test]
    fn partition_counts_sum() {
        let n = 6usize;
        let q = 0.5f64;
        let trials = 3000usize;
        let mut a = 0;
        let mut b = 0;
        let mut c = 0;
        for t in 0..trials {
            let mut s = Sim::new(n);
            s.reset(q, trial_seed(7, n, q, t));
            match s.run().event {
                Event::A => a += 1,
                Event::B => b += 1,
                Event::C => c += 1,
            }
        }
        assert_eq!(a + b + c, trials);
    }

    #[test]
    fn full_deletion_limit_is_absorbed() {
        // q = 0: every step deletes the chosen discordant edge, so the process must
        // terminate with no discordant edges and at least one deletion.
        let n = 30usize;
        let mut s = Sim::new(n);
        s.reset(0.0, 99);
        let out = s.run();
        assert!(s.absorbed());
        assert!(out.deletions > 0);
        assert_eq!(out.deletions + out.live_edges, s.total_edges());
    }
}
