//! `ovmodel-sim`: Monte Carlo stress test of Conjectures 4.1 and 4.2 of
//! Eichhorn–Hermann–Seiler, *The offended voter model* (EJP 31 (2026), paper 4).
//!
//! The model and the event definitions are transcribed from the Lean formalization:
//! `EJP/P25_EJP1465/State.lean` (`balancedInit`, `EventA/B/C`), `Dynamics.lean`
//! (`stepPMF`) and `Series.lean` (`S`).

mod exact;
mod series;
mod sim;

use clap::Parser;
use rayon::prelude::*;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::PathBuf;
use std::time::Instant;

use exact::exact_absorption;
use series::s_value;
use sim::{trial_seed, Event, Sim, TrialOutcome};

const CHECKPOINTS: [f64; 4] = [0.25, 0.50, 0.75, 0.90];

#[derive(Parser, Debug)]
#[command(
    name = "ovmodel-sim",
    version,
    about = "Monte Carlo simulator for the offended voter model"
)]
struct Cli {
    /// Comma-separated population sizes N.
    #[arg(long, default_value = "100,200,400,800")]
    ns: String,
    /// Comma-separated voting probabilities q.
    #[arg(long, default_value = "0.05,0.1,0.25,0.5,0.75,0.9")]
    qs: String,
    /// Trials per (N, q).
    #[arg(long, default_value_t = 1000)]
    trials: usize,
    /// Base random seed; per-trial seeds are derived deterministically.
    #[arg(long, default_value_t = 42)]
    seed: u64,
    /// Write per-(N, q) aggregated statistics to this CSV file.
    #[arg(long)]
    csv: Option<PathBuf>,
    /// N at or above which `--trials-large` is used.
    #[arg(long, default_value_t = 800)]
    large_n_threshold: usize,
    /// Trials per (N, q) for N >= `--large-n-threshold` (defaults to `--trials`).
    #[arg(long)]
    trials_large: Option<usize>,
    /// Optional exact-DP check for small N (comma-separated), e.g. `--exact 4,6`.
    #[arg(long)]
    exact: Option<String>,
    /// Skip codegree diagnostics for N above this threshold (quadratic cost).
    #[arg(long, default_value_t = 2048)]
    codegree_max_n: usize,
    /// Rayon worker threads (0 = rayon default).
    #[arg(long, default_value_t = 0)]
    threads: usize,
}

fn parse_usizes(s: &str) -> Result<Vec<usize>, String> {
    s.split(',')
        .map(|p| {
            p.trim()
                .parse::<usize>()
                .map_err(|e| format!("bad integer {p:?}: {e}"))
        })
        .collect()
}

fn parse_floats(s: &str) -> Result<Vec<f64>, String> {
    s.split(',')
        .map(|p| {
            p.trim()
                .parse::<f64>()
                .map_err(|e| format!("bad float {p:?}: {e}"))
        })
        .collect()
}

#[derive(Clone, Debug, Default)]
struct Agg {
    n: usize,
    q: f64,
    trials: usize,
    a: usize,
    b: usize,
    c: usize,
    sum_steps: f64,
    sum_deletions: f64,
    sum_edge_frac_a: f64,
    sum_zmin_frac_a: f64,
    sum_components_b: f64,
    sum_second_b: f64,
    cp_n: [usize; 4],
    cut_n: [usize; 4],
    cut_sum: [f64; 4],
    min_deg_sum: [f64; 4],
    max_deg_sum: [f64; 4],
    codeg_n: [usize; 4],
    codeg_min_sum: [f64; 4],
    codeg_min_global: [f64; 4],
    codeg_max_sum: [f64; 4],
    codeg_max_global: [f64; 4],
    codeg_same_sum: [f64; 4],
    codeg_same_max_sum: [f64; 4],
    codeg_opp_sum: [f64; 4],
    codeg_opp_max_sum: [f64; 4],
    cp_connected: [usize; 4],
    components_sum: [u64; 4],
    components_max: [u32; 4],
    zero_frac_sum: [f64; 4],
    zero_frac_n: [usize; 4],
    zero_fracs: [Vec<f64>; 4],
    a_edge_fracs: Vec<f64>,
    a_ge_dense: [usize; 3],
}

impl Agg {
    fn new(n: usize, q: f64) -> Self {
        Self {
            n,
            q,
            codeg_min_global: [f64::INFINITY; 4],
            codeg_max_global: [f64::NEG_INFINITY; 4],
            zero_fracs: std::array::from_fn(|_| Vec::new()),
            ..Default::default()
        }
    }

    fn add(&mut self, t: &TrialOutcome) {
        self.trials += 1;
        self.sum_steps += t.steps as f64;
        self.sum_deletions += t.deletions as f64;
        match t.event {
            Event::A => {
                self.a += 1;
                let frac = t.live_edges as f64 / (self.n * (self.n - 1) / 2) as f64;
                self.sum_edge_frac_a += frac;
                self.sum_zmin_frac_a += t.z_min as f64 / self.n as f64;
                self.a_edge_fracs.push(frac);
                for (i, thr) in [0.05f64, 0.01, 0.001].iter().enumerate() {
                    if frac >= *thr {
                        self.a_ge_dense[i] += 1;
                    }
                }
            }
            Event::B => {
                self.b += 1;
                self.sum_components_b += t.components as f64;
                self.sum_second_b += t.second_largest as f64;
            }
            Event::C => self.c += 1,
        }
        for i in 0..4 {
            if let Some(cp) = t.checkpoints[i] {
                self.cp_n[i] += 1;
                self.min_deg_sum[i] += cp.min_deg;
                self.max_deg_sum[i] += cp.max_deg;
                self.components_sum[i] += cp.components as u64;
                self.components_max[i] = self.components_max[i].max(cp.components);
                if cp.components == 1 {
                    self.cp_connected[i] += 1;
                }
                if cp.codeg_zero_frac.is_finite() {
                    self.zero_frac_sum[i] += cp.codeg_zero_frac;
                    self.zero_frac_n[i] += 1;
                    self.zero_fracs[i].push(cp.codeg_zero_frac);
                }
                if cp.cut_ratio.is_finite() {
                    self.cut_sum[i] += cp.cut_ratio;
                    self.cut_n[i] += 1;
                }
                if cp.codeg_min.is_finite() && cp.codeg_max.is_finite() {
                    self.codeg_n[i] += 1;
                    self.codeg_min_sum[i] += cp.codeg_min;
                    self.codeg_min_global[i] = self.codeg_min_global[i].min(cp.codeg_min);
                    self.codeg_max_sum[i] += cp.codeg_max;
                    self.codeg_max_global[i] = self.codeg_max_global[i].max(cp.codeg_max);
                    if cp.codeg_same_mean.is_finite() {
                        self.codeg_same_sum[i] += cp.codeg_same_mean;
                        self.codeg_same_max_sum[i] += cp.codeg_same_max;
                    }
                    if cp.codeg_opp_mean.is_finite() {
                        self.codeg_opp_sum[i] += cp.codeg_opp_mean;
                        self.codeg_opp_max_sum[i] += cp.codeg_opp_max;
                    }
                }
            }
        }
    }

    fn p_a(&self) -> f64 {
        self.a as f64 / self.trials as f64
    }

    fn p_b(&self) -> f64 {
        self.b as f64 / self.trials as f64
    }

    fn p_c(&self) -> f64 {
        self.c as f64 / self.trials as f64
    }

    fn edge_frac_a(&self) -> Option<f64> {
        (self.a > 0).then(|| self.sum_edge_frac_a / self.a as f64)
    }

    fn zmin_frac_a(&self) -> Option<f64> {
        (self.a > 0).then(|| self.sum_zmin_frac_a / self.a as f64)
    }

    fn mean_cut(&self, i: usize) -> Option<f64> {
        (self.cut_n[i] > 0).then(|| self.cut_sum[i] / self.cut_n[i] as f64)
    }

    fn mean_deg(&self, i: usize) -> Option<(f64, f64)> {
        (self.cp_n[i] > 0).then(|| {
            (
                self.min_deg_sum[i] / self.cp_n[i] as f64,
                self.max_deg_sum[i] / self.cp_n[i] as f64,
            )
        })
    }

    /// Per-checkpoint codegree summary:
    /// `(mean min, global min, mean max, global max, same mean, same max mean,
    ///   opposite mean, opposite max mean)`.
    fn codeg_summary(&self, i: usize) -> Option<(f64, f64, f64, f64, f64, f64, f64, f64)> {
        (self.codeg_n[i] > 0).then(|| {
            let d = self.codeg_n[i] as f64;
            (
                self.codeg_min_sum[i] / d,
                self.codeg_min_global[i],
                self.codeg_max_sum[i] / d,
                self.codeg_max_global[i],
                self.codeg_same_sum[i] / d,
                self.codeg_same_max_sum[i] / d,
                self.codeg_opp_sum[i] / d,
                self.codeg_opp_max_sum[i] / d,
            )
        })
    }

    fn mean_components(&self, i: usize) -> Option<f64> {
        (self.cp_n[i] > 0).then(|| self.components_sum[i] as f64 / self.cp_n[i] as f64)
    }

    fn frac_connected(&self, i: usize) -> Option<f64> {
        (self.cp_n[i] > 0).then(|| self.cp_connected[i] as f64 / self.cp_n[i] as f64)
    }

    fn mean_zero_frac(&self, i: usize) -> Option<f64> {
        (self.zero_frac_n[i] > 0).then(|| self.zero_frac_sum[i] / self.zero_frac_n[i] as f64)
    }

    /// `(mean, p95, max)` of the per-trial zero-codegree fraction.
    fn zero_frac_stats(&self, i: usize) -> Option<(f64, f64, f64)> {
        if self.zero_fracs[i].is_empty() {
            return None;
        }
        let mut v = self.zero_fracs[i].clone();
        v.sort_by(|x, y| x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal));
        let n = v.len();
        let idx = (((n - 1) as f64) * 0.95).round() as usize;
        Some((v.iter().sum::<f64>() / n as f64, v[idx], v[n - 1]))
    }

    fn mean_components_b(&self) -> Option<f64> {
        (self.b > 0).then(|| self.sum_components_b / self.b as f64)
    }

    fn mean_second_b(&self) -> Option<f64> {
        (self.b > 0).then(|| self.sum_second_b / self.b as f64)
    }

    /// 95th/99th percentile and maximum of `|E_inf| / C(N,2)` over `A_N` trials.
    fn edge_frac_quantiles(&mut self) -> (Option<f64>, Option<f64>, Option<f64>) {
        if self.a_edge_fracs.is_empty() {
            return (None, None, None);
        }
        self.a_edge_fracs
            .sort_by(|x, y| x.partial_cmp(y).unwrap_or(std::cmp::Ordering::Equal));
        let n = self.a_edge_fracs.len();
        let idx = |p: f64| (((n - 1) as f64) * p).round() as usize;
        (
            Some(self.a_edge_fracs[idx(0.95)]),
            Some(self.a_edge_fracs[idx(0.99)]),
            Some(self.a_edge_fracs[n - 1]),
        )
    }
}

struct Row {
    agg: Agg,
    s_x: f64,
    secs: f64,
    p95: Option<f64>,
    p99: Option<f64>,
    max: Option<f64>,
}

/// Wilson score interval for a binomial proportion.
fn wilson(p: f64, n: usize) -> (f64, f64) {
    if n == 0 {
        return (0.0, 1.0);
    }
    let z = 1.959_963_984_540_054;
    let nf = n as f64;
    let denom = 1.0 + z * z / nf;
    let center = (p + z * z / (2.0 * nf)) / denom;
    let half = z * ((p * (1.0 - p) / nf + z * z / (4.0 * nf * nf)).sqrt()) / denom;
    ((center - half).max(0.0), (center + half).min(1.0))
}

fn run_mc(n: usize, q: f64, trials: usize, seed: u64, codegree_max_n: usize) -> Vec<TrialOutcome> {
    (0..trials)
        .into_par_iter()
        .map_init(
            || Sim::new(n),
            |sim, t| {
                sim.codegree_max_n = codegree_max_n;
                sim.reset(q, trial_seed(seed, n, q, t));
                sim.run()
            },
        )
        .collect()
}

fn fmt_p(p: f64) -> String {
    if p == 0.0 {
        "0".to_string()
    } else if p < 1e-3 {
        format!("{p:.2e}")
    } else {
        format!("{p:.4}")
    }
}

fn fmt_opt(v: Option<f64>, prec: usize) -> String {
    match v {
        Some(x) => format!("{x:.prec$}"),
        None => "—".to_string(),
    }
}

fn write_csv(path: &PathBuf, rows: &[Row]) -> std::io::Result<()> {
    let f = File::create(path)?;
    let mut w = BufWriter::new(f);
    let mut header: Vec<String> = [
        "n",
        "q",
        "trials",
        "pA",
        "pB",
        "pC",
        "pA_lo",
        "pA_hi",
        "Sx",
        "diff",
        "diff_lo",
        "diff_hi",
        "mean_steps",
        "mean_deletions",
        "mean_edge_frac_A",
        "mean_zmin_frac_A",
        "mean_components_B",
        "mean_second_largest_B",
        "edge_frac_A_p95",
        "edge_frac_A_p99",
        "edge_frac_A_max",
        "n_A_ge_005",
        "n_A_ge_001",
        "n_A_ge_0001",
        "seconds",
        "n_reached_50",
        "n_reached_75",
        "n_reached_90",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    for frac in CHECKPOINTS {
        let pct = (frac * 100.0).round() as u32;
        for name in [
            "mean_min_deg",
            "mean_max_deg",
            "mean_cut",
            "n_cut",
            "n_codeg",
            "mean_codeg_min",
            "min_codeg",
            "mean_codeg_max",
            "max_codeg",
            "mean_codeg_same",
            "mean_codeg_same_max",
            "mean_codeg_opp",
            "mean_codeg_opp_max",
            "mean_components",
            "frac_connected",
            "mean_zero_codeg_frac",
            "p95_zero_codeg_frac",
            "max_zero_codeg_frac",
            "max_components",
        ] {
            header.push(format!("{name}_{pct}"));
        }
    }
    writeln!(w, "{}", header.join(","))?;

    for row in rows {
        let a = &row.agg;
        let (lo, hi) = wilson(a.p_a(), a.trials);
        let mut fields: Vec<String> = vec![
            a.n.to_string(),
            format!("{}", a.q),
            a.trials.to_string(),
            format!("{:.10}", a.p_a()),
            format!("{:.10}", a.p_b()),
            format!("{:.10}", a.p_c()),
            format!("{:.10}", lo),
            format!("{:.10}", hi),
            format!("{:.10}", row.s_x),
            format!("{:.10}", a.p_a() - row.s_x),
            format!("{:.10}", lo - row.s_x),
            format!("{:.10}", hi - row.s_x),
            format!("{:.3}", a.sum_steps / a.trials as f64),
            format!("{:.3}", a.sum_deletions / a.trials as f64),
            fmt_opt(a.edge_frac_a(), 6),
            fmt_opt(a.zmin_frac_a(), 6),
            fmt_opt(a.mean_components_b(), 4),
            fmt_opt(a.mean_second_b(), 4),
            fmt_opt(row.p95, 6),
            fmt_opt(row.p99, 6),
            fmt_opt(row.max, 6),
            a.a_ge_dense[0].to_string(),
            a.a_ge_dense[1].to_string(),
            a.a_ge_dense[2].to_string(),
            format!("{:.3}", row.secs),
            a.cp_n[1].to_string(),
            a.cp_n[2].to_string(),
            a.cp_n[3].to_string(),
        ];
        for i in 0..4 {
            let (mn, mx) = a.mean_deg(i).unwrap_or((f64::NAN, f64::NAN));
            fields.push(if mn.is_nan() {
                "—".to_string()
            } else {
                format!("{mn:.6}")
            });
            fields.push(if mx.is_nan() {
                "—".to_string()
            } else {
                format!("{mx:.6}")
            });
            fields.push(fmt_opt(a.mean_cut(i), 6));
            fields.push(a.cut_n[i].to_string());
            fields.push(a.codeg_n[i].to_string());
            match a.codeg_summary(i) {
                Some((cmin, cmin_g, cmax, cmax_g, csame, csame_max, copp, copp_max)) => {
                    fields.push(format!("{cmin:.6}"));
                    fields.push(format!("{cmin_g:.6}"));
                    fields.push(format!("{cmax:.6}"));
                    fields.push(format!("{cmax_g:.6}"));
                    fields.push(format!("{csame:.6}"));
                    fields.push(format!("{csame_max:.6}"));
                    fields.push(format!("{copp:.6}"));
                    fields.push(format!("{copp_max:.6}"));
                }
                None => {
                    for _ in 0..8 {
                        fields.push("—".to_string());
                    }
                }
            }
            fields.push(fmt_opt(a.mean_components(i), 3));
            fields.push(fmt_opt(a.frac_connected(i), 3));
            fields.push(fmt_opt(a.mean_zero_frac(i), 6));
            fields.push(fmt_opt(a.zero_frac_stats(i).map(|x| x.1), 6));
            fields.push(fmt_opt(a.zero_frac_stats(i).map(|x| x.2), 6));
            fields.push(a.components_max[i].to_string());
        }
        writeln!(w, "{}", fields.join(","))?;
    }
    Ok(())
}

fn print_table(rows: &[Row]) {
    println!();
    println!(
        "| N | q | S(x_q) | P(A_N) | P(A_N)-S(x_q) [95% CI] | P(B_N) | P(C_N) | mean \\|E∞\\|/C(N,2) on A | p99 \\|E∞\\|/C(N,2) on A | cut ratio @75% |"
    );
    println!("|---:|---:|---:|---:|:---|---:|---:|---:|---:|---:|");
    for row in rows {
        let a = &row.agg;
        let (lo, hi) = wilson(a.p_a(), a.trials);
        println!(
            "| {} | {} | {:.5} | {} | {:+.4} [{:+.4}, {:+.4}] | {} | {} | {} | {} | {} |",
            a.n,
            a.q,
            row.s_x,
            fmt_p(a.p_a()),
            a.p_a() - row.s_x,
            lo - row.s_x,
            hi - row.s_x,
            fmt_p(a.p_b()),
            fmt_p(a.p_c()),
            fmt_opt(a.edge_frac_a(), 4),
            fmt_opt(row.p99, 4),
            fmt_opt(a.mean_cut(2), 3),
        );
    }
}

fn print_codegree_table(rows: &[Row]) {
    println!();
    println!(
        "| N | q | del | reached | codeg min mean [global] | codeg max mean [global] | same mean | opp mean | same max | opp max | conn | zero% mean/p95/max |"
    );
    println!("|---:|---:|---:|---:|:---|:---|---:|---:|---:|---:|---:|---:|");
    for row in rows {
        let a = &row.agg;
        for (i, pct) in [(1usize, 50u32), (2, 75), (3, 90)] {
            let Some((cmin, cmin_g, cmax, cmax_g, csame, csame_max, copp, copp_max)) =
                a.codeg_summary(i)
            else {
                continue;
            };
            let (zmean, zp95, zmax) =
                a.zero_frac_stats(i)
                    .unwrap_or((f64::NAN, f64::NAN, f64::NAN));
            println!(
                "| {} | {} | {}% | {} | {:.3} [{:.3}] | {:.3} [{:.3}] | {:.3} | {:.3} | {:.3} | {:.3} | {:.2} | {:.2e}/{:.2e}/{:.2e} |",
                a.n,
                a.q,
                pct,
                a.cp_n[i],
                cmin,
                cmin_g,
                cmax,
                cmax_g,
                csame,
                copp,
                csame_max,
                copp_max,
                a.frac_connected(i).unwrap_or(f64::NAN),
                zmean * 100.0,
                zp95 * 100.0,
                zmax * 100.0,
            );
        }
    }
}

fn print_verdict(rows: &[Row], ns: &[usize], qs: &[f64]) {
    let n_small = *ns.first().unwrap();
    let n_large = *ns.last().unwrap();
    let at = |n: usize, q: f64| {
        rows.iter()
            .find(|r| r.agg.n == n && (r.agg.q - q).abs() < 1e-12)
    };
    let mut improved = 0usize;
    let mut max_abs_diff_large: f64 = 0.0;
    let mut max_pb_large: f64 = 0.0;
    let mut small_q_bias: Option<(f64, f64)> = None;
    for &q in qs {
        if let Some(r) = at(n_large, q) {
            let d = r.agg.p_a() - r.s_x;
            max_abs_diff_large = max_abs_diff_large.max(d.abs());
            max_pb_large = max_pb_large.max(r.agg.p_b());
            if let Some(rs) = at(n_small, q) {
                if d.abs() < (rs.agg.p_a() - rs.s_x).abs() {
                    improved += 1;
                }
            }
            if small_q_bias.is_none() {
                small_q_bias = Some((q, d));
            }
        }
    }
    println!();
    println!("**Empirical verdict.**");
    println!(
        "- At N = {n_large}: max |P(A_N) - S(x_q)| = {max_abs_diff_large:.4}, max P(B_N) = {max_pb_large:.2e}."
    );
    println!(
        "- |P(A_N) - S(x_q)| is smaller at N = {n_large} than at N = {n_small} for {improved}/{} q-values.",
        qs.len()
    );
    if let Some((q, d)) = small_q_bias {
        println!(
            "- Smallest q = {q}: bias P(A_N) - S(x_q) = {d:+.4} at N = {n_large} (positive means an early-segregation/homophily excess)."
        );
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let cli = Cli::parse();
    if cli.threads > 0 {
        rayon::ThreadPoolBuilder::new()
            .num_threads(cli.threads)
            .build_global()?;
    }
    let ns = parse_usizes(&cli.ns)?;
    let qs = parse_floats(&cli.qs)?;

    if let Some(spec) = &cli.exact {
        let exact_ns = parse_usizes(spec)?;
        println!("| N | q | exact P(A) | exact P(B) | exact P(C) |");
        println!("|---:|---:|---:|---:|---:|");
        for &n in &exact_ns {
            for &q in &qs {
                let r = exact_absorption(n, q);
                println!("| {n} | {q} | {:.6} | {:.6} | {:.6} |", r.p_a, r.p_b, r.p_c);
            }
        }
        return Ok(());
    }

    let mut rows: Vec<Row> = Vec::new();
    for &n in &ns {
        for &q in &qs {
            let trials = if n >= cli.large_n_threshold {
                cli.trials_large.unwrap_or(cli.trials)
            } else {
                cli.trials
            };
            let x = q / (2.0 * (1.0 - q));
            let s_x = s_value(x);
            eprintln!(
                "running N={n}, q={q}, trials={trials} (S(x)={s_x:.6}, seeding from {})",
                cli.seed
            );
            let t0 = Instant::now();
            let outcomes = run_mc(n, q, trials, cli.seed, cli.codegree_max_n);
            let mut agg = Agg::new(n, q);
            for t in &outcomes {
                agg.add(t);
            }
            let secs = t0.elapsed().as_secs_f64();
            eprintln!(
                "  done in {secs:.2}s: A={} B={} C={} (P(A)={:.4}, P(B)={:.2e})",
                agg.a,
                agg.b,
                agg.c,
                agg.p_a(),
                agg.p_b()
            );
            let (p95, p99, max) = agg.edge_frac_quantiles();
            rows.push(Row {
                agg,
                s_x,
                secs,
                p95,
                p99,
                max,
            });
        }
    }

    if let Some(path) = &cli.csv {
        write_csv(path, &rows)?;
        eprintln!("wrote {}", path.display());
    }
    print_table(&rows);
    print_codegree_table(&rows);
    print_verdict(&rows, &ns, &qs);
    Ok(())
}
