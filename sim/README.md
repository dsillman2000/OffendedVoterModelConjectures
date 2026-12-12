# ovmodel-sim

A self-contained Monte Carlo stress test of Conjectures 4.1 and 4.2 of
Eichhorn–Hermann–Seiler, *The offended voter model* (EJP 31 (2026), paper 4,
[arXiv:2502.18619](https://arxiv.org/abs/2502.18619)), transcribed from the Lean
formalization in this repository.

## Model

* State `(Z, E)`: the opinion-1 vertex set `Z ⊆ {0,…,N-1}` and the surviving edge
  set `E ⊆ E(K_N)`.
* Initial state (`State.balancedInit`): complete graph `K_N`, with the first
  `floor(N/2)` vertices holding opinion 1.
* One step (`Dynamics.stepPMF`): choose a surviving **discordant** edge uniformly;
  with probability `q/2` the opinion-0 endpoint adopts 1, with probability `q/2`
  the opinion-1 endpoint adopts 0, with probability `1-q` the edge is deleted.
* Absorption (`State.IsAbsorbed`): no surviving discordant edge remains.
* Final events (`State.EventA/B/C`):
  * `A_N` segregation: absorbed and `zMin > 0` (both opinions survive);
  * `B_N` disconnected consensus: absorbed, `zMin = 0`, surviving graph disconnected;
  * `C_N` connected consensus: absorbed, `zMin = 0`, surviving graph connected.
* Corrected survival series (`Series.S`):
  `S(x) = (4/π) Σ_j (-1)^j/(2j+1) exp(-(π²/2)(2j+1)² x)`.
  Conjecture 4.2 (corrected) predicts `P(A_N) → S(q/(2(1-q)))`.

## Implementation

`src/sim.rs` keeps, per trial:

* `discordant: Vec<(u16, u16)>` plus a flat `disc_pos: Vec<u32>` position table,
  for O(1) uniform sampling and O(1) swap-removal;
* per-vertex adjacency lists plus a flat `adj_pos: Vec<u32>` table, for O(1) edge
  deletion;
* an O(deg(u)) flip update: flipping `u` toggles the discordance of every incident
  surviving edge, updating the tables in O(1) per neighbour;
* reused BFS buffers for connectivity, one workspace per rayon worker
  (`map_init`), so there are no per-step heap allocations.

Randomness is a `SmallRng` seeded deterministically from `--seed`, `N`, `q` and the
trial index (SplitMix64 mixing), so runs are reproducible.

## Usage

```bash
cargo test --release                       # 17 tests, including exact N=4/6 checks
cargo run --release -- \
  --ns 100,200,400,800 \
  --qs 0.05,0.1,0.25,0.5,0.75,0.9 \
  --trials 2000 --large-n-threshold 800 --trials-large 200 \
  --seed 42 --csv results.csv
```

`--trials-large` (for `N >= --large-n-threshold`) lets the large-`N` cells use
fewer trials to keep the sweep under a couple of minutes. `--exact 4,6` prints the
exact DP probabilities instead of running Monte Carlo (useful for validation).

Per `(N, q)` the CSV contains `P(A)`, `P(B)`, `P(C)`, a Wilson 95% interval for
`P(A)`, `S(x_q)`, the bias `P(A)-S(x_q)`, mean steps/deletions, the mean surviving
edge fraction on `A_N`, and mean min/max degree and cut-discrepancy ratio at the
25/50/75/90% deletion checkpoints. The cut-discrepancy ratio is

```text
actual discordant edges / (p * zMin * (N - zMin)),  p = |E| / C(N,2),
```

i.e. the discordant-edge count normalized by its expectation for a uniform random
surviving graph with the same `|E|` and opinion balance. Values near 1 mean the graph is
ER-like; values below 1 indicate community fission (homophily). The checkpoint is only
recorded for trials that reach the deletion threshold while still unabsorbed, so at
large `q` (where most trials reach consensus earlier) it is a selected subpopulation;
the CSV reports `n_cut_*` and `n_reached_50/75/90` alongside.

The same checkpoints also record the normalized common-neighbor (codegree) statistics
requested by the Gemini audit:

```text
codeg(u,v) / ((N-2) p^2),   p = |E| / C(N,2).
```

For each checkpoint the CSV reports the mean and global min/max of this ratio, the
same-opinion and opposite-opinion means and maxima, the number of trials with a
valid codegree sample (`n_codeg_*`), the vertex-level component count, and the
fraction of pairs with zero common neighbors (mean, p95 and max across trials).
Codegrees are computed from a bitset copy of the surviving adjacency matrix, only
when a checkpoint triggers; this is `O(N^2 * ceil(N/64))` per checkpoint.
`--codegree-max-n` (default 2048) skips the diagnostic above that `N`, where it would
dominate runtime.

A codegree sweep at `N = 100..1600`, `q = 0.05,0.1,0.25,0.5`, 2000 trials (200 for
`N >= 800`) takes about 6.5 minutes; the 50/75% checkpoints are cheap, while the
90% checkpoints at `N = 1600` dominate. For the standard two-minute sweep, use
`--codegree-max-n 800` or fewer large-`N` trials. The `N = 3200` check at `q = 0.05`
takes about 25 s per 20 trials.

## Tests

* `series`: reference values of `S(1/2)`, `b(1/2)`, the strict gap, `S(1e-3)=1`,
  `S(1e-2)=1-1.1466e-6`, `S(10)≈4.7e-22`, and monotonicity.
* `sim`: absorption invariants on every trial (`A+B+C` partition, `A ⇒`
  disconnected, `zMin=0` for `B`/`C`, discordant count zero at termination), a
  single-step distribution check against brute-force enumeration, and `q=0`
  full-deletion termination.
* `exact`: exact DP at `N=4` matches an independent reference and 50 000 Monte
  Carlo trials within 3 standard errors; the same check for `N=6`.

## Reproducibility

Runs are deterministic. Each trial seeds a `SmallRng` from `--seed`, `N`, `q` and the
trial index (SplitMix64 mixing), so the same command produces the same CSV and the same
stdout table. The release profile is set in `Cargo.toml`, the dependency graph is pinned
in `Cargo.lock`, and the compiler is pinned in `rust-toolchain.toml`.

CI runs the tests and a short sweep, printing the tables to stdout:

```bash
cargo test --release
cargo run --release -- \
  --ns 100,200 --qs 0.1,0.5 --trials 500 --seed 42 --codegree-max-n 0
```

The full sweeps reported in `RESULTS.md` use the commands recorded there and take
minutes rather than seconds. The exact small-`N` column is a dynamic program, not Monte
Carlo, and is checked against brute-force enumeration in `cargo test`.

This simulator is a numerical sanity check of the corrected limit, not a proof; the proof
is the Lean development in `../OffendedVoterModel/`.
