# Empirical stress test of Conjectures 4.1 and 4.2

Model and events transcribed from the Lean formalization (`OffendedVoterModel/Proof/`): complete
graph `K_N`, `floor(N/2)` opinion-1 vertices, uniform discordant edge, `q/2` each endpoint
adopts the other opinion, `1-q` deletion, absorbed when no discordant edge remains.
`S(x) = (4/pi) sum_j (-1)^j/(2j+1) exp(-(pi^2/2)(2j+1)^2 x)`, compared at
`x_q = q/(2(1-q))`.

## Exact small-N reference (`--exact 4,6`)

| N | q | P(A) | P(B) | P(C) |
|---:|---:|---:|---:|---:|
| 4 | 0.05 | 0.990808 | 0.000001 | 0.009191 |
| 4 | 0.1 | 0.965995 | 0.000011 | 0.033994 |
| 4 | 0.25 | 0.826847 | 0.000239 | 0.172914 |
| 4 | 0.5 | 0.478105 | 0.001429 | 0.520466 |
| 4 | 0.75 | 0.125880 | 0.001441 | 0.872679 |
| 4 | 0.9 | 0.012505 | 0.000262 | 0.987233 |
| 6 | 0.05 | 0.997385 | 0.000000 | 0.002615 |
| 6 | 0.1 | 0.983335 | 0.000006 | 0.016659 |
| 6 | 0.25 | 0.852237 | 0.000274 | 0.147489 |
| 6 | 0.5 | 0.435544 | 0.002586 | 0.561870 |
| 6 | 0.75 | 0.063170 | 0.001984 | 0.934846 |
| 6 | 0.9 | 0.001452 | 0.000086 | 0.998462 |

These values validate the simulator: 50 000 Monte Carlo trials at `N = 4` and `N = 6`
at `q = 0.5` agree with the exact DP within 3 standard errors.

## Main sweep (seed 42)

1 000 trials for `N <= 400` and 150 for `N = 800`. `P(A_N)-S(x_q)` has a Wilson 95%
interval. `cut@75%` is the discordant-edge count at 75% deletions divided by its
expectation for a uniform random surviving graph with the same edge density and opinion
balance (values near 1 mean the surviving graph is ER-like). The `trials reaching 75%`
column is essential: at large `q` almost no trajectory reaches 75% deletions, so the
checkpoint is heavily selected.

| N | q | S(x_q) | P(A_N) | P(A_N)-S [95% CI] | P(B_N) | P(C_N) | mean \|E∞\|/C(N,2) | p99 \|E∞\|/C(N,2) | cut@75% | trials reaching 75% | trials |
|---:|---:|---:|---:|:---|---:|---:|---:|---:|---:|---:|---:|
| 100 | 0.05 | 0.99589 | 1.0000 | +0.0041 [+0.0003, +0.0041] | 0 | 0 | 0.1785 | 0.3418 | 0.407 | 0.930 | 1000 |
| 100 | 0.1 | 0.93221 | 0.9990 | +0.0668 [+0.0621, +0.0676] | 0 | 0.0010 | 0.1259 | 0.4430 | 0.672 | 0.924 | 1000 |
| 100 | 0.25 | 0.55913 | 0.6890 | +0.1299 [+0.1005, +0.1578] | 0 | 0.3110 | 0.0820 | 0.3426 | 0.857 | 0.674 | 1000 |
| 100 | 0.5 | 0.10798 | 0.1380 | +0.0300 [+0.0100, +0.0528] | 0 | 0.8620 | 0.0450 | 0.1610 | 0.929 | 0.190 | 1000 |
| 100 | 0.75 | 0.00078 | 0.0030 | +0.0022 [+0.0002, +0.0080] | 0 | 0.9970 | 0.0303 | 0.0529 | 0.943 | 0.005 | 1000 |
| 100 | 0.9 | 0.00000 | 0 | -0.0000 [-0.0000, +0.0038] | 0 | 1.0000 | — | — | — | 0.000 | 1000 |
| 200 | 0.05 | 0.99589 | 1.0000 | +0.0041 [+0.0003, +0.0041] | 0 | 0 | 0.0973 | 0.1930 | 0.703 | 0.995 | 1000 |
| 200 | 0.1 | 0.93221 | 0.9910 | +0.0588 [+0.0508, +0.0630] | 0 | 0.0090 | 0.0691 | 0.3142 | 0.834 | 0.973 | 1000 |
| 200 | 0.25 | 0.55913 | 0.6650 | +0.1059 [+0.0760, +0.1344] | 0 | 0.3350 | 0.0410 | 0.2036 | 0.934 | 0.703 | 1000 |
| 200 | 0.5 | 0.10798 | 0.1270 | +0.0190 [-0.0002, +0.0411] | 0 | 0.8730 | 0.0205 | 0.0964 | 0.968 | 0.201 | 1000 |
| 200 | 0.75 | 0.00078 | 0 | -0.0008 [-0.0008, +0.0031] | 0 | 1.0000 | — | — | 0.971 | 0.002 | 1000 |
| 200 | 0.9 | 0.00000 | 0 | -0.0000 [-0.0000, +0.0038] | 0 | 1.0000 | — | — | — | 0.000 | 1000 |
| 400 | 0.05 | 0.99589 | 1.0000 | +0.0041 [+0.0003, +0.0041] | 0 | 0 | 0.0493 | 0.1162 | 0.861 | 1.000 | 1000 |
| 400 | 0.1 | 0.93221 | 0.9780 | +0.0458 [+0.0347, +0.0532] | 0 | 0.0220 | 0.0357 | 0.2183 | 0.922 | 0.971 | 1000 |
| 400 | 0.25 | 0.55913 | 0.6130 | +0.0539 [+0.0233, +0.0836] | 0 | 0.3870 | 0.0199 | 0.1113 | 0.967 | 0.689 | 1000 |
| 400 | 0.5 | 0.10798 | 0.1310 | +0.0230 [+0.0035, +0.0454] | 0 | 0.8690 | 0.0094 | 0.0373 | 0.984 | 0.213 | 1000 |
| 400 | 0.75 | 0.00078 | 0.0010 | +0.0002 [-0.0006, +0.0049] | 0 | 0.9990 | 0.0046 | 0.0046 | 0.988 | 0.005 | 1000 |
| 400 | 0.9 | 0.00000 | 0 | -0.0000 [-0.0000, +0.0038] | 0 | 1.0000 | — | — | — | 0.000 | 1000 |
| 800 | 0.05 | 0.99589 | 1.0000 | +0.0041 [-0.0209, +0.0041] | 0 | 0 | 0.0261 | 0.0621 | 0.934 | 1.000 | 150 |
| 800 | 0.1 | 0.93221 | 0.9667 | +0.0345 [-0.0079, +0.0535] | 0 | 0.0333 | 0.0180 | 0.0978 | 0.962 | 0.980 | 150 |
| 800 | 0.25 | 0.55913 | 0.6400 | +0.0809 [+0.0014, +0.1533] | 0 | 0.3600 | 0.0098 | 0.0423 | 0.984 | 0.707 | 150 |
| 800 | 0.5 | 0.10798 | 0.1333 | +0.0254 [-0.0200, +0.0890] | 0 | 0.8667 | 0.0048 | 0.0220 | 0.992 | 0.220 | 150 |
| 800 | 0.75 | 0.00078 | 0 | -0.0008 [-0.0008, +0.0242] | 0 | 1.0000 | — | — | 0.994 | 0.007 | 150 |
| 800 | 0.9 | 0.00000 | 0 | -0.0000 [-0.0000, +0.0250] | 0 | 1.0000 | — | — | — | 0.000 | 150 |

## Tail of the surviving graph at segregation (`q = 0.05`)

`|E∞|/M` on `A_N`, with the fraction of `A_N` trials above the thresholds used by the
no-dense-disconnection reduction.

| N | trials | mean \|E∞\|/M | p95 | p99 | max | P(≥5% \| A) | P(≥1% \| A) | P(≥0.1% \| A) | cut@75% |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 20000 | 0.1787 | 0.2644 | 0.3422 | 0.5323 | 1.000 | 1.000 | 1.000 | 0.404 |
| 200 | 20000 | 0.0971 | 0.1587 | 0.2237 | 0.5634 | 1.000 | 1.000 | 1.000 | 0.704 |
| 400 | 20000 | 0.0506 | 0.0853 | 0.1422 | 0.4828 | 0.306 | 1.000 | 1.000 | 0.860 |
| 800 | 5000 | 0.0262 | 0.0465 | 0.0851 | 0.3778 | 0.042 | 1.000 | 1.000 | 0.933 |
| 1600 | 500 | 0.0138 | 0.0239 | 0.0462 | 0.1694 | 0.008 | 0.786 | 1.000 | 0.968 |

## Corrected findings after auditing `cut@75%`

* **The cut formula is correct.** `expected = p * zMin*(N-zMin)` with `p = |E|/C(N,2)`;
  this equals `|E| * z(N-z)/C(N,2)`, the correct uniform-graph expectation. A unit test
  now checks it against random graphs. There is no factor-of-2 error.
* **The earlier "cut ratio ~0.3" was a reporting bug, not physics.** The CSV header was
  missing the `seconds` column, shifting labels by one; the 0.3 values were
  **max-degree fractions**. With the header fixed, the true cut ratio at 75% deletions is
  `0.40, 0.70, 0.86, 0.93, 0.97` at `N = 100, 200, 400, 800, 1600` (`q = 0.05`), and
  `0.93-0.99` at `N = 800` across `q`. The surviving graph at 75% deletions is therefore
  **close to ER-like for large `N`**, not strongly homophilic; the graph fissions late,
  near ~99% deletion, not early.
* **The degree range at 75% is moderate.** The max-degree fraction is 0.30-0.42 and
  decreases with `N`; this was the quantity that had been misread as the cut ratio.
* **The final `A_N` components are sparse, not dense.** `N * mean(|E∞|/M)` is roughly
  constant: about 18-22 at `q = 0.05` and 4-4.5 at `q = 0.5`. The two final components
  have average degree `O(1)` (tens), so `|E∞| = O(N) = o(N^2)`.
* **The tail is still heavy at accessible `N`.** For `q = 0.05`, the fraction of `A_N`
  trials with `|E∞| >= 0.05 M` falls `1.00, 1.00, 0.31, 0.04, 0.008` at
  `N = 100, 200, 400, 800, 1600`, consistent with `P(D_eps) -> 0` for fixed `eps`. But for
  `eps = 0.01` the fraction is still 0.79 at `N = 1600` (the mean there is 1.38%), so the
  no-dense-disconnection hypothesis is asymptotic, not yet operative at this size.

## Conjecture verdict

* **4.1 (`P(B_N) -> 0`):** supported; 3 events in ~113 000 trials (`P(B_N) <= 5e-4`).
  Connected consensus is the generic consensus outcome.
* **4.2:** the lower bound is not tight at accessible `N`; `P(A_N)-S(x_q)` is positive
  everywhere. It decays with `N` at `q = 0.1` (`+0.067, +0.059, +0.046, +0.028, +0.006`
  for `N = 100...1600`) and roughly at `q = 0.25, 0.5`, but it is pinned near its maximal
  value `1-S = 0.0041` at `q = 0.05` through `N = 1600`. The data are consistent with a
  slow positive correction (the edge budget lost to the `O(1/N)` disconnection threshold,
  exponentially amplified in the hitting probability), not with a counterexample.

## On the no-dense-disconnection reduction

The reduction is a sound strategy and the data support its key hypothesis
(`|E∞|/M = O(1/N)`). But it is **not** a consequence of the existing Lean lemmas:
`coupled_notAbsorbed_le_survProb` and `probA_ge_survProb_sub_binom` are the one-sided
(lower-bound) coupling. The matching upper bound needs a new delayed-absorption argument:
`(A_N ∪ B_N) ∩ {|E∞| < eps M}` implies absorption after the `(1-eps)M`-th deletion, and
the walk is a lazy SSRW independent of the deletion clock, so
`P(A_N ∪ B_N) <= P(binomial upper tail at n0) + survProb n0 -> S((1-eps)x_q)`. This
requires a negative-binomial/binomial upper-tail lemma and an event-inclusion argument in
the coupled chain; it is a focused formalization project, not a drop-in edit.

## Reproduction

```bash
cargo test --release
cargo run --release -- \
  --ns 100,200,400,800 --qs 0.05,0.1,0.25,0.5,0.75,0.9 \
  --trials 1000 --large-n-threshold 800 --trials-large 150 \
  --seed 42 --csv results/sweep.csv
cargo run --release -- \
  --ns 100,200,400,800 --qs 0.05 --trials 20000 \
  --large-n-threshold 800 --trials-large 5000 --seed 42 --csv results/q05_highstat.csv
```

## Codegree diagnostics (2026-12-07)

The adversarial audit asked for normalized codegrees `codeg(u,v) / ((N-2)p^2)` at
50/75/90% deletions, split by same/opposite opinion, plus the degree envelope and
`n_reached_90`. The simulator now records these from a bitset adjacency matrix at each
checkpoint, together with the number of connected components and the fraction of pairs
with zero common neighbors. All 17 tests pass.

At 50% and 75% deletions the normalized codegrees are tight and same/opposite means
agree to within a few percent. At 90% (`p = 0.1`) the extremes widen, but the bulk
concentrates as `N` grows. For `q = 0.05`, 90% deletions:

| N | reached (of trials) | codeg min mean [global] | codeg max mean [global] | same / opp mean | zero% mean / p95 / max | connected |
|---:|---:|:---|:---|---:|---:|---:|
| 200 | 1405/2000 | 0.000 [0.000] | 11.55 [18.69] | 1.941 / 0.321 | — | — |
| 400 | 1945/2000 | 0.000 [0.000] | 7.00 [12.31] | 1.340 / 0.761 | — | — |
| 800 | 200/200 | 0.000 [0.000] | 4.41 [8.02] | 1.120 / 0.923 | — | — |
| 1600 | 100/100 | 0.023 [0.000] | 3.11 [5.07] | 1.045 / 0.978 | 1.78 / 4.91 / 62.3 | 100% |
| 3200 | 60/60 | 0.155 [0.000] | 2.41 [3.47] | 1.020 / 0.992 | 1.47e-5 / 0 / 5.67e-4 | 100% |

The N=1600 row hides a real outlier: one of the 100 trials has 62.3% zero-codegree
pairs, i.e. two dense opinion communities joined sparsely. That trial is still
connected at every checkpoint, and its terminal graph is sparse. At N=3200 the largest
zero-codegree fraction in 60 trials is 5.67e-4, three orders of magnitude smaller, and
every graph is connected. The same/opposite asymmetry at 90% decays monotonically:
`1.94/0.32` (N=200), `1.34/0.76` (400), `1.12/0.92` (800), `1.05/0.98` (1600),
`1.02/0.99` (3200).

Interpretation: the global `min = 0` is not a failure of connectivity; it is the
finite-N tail of community fission / Poisson shot noise, which is concentrated on
cross-community pairs and decays rapidly with `N`. For the proof this suggests a
high-probability codegree or operator-norm invariant, not a deterministic all-pairs
invariant. Gemini's review of the first table agreed that the `min=0` was not fatal and
recommended the N=3200 check; the 62% N=1600 outlier is the main caveat.

Run commands:

```bash
cargo run --release -- --ns 1600 --qs 0.05 --trials 100 \
  --seed 42 --csv results/codegree_n1600_zero.csv
cargo run --release -- --ns 3200 --qs 0.05 --trials 60 \
  --seed 42 --codegree-max-n 3200 --csv results/codegree_n3200_60.csv
```
