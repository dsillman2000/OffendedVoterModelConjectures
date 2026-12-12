# OffendedVoterModelConjectures

A Lean 4 + mathlib formalization of a **conditional** proof of Conjectures 4.1 and 4.2
(with the corrected series) of

> R. Eichhorn, F. Hermann, M. Seiler, *The offended voter model*,
> Electron. J. Probab. **31** (2026), article no. 4, 1–28, arXiv:2502.18619.

The note this development accompanies is *Closing Conjectures 4.1 and 4.2 of The Offended
Voter Model: a delta-note*; its PDF is `paper/main.pdf` and its source `paper/main.tex`.
The development is written so that a reader of the paper can check it: every paper-level
object below is named, and the two entry points are stated in the paper's terms.

## Status, precisely

* **The conjectures are open.** Nothing here proves them unconditionally. The proof is
  conditional on one external input, Tropp's matrix Freedman inequality, recorded as the
  `Prop`-valued hypothesis `External.DiscreteMatrixFreedmanStatement`
  (`OffendedVoterModel/Proof/External/Matrix.lean`). That hypothesis is a hypothesis of
  the exported theorems, not an axiom of this development: `#print axioms` on them
  reports `[propext, Classical.choice, Quot.sound]`.
* **Correction, not refutation.** Conjecture 4.2 as printed uses the exponent `(j+1)^2`
  and the series `b`. The intended series is the odd-mode series `S`
  (`(2j+1)^2`). The two differ already at `q = 1/2`, where `b(1/2) ≈ 0.10795509` and
  `S(1/2) ≈ 0.10797704`. Only the literally printed form is refuted, by
  `literal_conj_4_2_false`; the corrected form is proved under the same hypothesis.
* **No `sorry`**, and the build is warning-free.

## Build

```sh
lake exe cache get
lake build
```

The toolchain is pinned in `lean-toolchain` (Lean 4.36.0) and the mathlib revision in
`lake-manifest.json`. Nothing outside mathlib is required.

The note rebuilds with `make paper` (two LuaLaTeX passes; the class file and the Source
Serif and Roboto Mono fonts it needs are in `paper/`). `make build` is `lake build`.

## Layout

* `OffendedVoterModel/Foundations/` — reusable pieces that mention nothing from the paper:
  finite graphs and cuts, PMFs and stopped kernels, the binomial and Chernoff estimates,
  and the spectral facts for the lazy simple random walk on a path.
* `OffendedVoterModel/Proof/` — the paper layer: the states and terminal events, the
  chain and its clock, the epoch bootstrap with its drift and degree tails, the
  near-boundary estimate, and the assembly.

## Correspondence with the paper

| Paper | Lean |
| --- | --- |
| vertices `Λ_N`, adjacency `A`, spin vector `σ` | `State N` (`Proof/State.lean`) |
| balanced complete start | `State.balancedInit` |
| minority count | `State.zMin` |
| terminal events `A_N`, `B_N`, `C_N` (Def. 2.1) | `probA`, `probB`, `probC` (`Proof/Dynamics.lean`); disjointness in `Proof/Events.lean` |
| the chain `(Z,E)_n` and absorption | `stepPMF`, `iterateKernel`, `Proof/Dynamics.lean` |
| the clock, update and deletion marks | `Proof/Clock.lean` |
| series `β`, `S` | `Proof/Series.lean`, `Proof/Spectral.lean` |
| Conjecture 4.1, corrected 4.2 as propositions | `Conjecture_4_1`, `Conjecture_4_2_corrected` (`Proof/Conjectures.lean`) |
| the printed `(j+1)^2` form is false | `literal_conj_4_2_false` (`Proof/PartialResults.lean`) |
| no dense disconnection `NDD(q)` | `NoDenseDisconnection` (`Proof/Conjectures.lean`) |
| `NDD(q)` implies 4.1 and corrected 4.2 | `conj_4_1_and_4_2_of_noDenseDisconnection` (`Proof/Conjectures.lean`) |
| good-graph invariant, one-epoch bootstrap | `GoodGraph`, `OneEpochBootstrapProp` (`Proof/EpochBootstrap.lean`) |
| near-boundary estimate (the note's Lemma 2.1) | `NearBoundaryExitProp` (`Proof/EpochBootstrap.lean`), with `NearBoundary` |
| its deterministic bridge | `nearBoundary_connected_of_deletions` (`Proof/NearBoundary.lean`) |
| final assembly / mass of a stopped kernel | `massOf_iterate_le_stopped` (`Foundations/Probability/StoppedKernel.lean`) |
| the schedule and its envelope | `Proof/EpochScheduleHMain.lean`, `Proof/EpochSchedule*.lean` |
| matrix Freedman inequality (input) | `External.DiscreteMatrixFreedmanStatement` (`Proof/External/Matrix.lean`) |

The two entry points are

```lean
theorem noDenseDisconnection_of_freedman
    (hF : External.DiscreteMatrixFreedmanStatement) ... : NoDenseDisconnection q

theorem conj_4_1_and_4_2_of_freedman
    (hF : External.DiscreteMatrixFreedmanStatement) ...
    : Conjecture_4_1 q ∧ Conjecture_4_2_corrected q
```

both in `OffendedVoterModel/Proof/EpochConjecturesFinal.lean`.

## Provenance

This project was migrated from `dsillman2000/ejp-conjectures`, where the development and
its review took place. The literature review and the formalization were carried out with
AI assistance: Gemini and Academia Co-Scientist for the literature review, and Anomaly
OpenCode (DeepSeek V4.1 Flash and Muse Ember 1.1) for the formalization and its review.
The mathematical content and its verification remain the responsibility of the author.

## License

- Lean sources: Apache License 2.0 (`LICENSE`), matching mathlib so that either side can reuse the other.
- Technical note (`paper/`): CC BY 4.0 (`paper/LICENSE`).
- Bundled LaTeX packages and fonts keep their own licenses; see `THIRD-PARTY.md`.

If you build on this, `CITATION.cff` gives the machine-readable citation, including the Eichhorn–Hermann–Seiler paper it formalizes.
