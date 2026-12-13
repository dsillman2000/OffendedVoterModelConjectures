# Project Instructions

Lean 4.36 + mathlib formalization of a **conditional** proof of Conjectures 4.1 and 4.2
(with the corrected odd-mode series) of Eichhorn–Hermann–Seiler, *The offended voter
model* (EJP 31 (2026), article 4, arXiv:2502.18619). The write-up is the comment on
closing Conjectures 4.1 and 4.2 in `paper/` (`main.tex`, `main.pdf`); `README.md` maps
paper objects to Lean declarations and states the two entry points.

## Status: the conjectures are open

- Nothing here proves Conjectures 4.1 or 4.2 unconditionally. The proof is conditional on
  Tropp's matrix Freedman inequality, recorded as the `Prop`-valued hypothesis
  `External.DiscreteMatrixFreedmanStatement` (`OffendedVoterModel/Proof/External/Matrix.lean`).
- That input is a hypothesis of the exported theorems, never an axiom. `#print axioms` on
  `conj_4_1_and_4_2_of_freedman` must report `[propext, Classical.choice, Quot.sound]`.
  Do not add axioms anywhere.
- The published Conjecture 4.2 uses the exponent `(j+1)^2` and the series `b`. That printed
  form is refuted (`literal_conj_4_2_false`); the intended form uses the odd-mode series
  `S` (`(2j+1)^2`) and is proved only from the Freedman hypothesis. Keep printed `b` and
  corrected `S` distinct, and never present the corrected form as settling the printed
  statement.
- The root `OffendedVoterModel.lean` docstring and `Proof/Conjectures.lean` carry the same
  status language. Keep all three (docstring, module comment, note) consistent.

## Commands

- `lake exe cache get && make build` → `lake build`; must be warning-free and `sorry`-free.
- `make paper` → two LuaLaTeX passes over `paper/main.tex`. The class file, `lualatex-math`,
  and the Source Serif / Roboto Mono fonts are vendored in `paper/`; no TeX installation
  beyond LuaLaTeX is needed. `paper/main.pdf` is tracked: rebuild and commit it with any
  source change. CI does not build or publish the PDF.
- `cd sim && cargo test --release` → Monte Carlo unit tests and exact small-`N` DP checks.
- Deterministic sanity sweep (reproduces the same CSV and tables every run):
  `cd sim && cargo run --release -- --ns 100,200 --qs 0.1,0.5 --trials 500 --seed 42 --codegree-max-n 0`
- CI runs `lean-action` plus the Rust tests and that sweep; keep all of it green.
- Verify any Lean change with `make build`. A note change additionally needs `make paper`;
  a `sim/` change needs `cargo test --release`. Check that the note still compiles and
  that no `??` references remain.

## Lean conventions

- All new Lean files use the module system: `module`, `public import`, `public section`.
  Declarations imported by other modules need `@[expose]` so their bodies can be unfolded.
- If you add `#eval` to a module file, it needs `meta import` for each module whose IR the
  interpreter must execute; `supportInterpreter` in the lakefile does not fix `lake env lean`.
- `OffendedVoterModel/Foundations/**` is reusable and must not import
  `OffendedVoterModel/Proof/**` or mention paper-specific constants (`A_N`, `B_N`, `C_N`,
  `NDD`, the epoch schedule, ...). Proof modules import Foundations, never the reverse.
- Keep imports tight (`Mathlib.Data.Sym.Sym2`, not `import Mathlib`).
- Proof-layer files follow the existing topic split (`EpochSchedule*`, `EpochDrift*`,
  `EpochDegree*`, ...). Add a new file for a new topic instead of growing a catch-all.
- In Lean **doc comments**, math is `$A_N$`, `$Z^{\min}_n$` (dollar-delimited); in the
  LaTeX note it is ordinary math mode. Module doc comments should name the paper result and
  the declaration it supports.
- `OffendedVoterModel/Proof/Conjectures.lean` only *states* Conjectures 4.1 and 4.2
  (corrected) as `Prop`-valued definitions and records the Section-1 sandwich
  (`S (q/(2(1-q))) ≤ liminf probA`, `limsup probA ≤ S ((1-ε) q/(2(1-q)))`, and the `probB`
  bound) that implies both; it contains no axioms or `sorry`s and is imported at the root.
  Never add axioms there.

## Keeping the note and README in sync with the Lean proofs

`paper/main.tex` is the human-facing record of what has actually been formalized. A proved
Lean theorem that the note does not mention is invisible to readers, and a stale claim is
worse than no claim at all.

- Whenever a paper-level definition, theorem or lemma is added, strengthened, weakened or
  renamed, update `paper/main.tex` in the same change: statement, proof sketch, numbering,
  and the Lean declaration it cites. Add a sentence for every new result worth showing.
- Keep the note's status language identical to `Conjectures.lean`: conditional on
  `External.DiscreteMatrixFreedmanStatement`, conjectures open unconditionally, only the
  literal printed Conjecture 4.2 refuted.
- Update the paper-to-Lean correspondence table in `README.md` when an object, entry point
  or file moves, and keep the two named entry points accurate.
- `sim/RESULTS.md` records the full sweeps and their interpretation. Update it when the
  simulator, its defaults, or the reported tables change; the sim is a sanity check, not
  part of the proof.
- Verify note changes with `make paper` and inspect `paper/main.pdf`; verify README changes
  by following every path and declaration name they mention.

## Delegating to other agents

### `browse` CLI (browser chat: Gemini, Academia Co-Scientist)

- Check `browse status` first; open one named tab and keep its id for every call.
  `navigate` → `snapshot` → `fill`/`click` → `snapshot`/`wait_for` → `eval` for clipboard.
- To attach a local file, copy it into the browse file root
  (`/private/var/folders/.../T/opencode`) and upload by path; direct repo paths are outside
  the root. Use inline base64 only if copying is impossible.
- `navigator.clipboard.readText()` may require explicit user permission; `pbpaste` from the
  shell may be empty even when browser clipboard works.
- In Gemini's model picker, "Deeper analysis" is Neon; "Code & complex work" is Carbon.
  Capture long answers from the clipboard, normalize CRLF, and save verbatim with a
  provenance header.
- Academia Co-Scientist literature reviews are provisional: verify exact theorem
  numbers/quotes against the source PDF before relying on them.

### `agy` CLI (Antigravity)

- Single-shot, read-only delegation:
  `agy --model gemini-4-neon-low --print --print-timeout=600s --prompt "$(cat /path/to/prompt.md)"`
- Allow edits (default model for delegation):
  `agy --model gemini-4-hydrogen-medium --dangerously-skip-permissions --print --prompt "$(cat /path/to/prompt.md)"`
- In headless print mode, tool calls are auto-denied without
  `--dangerously-skip-permissions`. `--mode plan` is read-only and can block commands;
  prefer omitting it when the agent must verify by running builds.
- Put the full task context in a prompt file: repo state, exact file paths, constraints,
  verification commands, and "do not edit" when asking for advice. Always re-run
  `make build`/`make paper`/`cargo test --release` yourself afterward.

## Licensing

- Lean sources are Apache License 2.0 (`LICENSE`), matching mathlib.
- The technical note under `paper/` is CC BY 4.0 (`paper/LICENSE`).
- Vendored LaTeX packages and fonts keep their own licenses; see `THIRD-PARTY.md`.

## GitHub issue / PR sign-off

Any GitHub issue or pull request body written by OpenCode must end with the following
sign-off, placed **under a horizontal rule**:

```
---

_Written by OpenCode._
```
