# Third-party components

This repository ships a small amount of third-party material so that the technical
note builds offline. Each item remains under its own licence; nothing here is
relicensed by the Apache-2.0 (code) or CC BY 4.0 (note) terms that cover the rest of
the repository.

## LaTeX packages

| File | Licence | Notice |
| --- | --- | --- |
| `paper/lualatex-math.sty`, `paper/lualatex-math.lua` | LaTeX Project Public License 1.3c or later (LPPL-1.3c+) | Copyright 2011-2020 Philipp Stephani. The notice is retained in the file header; see https://www.latex-project.org/lppl.txt |

## Fonts

| File | Licence | Upstream |
| --- | --- | --- |
| `paper/fonts/RobotoMono-*.ttf` | SIL Open Font License 1.1 | https://github.com/googlefonts/robotomono (licence text in `paper/fonts/OFL.txt`) |
| `paper/fonts/SourceSerif4-*.ttf` | SIL Open Font License 1.1 | https://github.com/adobe-fonts/source-serif |
| STIX Two Math (`STIXTwoMath.otf`, used from the system font directory when present) | SIL Open Font License 1.1 | https://github.com/stipub/stixfonts |

The OFL text is vendored once in `paper/fonts/OFL.txt`, but it carries the Roboto Mono
copyright line. Vendoring `OFL-SourceSerif4.txt` and `OFL-STIXTwoMath.txt` from the
upstream repositories would make the directory self-describing.

## LaTeX class

`paper/wade.cls` is the author's own class, covered by the Apache-2.0 licence that
applies to the repository's source.

## Material not distributed here

Papers by other authors, including Eichhorn–Hermann–Seiler, are **not** redistributed in
this repository. Cite them; do not re-host them.
