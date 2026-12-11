.PHONY: build paper clean-paper

# The Lean development.
build:
	lake build

# The delta-note. Two passes for the cross-references.
paper:
	cd paper && lualatex -interaction=nonstopmode -halt-on-error main.tex
	cd paper && lualatex -interaction=nonstopmode -halt-on-error main.tex

clean-paper:
	rm -f paper/main.aux paper/main.log paper/main.out
