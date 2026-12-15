.PHONY: verify verify-node paper
PYTHON ?= python3
PDFLATEX ?= pdflatex
NODE ?= node
export SOURCE_DATE_EPOCH = 1797357600
export FORCE_SOURCE_DATE = 1
export TZ = UTC

# About 10 seconds on one core; standard library only.
verify:
	@mkdir -p build
	@$(PYTHON) code/check_expanded.py > build/verification.txt
	@cat build/verification.txt
	@diff -u code/checks/expected.txt build/verification.txt
	@echo 'Verification transcript MATCH'

# Optional: the original Node.js verifier of the same data (Node 18 or later).
verify-node:
	@mkdir -p build
	@"$(NODE)" code/check-expanded.mjs > build/verification-node.txt
	@diff -u code/checks/expected.txt build/verification-node.txt
	@echo 'Node transcript MATCH'

paper:
	@mkdir -p build
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	$(PDFLATEX) -halt-on-error -interaction=batchmode -output-directory=build paper/main.tex
	cp build/main.pdf paper/main.pdf
