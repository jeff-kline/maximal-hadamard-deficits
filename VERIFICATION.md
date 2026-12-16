# Reproducing the paper

From the repository root run `make verify PYTHON=/path/to/python3`. It needs make and Python 3.9 or later, standard library only, and runs on one core in about 10 seconds.

- [`code/check_expanded.py`](code/check_expanded.py) reads the 73 records of [`code/expanded.json`](code/expanded.json), at widths 20, 24, 28, 32, 36 and 40. For each width it checks that the basis is a Hadamard matrix, that every array is a set of mutually orthogonal $\pm1$ rows with the stated number of rows, and the certificate of each record: for a solo record, that no vector of $\mathcal V(P)$ is orthogonal to the array; for a pair record, that the bilinear form of Section 3.1 is positive on $\mathcal V(P)$; for a double or extra record, that no pair of half vectors gives a row orthogonal to the array, and, for an extra record, that $A$ is injective on $\mathcal V(P)$. Here $\mathcal V(P)$ is enumerated exactly by meeting halves in the middle. It then checks the coverage arithmetic of Section 4 for the stated Hadamard orders and the consecutive pairs used in the induction, and compares its six output lines with the [expected transcript](code/checks/expected.txt). It prints `Verification transcript MATCH` only when they agree.
- `make verify-node NODE=/path/to/node` runs the original verifier [`code/check-expanded.mjs`](code/check-expanded.mjs) on the same file and compares its output with the same transcript. It is optional; `make verify` does not need Node.js.

The two verifiers concern the finite data and the coverage arithmetic. The general arguments (the lattice proof of Theorem 2, the bilinear test, the two-block lift, the persistence of maximality under tensoring, and the induction on the Hadamard order) are proved in the paper; at width 32 they are also checked in Lean (below).

Run `make paper` to rebuild [the PDF](paper/main.pdf) with pdfLaTeX (packages geometry, amsmath, amssymb, amsthm, fancyhdr, xcolor, microtype, hyperref), using three passes and a fixed timestamp. Two builds give identical bytes.

## Lean formalization

`make lean` checks that `lean/tools/gen_width32.py` regenerates the width-32 Lean data from `code/expanded.json` and `lean/tools/pruning-rows.json`, builds the Lean 4 project in `lean/` (Lean v4.36.0, Mathlib pinned in `lean/lake-manifest.json`) and prints the axioms of the declarations listed in `lean/MaxDefAudit.lean`; the CI workflow also tests that output. Each uses only `propext`, `Classical.choice` and `Quot.sound`, and the project contains no `sorry`, no `native_decide` and no `axiom`; the width-32 searches and records are checked by `decide +kernel`. The build takes about 15 minutes on a GitHub runner after the Mathlib cache download. It was not run on the author's laptop. GitHub Actions runs it on every push to `main` or `lean` that changes `lean/` or `code/expanded.json` ([workflow](.github/workflows/lean.yml)); the release record will name the run on the release commit.

The classification of unimodular lattices is a hypothesis of the formal statements (`KneserNormOne` in `lean/MaxDef/Basic.lean`), not a theorem of the formalization; [`audit/kneser-hypothesis-check.md`](audit/kneser-hypothesis-check.md) checks the ranks at which it holds against published tables. The paper's Formal verification paragraph (Section 6) and the README state what is formalized; everything else is proved on paper. A process-separated AI review compared the Lean statements with the paper ([statement review](audit/lean-statement-fidelity.md)), and another checked the reader-facing descriptions against the Lean source ([prose check](audit/lean-prose-check.md)). The files in `lean/rounds/` record the orchestrator's review of each development round.

The release manifest gives SHA-256 digests of the tracked files. Run `shasum -a 256 -c MANIFEST.sha256` in an extracted candidate to verify them. [Manifest](MANIFEST.sha256)

## Candidate record

The working notes from which the paper was prepared are frozen in [`audit/inputs/`](audit/inputs/) with [SHA-256 digests](audit/inputs/SHA256SUMS). The living reading copy `paper/main.pdf`, whose title page carries the version DOI, has SHA-256 `661a88ffce792548848e8ffaa2ce6aaf9c50858be3bc6fd1422d49c56d9699b8`. The tagged v1.0.0 copy, without the DOI, has SHA-256 `58d5ada0474d6374d2026e3fb94bd49d0c54bd75cbd44ea431bedf8740514cb1`.
