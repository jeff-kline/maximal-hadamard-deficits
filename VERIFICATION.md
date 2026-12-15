# Reproducing the paper

From the repository root run `make verify PYTHON=/path/to/python3`. It needs make and Python 3.9 or later, standard library only, and runs on one core in about 10 seconds.

- [`code/check_expanded.py`](code/check_expanded.py) reads the 73 records of [`code/expanded.json`](code/expanded.json), at widths 20, 24, 28, 32, 36 and 40. For each width it checks that the basis is a Hadamard matrix, that every array is a set of mutually orthogonal $\pm1$ rows with the stated number of rows, and the certificate of each record: for a solo record, that no vector of $\mathcal V(P)$ is orthogonal to the array; for a pair record, that the bilinear form of Section 3.1 is positive on $\mathcal V(P)$; for a double or extra record, that no pair of half vectors gives a row orthogonal to the array, and, for an extra record, that $A$ is injective on $\mathcal V(P)$. Here $\mathcal V(P)$ is enumerated exactly by meeting halves in the middle. It then checks the coverage arithmetic of Section 4 for the stated Hadamard orders and the consecutive pairs used in the induction, and compares its six output lines with the [expected transcript](code/checks/expected.txt). It prints `Verification transcript MATCH` only when they agree.
- `make verify-node NODE=/path/to/node` runs the original verifier [`code/check-expanded.mjs`](code/check-expanded.mjs) on the same file and compares its output with the same transcript. It is optional; `make verify` does not need Node.js.

The two verifiers concern the finite data and the coverage arithmetic. The general arguments (the lattice proof of Theorem 2, the bilinear test, the two-block lift, the persistence of maximality under tensoring, and the induction on the Hadamard order) are proved in the paper.

Run `make paper` to rebuild [the PDF](paper/main.pdf) with pdfLaTeX (packages geometry, amsmath, amssymb, amsthm, fancyhdr, xcolor, microtype, hyperref), using three passes and a fixed timestamp. Two builds give identical bytes.

The release manifest gives SHA-256 digests of the tracked files. Run `shasum -a 256 -c MANIFEST.sha256` in an extracted candidate to verify them. [Manifest](MANIFEST.sha256)

## Candidate record

The working notes from which the paper was prepared are frozen in [`audit/inputs/`](audit/inputs/) with [SHA-256 digests](audit/inputs/SHA256SUMS). The reading copy `paper/main.pdf` has SHA-256 `a3c8eee4a3ab6ff1f03d47c14c6ff5fe7cd0fec78bfa061ef4369e831fc62b15`.
