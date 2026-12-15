# Clean-extraction reproduction

15 December 2026, by the coordinator, on the author's laptop (macOS, one core).

Object: local candidate commit `d2f87cfbc34cf222b32bf31a039d3d6a42caa700`, extracted with `git archive d2f87cf | tar -x` into an empty scratch directory outside the repository (the tar stream has SHA-256 `29fbb457271be7dac64cbeb129ea24398fceeda9c0c98f9f0bc4541090e67823`).

| Step | Command (in the extraction) | Result |
| --- | --- | --- |
| Interpreter | project venv, Python 3.9.6, run with `-I`; `sys.prefix != sys.base_prefix` | True |
| Verification, Node.js absent | `make -s verify PYTHON="<venv>/bin/python -I" PATH=/usr/bin:/bin` | six width lines, `Verification transcript MATCH`, about 5 s |
| Optional Node check | `make -s verify-node NODE=<path to Node v24.24.0>` | `Node transcript MATCH` |
| Paper, first build | `make -s paper` (pdfTeX 3.141592653-2.6-1.40.22, TeX Live 2021) | exit 0; `paper/main.pdf` SHA-256 `7c2120584165f40481ad0a49ccf26ce4a375c8de299b45d3da538f0dc00b6d4b` |
| Paper, second build | `make -s paper` | identical bytes |
| Manifest | `shasum -a 256 -c MANIFEST.sha256` | all 30 files OK |

The PDF built from the extraction equals the committed reading copy and the hash recorded in `VERIFICATION.md`. The first build ran with no `build/` directory present, so it is a first-run build.

Not covered: other operating systems and TeX distributions; a tag or provider archive (none exists).

## Rerun at 4c361c7

Commit `4c361c760e46e7247c2dcb108b4975fe004d2b6b` differs from d2f87cf only in records (`ADMISSION.md`, this file, the manifest, and `audit/inputs/`: the two data files the frozen working note links to, a placeholder for an excluded earlier note, and a path fix in the input digests). From a clean `git archive 4c361c7` extraction: `make -s verify` with Node.js absent prints `Verification transcript MATCH`; `make -s paper` gives SHA-256 `7c2120584165f40481ad0a49ccf26ce4a375c8de299b45d3da538f0dc00b6d4b`; every manifest digest checks.

## Rerun at 123a8f9

Commit `123a8f9` changes the paper and README (Verheiden credit, revised abstract), so the reading copy changed. From a clean `git archive 123a8f9` extraction: `make -s verify` with Node.js absent prints `Verification transcript MATCH`; two `make -s paper` builds both give SHA-256 `a3c8eee4a3ab6ff1f03d47c14c6ff5fe7cd0fec78bfa061ef4369e831fc62b15`, equal to the committed PDF and the hash in `VERIFICATION.md`; every manifest digest checks. Neither verifier nor `code/expanded.json` changed.

## Rerun at 49ba0e3

Commit `49ba0e3` adds Table 1 to the paper and its copy to the README, so the reading copy changed (now 9 pages). From two clean `git archive 49ba0e3` extractions: `make -s verify`, with the project venv as `PYTHON` and Node.js absent from `PATH`, prints `Verification transcript MATCH`; `make -s verify-node` with an explicitly given Node.js v24 prints `Node transcript MATCH`; `make -s paper` in each extraction gives SHA-256 `bbe4fdd5d136442294f2bffc6737bd8574fc56c3751e967f562ff10e2844b959`, equal to the committed PDF and the hash in `VERIFICATION.md`; all 37 entries of `MANIFEST.sha256` check.

## Rerun at 051cfe7

Commit `051cfe7` rewords the certificate-count sentence in the paper and README, so the reading copy changed. From two clean `git archive 051cfe7` extractions: `make -s verify` (project venv as `PYTHON`, Node.js absent from `PATH`) prints `Verification transcript MATCH`; `make -s verify-node` with an explicitly given Node.js v24 prints `Node transcript MATCH`; `make -s paper` in each extraction gives SHA-256 `58d5ada0474d6374d2026e3fb94bd49d0c54bd75cbd44ea431bedf8740514cb1`, equal to the committed PDF and the hash in `VERIFICATION.md`; all 37 entries of `MANIFEST.sha256` check.
