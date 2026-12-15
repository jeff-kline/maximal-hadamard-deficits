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
