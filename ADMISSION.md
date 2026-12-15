# Release record

**Current verdict: not yet admitted.** Version 1.0.0 is a local release candidate (15 December 2026). Jeffery Kline. Admission is a release decision, not peer review or a certificate of correctness. Independent human expert review remains outstanding.

December 15, 2026. This is the record for version 1.0.0 of *Which deficits occur for maximal partial Hadamard matrices?*, a sequel to *Partial Hadamard matrices with deficit near* $n^{2/3}$ (doi:10.5281/zenodo.25221567). The author approved the title, abstract and README introduction on 15 December 2026 ([approved text](audit/approved-prose-2026-12-15.md)). Jeffery Kline's [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) governs the release decision.

| Gate | Result | Evidence |
| --- | --- | --- |
| P1 · Prior work and attribution | PARTIAL | No source we read states Theorem 1, Theorem 3, the exclusion of deficits 9, 10, 11 and 13 by a $\pm1$ row, or the characteristic-vector step. Verheiden's thesis was read (appendix tables excepted); his 1978 paper was read for the predecessor release. The full texts of Verheiden (1979) and (1980), Beder (1998), Bulutoglu–Kaziska (2009), Kneser (1957), Goldberger–Strassler (2021) and Manjhi (2025) were not obtained (automated requests failed; a failed request does not establish a paywall). Tagging with P1 PARTIAL needs the author's explicit acceptance for this release. [Prior work](audit/PRIOR-ART.md) |
| A1 · Claims and verification | PENDING | Cold examinations: lattice proof VERIFIED ([report](audit/lattice.md)); constructions VERIFIED, no must-fix ([report](audit/constructions.md)); all 73 certificates reproduced independently ([report](audit/certificates.md)); known arrays consistent ([report](audit/known-arrays.md)). A cold claims and citation audit of the assembled paper and README found no mathematical or numerical error and listed credit and documentation fixes, applied ([report](audit/claims.md)); a cold check of the text added in response found two overstatements, corrected ([report](audit/claims-addendum.md)). The author approved the post-review wording changes and the credit text added after the claims audit ([approved text](audit/approved-prose-2026-12-15.md)). [Audit ledger](audit/LEDGER.md) |
| R1 · Reproduction and archive | PENDING | `make verify` prints MATCH with Node.js absent; `make verify-node` prints MATCH. Clean-extraction build and verification, tag, archive and DOI: not done. [Verification](VERIFICATION.md) |

Obstacle: the passage from an integral completion to a $\pm1$ completion. Verheiden's thesis (1978, p. 5) notes that an integral completion need not be a $\pm1$ completion, and his seven-row theorem crosses this step by a case analysis, partly by computer. Here the characteristic vector $ne_1$ makes every norm-one lattice vector a $\pm1$ row.

Reach: Theorem 2, applied repeatedly, gives Verheiden's seven-row completion theorem without computer search, and gives the $\pm1$ form of his remark (thesis, p. 11) on deficits 9, 10, 11 and 13. The author chose to leave out a remark on deficit 8 and $E_8$.

The repository is local and private to the author. No push, tag, release, DOI, archive deposit or website change has been made or authorized.
