# Build results / 验收记录

## Windows clean Lean 4.14.0 build

- 2026-12-09, Windows and PowerShell 7. Lean 4.14.0 (commit 410fab728470), Node.js 24.16.0.
- Started with an empty project build directory. Used only Init, trust level zero, single-thread compiler invocation and a 256 MiB Lean memory setting, with a 448 MiB cap per single-process Windows Job. Serial module-build peak was 117 MiB. Clean verification took 40.5 seconds.
- All 35 Lean files compiled. All 40 audited declarations depend on a subset of the three standard axioms: propext, Classical.choice and Quot.sound. The import and forbidden-token scans passed.
- Six kernel controls passed, including rank one and critical-rank cases with varying fixed leaves. The r > m instantiation was rejected exactly at its false rank premise.
- Independent raw-graph enumeration passed: 8 minimum-maximal checks, 20 graph/rank checks and 12 exact optimum checks, 36,112 first projection fibres, 2,504 endpoint fibres, 14,162 weight comparisons, 7,466 strict lifted deletions, and 577 stable-conflict exchanges. One control used no common empty arm. Two outside-range controls were counterexamples to proof ingredients, not claims about the graph theorem at those ranks.
- At m = r = 1, 2, 3, 4, the small graph leaf-star sizes are 1, 9, 78, 683 for the spiders and 1, 8, 68, 602 for the disjoint path unions. The finite checks are not a premise of the general Lean theorem.

## Papers / 论文

The English and Chinese articles (8 and 6 pages) were built offline in two XeLaTeX passes. Every rendered page was visually checked, and the author metadata, public ORCID and embedded fonts were verified. The project is distributed as MIT code and CC BY 4.0 documentation. The literature audit records both the established auxiliary results and the scope and limits of the searches.
