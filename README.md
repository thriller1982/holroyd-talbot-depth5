# The Holroyd–Talbot star bound for depth-five uniform spiders

**thriller1982** · [ORCID 0009-0005-9968-512X](https://orcid.org/0009-0005-9968-512X)

Let $T_m$ consist of $m\ge1$ five-edge paths sharing only their centre. The minimum size of a maximal independent set is $2m$. For each $1\le r\le m$, every pairwise intersecting family of independent $r$-sets is at most the star at **any fixed leaf**. That star attains the bound. Its exact size is $[x^{r-1}]P_3P_5^{m-1}+[x^{r-2}]P_2P_4^{m-1}$, where $P_j$ is the independence polynomial of the path on $j$ vertices and negative degrees give zero.

结论覆盖完整非严格 Holroyd–Talbot 区间，含临界秩 $r=m$；不主张严格唯一性、任意蜘蛛树或区间外的秩。论文另给出 $mP_5$ 的数学推论，不把它误称为 Hurlbert 综述对比的 $mP_6$，也不把该推论冒充独立的 Lean 图定理。

- [English paper](paper/paper-en.pdf) · [中文论文](paper/paper-zh.pdf) · [完整证明](PROOF.md)
- [文献查新](LITERATURE-AUDIT.md) · [审查](REVIEW.md) · [复验记录](BUILD-RESULTS.md)

**Cite v1.0.0 / 引用：** [Zenodo DOI 10.5281/zenodo.24989498](https://doi.org/10.5281/zenodo.24989498) · [GitHub Release](https://github.com/thriller1982/holroyd-talbot-depth5/releases/tag/v1.0.0). The release ZIP is immutable; only the citation files on main were updated after publication.

## Proof and attribution

After two coordinate compressions, two centre-containing traces need not omit a common arm. They have total rank at most $2m-2$, so at least one of the $2m$ endpoint labels is absent from both. This permits a weight-preserving-or-increasing centre shift. The rooted and centre-free terms then reach the same fixed leaf star by different middle-vertex eliminations. In the centre-free part the trace-conflict graph is bipartite; adding the erased traces of its heavier side increases the weight unless there are no conflict edges. The machine proof uses the global bipartition over all nonisolated vertices, which is equivalent to summing the component argument.

The maximum-star location is known from Hurlbert–Kamat; that result does not bound arbitrary intersecting families. Nagy's Theorem 4 already covers all the paired layers used here. The proofs of the paired auxiliary lemmas are self-contained in this project. The literature audit records the sources, recent partial bounds and limits of the search, not an absolute priority claim.

## Exact graph statement

```lean
theorem Spider.graph_holroydTalbot {m r : Nat} (_hm : 1 ≤ m) (hr : 1 ≤ r)
    (hbound : r ≤ m) (F : List (Spider.VertexSet m)) (hF : F.Nodup)
    (hind : ∀ A ∈ F, Spider.IndependentSet A ∧ Spider.vertexCard A = r)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ v, A v ∧ B v) (j : Fin m) :
    F.length ≤ (Spider.vertexStar r (.leaf j)).length
```

The graph uses arbitrary predicates on the actual finite vertex type. Encoding and decoding preserve independent sets and their ranks. `Spider.graph_leaf_star_attains` proves attainment and `Spider.graph_leaf_star_coefficient` proves the exact coefficient formula.

## Reproduce

On Windows with PowerShell 7, Lean 4.14.0 and Node.js:

```powershell
.\verify.ps1 -LeanBootstrap $pathToLeanBootstrap
```

The bootstrap exposes Lean 4.14.0 on PATH. The verifier builds into a fresh directory with `--trust=0 -j1 -M256` and a single-process job cap. It requires only `Init` and no Mathlib or network access. The independent enumeration is a separate finite check, not an input to the rank-uniform proof. See [SHA256SUMS.txt](SHA256SUMS.txt).

[MIT](LICENSE) for code; [CC BY 4.0](LICENSE-DOCS.md) for the papers and documentation.
