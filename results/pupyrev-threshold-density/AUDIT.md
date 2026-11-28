# Source and statement audit

On 2026-11-28 UTC, Git history of Sergey Pupyrev’s public site first shows the proposed bound in revision 83be5e587ca7aee33d344ba07c6ce501a91996ff, dated 2020-06-10 UTC. The existing phrasing is unchanged. [Pinned statement, line 196](https://github.com/spupyrev/spupyrev.github.io/blob/83be5e587ca7aee33d344ba07c6ce501a91996ff/openproblems.html#L196)

| Source hypothesis | Lean representation |
|---|---|
| Finite, undirected simple graph of order n | Statement.lean, lines 5–9. Each edge has two distinct, increasing endpoints in Fin n. Nodup prevents multiple edges. Any simple graph on numbered vertices has such a listing. |
| Near/far edge coloring | Lines 11–17. One binary digit per listed edge. The comparison is equivalent over integers to absolute difference at most t. Nonedges receive no constraints. |
| All labelings, common finite palette r and threshold t | Lines 19–21. Fin r is an interval of r consecutive integers. Any integer coloring within a range can be translated into this interval. Binary encoding indexes all subsets once. |
| m ≤ 2n−3 | Lines 23–27. Restrict n ≥ 2 to avoid trivial small orders. The witness has n = 8 and also disproves the unrestricted statement. |
| Planarity | The first bullet quantifies over graphs. The illustration is planar, and only the third bullet adds a planarity restriction. A rotation-system witness is supplied in PROOF.md for that stronger interpretation. |
| Source sanity case | Proof.lean, singleEdge, verifies both edge labels on the smallest nontrivial tree using the published two-color palette and threshold zero. |

## Literature search and specialization

Search dated 2026-11-28 UTC. Searched “total threshold colorability density”, “maximum number of edges threshold-colorable Pupyrev”, “total weak unit interval graphs maximum average degree”, “pandichotomous graphs density line”, the exact bound with Pupyrev’s name, and the solved-conjectures index. We found no earlier resolution. The related papers give several distinct comparisons.

- Alam et al. establish threshold colorability for specific sparse classes. Their 2-independent-set-plus-forest lemma cannot give any violation at n ≥ 2. When the independent set has size s ≥ 1 and the forest is nonempty, at most n−s edges meet the set and at most n−s−1 lie in the forest, so m ≤ 2n−2s−1 ≤ 2n−3. Forests satisfy the proposed bound separately. [Alam et al., Lemma 1](https://arxiv.org/abs/1306.2053)
- Alam et al. prove sufficient conditions for total weak unit **interval** drawings for triangle-free outerplanar graphs and at low maximum average degree. The witness has triangles and average degree 7/2 > 26/11. Their series-parallel result concerns unit disks in the plane. The model for the first bullet uses a scalar vertex color. [WG article](https://arxiv.org/abs/1408.6928)
- Angelini et al., Theorem 11, realize d-degenerate graphs in Euclidean dimension d for d ≥ 2. Theorem 16 gives an upper bound of the form μdn with μ < 7.23, compatible with fourteen edges at d=1 and n=8. Their bipartite classifications in the plane do not furnish a line realization here. [SoCG 2025](https://doi.org/10.4230/LIPIcs.SoCG.2025.9)
- The original model fixes the palette and threshold prior to the choice of edge labels. We certify these stronger uniform quantifiers. The source’s square-grid and two-dimensional questions are distinct. [Original definition](https://doi.org/10.1016/j.dam.2015.09.003) · [Poser’s problem list](https://spupyrev.github.io/openproblems.html#threshold)

## Fresh-context internal review, 2026-11-28 UTC

The reviewer checked the pinned line of the original website, the model’s quantifier order, the scope of the three distinct questions and the numerical witness. A separate decoder reconstructed every one of the 16,384 rows and confirmed an observed maximum normalized color of 180. It checked the two anchor distances used by the written family extension. All 256 Lean blocks match the certificate. The review identified the SoCG 2025 dimension estimate as relevant prior work. Its bound is compatible with the example, and we added it to the entry and bibliography. The nontrivial order convention is explicit in the statement. Bibliographic metadata were checked against the journal DOI, including the seventh author and the 2017 issue date. No finding remains open.

## Private release replay

A fresh clone of the solve commit used the pinned package cache and rebuilt all entry modules from source. The first attempt hit a local Git configuration rewriting HTTPS to SSH in the read-only dependency cache. Ignoring that user-level URL rewrite restored the manifest URLs. The complete verifier then regenerated all 16,384 certificate rows, independently solved all labelings, built the theorem, passed the three-axiom allowlist and replayed the four non-umbrella Lean modules in leanchecker. The private paper section compiled with its bibliography and all four draft posts fit the platform length limit.
