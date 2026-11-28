# Internal audit

## Statement map

The reference is the final published ISAAC 2022 paper, §2.3, pp. 7:6–7:7, Lemma 6 and the conjecture immediately following its proof. [Paper](https://doi.org/10.4230/LIPIcs.ISAAC.2022.7)

| Source condition | Location in Statement.lean | Convention |
|---|---|---|
| Complete binary tree, k levels, n=2ᵏ−1 | lines 5–6 and 14–17 | Positive k. Heap vertex j+1 has parent ⌊j/2⌋, giving both children of each internal node. |
| Bijection from vertices to positions | lines 8–9 | A list permuting 0 through n−1 is the array of positions in heap order. Shifting all positions by one preserves costs. |
| One term per edge, bit cost of positive span | lines 11–17 | Both subtractions are natural truncated differences. Their sum is the absolute difference. Distinct vertices have distinct positions. Iterating j over 0 through n−2 visits every nonroot once. |
| Proposed cost ⌈5n/3⌉−k−1 | lines 19–20 | Integer ceiling via (5n+2) div 3. For k≥1, n≥k, so no truncation changes this subtraction (k=1 gives zero). |
| Optimal over all layouts | lines 22–27 | Attainment plus universal lower bound, with no planarity or recursive-contiguity assumption. |

## Prior work and specialization search, 2026-11-28 UTC

We searched the paper title, “minimum logarithmic arrangement complete binary trees”, “MLogA tree conjecture Mestre Pupyrev”, rounded distance/bit-cost variants, the authors' publications, and GitHub and X results. We checked the public solved-conjectures collection and the author's problem list. We found no earlier resolution (search dated 2026-11-28). Unindexed work and layouts whose published cost analysis uses other metrics remain possible. [Collection](https://github.com/1337isnot1337/solved-conjectures) · [Author's problem list](https://spupyrev.github.io/openproblems.html) · [Mestre's publications](https://profiles.sydney.edu.au/julian.mestre/publications)

The ISAAC result constructs an upper bound. Its checks through 15 vertices do not include the 31-vertex tree. Pupyrev's separate web question uses the raw real logarithm. Lindstrom and Rajan optimize a weighted edge product for hierarchical layouts, which changes both the edge weights and the scoring function. That theorem does not supply an integer upper bound below Lemma 6. The cited results on approximation relative to the optimum do not by themselves show a strict improvement over the explicit layout. [ISAAC paper](https://doi.org/10.4230/LIPIcs.ISAAC.2022.7) · [Lindstrom and Rajan](https://arxiv.org/abs/1307.5899)

OpenAlex's record returned one indexed citing work. It concerns minimum sum vertex cover and charges an edge by the time its first endpoint is selected. This is another objective. [Citation record](https://openalex.org/W6910550561) · [Citing paper](https://arxiv.org/abs/2609.27117)

## Arithmetic and formal check

The position permutation and bit lengths replay in Python. An independently implemented tree traversal reads the inverse permutation using one-based heap numbering, counts all reached dyadic thresholds, and checks the two layout recurrences. Both produce 45 and 46. The two-level sanity lemma checks the source's center layout at its first nontrivial size. The kernel accepts the final theorem with only the three standard axioms.

## Fresh-context internal review, 2026-11-28 UTC

The reviewer received the source and candidate entry without the development conversation. They reconstructed the edge lengths by enumerating each internal parent's two children. Multiplicities at lengths 1, 2, 3, 4, 7 are respectively 19, 4, 3, 1, 3. Costs by level are 4, 8, 15, 18. The sum is 45. Their clean, source-only build using the pinned toolchain passed the precise negation, kernel replay, both numerical replays and the axiom audit. They checked the proof, paper and announcement drafts against the source and found no open mismatch.

For a stronger prior-art test, the reviewer translated the MINWEP layout from Lindstrom and Rajan's Listing 1 and evaluated its actual positions using integer bit costs. At five and six levels its scores are 46 and 98, the respective Mestre–Pupyrev construction scores. At levels seven through sixteen its score exceeds the proposed bound. Reconstructing the other thirteen labelled layouts in Fig. 5(b–n) at six levels gave scores at least 104 and reproduced the published edge means and maxima. The MINEP theorem optimizes the unrounded product within a restricted layout class. This tests specific previously published layouts and does not classify all layouts at arbitrary levels. [Lindstrom and Rajan](https://arxiv.org/abs/1307.5899)

The reviewer cautioned against calling 45 the exact optimum. All release text describes a feasible cost and an upper bound. All review findings are closed.

## Release replay

A fresh private clone of solve commit `e2044418d096f9d39179069946cc22083cb1fd4b` reproduced both headlines, built all three Lean modules from their sources, printed only the standard axioms and replayed the statement and proof modules with leanchecker. Runtime 3.96 s, maximum child RSS 878384 KiB. The shared dependency checkout used the manifest-pinned package cache. On this machine set `PROOFS_LEAN_PACKAGES=/home/alex/dev/proofs/lean/.lake/packages` and `GIT_CONFIG_GLOBAL=/dev/null` to use that cache with the HTTPS origins from the manifest.
