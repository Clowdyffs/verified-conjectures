# Statement and priority audit

Reviewed privately on 2026-11-28. The reference is Arumugam’s IWOCA sheet last updated 27 January 2011. [Source](https://tomasz-radzik.github.io/IWOCA/problems/Arumugam1.pdf)

| Source condition | Lean encoding |
|---|---|
| All positive integers k ≥ 3 | `ProblemTwo` quantifies over every natural k with `3 ≤ k`. |
| A connected graph | `SimpleGraph V` is undirected and loopless. `Fintype V` gives finiteness. A walk exists between every pair. |
| k-regular | Each vertex has a finite set of cardinality k whose elements are exactly its neighbors. |
| Nonempty M | `M.Nonempty`. |
| Set of distances to M | `seen G M v` contains a radius when an M-vertex is joined to v by a walk of that length and all other walks to that M-vertex are at least as long. |
| All vertices distinguished | `Function.Injective (seen G M)` includes both marked and unmarked vertices. |

The definitions and walk constructors are in `lean/Conjectures/ArumugamLandmarks/Statement.lean`. The final theorem has type `Landmark.ProblemTwo` without extra assumptions. All components kernel-checked with the three standard axioms. The project-level release replay and priority review are tracked separately. The cubic and general resolutions together prove exactly Problem 2. The stronger probabilistic size bound and error-tolerance results of the overnight draft are omitted.

## Search and specialization

Searched for “distance pattern distinguishing regular graph”, “DPD graphs every regular degree”, “distance pattern distinguishing Cartesian product realization”, the original problem and the exact titles of relevant articles. Lookups used the IWOCA list, research papers and the author's thesis.

- Germina and Joseph, Theorem 2.13, exclude sufficiently high degree relative to order. Our construction has no such order restriction. Their Remark 2.14 gives the 7-cycle at degree two. [Article](https://www.m-hikari.com/ijcms-2011/13-16-2011/germinaIJCMS13-16-2011.pdf)
- Jose and Germina give finite recognition methods. Recognition of a given graph does not supply an example at every degree. [Article](https://doi.org/10.1155/2014/328703)
- Ananthakumar’s thesis, Chapter 4, poses this question again as Problem 4.8.3. Theorem 4.3.3 uses rectangular path grids. Its boundary vertices have different degrees. Theorem 4.5.3 uses pendant paths to embed complete graphs, which also introduces different degrees. [Thesis](https://www.academia.edu/126560019/Studies_in_graph_theory_distance_related_concepts_in_graphs)
- Ananthakumar’s paper on local DPD concerns distinguishing adjacent vertices. The condition in this problem distinguishes every pair. [Local DPD paper](https://doi.org/10.1080/09720529.2021.1891695)
- The full-text comparison below closes the prior-art check on the 2020 realization paper.

## Fresh-context internal review, 2026-11-28

The reviewer matched the quantified result to the original sheet, checked the shortest-walk bridge and degree, and accepted the parity and Sidon arguments, including the separate cubic case. The reviewer corrected the posed date to IWOCA 2009. January 2011 is the date of the updated sheet. [IWOCA catalogue](https://tomasz-radzik.github.io/IWOCA/problems_list.html)

Ding (2017), Theorems 3.1–3.4, concerns attaching paths and rectangular grids. These operations do not produce the required regular examples of arbitrary degree. The reviewer checked subsequent citations of Kumar (2020) and its abstract. No full text was accessible from the publisher, OpenAlex or Semantic Scholar, at that stage. The subsequent full-text review below supersedes this access limitation. [Ding](https://sxzz.whu.edu.cn/sxzz/ch/reader/create_pdf.aspx?file_no=20170614&flag=&quarter_id=6&year_id=2017)

## Clean release replay

A fresh sparse clone of local private snapshot `df1cec48bc3ecd303afe50e03c4b8052bac9b902` started without project build products. The shared dependency cache matched every manifest revision. The exact numerical replay, Lake build, axiom audit, and individual `leanchecker` replays of Statement, Cubic and Proof passed. Elapsed time was 20.6 seconds with peak child RSS 4,287,552 KiB. Lake suggested the optional Lean module syntax for two files. This hash belongs to the isolated private replay checkout, not the collection solve history.

## Full-text comparison, 2026-11-28 UTC

R. Ananthakumar’s paper appeared online on 4 July 2019 and in volume 23 (2020), pp. 809–823. Definition 1.1 uses the same ordinary set of distances as Arumugam’s question. Theorem 2.3 treats rectangular path grids with boundary vertices of different degrees. Theorem 2.5 characterizes split DPD graphs as certain subgraphs of bistars. Theorems 2.6–2.7 and 3.1, 3.5 and 3.6 concern trees. The parameters realized in §3 include the DPD-number, its difference from metric dimension, and the cardinality of a DPD-set at a prescribed order. A nontrivial finite tree has a leaf, so it cannot be regular of degree at least three. Theorems 4.1–4.2 exclude graphs with specified structures. None of these results supplies a connected regular DPD graph at every degree. [Article](https://doi.org/10.1080/09720529.2019.1624347)

A fresh-context internal reviewer checked the supplied article, the original IWOCA sheet, the Lean statement and the cubic and general constructions. Germina and Joseph’s Theorem 2.13 gives an obstruction at high degree relative to order. Their Remark 2.14 gives a cycle of degree two. Searches by the source question, author, graph classes and later citations found no earlier resolution (search dated 2026-11-28). The full Lean theorem passed a fresh checkout replay with pinned dependencies.
