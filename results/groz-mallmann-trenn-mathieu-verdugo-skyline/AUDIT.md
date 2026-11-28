# Statement and novelty audit

The precise 2020 question appears in the conclusions of [arXiv:1710.02058v2, p. 11](https://arxiv.org/pdf/1710.02058v2#page=11). The strict, same-coordinate Boolean probe is defined on p. 2. The source defines strict domination as weak domination in every coordinate with strict improvement in at least one. Its earlier 2017 version's Future Work section conjectures a bound for noisy comparisons. [2017 version](https://arxiv.org/pdf/1710.02058v1#page=15)

| Source condition | Mathematical treatment |
| --- | --- |
| Finite input, arbitrary dimension | The public theorem accepts every positive finite input size and every dimension. The empty input is handled by the executable. |
| Nondominated points | Every output ID satisfies the maximality equivalence against every input ID. |
| Points may tie | Both weak and strict pivot prefixes are located. All input IDs equal to a maximal vector are emitted. The output parameter counts distinct maximal vectors. |
| Noiseless atomic queries | Every raw query receives an axis and two input IDs. Lexicographic merge and tournament costs count short-circuit probes. Sortedness and rank witnesses are proof data. |
| Uniform upper bound | The explicit constant 64 is independent of input size, dimension, skyline size and coordinate domain. |
| Unknown skyline size | The executable restart loop stops on a successful budget and charges preceding failed attempts. |
| Prior bounds | The theorem gives an upper bound in the noiseless comparison model. No lower bound or noisy guarantee is claimed. |

## Literature review, 2026-11-28

Searched “skyline noiseless atomic comparisons arbitrary dimensions”, “output-sensitive maxima coordinate comparisons”, Pareto and maximal-vector variants, later citations and the original 2017 and 2020 versions. We found no earlier resolution (search dated 2026-11-28). Groz et al.'s deterministic bound is $O(nd\log(dh))$. The lower bound in their Theorem 7 assumes noise, a separate model. Groz and Milo's iterative lexicographic extraction and Chan's doubly exponential schedule are earlier components. [Groz et al.](https://arxiv.org/pdf/1710.02058v2) · [Groz and Milo](https://doi.org/10.1145/2745754.2745775) · [Chan](https://doi.org/10.1007/BF02712873)

Kirkpatrick and Seidel's classical maxima algorithm gives the desired time for two and three dimensions. Its high-dimensional bound has a logarithmic exponent depending on $d$. Barbay and Rojas exhibit balanced instances where even their structural-entropy bound has that exponent. Liu, Xiong and Xu analyze a planar algorithm. Hu et al. study external-memory transfers at fixed dimension. These bounds do not specialize to the uniform deterministic atomic-query claim. [Kirkpatrick–Seidel](https://doi.org/10.1145/323233.323246) · [Barbay–Rojas](https://arxiv.org/pdf/1701.03693) · [Liu–Xiong–Xu](https://doi.org/10.1016/j.ipl.2014.06.014) · [Hu et al.](https://www.cse.cuhk.edu.hk/~taoyf/paper/soda13.pdf)

## Internal findings

- The original tie-free formulation selected a maximum of the first coordinate. The present lexicographic selection and two tie boundaries handle all weak and equal coordinates.
- A proof about permissible trace shapes allowed traces unrelated to the actual pass. The revised implementation performs the counted sorts, binary searches, tournaments, filtering and restarts. The direct theorem uses the resulting output and count.
- An unconstrained natural-number input model leaves the connection to arbitrary ordered coordinate alphabets implicit. The finite rank representation proves strict comparison equivalence from the order laws, with ranks used solely as mathematical witnesses.
- The array implementation's memory and elementary-work estimates are supported by the written proof. The candidate Lean reference uses ordinary lists and separately bounds oracle calls.
- Python reproduced 11,681 exhaustive inputs with 444,700 probes. The separate JavaScript implementation agreed with exhaustive dominance on the same input families and seven additional cases, including high dimension and three failed budgets. These finite checks exercise algorithms rather than establishing asymptotics.

## Source-to-statement map and fresh review

In the entry’s `Statement.lean`, lines 8–12 give coordinatewise weak domination and skyline maximality, lines 14–21 define equality of vectors and exactly one representative per maximal vector, lines 24–25 specify the raw-oracle entry point, and lines 30–37 state output-set correctness, the existence of a representative list, and the uniform bound for every such list. The source calls the size of the skyline $k$; counting distinct maximal vectors also covers indexed inputs with coincident vectors. In the source set convention the lists represent sets. The theorem specifies the set of returned IDs and imposes no order on it. The executable returns the empty set and makes zero comparisons when $n=0$.

A fresh internal reviewer given the public question and final sources re-elaborated the proof with Lean 4.35.0 on 2026-11-28. The reviewer checked that only actual input IDs are compared, coordinate ranks are proof-only, budget failures are charged, comparisons along tied coordinates are counted, and every valid representative list gives exactly the same $h$. They found no mathematical blocker. They identified Chan and Lee’s grouping-and-search lemma for the plane as a closer precursor, and the entry and paper now credit it. Its staircase search depends on planar order. They also checked that the written array-work estimate is separately identified. [Chan and Lee, §2.1, Lemma 2.1](https://tmc.web.engr.illinois.edu/comp.pdf)

## Solve receipt, 2026-11-28 UTC

The private solve commit is `506e4b18610d3881a6fe3955c1b151b60b908e80`. A fresh clone sharing only Git objects checked out the exact entry and module at that commit. Its working tree was clean. The entry verifier rebuilt the 12 Lake targets with Lean 4.35.0 using only the standard library. The final theorem had exactly the three permitted axioms. Secondary kernel checking succeeded on ten source modules. Python reported 11,681 ordered inputs and 444,700 atomic comparisons. JavaScript independently passed all 11,681 inputs and seven additional boundary cases. The explicit theorem printed by the verifier is 64 n d (1 + floor(log2 h)) raw comparisons for h ≥ 1.
