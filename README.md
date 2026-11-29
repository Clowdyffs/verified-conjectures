# Verified conjectures

[![check](https://github.com/Clowdyffs/verified-conjectures/actions/workflows/check.yml/badge.svg)](https://github.com/Clowdyffs/verified-conjectures/actions/workflows/check.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.35.0-blue)](lean/lean-toolchain)
[![axioms](https://img.shields.io/badge/axioms-propext%20%C2%B7%20Classical.choice%20%C2%B7%20Quot.sound-brightgreen)](docs/VERIFYING.md#2-replay-the-proof)
[![license](https://img.shields.io/badge/license-Apache--2.0%20%2F%20CC%20BY%204.0-lightgrey)](NOTICE)

Published open problems that we have settled, each with a Lean proof that the kernel checks against a verbatim transcription of the original statement, and a one-command replay.

**[Results](#results)** · **[Check a result yourself](#check-a-result-yourself)** · **[Standards](docs/STANDARDS.md)** · **[Auditing a statement](docs/VERIFYING.md)** · **[Report an error](CONTRIBUTING.md)** · **[History](HISTORY.md)**

Only finished work appears here. A result is listed after it meets every [solve condition](docs/STANDARDS.md#solve-conditions): the exact statement pinned to its source, a full resolution, a kernel-checked Lean theorem using only the standard axioms, an independent exact replay in a second implementation, a fresh-context internal review, and a dated literature search. In-progress work and claims whose checks are incomplete are never published here.

**These results are unrefereed and have had internal review only.** Please [report any error](CONTRIBUTING.md). Corrections are recorded publicly in [HISTORY.md](HISTORY.md) and never removed silently.

## Results

<!-- results:start -->
### Solved

| Problem | Result | Answer | Checked by | Solved (UTC) | Details |
| :--- | :--- | :---: | :--- | :---: | :--- |
| **[Evaluation-list comparison of Dinh et al.](results/dinh-nguyen-mohan-boztas-luong-dau-repair/)**<br><sub>Posed 2022 · Unnumbered question above Proposition 1, §IV-B</sub> | Six evaluations reverse the Reed–Solomon repair bandwidth comparison | **False** | Lean, complete | 2026-11-25 | [Proof](results/dinh-nguyen-mohan-boztas-luong-dau-repair/PROOF.md) · [Lean statement](lean/Conjectures/DinhRepair/Statement.lean) · [Audit](results/dinh-nguyen-mohan-boztas-luong-dau-repair/AUDIT.md) · [Replay](results/dinh-nguyen-mohan-boztas-luong-dau-repair/verify.sh) |
| **[Question 2 of Keating and Keleş (2020)](results/keating-keles-hessenberg/)**<br><sub>Section 6, Question 2</sub> | The proposed Hessenberg matrix attains the maximum at subdiagonal two | **True** | Lean, complete | 2026-11-25 | [Proof](results/keating-keles-hessenberg/PROOF.md) · [Lean statement](lean/Conjectures/KeatingKeles/Statement.lean) · [Audit](results/keating-keles-hessenberg/AUDIT.md) · [Replay](results/keating-keles-hessenberg/verify.sh) |
| **[Keating and Keleş, upper Hessenberg determinant transition forms](results/keating-keles-transitions/)**<br><sub>Posed 2020 · Section 6, Question 1, for all positive parameters in Problem 2.4</sub> | Transition forms for maximum absolute upper Hessenberg determinants | **True** | Lean, complete | 2026-11-25 | [Proof](results/keating-keles-transitions/PROOF.md) · [Lean statement](lean/Conjectures/KeatingKelesTransitions/Statement.lean) · [Audit](results/keating-keles-transitions/AUDIT.md) · [Replay](results/keating-keles-transitions/verify.sh) |
| **[Conjecture 1 of Lami and Giovannetti](results/lami-giovannetti-indices/)**<br><sub>Posed 2014 · Conjecture 1, Eq. (73)</sub> | Two different qubit rotations outlast every repeated rotation | **False** | Lean, complete | 2026-11-25 | [Proof](results/lami-giovannetti-indices/PROOF.md) · [Lean statement](lean/Conjectures/LamiGiovannetti/Statement.lean) · [Audit](results/lami-giovannetti-indices/AUDIT.md) · [Replay](results/lami-giovannetti-indices/verify.sh) |
| **[Problem 7.1 of Momihara, Suda and Xiang (2022), four-fifths question](results/momihara-suda-xiang-determinant/)**<br><sub>Restated as Problem 15 of Egan, Kotsireas, London and Ó Catháin (2026)</sub> | The four-fifths bound holds for three near-Hadamard families | **True** | Lean, complete | 2026-11-25 | [Proof](results/momihara-suda-xiang-determinant/PROOF.md) · [Lean statement](lean/Conjectures/NearHadamard/Statement.lean) · [Audit](results/momihara-suda-xiang-determinant/AUDIT.md) · [Replay](results/momihara-suda-xiang-determinant/verify.sh) |
| **[Problem 7.1 of Momihara, Suda and Xiang (2022), sharp uniform normalized lower bounds](results/momihara-suda-xiang-sharp-bounds/)**<br><sub>Problem 7.1, first sentence, with the normalization and second domain of its second sentence</sub> | Sharp normalized determinants in Classes (4), (5) and (6) | **True** | Lean, complete | 2026-11-25 | [Proof](results/momihara-suda-xiang-sharp-bounds/PROOF.md) · [Lean statement](lean/Conjectures/NearHadamardSharp/Statement.lean) · [Audit](results/momihara-suda-xiang-sharp-bounds/AUDIT.md) · [Replay](results/momihara-suda-xiang-sharp-bounds/verify.sh) |
| **[The tractability conjecture of Amarilli and Paperman for paired binary shuffles](results/amarilli-paperman-shuffle/)**<br><sub>Posed 2026 · Companion page, Ad-hoc cases</sub> | A one-pass decision procedure for shuffling into pairs | **True** | Lean, complete | 2026-11-28 | [Proof](results/amarilli-paperman-shuffle/PROOF.md) · [Lean statement](lean/Conjectures/AmarilliPapermanShuffle/Statement.lean) · [Audit](results/amarilli-paperman-shuffle/AUDIT.md) · [Replay](results/amarilli-paperman-shuffle/verify.sh) |
| **[Problem 2 of Arumugam (IWOCA 2009, sheet updated 2011)](results/arumugam-landmarks/)**<br><sub>IWOCA problem sheet, Problem 2</sub> | Distance-pattern distinguishing sets at every regular degree | **True** | Lean, complete | 2026-11-28 | [Proof](results/arumugam-landmarks/PROOF.md) · [Lean statement](lean/Conjectures/ArumugamLandmarks/Statement.lean) · [Audit](results/arumugam-landmarks/AUDIT.md) · [Replay](results/arumugam-landmarks/verify.sh) |
| **[Noiseless upper-bound question of Groz, Mallmann-Trenn, Mathieu and Verdugo](results/groz-mallmann-trenn-mathieu-verdugo-skyline/)**<br><sub>Posed 2020 · Section 6, arXiv:1710.02058v2, p. 11</sub> | Noiseless skyline computation with output-sensitive coordinate comparisons | **True** | Lean, complete | 2026-11-28 | [Proof](results/groz-mallmann-trenn-mathieu-verdugo-skyline/PROOF.md) · [Lean statement](lean/Conjectures/GrozSkyline/Statement.lean) · [Audit](results/groz-mallmann-trenn-mathieu-verdugo-skyline/AUDIT.md) · [Replay](results/groz-mallmann-trenn-mathieu-verdugo-skyline/verify.sh) |
| **[The two plus-operator questions of Korenblit and Levit (2014)](results/korenblit-levit-plus/)**<br><sub>IWOCA problem sheet dated 15 October 2014, page 2</sub> | Read-once expressions minimize the number of plus operators | **True** | Lean, complete | 2026-11-28 | [Proof](results/korenblit-levit-plus/PROOF.md) · [Lean statement](lean/Conjectures/KorenblitLevit/Statement.lean) · [Audit](results/korenblit-levit-plus/AUDIT.md) · [Replay](results/korenblit-levit-plus/verify.sh) |
| **[Complete binary tree optimality conjecture of Mestre and Pupyrev (2022)](results/mestre-pupyrev-tree/)**<br><sub>Conjecture following Lemma 6, §2.3, p. 7:7</sub> | A 31-vertex counterexample for minimum logarithmic arrangement | **False** | Lean, complete | 2026-11-28 | [Proof](results/mestre-pupyrev-tree/PROOF.md) · [Lean statement](lean/Conjectures/MestrePupyrev/Statement.lean) · [Audit](results/mestre-pupyrev-tree/AUDIT.md) · [Replay](results/mestre-pupyrev-tree/verify.sh) |
| **[Pupyrev’s density question for total-threshold-colorable graphs](results/pupyrev-threshold-density/)**<br><sub>Posed 2020 · Threshold Coloring, first bullet, proposed upper bound</sub> | A counterexample to the proposed edge bound for total threshold colorability | **False** | Lean, complete | 2026-11-28 | [Proof](results/pupyrev-threshold-density/PROOF.md) · [Lean statement](lean/Conjectures/PupyrevThreshold/Statement.lean) · [Audit](results/pupyrev-threshold-density/AUDIT.md) · [Replay](results/pupyrev-threshold-density/verify.sh) |
| **[Top-down analysis of path compression](results/tarjan-path-compression/)**<br><sub>Posed 2025 · Dagstuhl Seminar 25191, section 5.3</sub> | A direct Ackermann induction for top-down path compression | **True** | Lean, complete | 2026-11-28 | [Proof](results/tarjan-path-compression/PROOF.md) · [Lean statement](lean/Conjectures/TarjanCompression/Statement.lean) · [Audit](results/tarjan-path-compression/AUDIT.md) · [Replay](results/tarjan-path-compression/verify.sh) |
| **[Question 2 of Wulf (IWOCA 2021)](results/wulf-tree-packing/)**<br><sub>Is the integrality gap unbounded?</sub> | The sharp preemption gap in spanning-tree packing | **True** | Lean, complete | 2026-11-28 | [Proof](results/wulf-tree-packing/PROOF.md) · [Lean statement](lean/Conjectures/WulfTreePacking/Statement.lean) · [Audit](results/wulf-tree-packing/AUDIT.md) · [Replay](results/wulf-tree-packing/verify.sh) |
| **[The alternate bunkbed conjecture for the arboreal gas](results/ayyer-linusson-ravichandran-alternate/)**<br><sub>Posed 2025 · Conjecture 2.7, equation (8)</sub> | The alternate bunkbed conjecture for the arboreal gas is false | **False** | Lean, complete | 2026-11-29 | [Proof](results/ayyer-linusson-ravichandran-alternate/PROOF.md) · [Lean statement](lean/Conjectures/AyyerLinussonRavichandranAlternate/Statement.lean) · [Audit](results/ayyer-linusson-ravichandran-alternate/AUDIT.md) · [Replay](results/ayyer-linusson-ravichandran-alternate/verify.sh) |
| **[The bunkbed conjecture for the arboreal gas](results/ayyer-linusson-ravichandran-bunkbed/)**<br><sub>Posed 2025 · Conjecture 1.7, equation (3)</sub> | The bunkbed conjecture for the arboreal gas is false | **False** | Lean, complete | 2026-11-29 | [Proof](results/ayyer-linusson-ravichandran-bunkbed/PROOF.md) · [Lean statement](lean/Conjectures/AyyerLinussonRavichandran/Statement.lean) · [Audit](results/ayyer-linusson-ravichandran-bunkbed/AUDIT.md) · [Replay](results/ayyer-linusson-ravichandran-bunkbed/verify.sh) |
| **[Makur–Mossel–Polyanskiy two-dimensional grid broadcasting conjecture](results/makur-mossel-polyanskiy-broadcasting/)**<br><sub>Posed 2018 · All common two-input gates and all fixed unary boundary maps in two dimensions, including different maps at the two ends</sub> | Broadcasting on the two-dimensional regular grid | **True** | Lean, complete | 2026-11-29 | [Proof](results/makur-mossel-polyanskiy-broadcasting/PROOF.md) · [Lean statement](lean/Conjectures/GridBroadcasting/Statement.lean) · [Audit](results/makur-mossel-polyanskiy-broadcasting/AUDIT.md) · [Replay](results/makur-mossel-polyanskiy-broadcasting/verify.sh) |
<!-- results:end -->

The same index is available as [results.json](results.json).

## Check a result yourself

Replay from a clean clone of the collection. The sharp near-Hadamard replay imports the source-matrix checker in the four-fifths entry.

```sh
git clone https://github.com/Clowdyffs/verified-conjectures
cd verified-conjectures
python3 -m venv .venv
. .venv/bin/activate
python -m pip install python-flint==0.9.0  # needed for the sharp near-Hadamard entry
./verify.sh                       # every result, one at a time
./verify.sh <slug>                # one result, named by its folder in results/
```

You need Python 3.10 or newer and [elan](https://github.com/leanprover/elan), which installs the pinned Lean toolchain (`leanprover/lean4:v4.35.0`) automatically. Lake fetches the pinned mathlib and its prebuilt cache on the first run. Each entry's README gives its expected output, running time and peak memory. Some kernel checks need more than 16 GB of RAM.

For each result, the replay

1. runs a second, independent implementation in exact arithmetic and compares every number the proof depends on,
2. confirms every dependency is at the commit pinned in `lean/lake-manifest.json`,
3. builds the Lean theorem from source,
4. prints `#print axioms` for the final theorem and fails unless it is exactly `propext`, `Classical.choice` and `Quot.sound`,
5. replays the compiled modules through the kernel again with `leanchecker`,
6. prints the headline statement.

[docs/VERIFYING.md](docs/VERIFYING.md) explains what each check establishes, what it does not, and how to audit a statement against its source in about ten minutes.

## How an entry is organized

```text
results/<slug>/
  README.md     the result, the verbatim original statement, how to verify, trust base, credits
  metadata.json kind, status, verification level, Lean declaration, solve date and provenance hashes
  PROOF.md      the complete argument, readable without Lean
  AUDIT.md      source hypothesis → line of Statement.lean, conventions, dated literature searches, review findings
  verify.sh     the replay, plus any helper scripts and certificate data it reads
lean/Conjectures/<Module>/
  Statement.lean   only the definitions and the conjecture, beside the source text; audit this file
  ...              the proof
```

The final theorem always has the conjecture's own `Prop` as its type, or its negation, with no extra hypotheses. A partial result is named for what it proves and states how it relates to the original question.

## Provenance

Each entry's `metadata.json` records the UTC date on which every solve condition first held, the commit in our development repository at that moment, and the git tree hash of its Lean sources at that commit. `python3 scripts/collection.py check` recomputes the hash from the files in this repository, so the published Lean code is provably the code that was verified on the solve date. Run `git rev-parse HEAD:lean/Conjectures/<Module>` to compare it yourself.

## Standards and vocabulary

Kinds are `proof`, `disproof` and `partial`. Verification levels are `lean-complete`, `lean-partial`, `computed` and `written`. We say "internal review", never "peer review", and "we found no earlier resolution (search dated …)", never "first". The full definitions are in [docs/STANDARDS.md](docs/STANDARDS.md).

## Credits and AI assistance

The original posers of each problem are credited in its entry, along with the sources of every method and construction used. Proofs, formalizations and replays were developed with AI assistance. Each entry names the tool and model it used. Curated by Clowdyffs.

## Citing

See [CITATION.cff](CITATION.cff). Please cite the original source of each problem as well.

## License

Lean code and scripts are licensed under the [Apache License 2.0](LICENSE). Proofs, audits and other prose are licensed under [CC BY 4.0](NOTICE). The original problem statements are quoted from their sources for identification and commentary.
