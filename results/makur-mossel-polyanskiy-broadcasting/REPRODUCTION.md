# Finite reproduction

The script layers.py counts each full set of flipped wires exactly. At depth k, for each row y and root b its jth integer coefficient counts wire assignments with j flips. Evaluate the resulting law as ∑ c_j δ^j(1−δ)^(k(k+1)−j), then take half the sum of the absolute differences. At each stage the masses over all configurations equal the complete binomial counts. This gives the TV as an exact function of δ (an absolute sum of polynomials), including any changes in sign. The script prints all eight depth-two signed coefficient vectors.

| NAND depth | δ=1/100 | δ=1/10 | δ=1/4 |
|---|---|---|---|
| 1 | 49/50 | 4/5 | 1/2 |
| 2 | 12242699/12500000 | 472/625 | 11/32 |
| 3 | 1498577549651/1562500000000 | 44608/78125 | 35/256 |
| 4 | 93452797638186894780313/97656250000000000000000 | 610699136/1220703125 | 5365/65536 |

For AND under the shared copy/reset representation, any input forced to zero settles its gate at zero under both roots. Disagreement can propagate only along copying wires with no incoming forced-zero obstruction. This reproduces the local mechanism used in MMP §III. For example, with left parent 0 and right ?, an uncertain output requires left wire force 1 and right wire copy, with probability δ(1−2δ). If the gate is NAND, complementation changes the output labels and leaves that probability unchanged.

For XOR the root coefficient obeys addition modulo two with identity ends. Its rows at depths 0…4 are 1, 11, 101, 1111, 10001. The full signed laws generally contain correlations. At powers of two only the two endpoint coefficients survive, the dyadic fact in MMP's coding argument. At such a depth simultaneously toggling the two fresh boundary noise bits toggles the row by exactly the source word. The two-bit noise law and its translate overlap by a positive amount depending only on δ. Using that overlap at successive disjoint dyadic depths gives a fresh chance to couple the complete rows. The exact replay checks the Pascal identity and computes the binary laws for AND, XOR, NAND, and IMP through depth four.

Run python -B layers.py in this folder. Domain at depth four contains 20 independent edges per root, grouped by row and flip count. There is no limiting inference from these data. The local potential calculation is a separate all-parameter argument.

The JavaScript replay also evaluates these twelve NAND entries by direct signed-law propagation at the three rational crossover probabilities and checks every fraction in the table.

## Different left and right maps

Python enumerates sets of flipped edges and counts outcomes by Hamming weight. JavaScript instead marginalizes the possible received bits at each site and multiplies site probabilities to propagate complete row laws. They compare all 16 two-input gate tables, all 16 ordered pairs of unary maps, depths 1 through 3, both roots and noise 1/3, 1/4 and 1/10. All 4,608 conditional distributions are normalized, including zero-probability configurations. At each fixed depth k and noise 1/d, two integers with the common denominator d^(k(k+1)) represent equal probabilities exactly when their numerators agree. The verifier compares the complete serialized lists byte for byte. Their SHA-256 digest is `16bbf68ccb3191448791b58213a74294d228915fc57318d95f6b0432190bfa9d`. The unbounded-depth result is checked separately in Lean.
