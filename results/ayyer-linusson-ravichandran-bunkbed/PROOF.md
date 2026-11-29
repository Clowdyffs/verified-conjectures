# A reversal at uniform activity 1/64

Let $G$ be a finite simple graph. In its bunkbed every vertex has two copies and a possible rung. Each horizontal base edge has one possible copy on each sheet. Write $D(G)$ for the unnormalized weight of connections from the lower copy of the first terminal to the lower copy of the second terminal, minus the weight of connections from the same source to the upper copy of the second terminal. We prove that $D(G)<0$ for some $G$ at uniform activity $1/64$. Dividing by the positive partition function preserves the sign.

## Counting with component partitions

Give each available edge integer weight 64 when absent and 1 when present. This multiplies every forest weight by the same positive factor $64^{|E(\widetilde G)|}$. A boundary state is the partition into connected components induced on the named vertices of an acyclic partial selection. Let $E_{ab}$ act on an observable of the resulting partition. It returns zero when $a,b$ already belong to one block. Otherwise it merges their blocks and evaluates the observable. An optional edge acts as $64I+E_{ab}$. The operators commute because a fixed set of additional edges is either cyclic in every ordering or acyclic with the same final partition. In particular $E_{ab}^2=0$. This prescription counts each unrooted forest once, including isolated vertices. [Forest subset correspondence](../../lean/Conjectures/AyyerLinussonRavichandran/ForestFold.lean) · [Partition operators](../../lean/Conjectures/AyyerLinussonRavichandran/Operators.lean)

A base pendant leaf at a vertex $c$ contributes a three-edge lifted path between its two copies. All proper subsets leave its two outer ports separate, of total weight $65^3-1=274624$. The full path contributes $E_{c_0c_1}$. Thus $k$ fresh base leaves contribute
$274624^k(I+kE_{c_0c_1}/274624)$. If an observable has nonnegative forest weight on **every** ordinary graph in this family, the coefficient of $k$ must be nonnegative, since the leaf count can be any natural number. The same reasoning applies with earlier forced merges already in the observable. By induction the universal conjecture would give a nonnegative gap after forcing all ten designated centre rungs, while other rungs stay optional. The original optional rung at a forced centre contributes the positive factor 64, since selecting it again would close a cycle. This argument will return a counterexample in the ordinary model, in which every rung is optional. [Leaf forcing](../../lean/Conjectures/AyyerLinussonRavichandran/Forcing.lean)

## The base graph before attaching the leaves

Start with a path $p_0,\ldots,p_{20}$ and ten distinct centres $c_0,\ldots,c_9$. Use the word

    0 1 2 3 1 0 4 5 6 3 2 7 6 5 4 8 9 7 2 9 8.

For each $i$, join $p_i$ to $c_{w_i}$ by $m=1065924$ length-two paths. Every path has its own new middle vertex. There are no duplicate base edges, and the two terminals are $p_0,p_{20}$. Each added middle vertex contributes both horizontal lifts of the two incident base edges and its optional rung. The realization lemma constructs each extension as a finite simple graph and proves that its edge choices have exactly the claimed effect on every boundary observable. [Graph realization](../../lean/Conjectures/AyyerLinussonRavichandran/SpokeGraph.lean) · [Private-vertex elimination](../../lean/Conjectures/AyyerLinussonRavichandran/Eliminate.lean) · [Graph-to-fragment correspondence](../../lean/Conjectures/AyyerLinussonRavichandran/Devices.lean)

With the ten centre rungs forced, the two copies of a centre become a single port $c$. Write $x,y$ for the lower and upper occurrence ports. The five possible boundary partitions are represented by the identity, $A=E_{xy}$, $B=E_{xc}$, $C=E_{yc}$ and $T=BC$. The three products of two distinct single merges all equal $T$. Two identical merges or any three merges give zero.

| Effect | $I$ | $A$ | $B$ | $C$ | $T$ |
|---|---:|---:|---:|---:|---:|
| One subdivided spoke | 1159725056 | 4096 | 278528 | 278528 | 192 |
| Full bundle and occurrence rung, divided by a positive common factor | 89470976 | 338229968 | 22904574912 | 22904574912 | 6036756379929 |

The first row sums all 32 choices of the five private edges. For the second, let $X=1159725056$ and write the first row as $X I+N$. The cube of $N$ vanishes. In $(XI+N)^m$ only terms of degrees zero, one and two in $N$ survive. Multiplying by the occurrence rung $64I+A$ and dividing by $962072674304 X^{m-2}$ gives the displayed second row. This is an identity of operators, valid even when earlier edges already identify some of the three ports. Each horizontal path-edge pair independently contributes weights $4096,64,64,1$ for neither, lower only, upper only and both. [Exact operator identities](../../lean/Conjectures/AyyerLinussonRavichandran/Bundle.lean)

## Two probes determine the sign

Add a mandatory edge from the lower source to the target copy of interest. The probe can be inserted into a forest precisely when the terminals are disconnected. If $W_s,W_c$ are the resulting forest weights for same- and cross-sheet probes, respectively, then the signed connected weight is $W_c-W_s$. The two probes are evaluated under the same normalization.

Process the word in order, inserting each path-edge pair immediately before the bundle at its right endpoint. For each of the four path choices or five bundle choices, attempt the corresponding merges. Reject a cycle, multiply by the indicated integer weight and add the result for the remaining state. Initially the only extra identification is the probe. A future choice can depend on a seen vertex only through its component relation on the remaining boundary vertices. Checking both the listed mergers and the resulting equivalence relation on that boundary certifies each backward-table entry against the raw recurrence. The final value on an empty continuation is 1. [Raw recurrence and checker](../../lean/Conjectures/AyyerLinussonRavichandran/WeightedMenu.lean) · [Link to the graph expression](../../lean/Conjectures/AyyerLinussonRavichandran/Compression.lean)

The two scaled counts and their difference are listed below. Both wiring decisions remove exactly the same positive factor. These integers count the reduced, forced-centre problem.

    same-wired 95099070957633046565773231010483424688603747560773598853352719542365034082678400827855739533574531293101486676819302742466176923199910952300640372666883352075098331951511666543307208912364902096370260414080250738275580837828504648828942574395178196138122491697629953965146724634034361857702311537982827754452985618400437346022337123570417664
    cross-wired 95099070957633046565773231010483424688603747560773598853352719542365034082678400827844345731985599212771933936473915471578915339987750603367966382930046431666647953601223740910001268565490730508069440873683085845783634047444935786910520265500493658237110582340179303874820181673035364085582381542851965789623000141885221335534606637034635264
    scaled gap -11393801588932080329552740345387270887261583212160348932673989736836920408450378350287925633305940346874171588300819540397164892491946790383568861918422308894684537901011909357450650090326542960998997772119929995130861964829985476515216010487730486535782400

The cross-wired weight is strictly smaller. This contradicts the forced-centre implication of a universal ordinary inequality. Hence at activity $1/64$ some finite simple ordinary bunkbed has strictly greater cross-sheet connection probability. Python checks the two wiring counts. A separate JavaScript implementation retains the three terminals, counts the events directly and obtains the same two integers by taking complements. [Python replay](full_boundary.py) · [JavaScript replay](full-replay.mjs) · [Final theorem](../../lean/Conjectures/AyyerLinussonRavichandran/Disproof.lean)

The proof establishes existence using finite pendant-leaf counts. It does not need an infinite graph, an inhomogeneous final activity or a post chosen in advance by the original measure.
