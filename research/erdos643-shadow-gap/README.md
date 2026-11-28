# A linear excess over the pair shadow

For every prime \(p\ge 5\) there is a 3-uniform hypergraph on \(n=2p^2+3p\)
vertices whose disjoint edge pairs all have distinct unions. It has
\(10p^2+p(p-1)/2\) edges and \(10p^2\) pairs in its shadow. The ratio of the
excess to \(n\) tends to \(1/4\) along these prime orders.

The complete five-vertex blocks are related to Füredi's Example 1.3. The
12-vertex, 31-edge, 30-pair example in Left to Solve notes 151608 and 160458
already refutes the exact shadow inequality. The construction here quantifies
the additive gap. [Füredi's paper](https://www.renyi.hu/~furedi/PUBS3/furedi_030_cca1984_disj-union-free.pdf#page=2)

## The tripartite family

Label each of three vertex parts by \(\mathbb F_p\). Include every transversal
\((x,y,z)\) with \(z=x+y\). Also include \((x,y,z)\) with \(z=2x+3y\) when
\(d=z-x-y\) lies in \(D=\{1,\ldots,(p-1)/2\}\subset\mathbb F_p\).
The defect \(d=x+2y\) determines \(x\) for each fixed \(y\), so the second
table adds \(p|D|\) different transversals.

A repeated disjoint union of transversals would exchange one coordinate of
a pair of transversals. This follows because both decompositions choose one
vertex from each part per edge. Of the three parts, the number exchanged is
one or two for a genuinely new decomposition. Relabeling the two edges of
that decomposition reduces the second case to the first.

Fix the two unexchanged coordinates. In each of the two inputs, the first
and second tables give the two candidate values of the remaining coordinate.
The ordered pair of candidates determines the input. For the \(z\)-coordinate
these forms are \(x+y\) and \(2x+3y\), with determinant 1. For \(x\) they are
\(z-y\) and \((z-3y)/2\). For \(y\) they are \(z-x\) and \((z-2x)/3\). Both
pairs determine their two inputs. A coordinate exchange would give the same
unordered pair of candidate values at two distinct inputs. Equal orientations
contradict injectivity. Opposite orientations give opposite nonzero defects
since the difference of the two candidates equals the defect up to a fixed sign.
The set \(D\) excludes opposite defects.

## Adding the complete blocks

Give each first-table transversal two private vertices and add all ten
triples on its five vertices. Two such blocks meet in at most one vertex
because two coordinates determine a first-table transversal. Keep the
second-table transversals.

A union of two disjoint edges can involve private vertices of at most two
blocks. If it involves two, each decomposition has one edge supported in each
of those blocks. The edges can only exchange common vertices, and the blocks
share at most one. The sizes force the decomposition to agree. If only one
block is involved, two disjoint triples cannot both lie in that five-vertex
block. Each decomposition therefore uses one block triple and one
transversal. The block contains just one terminal in each of the three parts,
so the transversal cannot exchange its vertex in a part with any different
terminal of the same part in the block. When the union has no private
vertex, the tripartite argument applies.

Each of the \(p^2\) blocks contributes ten triples and ten different pairs.
Pairs from different blocks are distinct. Every pair of vertices on a
second-table transversal also lies on a first-table transversal, since that
table determines the remaining coordinate from either pair. The second
table thus adds \(p|D|\) edges and zero shadow pairs.

## Verification

The Lean declaration \`prime_field_shadow_gap\` checks the construction,
uniformity, absence of repeated disjoint unions, and the three cardinalities
for every prime \(p\ge5\). The independent integer enumerator checks every
disjoint edge pair at \(p=5,7,11\).

## A quadratic excess with shared auxiliary vertices

For every prime $p\ge 7$ there is a 3-uniform family on $17p$ vertices with
$10p^2+p(p-1)/2$ edges, $10p^2$ covered pairs, and no repeated disjoint
union. The gap is a positive fraction of the square of the vertex count.
In particular, allowing any fixed linear additive term does not repair
the proposed pair-shadow inequality.

Use the same terminal triples and second table. Give the complete block
indexed by $(x,y)$ one auxiliary vertex in each of two parts. Its label
in the first part consists of $x+3y$ and a color in $\{0,\dots,6\}$.
The second part uses $x+4y$ and a separate color. The five uncolored
coordinate forms are pairwise independent. Two vertices in distinct
parts therefore determine at most one block.

Fix one of the auxiliary coordinate forms $L$ and one of the three
terminal positions $i$. Let $g_i(u)$ be the ordinary terminal value of
the block $u$. Let $h_i(u)$ be the value in the second table when the
other two terminal values are fixed to those of $u$. The three choices
of $h_i$ are $(x-2y)/2$, $(y-x)/3$, and $2x+3y$. Both maps
$u\mapsto(L(u),g_i(u))$ and $u\mapsto(L(u),h_i(u))$ are invertible.
They define a permutation $u\mapsto v$ by
$L(u)=L(v)$ and $h_i(u)=g_i(v)$. Each block has at most six distinct
neighbors, taking the three permutations and their inverses. Greedy
coloring separates every unequal pair linked this way.

Any repeated disjoint union of triples would exchange two distinct
vertices between two fixed pairs. When all four triples come from
blocks, the pair uniqueness forces all six vertices into one
five-vertex block. When they use only terminal vertices, the original
tripartite argument applies. With two terminal exchanged vertices, a
pair containing an auxiliary vertex makes the two exchanged vertices
belong to distinct terminal parts. Neither alternative triple over the
other pair can belong to the second table, since it uses all three
terminal parts. The resulting four block triples are impossible.

The remaining case exchanges an auxiliary vertex and a terminal
vertex. If exactly one triple is from the second table, the two blocks
sharing the auxiliary vertex are linked by one of the permutations.
They must be distinct because the added triple has nonzero defect.
Sharing the auxiliary vertex would give them the same color, a
contradiction. If two triples are from the second table, the common
auxiliary label and the common replaced terminal value determine the
same block. Its two other terminal vertices would belong to both
fixed pairs, contrary to disjointness.

Every block contributes ten distinct pairs and ten distinct triples.
An added transversal covers only pairs already present in the blocks.
The number of added transversals is $p(p-1)/2$.

Lean verifies the exact cardinalities, absence of repeated disjoint
unions, and counterexamples to every fixed linear additive correction.
The main declarations are `prime_field_quadratic_shadow_gap` and
`violates_linear_pair_shadow_slack`. Compile `ShadowGap.lean`,
`Erdos643CompactLabels.lean`, and `Erdos643Switch.lean` to files of
the same basename with extension `.olean` in the proof directory.
Then check `Erdos643CompactShadow.lean` with that directory prepended
to `LEAN_PATH` in the pinned formal-conjectures environment.
The independent enumerator `verify-compact.py` checks all disjoint
pairs at $p=7,11,13$.

## Two auxiliary colors on an infinite prime progression

Over a prime field with quadratic character values
$\chi(2)=\chi(5)=1$ and $\chi(3)=-1$, give both auxiliary labels
the same two-valued color of $d=x+2y$. The color records whether
$\chi(d)=1$. Retain the raw labels $x+3y$ and $x+4y$ and the same
set of second-table triples.

The transition from a block $u$ to the block $v$ with the same raw
auxiliary label and the replacement terminal value has the following
multipliers on the defect coordinate.

| Raw auxiliary label | First terminal | Second terminal | Third terminal |
|---|---:|---:|---:|
| $x+3y$ | $5/6$ | $4/3$ | $3/2$ |
| $x+4y$ | $3/4$ | $5/3$ | $5/3$ |

All six multipliers have character $-1$. A transition at zero defect
fixes its block. Every transition between distinct blocks therefore
changes the color, which is exactly the separation required in the
switch proof. The construction and its cardinality proofs use the same
implementation for any number of colors.

Quadratic reciprocity gives the required character values for every
prime $p\equiv31\pmod{120}$. Dirichlet's theorem gives arbitrarily
large primes in this reduced progression. The resulting family has
$7p$ vertices, $10p^2+p(p-1)/2$ triples, and $10p^2$ pairs in its
shadow. The explicit gap divided by the square of the vertex count
tends to $1/98$. The Lean statement `explicit_quadratic_slack` verifies
that every smaller rational quadratic correction fails on arbitrarily
large numbered vertex sets.

KoaOkano's affine packing of the 12-vertex seed gives another explicit
quadratic family. AtTheGallows's footprint-packing analysis gives
a stronger asymptotic lower bound via Wilson designs. The two-color
argument gives an explicit size and deficit for each prime in the
stated progression.
[Affine packing](https://github.com/KoaOkano/open-math-agents/tree/codex/conjecture-research/research/erdos643) ·
[Footprint packing](https://github.com/AtTheGallows/open-math-agents/tree/514564fe4a59cc9eba94754366d8c41338c6ce4c/research/erdos643)

Compile `Erdos643BinaryColor.lean` after `Erdos643CompactLabels.lean`
and before `Erdos643CompactShadow.lean`. Then check
`Erdos643BinaryBounds.lean` with the compiled files on `LEAN_PATH`.
The independent `verify-binary.py` checks exact counts and every
potential switch at $p=31,41,89$. It detects collisions in the
uncolored control at all three sizes.
