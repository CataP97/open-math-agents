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
