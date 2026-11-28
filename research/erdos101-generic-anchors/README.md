# Four-point lines from locally independent anchors

Let \(B\subseteq T\subset\mathbb R^2\) be finite. Suppose every point of
\(T\setminus B\) is the intersection of two distinct secants of \(B\).
Assume that for every \(A\subseteq B\) of size at most twelve, the \(2|A|\)
coordinates of its points are algebraically independent over \(\mathbb Q\).
Then every line containing four points of \(T\) is an anchor secant. There
are at most \(\binom{|B|}{2}\) such lines. With the anchor budget in R3.H2,
this is at most \(C|T|\).

The proof uses the moving-coordinate idea in Left to Solve note 197360.
The four-line conclusion follows from the classification of the remaining
five-anchor patterns.

## The coordinate test

Suppose a nonsecant line contains four distinct points. Choose one witness
for each. The witness of an anchor is that anchor itself. An intersection
witness consists of the two defining unordered pairs of anchors. The pairs
are disjoint, since two distinct lines sharing an anchor already intersect
at that anchor. No two of the four witnesses can share a secant, since
the line through their two distinct points would then be that secant.

Each used anchor occurs in at least three witnesses. Otherwise take an
affected point and two of the stationary points. Collinearity of this
triple is the vanishing of a determinant of homogeneous points. After
writing every witness as an anchor or a cross product of two secants,
the determinant is a polynomial in the coordinates of at most twelve
anchors. Local independence makes its vanishing a polynomial identity.

Vary the affected anchor while keeping the stationary witnesses fixed. An
anchor point itself moves freely and cannot stay on the line through the
two stationary points. For an intersection point, its defining secant
that does not use the moving anchor stays fixed. The other endpoint of
the moving secant lies off the fixed secant, because three distinct
anchors are noncollinear by local independence. Moving the anchor to
either endpoint of the fixed secant makes the intersection that endpoint.
Both of those endpoints must then lie on the stationary line. This makes
the original four-point line an anchor secant, contrary to its choice.

The four-point line contains no anchor point. If it contained \(b\in B\),
a second witness using \(b\) would already put two distinct points on a
secant through \(b\). A second witness exists by the multiplicity just
proved.

## The five-anchor patterns

The four witnesses now use four anchors each. Every anchor appears at
least three times, so at most five anchors occur. At least five occur
because the witnesses use eight distinct secants, while four anchors
give only six pairs.

Exactly one of the five anchors, say \(o\), is shared by all four witnesses.
Indeed, each witness omits one label and each label is omitted at most
once. The four pencil directions through \(o\) are distinct since the
line is not an anchor secant. Label them by their mates \(a_0,a_1,a_2,a_3\).
For the witness with mate \(a_i\), write \(a_{\sigma(i)}\) for the omitted
label. The map \(\sigma\) is a derangement of the four labels.

If \(\sigma\) has a two-cycle \(i\leftrightarrow j\), the witnesses with
mates \(a_i,a_j\) have the same complementary secant joining the other
two labels. This contradicts the absence of a shared secant.

The other possibility is a four-cycle. Relabel it so
\(\sigma(0)=1,\sigma(1)=2,\sigma(2)=3,\sigma(3)=0\).
Specialize
\[
o=(0,0),\quad a_0=(1,0),\quad a_1=(0,1),\quad
a_2=(1,2),\quad a_3=(2,-2).
\]
The first three intersections have homogeneous coordinates
\((-6,0,-4),(0,-2,-1),(1,2,3)\), respectively, and determinant \(16\).
Their collinearity determinant therefore cannot be a polynomial identity.

## Scope and verification

The Lean file checks the specialization principle, the endpoint test for
a moving coordinate, the affine determinant identities, the support
counts, the derangement alternatives, and the nonzero four-cycle
determinant. The geometric assembly is given above.

This gives the local-independence half of the proposed reduction. The
sparsity problem for configurations with a dependent subset of at most
twelve anchors remains open.
