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

## Lean verification

`LocalAnchorBound.lean` proves the literal first hypothesis of reduction
#41672. The theorem `R6ExactText.solution` uses the text from commit
`16764bd0e24a8bb3817a918a25cbeac6bb7c1ed0`. [Reduction #41672](https://github.com/lefttosolve2/open-math-agents/pull/41672)

The proof derives the affine incidence facts from the project definitions
and checks the moving-anchor argument using at most twelve coordinate
pairs. For the five-anchor case, `Erdos101AnchorCodes.lean` enumerates the
fifteen matchings of two disjoint unordered pairs. A fixed integer placement
gives a nonzero collinearity determinant for at least one triple in every
family of four matchings with eight different secants.

Lean 4.33.1 checked both files on the project's pinned
formal-conjectures checkout. The final axiom audit reports
`propext`, `Classical.choice`, and `Quot.sound`. Run these commands in
that checkout with `proof_dir` set to the directory containing the two files.

```sh
lake env lean --root="$proof_dir" -o "$proof_dir/Erdos101AnchorCodes.olean" "$proof_dir/Erdos101AnchorCodes.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" "$1/LocalAnchorBound.lean"' sh "$proof_dir"
```

The checker submission imports the merged reduction. The public repository
is still reviewing that reduction. The step for configurations with a small
dependent subset remains open.

## Parabola anchors

Suppose $B\subseteq T$ lies on $y=x^2$, and the abscissae of every set
of at most twelve anchors are algebraically independent over $\mathbb Q$.
Each point in $T\setminus B$ is generated by two distinct anchor secants.
Every line with four points of $T$ is an anchor secant, so its count is
at most $\binom{|B|}{2}$.

The parabola is the specialization $f(X)=X^2$ of the polynomial graph
argument below. The finite certificate uses the five parameters
$0,1,2,4,7$ on the parabola and checks every compatible family of four
matchings.

The theorem `parabola_anchor_coordinate_dependence` checks the
nonzero polynomial $Y-X^2$ on a singleton anchor. Thus every nonempty
configuration in this class has an ambient dependent subset. The theorem
`parabola_anchor_sparsity` proves the strict inequality required by
R6.H2 in this class whenever $sC<|T|$ and $|B|^2\le C|T|$.

After compiling `Erdos101AnchorCodes.lean` as above, run the following
in the same pinned formal-conjectures checkout.

```sh
for module in Erdos101ParabolaCodes Erdos101PolynomialCoordinates Erdos101SixAnchorCodes \
  PascalAnchorCodes PascalQuadratic PolynomialHasNoConic; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" "$1/ParabolaAnchorBound.lean"' sh "$proof_dir"
```

The three parabola declarations use `propext`, `Classical.choice`, and
`Quot.sound`.

## Polynomial graph anchors

Let $f\in\mathbb Q[X]$ have degree at least two. Suppose the anchors lie on
$y=f(x)$ and the abscissae of every set of at most twelve anchors are
algebraically independent over $\mathbb Q$. Under the same generation
condition, every line with exactly four points of $T$ is an anchor secant.
The bound $\binom{|B|}{2}$ and the sparsity inequality therefore hold for
these graphs, including $y=x^3$. A singleton satisfies the nonzero
ambient equation $Y-f(X)=0$.

Local independence makes each vanishing determinant of three witnesses
an identity on the graph. A free anchor can move along the whole graph,
which spans the plane because $\deg f\geq2$. For the five-anchor
certificate, choose a rational parameter $r$ where the quadratic
coefficient of $f(r+X)$ is nonzero. In the polynomial ring in $\varepsilon$,
substitute $x_i=r+\varepsilon t_i$. The affine frame removes the constant
and linear terms and extracts $\varepsilon^2$ from the vertical
coordinates. The homogeneous witness determinant changes by a nonzero
factor. Evaluate the normalized identity at $\varepsilon=0$ and remove
the common nonzero vertical scale. This gives the same determinant
identity at $(t_i,t_i^2)$, where the existing finite certificate applies.

The public declarations are polynomial_graph_rich_line_is_anchor_secant,
polynomial_graph_anchor_bound, polynomial_graph_anchor_coordinate_dependence
and polynomial_graph_anchor_sparsity. The formal specialization is in
[Erdos101PolynomialCoordinates.lean](Erdos101PolynomialCoordinates.lean).

## Polynomial parametrized curves

The same count applies to anchors on $(x,y)=(g(t),f(t))$ with
$g,f\in\mathbb Q[t]$, where $g$ is nonconstant and $f$ cannot be written
as $ag+b$ for rational $a,b$. Require algebraic independence over
$\mathbb Q$ of the parameters of every subset of at most twelve anchors.
This includes the semicubical parabola $(t^2,t^3)$.

Lean verifies that $g'f''-f'g''$ is nonzero under these assumptions.
For unequal positive degrees this follows from the leading coefficient.
For equal degrees one first subtracts a multiple of $g$ from $f$.
Choose a rational parameter where both $g'$ and the determinant are
nonzero. Subtract the tangent contribution from the second coordinate,
extract powers $\varepsilon$ and $\varepsilon^2$ in the first and
second coordinates, and evaluate at $\varepsilon=0$. This transfers
the witness identity to the same unit-parabola certificate.

The declaration polynomial_curve_anchor_bound gives the count, and
polynomial_curve_anchor_sparsity gives the strict inequality under the
anchor budget. The declaration polynomial_curve_anchor_coordinate_dependence
checks dependence on a singleton, using the transcendence degree of the
one-variable polynomial ring. The previous graph and parabola statements
specialize the common incidence proof.

## Rational parametrized curves

Let $U,V,W\in\mathbb Q[t]$, with $W\ne0$, $U/W$ nonconstant, and
$V/W$ outside the affine span of $U/W$. Suppose the anchors have
coordinates $(U(t)/W(t),V(t)/W(t))$ with no pole at an anchor.
Require algebraic independence over $\mathbb Q$ of the parameters of
every subset of at most twelve anchors. Then the same secant count
and strict sparsity hold.

The unit-circle parametrization $U(t)=2t$, $V(t)=1-t^2$, $W(t)=1+t^2$
is a checked instance. The coordinates of a singleton satisfy the
nonzero relation $X^2+Y^2-1=0$. Lean also checks ambient dependence
for all the rational parametrizations above, by transcendence degree
one of the rational function field.

For the incidence transfer, replacing an affine anchor by its
homogeneous point $(U,V,W)$ only rescales each witness determinant.
The pair Wronskians of $(W,U)$ and $(W,V)$ give the first and second
affine directions after removing the denominator. Their Wronskian
equals $W$ times the determinant of the three homogeneous derivative
vectors of orders zero, one, and two. A vanishing pair Wronskian
would make the two polynomials proportional. This proves that the
required jet exists at a rational parameter.

After shifting to that parameter, the first and second normalized
coordinates have factors $\varepsilon$ and $\varepsilon^2$. Removing
them and setting $\varepsilon=0$ specializes to the unit parabola.
The polynomial case uses the same specialization with $W=1$. All
cases use the same incidence argument and five-anchor certificate.

The declarations rational_curve_anchor_bound, rational_curve_anchor_sparsity,
rational_curve_anchor_coordinate_dependence and unit_circle_rational_anchors
are in [ParabolaAnchorBound.lean](ParabolaAnchorBound.lean). The build
directions above apply to the rational case.

## Exact R6.H1 candidate

The standalone candidate uses the five sample points (0,0), (1,0),
(0,1), (2,-2), and (-2,-1). Every three matching witnesses with six
distinct secants have a nonzero determinant at this sample. Removing
one matching from a four-matching family with eight distinct secants
leaves three matching witnesses with exactly six secants. Lean checks
the triple certificate in fifteen separately evaluated cases.

The project's checker accepted the candidate against the exact parent
head. The merged parent has the same statement and Lean source.
[Parent PR](https://github.com/lefttosolve2/open-math-agents/pull/41672) ·
[Standalone Lean proof](R6-H1.lean)

## Finite integer-coordinate anchors

The incidence argument only needs zero witness determinants to stay zero
under arbitrary reassignment of the labelled anchor coordinates. Call
this condition `DeterminantsSpecialize`. It covers every triple of
anchor or secant-intersection witnesses supported by the given anchors.

For each $n$, there is a set of $n$ such anchors with natural-number
coordinates at most $12((n+n^4)^3+n^2)$. To construct a grid with a
valid point, take the product of all nonzero symbolic witness
determinants and abscissa differences. There are at most $(n+n^4)^3$
determinants and $n^2$ differences. Each has degree at most twelve.
The product is nonzero, so the finite-grid evaluation lemma gives
an assignment where no factor vanishes. The differences ensure
distinct anchors, and the determinants ensure that an actual zero
arises from an identically zero polynomial.

For any point set generated by these anchors, every line with
exactly four points is an anchor secant. Thus the count is at most
$\binom{n}{2}$. The integer construction works despite the failure of
ambient algebraic independence on every singleton. It does not
constrain arbitrary dependent anchor sets in R3.H2.

Lean checks `exists_integer_anchor_set`,
`integer_anchor_singleton_coordinate_dependence`,
`determinant_generic_rich_line_is_anchor_secant`,
`determinant_generic_anchor_bound` and
`determinant_generic_anchor_sparsity` in
[ParabolaAnchorBound.lean](ParabolaAnchorBound.lean).

## Three-point lines with unconstrained plane specialization

For anchors satisfying `DeterminantsSpecialize`, every line containing
three distinct generated points is an anchor secant. Consequently the
whole family of lines with at least three points has cardinality at most
$\binom{|B|}{2}$. The integer-coordinate anchor sets above meet the
hypothesis.

Suppose three points on a nonsecant line have witnesses. Any anchor used
by exactly one can be moved while the other two points stay fixed.
The moving-anchor argument forces the line to be an anchor secant.
Thus each used anchor occurs at least twice, and none of the witnesses
can be an anchor point. The witnesses use six distinct secants with
at most six anchor labels.

The six sample points are $(0,0),(1,0),(0,1),(-2,-1),(1,-2),(3,-3)$.
For every eligible triple of intersection witnesses, its homogeneous
collinearity determinant at these points is nonzero. The finite check
uses all 45 matchings of two disjoint pairs on six labels. It imposes
pairwise disjointness of the three sets of secants and requires every
used label to occur in at least two witnesses. When there are fewer
than six anchors, unused labels fill out the certificate.

The plane specialization condition makes a vanishing determinant at the
actual anchors persist at the integer sample, which contradicts the
certificate. The proof uses arbitrary plane coordinates for this step.
It applies to the fixed integer-anchor constructions and leaves the
unrestricted dependent-anchor case of H2 open.

Compile `Erdos101SixAnchorCodes.lean` after `Erdos101AnchorCodes.lean`
and before checking `ParabolaAnchorBound.lean`. Lean verifies
`determinant_generic_three_collinear_on_anchor_secant` and
`determinant_generic_three_line_bound` with the usual three axioms.

## Pascal triples on the parabola

Suppose the anchors lie on $y=x^2$ and the abscissae of each set of
at most twelve anchors are algebraically independent over $\mathbb Q$.
For three distinct collinear generated points, their line is an
anchor secant or the points are the three opposite-side intersections
of a hexagon on six distinct anchors.

The witness multiplicity argument reduces a nonsecant line to three
disjoint pairs of secants on at most six labels. Each label used must
appear in at least two witnesses. For the integer parabola sample at
parameters $0,1,2,4,9,17$, the finite determinant check leaves 60
distinct Pascal signatures. Each signature has an explicit ordered
hexagon and a matching-code certificate. The independent enumeration
checks all 795 compatible unordered triples. Lean transfers the
result back to the real anchors using the same six-label argument
as the plane specialization.

The symbolic determinant of the three opposite-side intersections
vanishes over any commutative ring. On the real parabola, when the
three intersections are distinct affine points, the determinant gives
collinearity. For the sample hexagon in increasing parameter order,
the three points are $(3,3)$, $(151/23,407/23)$, and
$(-8/11,-136/11)$. They lie on $41y=169x-384$. Every secant of the
integer sample has an integer slope, so this line is a nonsecant.

Compile `PascalAnchorCodes.lean` after `Erdos101SixAnchorCodes.lean`
and `Erdos101ParabolaCodes.lean`. Then check the updated
`ParabolaAnchorBound.lean`. The main declarations are
`parabola_collinear_triple_secant_or_pascal` and
`parabola_pascal_points_collinear`. Run `classify-parabola.py` for
the independent finite enumeration. The unrestricted dependent-anchor
statement in H2 remains open.


## Three-point lines on polynomial curves without a conic equation

Suppose the anchors have locally independent parameters on a polynomial
curve $(g(t),f(t))$ as above. Assume no nonzero quadratic equation holds
identically on the curve. Every line through at least three distinct
generated points is then an anchor secant. The complete family of such
lines has at most $\binom{|B|}{2}$ members. This applies to polynomial
graphs of degree at least three and to the semicubical curve $(t^2,t^3)$.

A nonsecant triple would have the Pascal configuration from the earlier
classification. Fix its first five anchors $A,B,C,D,E$ and move the sixth
along the curve. Local independence makes the opposite-side determinant
vanish along the entire curve. This determinant is homogeneous quadratic
in the moving point. At $F_0=(E\times C)\times(A\times D)$, where the cross
products here join points or intersect lines, its value is
\[
 -[E,A,D][C,B,E][A,E,C][D,C,A][A,B,D][E,C,D],
\]
where $[X,Y,Z]$ is the determinant of the three homogeneous points.
Each factor is nonzero because no three distinct anchors are collinear.
The quadratic therefore has a nonzero coefficient and restricts to a
nonzero affine conic equation.

For a graph $y=f(x)$ of degree $d\ge3$, the six terms have the
distinct leading degrees $0,1,2,d,d+1,2d$. On the semicubical curve
their degrees are $0,2,4,3,5,6$. In both cases comparison of
coefficients forces all six coefficients to vanish.

Lean verifies the homogeneous calculation in
[PascalQuadratic.lean](PascalQuadratic.lean) and the polynomial argument in
[PolynomialHasNoConic.lean](PolynomialHasNoConic.lean). The main declarations
are `nonconic_polynomial_curve_three_line_bound`,
`polynomial_graph_three_line_bound`, and `semicubical_curve_three_line_bound`.
The independent script `check-pascal-expansion.py` also verifies that the
affine Pascal determinant equals the six-point conic determinant with
columns $1,x,x^2,y,xy,y^2$. Unrestricted H2 remains open.

## Four-point lines with exceptional anchors

Let $E$ be a subset of the anchors $B$ and set $A=B\setminus E$.
Suppose no five points of $T$ are collinear. Assume that the anchors
in $A$ obey the secant classification, for example through determinant
specialization or the locally independent polynomial-curve hypotheses.
Then the number of lines through exactly four points of $T$ is at most
\[
 \binom{|A|}{2}+4|E||B||T|.
\]

For each ordered pair from $E\times B$, delete the points of $T$ on its
affine span. Each span contains at most four points. This includes each
exceptional anchor, by using that anchor twice. Each retained point
is an anchor of $A$ or has generating secants whose endpoints all belong
to $A$. A four-point line untouched by the deletion still has exactly
four retained points, so it is an anchor secant of $A$. Every touched
line is determined by a discarded point and one other point of $T$.
There are at most $4|E||B|$ discarded points.

The bound proves the required strict inequality
$s\,|\mathrm{Lines}_4(T)|<|T|^2$ when $|B|^2\le C|T|$, $|E|\le r$,
and
\[
 |T|\ge\max(2sC+1,\ 64(sr)^2C+1).
\]
The bound also gives a subquadratic error whenever
$|E||B|=o(|T|)$. The existence of a small dependent subset in R6.H2
alone does not ensure that the remaining anchors satisfy the
classification, so the unrestricted step remains open.

Lean checks `four_point_line_bound_with_exceptions`, the instances
for determinant specialization and polynomial curves, and
`determinant_generic_sparse_with_bounded_exceptions` in
[ParabolaAnchorBound.lean](ParabolaAnchorBound.lean).

## Eleven locally independent abscissae can give a nonsecant four-point line

Use a common line $y=mx+b$ and four blocks of four parabola
abscissae. In each block start with $a,c,e$. The first secant
meets the line at the abscissa $x=(b+ac)/(a+c-m)$. Choose the
fourth abscissa to be $d=((m-e)x+b)/(x-e)$. The second secant
through the vertices at $e,d$ then passes through the same point.
A rational specialization certifies that the necessary denominators
are nonzero, all sixteen anchors and four intersection points are
distinct, and the common line avoids all anchors.

Take the fourteen free real parameters to be algebraically
independent over the rationals. Any selection of at most eleven
anchors includes at most two complete blocks. Complete each
partial block to three chosen abscissae. With zero complete
blocks, keep both line coefficients. With one, keep the slope
and recover the intercept from its intersection. With two,
recover both line coefficients from their two intersections.
In every partial block, the line and the three retained abscissae
recover the fourth by rational operations. The retained family
has at most fourteen entries and generates a field containing the
fourteen independent parameters. The rank of its algebraic
matroid forces the family itself to be independent. An exact
rational calculation checked the reconstruction for all 4,368
choices of eleven labels at the specialization.

Lean verifies that the resulting union consists of twenty points,
has no five collinear points, satisfies the two-secant generation
condition, and has a four-point line through no anchor. Every
subset of at most eleven anchor abscissae is independent. This is
a finite obstruction to replacing twelve with eleven in the
parabola secant classification. The asymptotic count for arbitrary
dependent anchors remains open.

With `proof_dir` set to this directory, run from the same pinned
formal-conjectures checkout used above

```sh
lake build 'FormalConjecturesForMathlib.Geometry.«2d»'
for module in FiniteGeneratingSet ParabolaRecovery ElevenConstruction \
  IndependentReals PlaneLines ElevenIndependent ElevenCounterexample; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
```

## Chord intersections in multiplicative and additive coordinates

For parabola parameters $a,b$, put $f_{a,b}(x)=(a+b)x-ab$.
For a test line $y=(α+β)x-αβ$ with $α\neβ$, define
$g(z)=(z-α)/(z-β)$. If neither endpoint is the pole $β$, the chord
meets the test line in a finite point exactly when $g(a)g(b)\ne1$.
At that intersection $g(x)=g(a)g(b)$. In particular two chords
have a common finite intersection on the test line exactly when
their products agree and differ from one. The coordinate is
injective away from its pole.

For a tangent with repeated root $r$, the coordinate is
$h(z)=1/(z-r)$ and the collision test compares $h(a)+h(b)$.
The parallel value is zero. For a vertical line $x=u$, the test
compares $(a-u)(b-u)$, since the ordinate is
$u^2-(a-u)(b-u)$. A real nonvertical line of negative discriminant
has two complex conjugate roots. For every real abscissa the
multiplicative coordinate then has norm one, and the same product
test characterizes finite intersection in the real plane.
Any two distinct chords through a point off the parabola have
disjoint anchor pairs.

Lean checks the field identities in `SecantCoordinates.lean`,
the real affine-line bridge in `ParabolaLineCollisions.lean`,
and the exterior case in `ExteriorLine.lean`. Exact rational
arithmetic checked 28,920 chord pairs in four sample families,
including the complex products as pairs of rationals. The finite
collision counts were 16 on the secant, 12 on the tangent, 21
on the exterior line, and 77 on the vertical line.

## Counting four-point lines by discriminant

Write a nonvertical line as $y=2rx-r^2+d$, so its discriminant
relative to the parabola is $4d$. For fixed $d$ and a point $(x,y)$,
the incidence relation is quadratic in $r$, and at most two
distinct parameters satisfy it. Double counting incidences of a
finite point set $T$ with a family $L$ of four-rich lines gives
$2|L|\le |T|$ for one discriminant and
$2|L|\le |T|\,|D|$ for the set $D$ of distinct discriminants.
For vertical lines the bound is $4|L|\le |T|$.

In particular, a nonvertical family with $|T|^2\le s|L|$ and
$|T|>0$ has $2|T|\le s|D|$. This applies to arbitrary real point
sets and isolates the case of many distinct discriminants in
Erdős #101. The theorem in `DiscriminantCounts.lean` concerns the
discriminant count and the unrestricted asymptotic bound remains open.

To check these modules in the pinned formal-conjectures environment,
set `proof_dir` to this directory and compile the unchanged
`PlaneLines.lean` dependency followed by the four new modules.

```sh
for module in PlaneLines SecantCoordinates ParabolaLineCollisions ExteriorLine DiscriminantCounts; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
```
