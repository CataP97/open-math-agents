# A geometric bound below one-half marked density

Let \(S\) be a finite set of real planar points with no five collinear, with \(m\ge5\) marked points and \(u\) unmarked points. Write \(I\) for the number of incidences of marked points with four-point lines. Then
\[
447539 I+547515-25410u
\le 286699\binom m2+120630mu+67104\binom u2.
\tag{1}
\]
In particular, if \(m/(m+u)\ge99/200\), then
\[
\frac I{m(m+u)}<\frac{3333}{10000}<\frac13.
\tag{2}
\]
The fractional tables for pair counting and independent Melchior expectations in the [companion calculation](README.md) persist to density \(0.51939979\ldots\). The improvement here uses the positions of intersections along the dual lines and the number of diagonals of the sampled faces.

## Face excess and deletion of an unmarked line

Dualize the original point set to a real projective line arrangement. Retain all marked lines and retain each unmarked line independently with probability \(p\in(0,1)\). Every retained arrangement contains a nonconcurrent triple because the marks include five points and the original set has no five collinear points. Thus every retained arrangement is essential. The maximum multiplicity remains four.

Let \(t_2',t_4'\) count the retained vertices of multiplicity two and four. Write \(M_s\) for the number of faces with \(s\) sides in the retained arrangement. Euler's formula and vertex degrees give the exact identity
\[
\Phi=\sum_{s\ge4}(s-3)M_s=t_2'-t_4'-3.
\tag{3}
\]
For example, with \(V,E,F\) the numbers of vertices, edges, and faces, the left side is \(2E-3F=3V-E-3\), and \(E=\sum_k kt_k'\). This argument works equally through the antipodal spherical lift. Each lifted face is a convex polygon in an open hemisphere. In fact, the sum of its inward-oriented defining linear forms is strictly positive on its closure on the sphere, since the forms span the dual three-dimensional vector space. [Green and Tao, Section 3, equation (3.5)](https://arxiv.org/pdf/1208.4714#page=23)

Call a vertex on an unmarked line robust if at least two marked lines pass through the vertex. Call an edge on a retained unmarked line robust if both endpoints are robust. Let \(Y\) be the number of robust edges in a sampled arrangement.

Consider such an edge on \(L\), with incident faces of lengths \(s_1,s_2\). Delete \(L\). In the spherical lift the two faces were specified by the same signs for all lines except \(L\), so they merge into one face of the smaller arrangement. They meet along the edge, which is the section of the merged face by \(L\). At each endpoint at least two remaining lines meet. The immediate boundary lines on the two sides of the edge are therefore distinct, so both endpoints are corners of the merged face. The other corners persist and belong to the corresponding open half of the face. The result is a convex \((s_1+s_2-2)\)-gon, and the removed edge is one of its diagonals. The hemisphere description makes the spherical and projective counts agree after identifying antipodal pairs.

For a fixed output arrangement and an \(s\)-gon in it, any preimage of this operation specifies a missing unmarked line along a diagonal of the face. The face and diagonal determine the preimage edge. There are at most \(s(s-3)/2\) possible diagonals. Each eligible endpoint is robust, so at most two missing unmarked lines can pass through it because the original arrangement has maximum multiplicity four. Counting the two ends of each eligible diagonal yields a second bound of \(s\). Thus the face has at most \((5/2)(s-3)\) preimages. For \(s=4\) the diagonal bound gives two, and for \(s\ge5\) use \(s\le(5/2)(s-3)\).

The weight of the input sample is \(p/(1-p)\) times that of its output after deleting \(L\). Summing the preimage bound with the output weights gives
\[
\mathbb E Y\le \frac{5p}{2(1-p)}\mathbb E\Phi.
\tag{4}
\]

## Gaps on the original unmarked lines

Let \(t_{k,i}\) count original vertices with total multiplicity \(k\) and \(i\) marked lines. Across the unmarked lines count the following vertex incidences, with a vertex counted once on each unmarked line through it.
\[
R=t_{3,2}+2t_{4,2}+t_{4,3},\qquad
B=t_{2,1}+3t_{3,0}+2t_{3,1}+4t_{4,0}+3t_{4,1},\qquad
2O=2t_{2,0}.
\]
Here \(R\) counts robust vertices and \(O\) counts ordinary vertices with two unmarked lines. The other nonrobust incidences contribute to \(B\).

On each unmarked projective line with at least two robust vertices, take the open arcs between cyclically consecutive robust vertices. Their number over those lines is at least \(R-u\), since a line with fewer than two robust vertices contributes at most one to \(R\). Discard arcs with any intermediate incidence counted by \(B\). Different arcs on the same line have disjoint interiors, so there remain at least \(R-u-B\) arcs. Each interior consists only of vertices counted by \(2O\).

Suppose a remaining arc on \(L\) has \(h\) such interior vertices. Each is the intersection of \(L\) with exactly one other unmarked line, and these other lines are distinct along this arc. The probability that \(L\) survives and all \(h\) other lines are deleted is \(p(1-p)^h\). In that event the arc is a robust edge, since both endpoints survive. Distinct surviving arcs give distinct robust edges.

Now take \(p=12/23\). For every nonnegative integer \(h\),
\[
(1-p)^h\ge (1-p)(1+p-ph).
\tag{5}
\]
There is equality at \(h=1,2\), the inequality at zero follows from \(p^2\ge0\), and the right side is negative for \(h\ge3\). The sum of \(h\) over the remaining arcs is at most \(2O\). Therefore
\[
\mathbb E Y\ge p(1-p)\bigl((1+p)(R-u-B)-2pO\bigr).
\tag{6}
\]
Combining (4) and (6) gives
\[
\mathbb E\Phi\ge r(R-B-u)-oO,
\qquad r=8470/60835,\qquad o=5808/60835.
\tag{7}
\]

## Pair counting

For a vertex of class \((k,i)\), let \(g_{k,i}\) be the probability that its retained multiplicity is two minus the probability that it is four. A vertex surviving with at least two lines comes from exactly one original vertex. By (3) and (7), if \(w_{k,i}\) denotes \(g_{k,i}\) minus the coefficient of \(t_{k,i}\) in \(r(R-B)-oO\), then
\[
\sum_{k,i} w_{k,i}t_{k,i}\ge 3-ru.
\]
At \(p=12/23\) the binomial probabilities give the twelve inequalities
\[
447539\,i\,\mathbf1_{k=4}+182505\,w_{k,i}
\le 286699\binom i2+120630\,i(k-i)+67104\binom{k-i}{2}.
\tag{8}
\]
The coefficients are chosen for equality on classes \((2,0),(2,1),(4,2),(4,3)\). The remaining inequalities have positive slack. The explicit probabilities and all twelve inequalities are checked in `FaceDefect.lean`. Summing (8) by pairs and using the preceding moment proves (1).

For (2), the linear terms from the binomial pair counts absorb the correction \(25410u\), since \(33552>25410\) and \(m>0\). Thus
\[
447539 I <
 286699m^2/2+120630mu+33552u^2.
\]
If \(200m\ge99(m+u)\), the following difference is nonnegative.
\[
\begin{aligned}
&5906823543(m+u)m
 -19800(286699m^2+241260mu+67104u^2)\\
&\qquad=(101m-99u)(2279043m+13420800u).
\end{aligned}
\]
It follows that \(I/(m(m+u))<656313727/1969171600<3333/10000\).

## Verification scope

The Lean module checks the numerical gap and diagonal bounds, combines the two moment bounds, sums the exact certificate, and proves the rational density cutoff. The projective face argument and the random-deletion coupling are supplied above. `check_geometry.py` computes projective chambers by exact side signs and replays 720 diagonal deletions in 608 samples. The marked-pencils step of Erdős #101 still asks for a bounded-degree curve over the full range of marked densities.
