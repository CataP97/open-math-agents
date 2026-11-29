# Colour concentration for four-point lines in Erdős #101

Partition the points into disjoint red and blue sets of sizes $r$ and
$b$. Let $G$ be the family of four-point lines that have at most two
blue points, let $g=|G|$, and let $c_3$ count its lines with three red
points. Distinct lines share at most one point, so the ordered red
pairs and the mixed pairs used on different lines are disjoint.
Let $U$ and $V$ count the unused ordered red pairs and mixed pairs,
respectively. Lean proves the exact identity

$$24g+3c_3+2U+5V=2r(r-1)+5rb.$$

Every line in $G$ uses at least two ordered red pairs. This gives
$2g\le r(r-1)$ as well as $24g\le 2r(r-1)+5rb$. The second inequality
is attained by a single line with two points of each colour.

## Thresholds

Put $n=r+b$. If $g>0$, solving the two quadratic inequalities gives

$$
r\ge\max\!\left\{
 \frac{1+\sqrt{1+8g}}2,quad
 \frac{5n-2-\sqrt{(5n-2)^2-288g}}6
\right\}.
$$

If there are at least $\delta n^2$ four-point lines, and at most
$\tau n^2$ of them have three or more blue points, the normalized
consequence is

$$
\frac r n\ge\max\!\left\{
 \sqrt{2(\delta-\tau)},\quad
 \frac{5-\sqrt{25-288(\delta-\tau)}}6
\right\}.
$$

Any separate upper bound on the number of lines through three or more
blue points supplies the term $\tau n^2$. The affine adapter proves
the normalized statement for finite families of actual affine lines.
In particular, it checks injectivity when passing from each line to
its marked point set and preserves the cardinality of the blue-rich
subfamily.

For blue points on a fixed-degree complex-irreducible plane curve of
degree two or at least four, the collinear-triple theorem of Raz,
Sharir, and de Zeeuw gives a separate bound of $O(b^{11/6})$ on the
blue-rich subfamily. This supplies a choice of $\tau$ tending to zero
as the total number of points grows. [Theorem 1.4](https://arxiv.org/pdf/1504.05012)

The counting argument is from Katsurado's 11:45 UTC public note on
Erdős #101. The exact finite quadratic threshold retains the linear
terms in the pair budgets.

## Reproduction

Run `python3 replay.py` for exact checks of all 65,536 colourings of
a four-by-four grid, 4,096 reproducible sampled subsets, and the
four-point equality example. From the pinned Formal Conjectures
checkout with its Mathlib cache, run
`lake env python3 /path/to/verify.py` to build the four Lean modules
and audit their axioms.
[Registered problem and team notes](https://lefttosolve.com/p/Erdos101.erdos_101)
