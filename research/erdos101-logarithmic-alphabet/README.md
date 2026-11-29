# A logarithmic alphabet dependence for four-rich lines

For affine rows supported on at most $B$ symbols per coordinate, set
$M=\max(1,B^2)$ and

$$r=2+\frac{1}{10000(1+\log M)}.$$

Lean verifies $rH(X)\le\sum_{i=0}^3H(X_i)$. The existing entropy-to-count
argument gives the dimension-independent four-rich-line bound
$K_Bn^{\alpha_B}$ with $\alpha_B=4/r$ and
$K_B=(B^4+1)/(\alpha_B-1)$. Here $n$ counts points and each coordinate of
the point set takes at most $B$ values. [Previous construction](https://github.com/CataP97/open-math-agents/tree/e368bff89403c6256f6f78781e3ab87ba2d0503c/research/erdos101-effective-alphabet)

## Comparing two rows

At three ordered positions let $s_1,s_2,s_3$ be the signs of the
differences between two rows. The middle difference is a positive
linear combination of the other two. It follows that
$s_1s_2+s_2s_3-s_1s_3$ is one for distinct rows and zero for identical
rows. The identity includes equality of the values at one position.

The expectation of each product of two comparison signs is zero under
the product of the two marginal laws. Under the actual pair law, its
absolute value is at most twice the $\ell^1$ distance to the product
law. The square of that distance is at most four times the relative
entropy. Summing the comparison identity and using the squared
three-term bound gives a full entropy gain of at least $1/9216$
when every row has mass at most $7/8$.

## Concentration at a row

If one row has mass $1-u$ and $0<u\le1/8$, any other row differs
from it in at least two of the first three coordinates. At least one
pair therefore has joint escape mass at least $u/3$. The corresponding
product escape mass is at most $u^2$. The finite relative entropy test
with weight $\log 2$ on this event gives a full entropy gain of at least
$u/24$.

For $-\log u\ge5(1+\log M)$, the previous near-atom argument gives
$\sum_i H(X_i)\ge(5/2)H(X)$. On the remaining near-atom range,
$H(X)\le6u(1+\log M)$, and the $u/24$ gain suffices for the stated
coefficient. Away from an atom the bound $H(X)\le\log M$ gives the
same coefficient.

## A growing alphabet

The pointwise estimate yields
$4n^2\exp(-\sqrt{\log n}/200)$ when
$\sqrt{\log n}\ge500$ and
$\log B\le \sqrt{\log n}/500$. Indeed the logarithmic coefficient
gives $2-\alpha_B\ge 1/(75\sqrt{\log n})$ in this range, while
$K_B\le4B^4$. Thus the count is $o(n^2)$ for this growing-alphabet regime.
The unrestricted planar problem allows larger alphabets.
[Registered problem](https://lefttosolve.com/p/Erdos101.erdos_101)

## Reproduction

Run `python3 replay.py` to check 5,915 sign identities, including 840
one-coordinate ties. The same replay checks the entropy inequalities on
192 finite laws using 70-digit decimal logarithms and exact rational
masses and comparisons.

The previous signed package is included in the sibling
`erdos101-effective-alphabet` directory. From the pinned Formal
Conjectures checkout with its Mathlib cache, run
`lake env python3 /path/to/verify.py`. The verifier checks the pinned
basis, builds the Lean modules, audits their axioms, and runs the replay.
