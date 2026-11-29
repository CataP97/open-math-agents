# A power saving for a fixed coordinate alphabet size

For each integer $q\ge4$ there are $C_q<\infty$ and $\eta_q>0$ such that
every finite $S\subset\mathbb R^D$ with at most $q$ values in each
coordinate has at most $C_q|S|^{2-\eta_q}$ unordered collinear
four-point subsets. The constants are independent of $D$ and of the
actual coordinate values. With no five collinear, this counts
four-point lines. This result uses $q$ fixed. The estimate in
[the main supplement](README.md) gives a uniform bound when $q$ varies.

## The one-coordinate inequality

Fix $0<t<u<1$ and a real alphabet $B$ of size at most $q$. Let $R$ be
the subset of $B^4$ consisting of
$(x,(1-t)x+ty,(1-u)x+uy,y)$. Any two symbols of a tuple determine the
whole tuple, because the four parameters $0,t,u,1$ are distinct. Write
$$
 T_R(f_0,f_1,f_2,f_3)=\sum_{(x_0,x_1,x_2,x_3)\in R}
                        \prod_{i=0}^3 f_i(x_i)
$$
for nonnegative functions on $B$. Cauchy–Schwarz on endpoint and
intermediate pairs gives $T_R(f)\le\prod_i\|f_i\|_2$.

With the four norms normalized to one, equality requires both sums
of squared endpoint and intermediate products over $R$ to equal one.
The two product distributions on the tuples must agree, by equality
in Cauchy–Schwarz. Therefore the Cartesian product of the endpoint
supports is mapped bijectively onto the Cartesian product of the
intermediate supports. If the endpoint supports have sizes $a,b$,
each intermediate support has size at least $a+b-1$. Indeed the sum
of two ordered finite real sets has a strictly increasing path of
length $a+b-1$ from their least to their greatest sum. Positive
scaling preserves the sizes of the sets. When $\max(a,b)>1$,
$(a+b-1)^2>ab$, contradicting the bijection. Hence the equality
cases are the four unit point masses at a tuple of $R$.
`AffineRectangles.lean` verifies the cardinality obstruction at the
heart of this equality argument using translated subsets and their
extremal elements.

There is in fact a common $p_q>2$ for all such relations such that
$$
  T_R(f)\le\prod_i\|f_i\|_{p_q}.
$$
For a fixed relation consider $p\in[2,5/2]$ and normalize each
function in $\ell^p$. Near the equality profile at a tuple
$(x_i^*)$, let $z$ be the largest $\ell^p$ norm of the part of any
function away from $x_i^*$. The term at that tuple is at most
$(1-z^p)^{1/p}\le1-z^p/p$. Every other tuple differs in at least
three coordinates, so its term is at most $z^3$. Since $|R|\le q^2$,
the inequality holds whenever $z\le(2/(5q^2))^2$. We next give a
uniform deficit away from those neighborhoods and obtain an explicit
$p_q$.

## A quantitative gap at the Cauchy–Schwarz exponent

Normalize the four functions in $\ell^2$. For a tuple $z\in R$,
write $P_z=f_0(z_0)^2f_3(z_3)^2$ and
$Q_z=f_1(z_1)^2f_2(z_2)^2$. Put $d=1-T_R(f)$. The two pair
projections are injective, and
$$
 2d=(1-\sum_z P_z)+(1-\sum_z Q_z)+\sum_z(\sqrt{P_z}-\sqrt{Q_z})^2.
$$
All three terms are nonnegative. Call a symbol heavy at a threshold
$\lambda$ if its squared function value is at least $\lambda$.
If $d\le\lambda^2/32$, any pair of heavy endpoints occurs in
$R$. A missing such pair would cost at least $\lambda^2$ in
$1-\sum P_z$. For its tuple we have
$\sqrt{Q_z}\ge\lambda-\sqrt{2d}\ge\lambda/2$,
so each intermediate symbol is heavy at $\lambda^2/4$. The same
argument runs from intermediate pairs to endpoint pairs.

Set $\lambda_0=1/(100q^9)$, $\lambda_{j+1}=\lambda_j^2/4$,
$H=1+\lceil\log_2 q\rceil$ and $d_*=\lambda_H^2/32$.
Suppose $d\le d_*$. Each coordinate has a heavy symbol at
$\lambda_0$ because its squared values sum to one. If some
coordinate had two, start with the pair of endpoint or intermediate
supports containing that coordinate, with sizes at least two
and one. The heavy-pair property and the ordered sumset bound then
give at least two heavy symbols in each coordinate of the other
pair at $\lambda_1$. Iterating, the sizes after step $j\ge1$
are at least $2^{j-1}+1$. Both coordinates in each direction are
linear combinations with two nonzero coefficients, so the sumset
bound applies also in the reverse direction. At step $H$ this
exceeds $q$, a contradiction.

Thus each coordinate has exactly one symbol heavy at $\lambda_0$.
Each has squared value at least $1-(q-1)\lambda_0\ge1/2$.
The chosen endpoint pair occurs in $R$. Its intermediate
symbols have squared values at least $1/16$, by
$\sqrt{Q_z}\ge1/2-\sqrt{2d}\ge1/4$. They are therefore the
two chosen intermediate symbols. After normalizing the functions
in any $\ell^p$ with $2\le p\le5/2$, the largest tail norm
away from this tuple is at most $\sqrt{2q\lambda_0}$.
This is at most $(2/(5q^2))^2$, as required in the one-coordinate
analysis.

If $d>d_*$, the finite-dimensional norm comparison gives
$\prod_i\|f_i\|_p\ge q^{4/p-2}$. Choose
$\eta_q=d_*/\log q$ and $p_q=4/(2-\eta_q)$, with natural
logarithm. Then $p_q\in(2,5/2]$ and
$q^{4/p_q-2}=\exp(-d_*)\ge1-d_*>T_R(f)$.
Together the two cases prove the inequality uniformly over all
alphabets of size at most $q$. An explicit lower bound is
$\eta_q\ge(400q^9)^{-8q}/(2\log q)$, since
$\lambda_H=4(\lambda_0/4)^{2^H}$ and $2^H\le4q$.

## Tensor products and the count

The inequality tensorizes over the coordinate relations, with the
same two parameters on every coordinate and potentially different
alphabets. To verify this, fix a valid tuple of first coordinates
and apply the remaining-coordinate inequality to the four slices.
Sum the products of their slice norms using the one-coordinate
inequality. The $\ell^{p_q}$ norm of the vector of slice norms is
the full $\ell^{p_q}$ norm. Induction proves the tensor-product
inequality in every dimension.

Write $p=p_q$ and $\alpha=4/p\in(1,2)$. Induct on $n=|S|$.
Split at any coordinate that takes more than one value, with fiber
sizes $n_1,\ldots,n_l$, $l\le q$. A collinear quadruple outside a
single fiber uses four distinct coordinate values. Fix four of
them in increasing order. They fix $t,u$. Using the indicator
functions of the four fibers in the remaining coordinates, the
tensor-product inequality bounds the number of such quadruples by
$(n_i n_j n_k n_l)^{1/p}$, with the indices taken over those four
fibers.

Let $M$ be the largest fiber size and $r=n-M$. At least three of
any four selected fibers are outside a fixed largest one, so the
product bound is at most $n^{1/p}r^{3/p}\le n^{\alpha-1}r$.
The induction deficit satisfies
$$
 n^\alpha-\sum_i n_i^\alpha
 \ge n^\alpha-M^{\alpha-1}n
 \ge (\alpha-1)n^{\alpha-1}r.
$$
The last inequality is concavity of $x^{\alpha-1}$. At most
$\binom q4$ choices of four coordinate values contribute. This
closes induction with $C_q=\binom q4/(\alpha-1)$ and
$\eta_q=2-\alpha$. For $q<4$ there are no collinear quadruples,
since the points on such a line would need four distinct values in
some coordinate.
