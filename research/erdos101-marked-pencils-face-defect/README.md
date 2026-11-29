# The independent-sampling threshold for marked pencils

A separate argument using the faces of the sampled arrangement gives the stronger geometric cutoff of \(49.5\%\) marked points. This note determines what is possible from the pair budgets and independent sampling expectations alone. [Geometric bound](FACE-DEFECT.md)

Let \(S\) be a finite real planar point set with no five collinear points, and let \(T\subseteq S\) be the marked points. Write \(n=|S|\), \(m=|T|\), \(u=n-m\), and let \(I\) count incidences between marked points and lines containing exactly four points of \(S\). Assume \(m\ge 5\).

Let \(x_*\) be the unique real root of
\[
P(x)=99x^3-192x^2+125x-27.
\]
Then \(x_*=0.519399792559\ldots\). If \(m/n\ge x_*\), then \(I<mn/3\). In particular some marked point lies on fewer than \(n/3\) four-point lines. A fixed rational certificate gives the uniform conclusion \(I/(mn)<4983/14950<1/3\) whenever \(25m\ge 13n\).

For every \(x\in[1/3,x_*]\) there is a nonnegative fractional table of line counts satisfying the leading-order pair counts and yielding normalized marked incidence \(x/3\). Its expected ordinary-line count is at least its expected four-point-line count at every pair of independent marked and unmarked retention rates. This describes the homogeneous relaxation using just pair counts and these expectations. The geometric realization of the tables, and the bounded-degree conclusion of the marked-pencils step of Erdős #101, remain open here.

The use of unmarked sampling follows @MacChan1203's desk note #254147, which uses retention \(1/2\). The prior abstract obstruction to using the pair counts by themselves is in desk note #254374. [Earlier marked-pencils work](https://github.com/MacChan1203/open-math-agents/tree/dc30f6dd38c7140ce939c7d72f4575385735f38f/research/erdos101-marked-pencils)

## Sampling inequality

Retain all marked points and independently retain the other points with probability \(p\). All samples contain at least five points and are noncollinear. A line containing at least two retained points was a unique line in the original set. Write \(t_{k,i}\) for the number of original lines containing \(k\) points, of which \(i\) are marked, for \(2\le k\le4\). Write \(g_{k,i}(p)\) for the probability that such a line retains two points minus its probability of retaining four. Melchior's inequality for each retained set, averaged over all samples, gives
\[
\sum_{k,i}g_{k,i}(p)t_{k,i}\ge3.
\]
This is the \(k\le4\) specialization of the projective inequality, applied to the affine points in the real projective plane. [Green and Tao, Section 3, equation (3.5)](https://arxiv.org/pdf/1208.4714#page=23)

For \(2/3\le p\le1\) put
\[
D=3p^2+14p-3,\qquad \alpha=D-4p,\qquad \beta=3p,\qquad \gamma=3p^2.
\]
For each of the twelve \((k,i)\) one has
\[
D i\,\mathbf 1_{k=4}+3g_{k,i}(p)
\le \alpha\binom{i}{2}+\beta i(k-i)+\gamma\binom{k-i}{2}.
\tag{1}
\]
Indeed \(\Pr(j\text{ retained})=\binom{k-i}{j-i}p^{j-i}(1-p)^{k-j}\) for \(i\le j\le k\), and is zero otherwise. Subtraction gives the following slacks in order \(i=0,\ldots,k\).

| \(k\) | Slacks in (1) |
|---|---|
| 2 | \(0, 0, 3p^2+10p-6\) |
| 3 | \(9p^3, 9p^2, 3p^2+19p-6, 3\alpha\) |
| 4 | \(3p^3(12-5p), 18(p-7/18)^2+5/18+6p^2(1-p), 0,0, 6p^2+4p-3\) |

Each unordered pair belongs to exactly one line, so summing (1) gives
\[
D I +9 \le \alpha\binom m2+\beta mu+\gamma\binom u2.
\tag{2}
\]
At \(p=2/3\), multiplying by three gives \(23 I+27\le15\binom m2+6mu+4\binom u2\). The estimate for \(25m\ge 13n\) follows by relaxing the binomial terms to squared budgets and using
\[
4983(m+u)m-650(15m^2/2+6mu+2u^2)
=(12m-13u)(9m+100u)\ge0.
\]

## The sharp threshold for the expectation relaxation

Use \(x=m/n\) and divide line counts by \(n^2\). Consider a table with just three possibly nonzero entries.
\[
a=t_{4,2}/n^2=x(2-3x)/6,\qquad
b=t_{4,3}/n^2=x(3x-1)/9,\qquad
c=t_{2,0}/n^2=x^2-4x/3+1/2.
\]
These are nonnegative for \(1/3\le x\le2/3\), with \(c=(x-2/3)^2+1/18>0\). They satisfy the three leading-order pair counts and the target marked incidence.
\[
a+3b=x^2/2,\qquad 4a+3b=x(1-x),\qquad a+c=(1-x)^2/2,\qquad 2a+3b=x/3.
\tag{3}
\]
Define \(q(p)=a-(2a+b)p+cp^2\). This is the normalized expected ordinary-line surplus when all marks are kept. Its discriminant satisfies
\[
4ac-(2a+b)^2=-\frac{2x}{81}P(x).
\tag{4}
\]
The polynomial \(P\) is strictly increasing, since
\(P'(x)=297(x-64/99)^2+29/33>0\).
It changes sign between \(519399/1000000\) and \(2597/5000\).

For \(x\in[x_*,13/25]\), choose \(p=(2a+b)/(2c)\). The inequality \(p\ge2/3\) follows from \(3(2a+b)-4c=(2x-1)(2-3x)\ge0\). Also
\(2c-(2a+b)=(8/3)(x-29/48)^2+23/864>0\), so \(p\le1\). By (4), \(q(p)\le0\). The prices \(\alpha,\gamma\) are nonnegative, so we can replace the binomial pair budgets in (2) with their squared upper bounds. Equality in (1) on the three types of the fractional table gives
\[
\alpha x^2/2+\beta x(1-x)+\gamma(1-x)^2/2
=D(x/3)+3q(p)\le D(x/3).
\]
Consequently \(DI+9\le Dmn/3\). Here \(D>0\), so the claimed strict inequality follows, including at the root. The fixed certificate covers \(x\ge13/25\).

For the feasibility direction, retain marks independently with probability \(s\), and other points independently with probability \(p\), with both rates in \([0,1]\). The three weights for this table are
\[
\begin{aligned}
g_{4,2}(s,p)&=s^2(1-2p)+4s(1-s)p(1-p)+(1-s)^2p^2
                  \ge s^2(1-2p),\\
g_{4,3}(s,p)&=3s^2(1-s)(1-p)+3s(1-s)^2p-s^3p
                  \ge -s^2p,\\
g_{2,0}(s,p)&=p^2.
\end{aligned}
\]
Their weighted sum is at least \(s^2[a-(2a+b)p]+cp^2\). If the bracket is nonnegative the lower bound is nonnegative. If it is negative, \(s^2\le1\) and the lower bound is at least \(q(p)\). Equation (4) gives \(q(p)\ge0\) for every real \(p\) when \(x\in[1/3,x_*]\). Thus allowing both independent retention rates leaves every fractional table in that interval feasible. In this homogeneous calculation the constant \(3\) and the linear terms in the binomial pair counts disappear upon division by \(n^2\).

For example at \(x=27/52\) the entries of the table are \((207,174,418)/5408\). Equation (4) is strict here, with numerator of the integer quadratic complementary square equal to \(360\).
\[
1672(418p^2-588p+207)=(836p-588)^2+360.
\]

## Line counts near the threshold

Suppose \(n\to\infty\), \(m/n\to x_*\), and \(I/(mn)\to 1/3\) in a sequence of real configurations. Fix \(p=(2a+b)/(2c)\) computed at \(x_*\). The normalized difference between the right side of (2) and \(DI\) tends to zero. Before discarding the slack terms, this difference is the sum of the nonnegative slacks in (1) over all lines plus three times the expected ordinary-line surplus. The class slacks at this \(p\) are fixed and are strictly positive outside \((2,0),(2,1),(4,2),(4,3)\). Thus the counts in the other classes are \(o(n^2)\), and the expected surplus is also \(o(n^2)\).

The limiting marked-marked pair count and the limiting incidence count determine the normalized \((4,2)\) and \((4,3)\) counts as \(a,b\) at \(x_*\). The unmarked-unmarked count then gives \(c\) for the \((2,0)\) class. The mixed pair count gives \(o(n^2)\) lines of type \((2,1)\) because \(4a+3b=x_*(1-x_*)\). Any sequence approaching equality therefore approaches the displayed fractional table.

## Verification

`MarkedSampling.lean` checks the twelve inequalities for the full real interval of retention rates, their finite sum, the fixed rational cutoff, the fractional identities, the feasibility for both rates, and the normalized budget at the critical threshold. The geometric use of Melchior's inequality and the probability argument from planar configurations to the table are supplied above. `check.py` independently derives the probabilities by enumerating subsets of a line and checks the certificates with exact rational arithmetic.
