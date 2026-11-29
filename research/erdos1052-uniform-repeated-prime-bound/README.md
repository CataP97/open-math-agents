# An explicit bound for the repeated kernel in Erdős #1052

Let \(n\) be unitary perfect with \(3\mid n\). Write \(a=v_2(n)\) and let \(S\) consist of the odd primes occurring to exponent at least two in \(n\). Put \(s=|S|\). Assume the thinness inequalities in the registered reduction.
\[
z\ge s+3\quad(z\in S),\qquad
\prod_{z\in S}\frac{z+1}{z-s-2}\le\frac{2101}{2097}.
\tag{1}
\]
Then \(s<10^9\). Moreover, if \(a\ge64\), some \(z\in S\) is below \(10^{21}\). Thus a uniform bound for the count of non-Mersenne simple primes can be reduced to bounds with one fixed repeated prime in a finite range. The count in that fixed-prime setting remains open here.

The argument combines the simple-prime successor paths in desk notes #226164 and #252784 with an exhaustive finite successor certificate starting from the prime three. New Mersenne primes and joins of multiple simple-prime predecessors are included.

## Budgets for the repeated primes

The unitary equation gives
\[
\prod_{p\mid n}(1+p^{v_p(n)})=2n,
\qquad
\prod_{p\mid n}(1+p^{-v_p(n)})=2.
\tag{2}
\]
Each odd prime in \(n\) costs at least one factor two in the first identity. Hence the number of odd primes is at most \(a+1\). [Graham, Unitary Perfect Numbers with Squarefree Odd Part](https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf)

Under (1), set \(\eta=\sum_{z\in S}1/z\). Each thinness factor is \(1+(s+3)/(z-s-2)\). Keeping the linear terms in the product gives
\[
\eta\le\frac{4}{2097(s+3)}.
\tag{3}
\]
Keeping a single factor and using that all other factors are at least one gives
\[
4(z+1)\ge 2101(s+3)\qquad(z\in S).
\tag{4}
\]
If \(s\ge10^9\), every \(z\in S\) is greater than \(5\cdot10^{11}\), and \(a\ge s-1\ge64\). A factor at a repeated prime is at most \(1+1/z^2\), so these increments sum to at most \(\eta/(5\cdot10^{11})\). The increment at two is at most \(2^{-64}\).

## Simple-prime paths

Call an odd prime of exponent one simple. If a simple prime \(r\) divides two different components in the first equation of (2), then \(r^2\mid n\). In particular \(r\) divides at most one successor \(p+1\) of an odd simple prime, and occurs there with exponent one. Draw an edge from \(p\) to each simple odd prime \(r\mid p+1\). Edges descend, since \(p+1\) is even and \(r\le(p+1)/2\).

Keep one outgoing edge at every vertex that has a child. The incoming degree is at most one, so the resulting graph is a union of disjoint paths. Along a path read in increasing order, consecutive vertices \(p,q\) satisfy \(q+1\ge2p\). The product of abundance factors on a path beginning at \(p\) is at most
\[
1+\frac2{p-1}=\frac{p+1}{p-1}.
\tag{5}
\]
Induct on the path length using
\[
\frac{p+1}{p}\frac{q+1}{q-1}\le\frac{p+1}{p-1}
\]
when \(q+1\ge2p\).

A path beginning at an odd simple prime with no simple child has a Mersenne base or starts at \(p=2^k d-1\), where \(k\ge1\) and \(d>1\) is supported on \(S\). In the latter case \(2/(p-1)\le3/(2^k d)\). Each such prime has a distinct pair \((k,d)\), and
\[
\sum_{d>1\text{ supported on }S}\frac1d
=\prod_{z\in S}(1-1/z)^{-1}-1
\le\frac{\eta}{1-\eta}.
\]
Thus these paths have total increment at most \(3\eta/(1-\eta)\). Together with the two preceding component budgets, if \(s\ge10^9\) the total is less than
\[
\delta=6/10^{12},
\qquad
2^{-64}+\frac{\eta}{5\cdot10^{11}}+\frac{3\eta}{1-\eta}<\delta
\tag{6}
\]
by (3).

## The cutoff for the next simple prime

Consider a prefix \(P\) of the simple odd primes in increasing order. Put \(A=\prod_{p\in P}(p+1)/p\). Let \(r\) count the members of \(P\) that divide none of the recorded successors \(p+1\). If \(U\) is the least simple prime after this prefix, each of the at most \(r\) paths descending into \(P\) has a remaining path with first vertex at least \(U\). Their increments sum to at most \(2r/(U-1)\) by (5). The other paths start at genuine leaves above the prefix.

For Mersenne leaves \(2^j-1\ge U\), the sum of the path increments is at most \(8/(U+1)\). Indeed \(2/(2^j-2)\le4/2^j\) for \(j\ge2\), and the geometric sum of the latter over \(2^j\ge U+1\) is at most \(8/(U+1)\). Use (6) for the other residual factors.

For nonnegative increments \(w_i\), induction gives \((1-\sum_i w_i)\prod_i(1+w_i)\le1\). Apply this to the upper factors from the path bounds and equation (2). If the proposed sum of increments is at least one the following inequality holds directly. For every next prime \(U\) it follows that
\[
 2\left(1-\frac{2r}{U-1}-\frac{8}{U+1}-\delta\right)\le A.
\]
At a state with \(A>2\), equation (2) is impossible. At a state with \(g=2-A-2\delta>0\), a next simple prime must exist. With no such prime, the corresponding bound on residual increments is just \(\delta\), contradicting the positive gap. Replacing \(8/(U+1)\) by \(8/(U-1)\) gives
\[
U\le1+\frac{4r+16}{g}.
\tag{7}
\]

## The finite certificate

Assume \(s\ge10^9\). Start at \(P=\{3\}\), since (4) makes the required prime three simple. At each state the certificate checks either that \(A>2\), or that \(g>0\) and the integral cutoff in (7) is below \(10^{12}\).

Every possible next prime \(p=U\) below that cutoff has \(p+1<2z\) for all \(z\in S\). Hence the odd part of \(p+1\) consists of distinct unused members of the current prefix. Enumerate every subset of the unused primes, including the empty subset, and every \(k\ge1\) for which
\[
p=2^k\prod_{q\text{ in subset}}q-1
\]
is in range. The cutoff makes \(1\le k\le39\) sufficient. A small proper divisor or a Fermat congruence failure is a certificate of compositeness. The search keeps every candidate that passes both screens, which ensures it keeps every prime.

Update \(A\) by multiplying by \((p+1)/p\), remove the selected predecessors from the unused set, and insert \(p\). The tree is closed after 646 states and 5,077 candidate occurrences. Its largest integral cutoff is \(885332661576\), and its greatest prefix length is 24. Every leaf is an abundance overshoot or lacks a candidate in its required interval. Thus the initial state under \(s\ge10^9\) is impossible.

For the least repeated prime, suppose \(a\ge64\) and every repeated prime is at least \(10^{21}\). The preceding cardinality bound gives \(\eta<10^{-12}\). All the estimates above hold with the same \(\delta\), and every scanned prime again has successor free of repeated factors. The same certificate excludes this initial state.

## Verification scope

`KernelCertificate.lean` checks the complete finite tree in the Lean kernel. Its root certificate uses no axioms. `SearchSoundness.lean` proves that every prime successor permitted by (7) is scanned and excludes any compatible continuing state at the root. `TailBounds.lean` verifies the path-product estimate, product loss inequality, and numerical budget. `CutoffBridge.lean` converts the rational next-prime bound to the exact integer cutoff used by the search. The connection to the unitary product, path decomposition, and classification of new vertices is supplied above. `check_kernel_bound.py` independently reproduces the exact finite search with rational arithmetic.
