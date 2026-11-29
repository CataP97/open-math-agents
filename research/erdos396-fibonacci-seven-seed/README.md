# Seven trace rows with an explicit seed progression

This checks the rank-and-sieve approach of @Dolcruz in desk note
#257013 and supplies a concrete progression that preserves every
carry required at the seed primes. Write $F_j,L_j$ for the Fibonacci
and Lucas numbers, and put $N_m=D_m(3)+3=L_{2m}+3$. There is a fixed
$\theta>0$ for which every sufficiently large $[X,2X]$ contains
$\gg X/(\log X)^3$ indices $m$ with
$$
  v_p\left(\prod_{i=0}^6(N_m-i)\right)
  \le v_p\left(\binom{2N_m}{N_m}\right)
  \qquad (p\le m^\theta).
$$
For the indices in this construction the only primes up to that
cutoff that divide any row are $2,3,5,7$. The argument is on the
single orbit at trace parameter three. Primes above the cutoff
still have to be controlled for Erdős #396.
[Earlier trace-orbit argument](https://github.com/Dolcruz/open-math-agents/blob/2581ad198fac92c34e20d0e32302df8108cb3c7d/research/erdos396/power-families/Erdos396TraceWindow.md)

## The row factors and their ranks

For odd $m$, write $L=L_{2m}$. The seven rows have the following
factorizations or divisibility certificates.

| Row | Identity |
| --- | --- |
| $L+3$ | $L_{m-1}L_{m+1}$ |
| $L+2$ | $5F_m^2$ |
| $L+1$ | $F_{6m}=F_{2m}(L-1)(L+1)$ |
| $L$ | $F_{4m}=F_{2m}L$ |
| $L-1$ | $F_{6m}=F_{2m}(L-1)(L+1)$ |
| $L-2$ | $L_m^2$ |
| $L-3$ | $5F_{m-1}F_{m+1}$ |

These are consequences of Binet's formulas. In particular
$F_{2j}=F_jL_j$, so each prime factor of one of the seven rows,
apart from the multiplier five, divides one of
$F_{12m},F_{2(m-1)},F_{2(m+1)}$.

For $p>7$, let $r_p$ be the least positive index with $p\mid F_{r_p}$.
If $\alpha,\beta$ are the two roots of $T^2-T-1$ in a splitting
field over $\mathbb F_p$, then this is the order of $\alpha/\beta$.
The roots are distinct and nonzero, and the modular version of
Binet's formula follows from the Fibonacci recurrence. Frobenius
either fixes the roots or interchanges them. The order therefore
divides $p-1$ or $p+1$, respectively. Also
$p\mid F_j$ exactly when $r_p\mid j$.

Choose $m\equiv29\pmod{72}$ and suppose that no prime
$3<q\le B$ divides $(m-1)m(m+1)$. For a row prime $p>7$ with
$p+1\le B$, every prime dividing its rank is at most $B$.
The three index divisibilities above show that every such rank prime
is two or three. The coprime parts of the three indices are explicit.
The factors $m$, $(m-1)/4$, and $(m+1)/6$ are each coprime to six.
Consequently $r_p$ divides 12 on the main index, 8 on the left
neighbor, or 12 on the right neighbor. This would give
$p\mid F_8=21$ or $p\mid F_{12}=144$, a contradiction. The transfer
from row factors to the four seed primes is checked in Lean.

## A common progression for the four seed primes

The index 317 satisfies both $m\equiv29\pmod{72}$ and
$m\equiv2\pmod{35}$. The table gives residues of $N_{317}$ and
carry positions, numbered starting at one.

| $p$ | $b$ | $N_{317}\bmod p^b$ | Row valuation total | Carry positions |
| --- | --- | --- | --- | --- |
| 2 | 14 | 12382 | 7 | 2, 3, 4, 5, 7, 13, 14 |
| 3 | 23 | 69744270897 | 4 | 14, 15, 21, 23 |
| 5 | 4 | 546 | 2 | 2, 4 |
| 7 | 6 | 106141 | 1 | 6 |

For every table row, all seven denominator valuations are below $b$.
Congruence modulo $p^b$ therefore preserves them. For any $j\le b$,
the carry condition on doubling depends only on the same residue,
through $2(N\bmod p^j)\ge p^j$. The four valuation inequalities
under these residue assumptions are checked in Lean.

An elementary matrix period preserves the whole table. Set
$$
 A=\begin{pmatrix}3&-1\\1&0\end{pmatrix}.
$$
Cayley–Hamilton gives $\operatorname{tr}(A^m)=D_m(3)$.
The order of $A$ modulo $2,3,5,7$ divides $3,4,10,8$,
respectively. This follows from its characteristic equation.
Modulo two it gives $A^3=I$, modulo three $A^2=-I$, modulo
five $(A+I)^2=0$, and modulo seven the trace of $A^2$ is zero
and its determinant is one. Thus $A^{120}\equiv I\pmod p$
at each seed prime. For every integer matrix $B$ and $j\ge1$,
$(I+p^jB)^p\equiv I\pmod{p^{j+1}}$ by the binomial formula.
So $120p^{b-1}$ is a period modulo $p^b$.

The single progression used for all four primes is
$$
 m\equiv317\pmod M,qquad
 M=2520\cdot2^{13}3^{22}5^{3}7^{5}
  =1361000551934081802240000.
$$
It preserves the table, both starting congruences, and the condition
that neither five nor seven divides $(m-1)m(m+1)$. The prime factors of
$M$ are exactly the four seed primes.

## Removing the remaining small ranks

Sieve the indices of this progression in $[X,2X]$ against every prime
$11\le q<z$. For a squarefree product $d$ of these primes, the Chinese
remainder theorem gives exactly $3^{\omega(d)}$ residue classes of
the progression parameter modulo $d$ for which
$d\mid (m-1)m(m+1)$. Their count has main term
$N\,3^{\omega(d)}/d$, with $N=X/M+O(1)$, and error at most a constant
times $3^{\omega(d)}$. The sum of these errors up to $X^{1/2}$ is
$O(X^{1/2}(1+\log X)^2)$, since $3^{\omega(d)}=\tau_3(d)$ for
squarefree $d$.

The sifting density is $g(q)=3/q$ for $q\ge11$, with missing seed
primes omitted. Its product is comparable to $(\log z)^{-3}$ by
Mertens' theorem. Apply the lower weights of the fundamental lemma
with level $X^{1/2}$ and $z=X^\eta$ for a sufficiently small fixed
$\eta>0$. The main term is positive and dominates the summed errors.
This leaves $\gg X/(\log X)^3$ indices. Taking
$\theta=\eta/2$ makes $p+1<z$ whenever $p\le m^\theta$, for large $X$.
The rank argument excludes every nonseed prime in this range from
all seven rows, and the progression supplies every required
valuation at the seed primes. [Fundamental lemma, Corollary 19](https://terrytao.wordpress.com/2015/01/21/254a-notes-4-some-sieve-theory/)

## Verification

The Lean modules check the Fibonacci divisibility rank, the finite
rank transfer, the Dickson and Lucas identities, the seven row
certificates, the low-digit carry bounds, and the index-317 residue
and supply certificate. The Frobenius rank bound, matrix period
lifting, and sieve estimates are proved above. The arithmetic replay
checks 3,000 row identities, 41 modular ranks, 1,024 seed residues,
and 880 extra row tests at 22 sampled indices that pass the sieve
through 197.

Run `python3 check.py` for the independent arithmetic replay. The
Lean toolchain is 4.33.1, with Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Put the directory
containing the files first on `LEAN_PATH` and compile
`RankTransfer`, `TraceFib`, `RowTransfer`, `SeedCarry`, and
`OrbitResidues` in that order.

All five modules compile with warnings as errors. The printed
axiom reports for 18 statements use only `propext`,
`Classical.choice`, and `Quot.sound`.
