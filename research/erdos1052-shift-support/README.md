# Uniform support and abundance tails for Erdős #1052

Let $c>0$ be the odd core, and let $S$ be a finite set of odd primes
coprime to $c$. The Lean proofs use the divisibility

$$
\prod_{p\in S}(1+p)\mid 2^A c\prod_{p\in S}p.
$$

The full balance equality implies this with $A=a+1$.
[Fixed-core seed-fork step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1)

## Verified bounds

Write $\tau(c)$ for the number of positive divisors of $c$. For every
integer $X\geq 0$,

$$
|\{p\in S:p\leq X\}|\leq
\tau(c)\bigl(1+\lfloor\log_2(X+1)\rfloor\bigr)^2.
$$

For every integer $M\geq 0$, set
$E=\tau(c)(2(M+3)^2+4)/2^M$. Then

$$
\sum_{\substack{p\in S\\p\geq 2^M}}\frac1p\leq E,\qquad
\prod_{\substack{p\in S\\p\geq 2^M}}\left(1+\frac1p\right)\leq\frac1{1-E}
\quad\text{when }E<1.
$$

These rational estimates hold uniformly in the exponent $A$. To bound the
full abundance product one can multiply its factors below $2^M$ by the
displayed upper bound. The remaining seed-fork question is to bound the
smaller of the two immediate children of a prime divisor of $2^a+1$.

## Proof

Draw an edge from $q$ to $p$ when both primes are in $S$ and
$p\mid 1+q$. Each $p$ has at most one parent, since the right side of
the divisibility has $p$-valuation one. An edge satisfies
$q-1\geq 2(p-1)$, because the even number $q+1$ is divisible by the
odd prime $p$. Select one child at every nonleaf. Each $q$ is determined
by its terminal leaf $\ell$ and the length $h$ of this selected path.
Write $\ell+1=2^k d$ with $d$ odd. The leaf condition gives $d\mid c$.
For $q\leq X$, both $2^k$ and $2^h$ are at most $X+1$. The
injection into triples $(d,k,h)$ gives the counting estimate.

The dyadic band $2^j\leq p<2^{j+1}$ contributes at most
$\tau(c)(j+2)^2/2^j$ to the reciprocal sum. The series telescopes
against $(2(j+3)^2+4)/2^j$. For nonnegative $t_i$, induction gives
$(1-\sum_i t_i)\prod_i(1+t_i)\leq 1$, which yields the product estimate.

The file was checked with Lean 4.33.1 and Mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474. Its public bounds use only
propext, Classical.choice, and Quot.sound. [ShiftSupport.lean](ShiftSupport.lean)

## Bounds by number of core primes

Write $r$ for the number of distinct prime factors of $c$. The count
below $X$ is at most

$$
\bigl(1+\lfloor\log_2(X+1)\rfloor\bigr)^{r+2}.
$$

In the leaf trace, only divisors $d\leq X+1$ of $c$ can occur. Each is
determined by its $r$ prime valuations, and each valuation is at most
$\lfloor\log_2(X+1)\rfloor$. This replaces the factor $\tau(c)$ in the
fixed-core count by a bound independent of the identities and exponents
of the core primes.

For $r\leq1$, the same dyadic argument gives the following bound on the
sum of $1/p$ for $p\in S$ with $p\geq 2^M$.

$$
E_M=\frac{2M^3+18M^2+66M+102}{2^M}.
$$

When $E_M<1$, the corresponding abundance product is at most
$1/(1-E_M)$. Both estimates are uniform when the single repeated prime,
its exponent, and the exponent of two all vary.

For $c=z^e$, let $F$ be the product of $(1+1/p)$ over the simple primes
$p<2^M$, and write $R=(1+z^{-e})F$. The exact unitary balance forces

$$
2(1-E_M)\le (1+2^{-a})R\le 2.
$$

The declaration one_repeated_prime_prefix_test takes the original
natural-number product equality and verifies this interval over the
rationals. A prefix satisfying $R<2(1-E_M)$ gives the bound
$2^a\le R/(2(1-E_M)-R)$, as checked by two_power_bound_of_prefix_gap.
The remaining step is to control which prefixes can arise uniformly.

[One-repeated-prime step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2)
