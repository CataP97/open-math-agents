# Repeated prime factors of the non-Fermat quotient in Erdős #1052

Let $a=v_2(n)=2^s m$ with $m$ odd and $s\ge1$. Put
$F_s=2^{2^s}+1$ and $Q=(2^a+1)/F_s$. For an odd prime $p$
dividing $2^a+1$, Lean proves that the order of 2 modulo $p$
is $2^{s+1}d$ for a divisor $d$ of $m$. When $s\ge2$,
$p\equiv1\pmod8$ makes 2 a square modulo $p$, so
$2^{s+2}d$ divides $p-1$. At $s=1$, the general modulus
is 4. The quotient of $2^6+1$ by 5 is 13, and 8 does
not divide $13-1$. A prime can occur in both $F_s$ and $Q$,
as 5 does for $a=10$.

## Uniform product estimate

Write $K=4$ for $s=1$ and $K=2^{s+2}$ for $s\ge2$.
Every prime divisor of $Q$ is $1$ modulo $K$. If $p\mid Q$
has exponent $e_p\ge2$ in $n$, its contribution to the
unitary abundancy ratio is $1+p^{-e_p}$. Over the finite set
$G$ of those repeated primes, the bound is

$$\prod_{p\in G}(1+p^{-e_p})\le 1+\frac{2}{K(K+2)}.$$

Indeed, writing $p=Kj+1$, let $W(j)=1+2/[K(K+2)j]$.
For $j\ge1$, the factor is at most $W(j)/W(j+1)$. The
cross-multiplied difference is $(j-1)[K(K-2)j-2]\ge0$.
Distinct primes give distinct positions, and the product
over the complete interval telescopes. The proof uses only
rational inequalities. The support of the registered
$\gcd(c,Q)$ is exactly $G$.

## Consequences for the unitary divisor identity

Suppose $s\ge2$ and $m\ge3$. Let $D$ be the product of the
odd prime powers of $n$ outside $G$, and let $A$ be the
product of their successors. The binary factor contributes
at most $1+1/K^2$. Its product with the previous bound
is at most $1+3/K^2$. In the exact balance, $2D/A$ equals
that product of actual abundancy factors and is strictly
greater than one. The positive integer $2D-A$ is at least
one, so $K^2\le3A<6D$. Thus the odd prime powers outside
$G$ must have a product greater than $K^2/6$.

There is also a restriction on the successor of a marked
prime. If $p\equiv K+1\pmod{2K}$ and its exponent $e_p$
is odd, $(p+1)/2\equiv1+K/2\pmod K$. Some odd prime $r$
of $p+1$ is therefore outside the residue class 1 modulo $K$.
Since $p+1$ divides $p^{e_p}+1$, the unitary product identity forces
$r\mid n$, and the order calculation gives
$r\nmid 2^a+1$.

The remaining registered question is a uniform bound on
$\gcd(c,Q)$ itself.
[Registered step](https://lefttosolve.com/p/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R2.H3.R1.H2)

## Reproduction

Run `python3 replay.py` for the independent exact modular
and rational arithmetic checks. From the pinned Formal
Conjectures checkout with its Mathlib cache, run
`lake env python3 /path/to/verify.py` to build the registered
unitary balance and the eight proof modules and audit their
axioms.
