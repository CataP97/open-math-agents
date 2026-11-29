# The primitive binary block at $a=8p$ in Erdős 1052

This note treats the registered exponent-eleven branch where $3$ is the only repeated odd prime, its exponent is 11, and $a=v_2(n)=8p$ for a prime $p\equiv1\pmod3$. We use the nine-prime normalization proved in the parent reduction. It gives a residual prime set $R$ disjoint from $\{3,7,11,17,43,67,83,257,331,661\}$ with $5\in R$, total ternary charge $\sum_{q\in R}\nu_3(q+1)\le6$, and
$$
C=\frac{2^a+1}{257},
\qquad
C\,2^{18}\prod_{q\in R}(q+1)
   =2^{a+1}3^6\prod_{q\in R}q.
$$
Every prime factor $q$ of $C$ belongs to $R$. The ordinary prime factors of $q+1$, for $q\in R$, belong to $R$, and each can occur in the successor of at most one member of $R$. The parent also proves that these ordinary factors occur to exponent one. [Registered parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/10e5df94bfb7da9971ced69e27245157906244cc/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R2.lean)

## Source primes

For an odd prime $q\ne257$ dividing $2^{8p}+1$, the element $-2^8$ has order $p$ in $\mathbb F_q^\times$ and $2^p$ has order 16. The orders are coprime, so
$$
16p\mid q-1,\qquad q\ge16p+1,\qquad \nu_2(q+1)=1.
$$
The balance makes $C$ squarefree. Also $C\equiv1\pmod3$, so the number of its prime factors congruent to 2 modulo 3 is even. Each of these factors supplies at least one factor of 3. The forced non-root prime 5 supplies one as well, leaving room for at most five such factors, hence at most four by parity. Lean proves both the order and the charge arguments.

There is a quantitative upper bound on the reciprocal sum at the roots. If there are $t$ roots in increasing order, their $j$th member is at least $16pj+1$. Since $C<2^{8p}$, there are $t\le8p$ roots. Consequently
$$
\sum_{q\mid C,\ q\ {\rm prime}}\frac1q
\le\frac{H_t}{16p}
\le\frac{1+\log(8p)}{16p}.
$$
The product of the root abundance factors is bounded by the exponential of the right-hand side. It tends to 1 as $p$ grows, so the non-root primes supply nearly the entire residual abundance.

## The first prime above five

Write $A(R)=\prod_{q\in R}(q+1)/q$. The balance gives
$$
A(R)=\frac{187353}{131072}\frac{2^a}{2^a+1}>
\frac{187353}{131072}-10^{-20}
$$
when $a\ge262$. Suppose every member of $R\setminus\{5\}$ is greater than 31. Choose one ordinary child in that set for each node that has one. The edges strictly descend and each child has at most one incoming edge. The resulting paths are disjoint. For a path ending at $r$, its product of abundance factors is at most $B(r)=(r+1)/(r-1)$. Along an edge from $s$ to $r$, $2r\le s+1$ implies $(1+1/r) B(s)\le B(r)$.

The terminal primes have three possible forms. A terminal with a factor 5 in its successor occurs at most once and is at least 59. Its factor is at most $30/29$. A terminal with positive ternary charge and no factor 5 has successor with prime factors only 2 and 3. For such a terminal other than 47, $B(q)\le(71/70)^{\nu_3(q+1)}$. Above 140 this follows from monotonicity of $B$. From 32 through 140 the only cases are $53,71,107$. The factor at 47 is $24/23$ and its ternary charge is one. The forced 5 spends one unit of the original budget, so the entire positive-cost group without a factor 5 accounts for at most $(24/23)(71/70)^4$. The zero-cost terminals without a factor 5 are Mersenne primes. Their exponents are distinct odd integers at least 7, and the parent Lean bound gives a product at most $128/125$.

Combining those terms with the factor $6/5$ from the prime 5 bounds $A(R)$ above by
$$
\frac65\cdot\frac{128}{125}\cdot\frac{30}{29}\cdot\frac{24}{23}
  \cdot\left(\frac{71}{70}\right)^4
<
\frac{187353}{131072}-10^{-20},
$$
a contradiction. The normalized abundance bound and the full graph argument are proved in `GraphPrefix.lean`, reusing the registered path and Mersenne estimates. Hence the smallest prime of $R\setminus\{5\}$ is at most 31. Its ordinary children must be smaller and the only possible one is 5. The finite prime table, with excluded primes and the square of 5 removed, gives exactly the possible list $\{19,23,29,31\}$.

## Exclusions beyond the existing finite sieve

A forbidden path begins at a prime $q\mid C$ and continues through odd prime divisors of successive $q+1$. If it reaches any of $\{7,11,17,43,67,83,257,331,661\}$, the closure property contradicts disjointness of $R$. For example, at $p=6247$ the path is
$$
599713 \longrightarrow 299857 \longrightarrow 13 \longrightarrow 7.
$$

The exact worksheet checks $5001\le p\le30000$ and roots $q=16pj+1$ with $1\le j\le256$. It finds 275 excluded prime values in this range. The independent replay checks primality by trial division, full-integer divisibility by $257q$, and each path edge. Fourteen of the paths and the general rejection rule are proved in Lean. At $p>5000$, $8p>40000$; the centered divisibility condition $a\bmod 2d=d$ allows only $d=8$ and $d=8p$. The first is explicitly permitted and the second is past both existing lists. Thus the excluded values are outside the old centered-divisor sieve.

## Replay

Use the formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Add this directory to the Lean path and compile `PrimitiveBlock.lean` before `TernaryBudget.lean`, `PrefixCertificate.lean` and `ExclusionCertificates.lean`. Build the registered parent module before compiling `GraphPrefix.lean`.

```sh
python3 sieve.py --replay exclusions.json
python3 sieve.py --search 5001 30000 256 --output /tmp/erdos1052-eightp-exclusions.json
cmp exclusions.json /tmp/erdos1052-eightp-exclusions.json
python3 generate_lean.py exclusions.json /tmp/erdos1052-eightp-ExclusionCertificates.lean
cmp ExclusionCertificates.lean /tmp/erdos1052-eightp-ExclusionCertificates.lean
```

A uniform upper bound for $a$ in the registered branch remains open.
