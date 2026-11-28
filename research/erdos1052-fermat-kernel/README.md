# Fermat factors in the thick-kernel branch of Erdős #1052

Write $a=v_2(n)$ and $S=\{p\text{ odd prime}:p^2\mid n\}$. The Lean
results apply to the 223/991/1783 case of H3 and the thick 223/607
case of H1, with their small-prime lists and admissibility product. The uniform upper bound on $a$ remains open.
[Assigned H3](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3) ·
[Thick 223/607 H1](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1) ·
[Erdős #1052](https://www.erdosproblems.com/1052)

The product identity $\prod_{p\mid n}(1+p^{v_p(n)})=2n$ forces the factors
of $F_k=2^{2^k}+1$ into $n$ if $a\equiv2^k\pmod{2^{k+1}}$.
Admissibility gives $4p\ge2101\lvert S\rvert+6299$ for each $p\in S$.
The listed odd primes below 1899 occur at most once. Consequently 5,
19, and 223 already supply the copies of 3, 5, and 7, respectively.
A prime excluded by the small-prime list also cannot divide a component
$1+p^{v_p(n)}$.

In each row, the obstruction primes divide $1+p^{2^j}$ in the listed
order, beginning at $j=0$. A corresponding odd multiple of $2^j$ in
$v_p(n)$ would reproduce that forbidden divisor. This forces the
exponent from a multiple of $2^j$ to a multiple of $2^{j+1}$.

| $k$ | Factor $p$ | Divisor of $v_p(n)$ | Obstruction primes |
|---|---:|---:|---|
| 7 | 59649589127497217 | 16 | 3, 5, 97, 113 |
| 7 | 5704689200685129054721 | 8 | 7, 277, 17 |
| 8 | 1238926361552897 | 8 | 3, 5, 17 |
| 9 | 2424833 | 4 | 3, 5 |
| 9 | 7455602825647884208337395736200454918783366342657 | 64 | 3, 5, 41, 17, 257, 193 |
| 9 | 99-digit factor of $F_9$ | 4 | 3, 5 |
| 10 | 45592577 | 64 | 3, 5, 41, 17, 97, 577 |
| 10 | 6487031809 | 2 | 5 |
| 11 | 319489 | 8 | 5, 37, 17 |
| 11 | 974849 | 8 | 3, 13, 281 |
| 11 | 167988556341760475137 | 4 | 17, 5 |
| 11 | 3560841906445833920513 | 4 | 3, 5 |
| 12 | 114689 | 2 | 3 |
| 12 | 26017793 | 4 | 3, 5 |
| 12 | 63766529 | 4 | 3, 13 |
| 12 | 190274191361 | 2 | 3 |
| 12 | 1256132134125569 | 2 | 3 |
| 12 | 568630647535356955169033410940867804839360742060818433 | 4 | 3, 5 |
| 13 | 2710954639361 | 2 | 3 |
| 13 | 2663848877152141313 | 4 | 3, 5 |
| 13 | 3603109844542291969 | 4 | 5, 17 |
| 13 | 319546020820551643220672513 | 4 | 3, 5 |

Pocklington certificates verify all listed primes. Lean computes every
divisibility and residue used in the table.
[Brent’s factorizations](https://maths-people.anu.edu.au/brent/pd/rpb161.pdf) ·
[Fermat factor list](https://www.fermatsearch.org/factors/faclist.php)

## Supply from odd components

The admissibility and thickness inequalities give $\lvert S\rvert\le20$.
For a seed prime $p\equiv2\pmod3$, each additional copy of $p$ in $a$
forces a distinct repeated prime outside the initial Fermat factors.
For any already forced subset $U\subseteq S$ of initial factors,
$v_p(a)+\lvert U\rvert\le\lvert S\rvert$.

For a prime $p$ occurring once in $F_k$, the even component contributes
$1+v_p(a)$, by lifting the exponent. The other components must
therefore supply at least 46 copies of the 49-digit prime of $F_9$
and at least 45 copies of 45592577 in the $F_{10}$ case. These are total
valuations, and an individual component can contribute multiple copies.

The forced factors in $F_9$, $F_{11}$, $F_{12}$, and $F_{13}$ leave too
little thickness by themselves. The respective lower bounds on
$\lvert S\rvert$ are 4, 5, 7, and 5.

## Supply from outside the three factors of the ninth Fermat number

For each ordered pair of distinct prime factors $p,q$ of $F_9$, the
checked residue of $q^{p-1}$ modulo $p^2$ differs from 1.
Lifting the exponent gives $v_p(1+q^e)\le1+v_p(e)$, and $4v_p(e)\le e$.
In the thick 223/607 case the mass threshold gives $\lvert S\rvert\le44$.
In the 223/991/1783 case it gives $\lvert S\rvert\le20$. Both mass
thresholds force a repeated prime below $2424833$, the smallest
factor of $F_9$. Every primitive prime created by an additional
copy of an initial seed prime $p$ in $a$ exceeds $p$, by its
multiplicative order. The smaller repeated prime thus takes one
further slot. The even component can supply at most 41 copies of
each $F_9$ factor in the 223/607 case and at most 17 in the
223/991/1783 case.

For a prime with maximum exponent $E$ among the three, write $X$
for its supply from odd components outside the three, and $B$ for
the even component's supply bound. Since each of the three primes
exceeds 256, the two other initial factors contribute at most
$2+2E/256$ copies. The supply identity gives
$256E\le256(B+2+X)+2E$. With $E\ge64$, integrality forces
$B+2+X\ge64$. Therefore at least 21 external copies are necessary
in the 223/607 case and at least 45 in the 223/991/1783 case.
These counts apply to one $F_9$ factor with exponent at least 64.

## Joint supply for all three factors of the ninth Fermat number

The higher stages associated with distinct seed primes have disjoint
sets of new repeated primes. A common prime would divide both
$1+x^{p^i}$ and $1+x^{q^j}$ for $x=2^{512}$. Its order for $x$ would
divide $2\gcd(p^i,q^j)=2$. Since the prime is odd and the powers are
$-1$, it would already divide $1+x$.

The new stages thus use at least $\sum_{p\mid F_9}v_p(a)$ distinct
repeated primes. The three initial primes and the smaller repeated
prime use four more. In total the even component supplies at most
$|S|-1$ copies across the three primes, including the initial copies.

Six modular-power certificates give exponents divisible by 512 at
which one Fermat factor is $-1$ modulo another. Any two exponents
giving $-1$ have the same 2-adic valuation, so cross-supply requires
a multiple of 512. Write $E$ for the sum of the three required
exponents, $I$ for the supply between the three factors, and $X$
for the total valuation supplied by all other odd components.
The forced exponents give $E\ge72$. If all three exponents are
below 512, then $I=0$ and $X+|S|\ge73$.

If any exponent is at least 512, then $E\ge520$, since the other
two exponents are at least four. Summing the preceding valuation
bounds over all six ordered pairs gives $256I\le1536+2E$.
Combining this with $E\le |S|-1+I+X$ gives $X+|S|\ge511$.
The resulting total lower bounds are 29 in the thick 223/607
branch and 53 in the thick 223/991/1783 branch. If an exponent
reaches 512, these bounds rise to 467 and 491, respectively.
These are totals over the three receiving primes and complement
the earlier bounds for a single receiving prime.

## Verification

Pinned formal-conjectures revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib revision
0df444a360eaa60ab8c11dca51a86af692955474.

With the merged OMAReductions library on LEAN_PATH, compile the
local files in this order.

1. Erdos1052Pocklington.lean
2. Erdos1052SeedAmplification.lean
3. FermatPrimes.lean
4. FermatKernel.lean
5. FermatKernelCapacityBase.lean
6. FermatKernelCapacitySpecialized.lean
7. FermatCrossSupply.lean
8. FermatNine.lean
9. FermatNineOrder.lean
10. FermatNineSupplier.lean

Each file uses the axioms audit for the principal declarations.

## Forced factors in higher Fermat strata

The following certificates extend the exponent divisibility calculation
to 20 factors in 17 additional strata. For each displayed factor $p$,
the certified power of two dividing $p-1$ exceeds $\sqrt p$. The partial
Pocklington test uses just that power of two. Repeated squaring verifies
$p\mid F_k$ without constructing $F_k$. The obstruction primes force
successive doublings of the divisor of $v_p(n)$.
[Fermat Search factor records](https://www.fermatsearch.org/factors/faclist.php)

| $k$ | Factor $p$ | Divisor of $v_p(n)$ | Obstruction primes |
|---|---:|---:|---|
| 15 | 1214251009 | 4 | 5, 37 |
| 16 | 825753601 | 16 | 113, 17, 353, 97 |
| 18 | 13631489 | 2 | 3 |
| 19 | 70525124609 | 4 | 3, 29 |
| 21 | 4485296422913 | 64 | 3, 5, 977, 17, 193, 769 |
| 23 | 167772161 | 2 | 3 |
| 25 | 25991531462657 | 4 | 3, 5 |
| 26 | 76861124116481 | 2 | 3 |
| 27 | 151413703311361 | 2 | 179 |
| 28 | 1766730974551267606529 | 16 | 3, 17, 41, 401 |
| 29 | 2405286912458753 | 4 | 3, 5 |
| 30 | 640126220763137 | 128 | 3, 5, 113, 17, 97, 1153, 257 |
| 30 | 1095981164658689 | 2 | 3 |
| 36 | 2748779069441 | 4 | 3, 101 |
| 36 | 1033434552359452673 | 64 | 3, 5, 113, 97, 193, 257 |
| 38 | 6597069766657 | 4 | 7, 5 |
| 38 | 2917004348489729 | 8 | 3, 29, 17 |
| 39 | 46179488366593 | 16 | 11, 5, 17, 193 |
| 42 | 1529992420282859521 | 2 | 11 |
| 43 | 7482850493766970889994241 | 32 | 43, 37, 89, 17, 97 |

For $k=21,30,36$, the tracked set $U$ consists of the factors in the
corresponding table rows. Every tracked factor is $2\bmod 3$ and occurs
to the first power in $F_k$. The upper bounds on $|S|$ and the
thickness inequalities give a repeated prime below $2424833$. The
disjoint prime stages for $U$ and that smaller member give a joint
upper bound of $|S|-1$ for the supply from the component at 2. Write
$E=\sum_{p\in U}v_p(n)$, let $I$ count the valuations supplied by
components at primes in $U$, and let $X$ count the valuations supplied
by odd components outside $U$. Then $E+1\le |S|+I+X$.

For $F_{21}$, $I=0$ because a prime cannot supply itself. For the pairs
in $F_{30}$ and $F_{36}$, the four cross-congruences give the divisors
below, in the respective directions. A crossed valuation is at most
$1+v_p(e)$ when the source exponent is $e$ and the receiving prime is
$p$, as checked by reduction modulo $p^2$. It follows that $4I\le8+E$.

| Stratum | Receiving prime $p$ | Source prime $q$ | Divisor of the source exponent |
|---|---:|---:|---:|
| $F_{30}$ | 640126220763137 | 1095981164658689 | $2^{31}$ |
| $F_{30}$ | 1095981164658689 | 640126220763137 | $2^{32}$ |
| $F_{36}$ | 1033434552359452673 | 2748779069441 | $2^{37}$ |
| $F_{36}$ | 2748779069441 | 1033434552359452673 | $2^{38}$ |

Let $T$ be the smaller cross-exponent divisor for the given pair. If
$E<T$, there is no internal contribution. If $E\ge T$, the two supply
inequalities give $3T\le4(|S|+X)+4$. In this range the external bound is
stronger than the one from the minimum forced demand. In particular,
the following lower bounds on $X$ hold in the two branches. A single
odd component can supply more than one copy.

| Stratum | $E$ at least | 223/607 | 223/991/1783 |
|---|---:|---:|---:|
| $F_{21}$ | 64 | 21 | 45 |
| $F_{30}$ | 130 | 87 | 111 |
| $F_{36}$ | 68 | 25 | 49 |

The stronger bounds when $E\ge T$ are $1610612691$ and $1610612715$
respectively for $F_{30}$, and $103079215059$ and $103079215083$ for
$F_{36}$. These also apply when a tracked component supplies the other
tracked prime. The estimates are necessary conditions on the higher
strata and leave the uniform upper bound on $a$ open.

Run `python3 build-higher-strata.py` to regenerate `FermatHigherStrata.lean`.
In the pinned project environment, compile `FermatHigherCertificate.lean`
and `FermatHigherStrata.lean`, then `FermatHigherCross.lean` and
`FermatHigherSupplyCore.lean`. Check `FermatHigherSupply.lean`. These files
use the prior kernel and seed-capacity modules. Axiom audits are included
in the Lean sources.
