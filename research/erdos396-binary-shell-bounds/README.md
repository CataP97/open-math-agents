# Lower bounds from the first binary shells in Erdős #396

Let $w$ be the number of factors in the descending product
$n(n-1)\cdots(n-w+1)$. Write $m=v_2(w!)=w-s_2(w)$, where $s_2$ counts
ones in the binary expansion. For the product to divide the central
binomial coefficient, it is necessary that $s_2(n)\ge m$.

Lean proves that for every nonnegative slack $t$, the endpoints below
$2^{m+t}$ lie in a finite list of size at most
$\sum_{j=0}^t \binom{m+t}{j}$. Each such endpoint is formed by starting from
$2^{m+t}-1$ and clearing no more than $t$ bits. In the first shell $t=1$,
there are at most $m+2$ candidates.

## Lean results

`first_shell_empty_through_64` gives $n\ge 2^{m+1}$ for
$19\le w\le64$ whenever the divisibility holds. Lean also checks the
large-prime obstruction at width 100 and the common exceptional endpoint
$n=1046519$ at widths 20 and 21. These pointwise certificates can be
reused in larger finite checks.

## Results of the integer replays

The independent integer replay excludes every endpoint below $2^{m+1}$ for
widths 19 through 512. It tests 129,877 possible endpoints, with 2,268
eliminated at two and 127,609 by an odd prime. The prime 3 excludes 127,557
of those remaining. The one candidate that requires a large prime is

$$
w=100,\quad n=316912650057057341578082779135,
\quad p=248857419834659684869\mid n-5.
$$

The replay also excludes the 39,945 new candidates between $2^{m+1}$ and
$2^{m+2}$ for widths 19 through 64. Together the two replays give
$n\ge2^{m+2}$ throughout that range. The second range uses 32 additional
factor and primality certificates.

## Arithmetic checks

Write $F_p(x)=v_p(x!)$ and $s_p(x)$ for its base-$p$ digit sum. Lean proves
that either of the equivalent arithmetic inequalities

$$
F_p(2n)+F_p(n-w)<3F_p(n),
\qquad
3s_p(n)<w+s_p(2n)+s_p(n-w)
$$

gives an obstruction at a prime $p$ when $n\ge w$. The replay compares
the digit formula with the independent floor sums for the selected
blocker of every endpoint. The recorded large primes have recursively
checked Lucas certificates.

## Reproduction

Run from the pinned Formal Conjectures checkout with its Mathlib cache
and Lean toolchain.

    lake env python3 /path/to/verify.py
    python3 /path/to/replay.py
    python3 /path/to/second_replay.py

`verification.json` records the observed module builds, axiom audits and
integer replay results. `verify.py` reruns both replays and builds the
seven Lean modules in a fresh directory.

The unrestricted problem still requires a construction or an obstruction
for endpoints above these shells.
[Registered problem](https://lefttosolve.com/p/Erdos396.erdos_396)
