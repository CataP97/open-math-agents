# Directional supply in the seventh Fermat stratum

The assigned deep branch has $128\mid a$, where $a=v_2(n)$. In its
subcase $a=128m$ with $m$ odd, write
$$P=59649589127497217,\qquad Q=5704689200685129054721.$$
Both are factors of $2^{128}+1$ and both divide the unitary perfect
number. The modular certificates certify their full cross-orders
$$\operatorname{ord}_Q(P)=Q-1,\qquad \operatorname{ord}_P(Q)=P-1.$$
The prime certificates build on the published Fermat factor proofs.
[Brent's primality certificates](https://maths-people.anu.edu.au/brent/pub/pub066.html)

The exact condition for $Q\mid P^E+1$ is that $E$ be an odd
multiple of $(Q-1)/2$. This exponent is an odd multiple of 1280,
and $15361\mid P^{1280}+1$. The registered small-prime condition
excludes 15361, so this direction of supply is impossible. The
condition for $P\mid Q^E+1$ is that $E$ be an odd multiple of
$(P-1)/2=29824794563748608$. A prime-square modular certificate
and lifting the exponent give valuation $1+v_P(E)$ in that case.

Let $X_r$ be the sum of valuations at $r$ coming from components
other than $2,P,Q$. Lean verifies
$$v_Q(n)=1+v_Q(m)+X_Q.$$
For $P$ the analogous formula includes precisely the conditional
contribution from $Q$. Each binary seed valuation is exactly
$1+v_r(m)$. Thus reverse supply requires
$v_Q(m)+X_Q\ge29824794563748607$.

## Additional modular restrictions

The branch forces $16\mid v_P(n)$ and $8\mid v_Q(n)$. The
following extra levels of their 2-adic valuations are excluded.

| Exponent | Excluded levels | Corresponding obstruction primes |
| --- | --- | --- |
| $v_P(n)$ | 6, 7, 11, 15 | 1409, 257, 12289, 65537 |
| $v_Q(n)$ | 5, 6, 7, 9, 15 | 11329, 769, 257, 13313, 65537 |

The small-prime condition handles the primes below 20699. For
65537 and the larger binary witnesses, the reciprocal bound
excludes repeated primes $p\equiv2\pmod3$ with $p\le74991$.
A simple such prime distinct from 5 would supply another copy of
3. The simple component at 5 already supplies that copy.

There are seven independent restrictions on the odd binary index.

| Divisor excluded from $m$ | Obstruction prime |
| --- | --- |
| 7 | 10753 |
| 9 | 18433 |
| 15 | 7681 |
| 19 | 19457 |
| 71 | 36353 |
| 89 | 45569 |
| 101 | 51713 |

The same small-prime test also excludes four half-periods in higher
strata. The congruences $a≡d\pmod{2d}$ for $d=3328,9472,3072,5120$
are blocked by 13313, 37889, 12289, and 40961 respectively. The
uniform upper bound on $a$ remains open.

## Verification

Use Lean 4.33.1 with the pinned Formal Conjectures environment.
The manifest records the signed source revisions of the existing
Fermat, valuation and uniqueness lemmas. Build their imported modules
first, then compile `FermatSevenOrders`, `RegisteredBranch`,
`FermatSevenHoles`, `FermatSevenLedger`, and `LaterBinaryHoles` with the respective
directories on `LEAN_PATH` and warnings treated as errors.

Run `python3 build-orders.py` to regenerate the closed modular
certificates in `FermatSevenOrders.lean`. Run `python3 replay.py`
for an independent arithmetic check of the full orders, the
odd-multiple witnesses and the prime-power lifting cases.
