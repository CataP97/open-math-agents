# The exact supplier of 7 and the source balance at 5

Consider the registered branch of Erdős 1052 in which $3\nmid n$, $8\mid v_2(n)$, 5 is repeated, and $v_7(n)=1$. The unitary product gives a unique component $1+q^e$, where $e=v_q(n)$, supplying 7. That component contributes exactly one copy of 7. The source base satisfies $q\equiv1\pmod6$ and differs from 2, 5 and 7. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/17f1ba3c1bd7a7536a6d6bcc71add758f8cbb8d7/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.lean)

## Exact seven-adic congruences

The order of 2 modulo 7 divides three, so the binary component supplies no 7. At the unique source, $e$ is odd and $7\nmid e$. When $3\nmid e$, exact contribution one means $q\equiv6\pmod7$ and $q\not\equiv48\pmod{49}$. When $3\mid e$, the residues of $q$ modulo 7 are 3, 5 or 6, and the excluded lifts modulo 49 are 19, 31 and 48. The latter are the roots of $x^3=-1$ modulo 49. The unit residue calculation is periodic in $e$ modulo 42. With an odd exponent, a base congruent to two modulo three would make the component supply 3. Consequently the source base is one modulo three, and odd primality gives the congruence modulo six.

For a simple source, the resulting local minima are

| Required divisors of $q+1$ | Congruence | Least prime |
| --- | --- | --- |
| 7 | $q\equiv13\pmod{42}$ | 13 |
| 7 and 5 | $q\equiv139\pmod{210}$ | 139 |
| 7 and 25 | $q\equiv349\pmod{1050}$ | 349 |

## Exactly two repeated primes

Write $E=v_5(n)$. The binary component and the component at 5 contribute zero to the 5-adic valuation. Lean checks the exact equality between $E$ and the sum of all other component valuations at 5.

If the repeated set has cardinality two, it consists of 5 and the registered residue-two prime $z\ge257$. Thus every prime divisor congruent to one modulo three is simple, including the unique supplier of 7. The component at 5 gives the following restrictions.

- When $E\equiv2\pmod4$, the divisor 13 is forced by $5^2+1=26$. It is simple and supplies 7 through $13+1=14$. Its component contributes zero at 5.
- When $E\equiv4\pmod8$, $5^4+1=2\cdot313$ forces the chain $313,157,79$. All three primes are simple. The last shift is $79+1=16\cdot5$, so exactly one of the $E$ copies at 5 comes from 79. At least three copies must come from the other external components.
- When $E\equiv8\pmod{16}$, the factor $5^8+1=2\cdot17\cdot11489$ forces 17. It is congruent to two modulo three and has even exponent in this branch. Hence 17 is repeated and the cardinality-two case is impossible.

The uniform bound on $v_2(n)$ remains open.

## Verification

`SevenCongruences.lean` checks the two binary exclusions and exact residue tables. `BranchFiveSeven.lean` reuses the registered component lemmas and the prior verified valuation and source arguments. Build the registered reduction and the two pinned companion dependencies, make their modules available on `LEAN_PATH`, and compile `SevenCongruences` followed by `BranchFiveSeven`. `python3 replay.py` independently checks all 2058 exponent/residue combinations, the simple minima and the component factorizations. [Prior source accounting](https://github.com/CataP97/open-math-agents/tree/ae0caa6f571e2736a58b2d5ded72821ab1e77d41/research/erdos1052-7927-source-parity) · [Unitary valuation identity](https://github.com/CataP97/open-math-agents/tree/dc3d55f29ba03887633b5cfd6b3a606a1a89bbea/research/erdos1052-fermat-128-coupled-supply)
