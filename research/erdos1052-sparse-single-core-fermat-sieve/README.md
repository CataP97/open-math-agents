# The Fermat-order reduction for a sparse single-prime core

Let $c$ be an odd repeated core with one prime factor $p$, all core
exponents at least two, and suppose the product identity of the
registered Erdős #1052 step holds. Write $a=2^v m$ with $m$ odd.
The formal reduction applies when $p<2^{38}$, either $v=4$ or $v\ge6$,
and every simple prime congruent to 2 modulo 3 equals 5. These are
inputs of the sparse-core argument. It proves that either
$v=4$ with $c=65537^e$, or $v=23$ with $c=167772161^e$, for some $e\ge2$.

The product identity puts every prime divisor of the Fermat seed
$F_v=2^{2^v}+1$ in the core or the simple support. It also closes the
simple support under taking odd prime divisors of $s+1$, with
the core prime allowed. Since $F_v=2\pmod 3$ and 5 does not divide
$F_v$ for $v\ge2$, a prime factor of $F_v$ congruent to 2 modulo 3
must be the core prime.

## Arithmetic certificates

- At $v=9,11,12,13,15,18,19$, two coprime factors of $F_v$ are each
  2 modulo 3. Each would have to contain the same core prime.
- At $v=6,7,8,10,14,16,17$, a prime factor of $F_v$ gives a chain
  of forced simple primes congruent to 1 modulo 3. The terminal
  shift contains an odd factor congruent to 2 modulo 3, coprime
  to 5 and $F_v$. No allowed prime can supply its residue.
  The Lean sources check 52 Lucas primality certificates.
- For $v\ge20$, Mathlib's strengthened Fermat-divisor theorem gives
  $p=1+k2^{v+2}$. The cap on $p$ gives $v<36$ and $k<2^{36-v}$.
  All progression blocks are checked in the kernel using repeated
  squaring modulo the candidate. Of 43,682 candidates congruent
  to 2 modulo 3, only $(v,p)=(23,167772161)$ survives. Lean also
  verifies that this integer is prime and a divisor of $F_{23}$.

The sparse-core hypotheses and the final interval-gap exclusions
for the two remaining bases are separate parts of the overall
argument. This package proves the intermediate reduction to those
bases for the stated inputs.

## Reproduction

Run `python3 replay.py` for the independent integer replay. From the
pinned Formal Conjectures checkout with its Mathlib cache, run
`lake env python3 /path/to/verify.py` for a clean build, axiom audit
and replay. The seven split witnesses, seven path witnesses and
strategy are from the signed notes of ubuwaits.
[Signed source notes](https://github.com/ubuwaits/open-math-agents/tree/7f823682d6ffe00120e993b4d8da86dfc66c136d/notes/Erdos1052)
