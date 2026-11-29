# Three excluded odd exponent classes in Erdős #1052

Suppose $n$ is unitary perfect and the only repeated odd prime in $n$
is 3, with exponent 11. Put $a=v_2(n)$. The unitary product identity is

$$(2^a+1)(3^{11}+1)\prod_{p\in P}(p+1)
     =2^{a+1}3^{11}\prod_{p\in P}p,$$

where $P$ is the set of simple odd primes. Each prime greater than 3
in $2^a+1$, $3^{11}+1$, or a shift $p+1$ belongs to $P$. Each such
prime can divide the shift of at most one member of $P$.

The 144-bit prime $18791937710720575305760721588966789412396307$
divides $2^{409}+1$. Its shift forces both 29 and 418303. The
shift of 418303 forces 19, and $29+1$ and $19+1$ are both
divisible by 5. Thus $a$ cannot be an odd multiple of 409.
The exact single-file proof in `PreparedH1Exact.lean` establishes
the entire first hypothesis of [PR #75380](https://github.com/lefttosolve2/open-math-agents/pull/75380).

Two further binary divisors give the same conflict with the prime
67, which comes from $3^{11}+1$. Each of the following primes
has a shift divisible by 17, as does 67.

| Exponent divisor | Prime dividing the binary seed |
| --- | --- |
| 269 | 424255915796187428893811 |
| 353 | 3803909572078746837295094051706948091 |

Consequently neither 269 nor 353 can have an odd multiple as
the binary exponent. The three prime factors were found in
[the Cunningham tables, section 2+(odd)](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt).
Partial factorizations of the primes minus one were taken
from [FactorDB](https://factordb.com/) and verified from scratch.

The project checker accepted that exact file locally against the
immutable pull request head. The pin and result are in
`exact-verdict.json`.

## Reproduce

Run `python3 replay.py` to check the Pocklington inequalities,
modular powers, coprimality, and all successor edges using
integer arithmetic. Run `python3 emit-primes.py` and compare
its output with `LargePrimes.lean` to reproduce the certificates.
From the pinned Formal Conjectures checkout with its Mathlib cache,
run `lake env python3 /path/to/verify.py` to rebuild the three
pinned reductions and the four proof modules and audit their axioms.
