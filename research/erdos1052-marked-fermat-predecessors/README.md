# A lower bound for the marked Fermat endpoint

Let $a$ be a power of two with $a\ge64$. Suppose a marked prime
$z\equiv17\pmod {24}$ divides $2^a+1$. Its first simple supplier
$p$ satisfies $z\mid p+1$ and $p\ge4z-1$. An ascending simple
supplier chain from $p$ ends at a prime $q\mid2^a+1$. Each edge
from $u$ to $v$ has $u\mid v+1$ and $2u\le v+1$. Lean proves
$a\ge512$ under these hypotheses. These are the chain conditions in
the Fermat-ending leaf of the merged reduction. [Merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/65729)

At $a=64$, the only permissible marked prime is the larger of the
two Fermat factors. Neither factor can be the endpoint of the
required increasing chain. At $a=128$, the possible endpoint has
one predecessor above the cutoff, and that predecessor has none.
At $a=256$, the corresponding backward search has three vertices.
No surviving vertex supplies $z$. Lean checks all of these
assertions using the exact factorizations and Pocklington certificates.

The same package proves a structural restriction. If each edge
multiplier is a power of two and $4a\mid q-1$, the last
(log_2(2a)) edges are doubling minus one. In this case
$q\ge16a^2+4a+1$. Otherwise an edge has a further odd prime divisor
of its multiplier. With the unitary balance and simple supplier $5$
for the single factor $3$, this additional divisor belongs to
the support and exceeds $3$.

The independent replay checks 59 entries in the primality
certificates, three exact binary seed products, and five predecessor
vertices. The uniform bound in the Fermat-ending leaf remains open.

## Reproduce

Use the Lean, Formal Conjectures and Mathlib versions in
`verification.json`. From the matching Formal Conjectures environment
the verifier rebuilds each Lean module and runs the independent replay.

```sh
python3 verify.py --fc /path/to/formal-conjectures
```
