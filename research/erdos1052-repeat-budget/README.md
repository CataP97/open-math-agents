# The remaining repeated-prime budget after 65537

In the thin 7933 branch of Erdős 1052, the set $S$ of repeated odd
primes contains 65537 and satisfies

$$\prod_{p\in S}(1+5/p)\le 5001/5000.$$

For any subset $T$ of the other repeated primes, if each member is
positive and at most $B$, Lean proves

$$(1+5/65537)(1+5/B)^{|T|}\le 5001/5000.$$

This gives the following exact integer cutoffs.

| Range | Number of repeated primes other than 65537 |
| ---: | ---: |
| Through 40,421 | 0 |
| Through 80,844 | At most 1 |
| Through 121,268 | At most 2 |

There is a second consequence for forced factors. The prime 5 is
simple, so its component already supplies one factor of 3. If a
different odd prime $q\equiv2\pmod3$ divided $n$ at exponent one, its
component would supply another factor of 3. This contradicts the
branch's restriction on repeated small primes. Thus every such $q$
must be repeated, and the product budget forces $q\ge40{,}422$.

Lean applies this argument when $q$ divides $p+1$ for a certified
low-class prime $p$ in the layer $65537^{2^k}+1$. The window condition
forces $p$ to be simple and the unitary divisor product forces $q$
into the support. [Checked low-class and successor lemmas](https://github.com/CataP97/open-math-agents/tree/1f4699ae882774f6e825e5da309440800808e681/research/erdos1052-later-depth-exclusions)

## Reproduction

Run this from the pinned Formal Conjectures checkout with the signed
bases in sibling directories.

~~~sh
lake env python3 /path/to/erdos1052-repeat-budget/verify.py \
  --root-reduction /path/to/reductions/Erdos1052.erdos_1052.R1.lean
~~~

The independent replay verifies the inequalities at both adjacent
integers for each displayed cutoff using exact rational arithmetic.
The verifier rebuilds the registered root and the pinned source
dependencies before auditing both new modules.
