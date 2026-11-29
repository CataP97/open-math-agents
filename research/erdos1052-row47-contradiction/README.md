# The 47 residual row has no solution above the seed floor

Let $p>20000$ be prime with $p=2\bmod3$. Let $R$ be a finite
set of primes at least 53 excluding 7, 17, 23, 31, 47, 67, 83, 331
and 661. Lean proves that the following equality is impossible.

```text
(2^p+1) ∏(r+1) = 2^(p−15) · 34263 · ∏r,  with both products over R.
```

This settles the mathematical assertion needed for the 47 row of
PR #81371, with exponent bound 20000. The exact step file
`ExactH3.lean` was accepted by the local project checker against that
pinned reduction with only the standard three axioms.
[Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/81371)

The seed and a large prime divisor of the seed reserve two of the
six ternary units in $34263=3^6\cdot47$. The other successors have
at most four ternary units and one unit of 47. Use those budgets to
bound the reciprocal sum. A supplier edge $r\mid i+1$ constrains
the positive even multiplier $(i+1)/r$. The proof tracks up to
three successive edges with a potential and a separate bound for
multipliers at least 94.

There are nine candidate terminal primes up to 600. The product
inequality and valuation budgets leave 74 eligible subsets. The
integer code rounds the potentials upwards and verifies all 45
table entries. The independent exact replay finds minimum gap
`4781531742967 / 17963679744000000` between the required reciprocal
sum and the upper bound across all eligible subsets. The proof uses
the transport and pure tail from the merged parent and the uniqueness
argument from its sibling.

## Reproduce

Use the pinned Lean, Formal Conjectures and Mathlib versions and
build the `OMAReductions` sources listed in `verification.json`.

```sh
python3 verify.py --fc /path/to/formal-conjectures \
  --modules-src /path/to/lean/package \
  --modules-olean /path/to/lean/build/lib/lean
```
