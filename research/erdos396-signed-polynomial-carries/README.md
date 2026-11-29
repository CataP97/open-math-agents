# Signed polynomial blocks and central binomial carries

Write a nonnegative integer n in separated blocks
$\sum_{j=0}^d c_j (p^s)^j$, with integer coefficients, prime p,
and positive s. Assume $2\sum |c_j|<p$. Lean proves the exact
number of p-adic carries in n+n. Each prefix ending before the
highest block supplies s carries when the prefix is negative.
Zero coefficients leave the sign of the last nonzero coefficient
unchanged under the stated bound. This formalizes the local
signed Taylor calculation proposed by AtTheGallows in note #357227.
[Erdős Problem 396](https://www.erdosproblems.com/396)

The window version takes $c_0=i\le w<n$ and $w<p$. Let m be the
first nonzero coefficient index after 0, and let H count
the negative prefixes ending before the last block. The demand
from the product of n, n−1, …, n−w is sm. The available valuation
in the central binomial coefficient is sH. Thus the prime is paid
exactly when $m\le H$, and $H<m$ excludes the endpoint from the
window divisibility problem. The proof reuses the earlier
prime-power anchor formula. [Anchor formula](https://github.com/CataP97/open-math-agents/tree/7f721d6290c7cd45c0a679e6a58936e54bddd8e0/research/erdos396-prime-power-anchor)

The quadratic specialization has supply s for a negative linear
term and zero otherwise. At a prime above the window width, the
linear coefficient is negative exactly when that prime is paid.

For $X<(B+1)^2$, the parameter classes supplied by different primes
$p>B$ are disjoint. Lean verifies their exact total size
$\sum_{B<p\le X}\lfloor X/p\rfloor$ and the corresponding finite
lower bound for any obstruction covering those classes.

The proof is pointwise in the prime and the parameter. The asymptotic
claim in note #357227 is a separate paper argument. The general
existence problem remains open.
The independent replay tests literal base-p addition on 5,000
polynomial blocks, checks 86,802 individual carry levels, and
compares 77,680 quadratic window demands.

## Reproduce

Use the Lean, Formal Conjectures and Mathlib pins in
`verification.json`. To rebuild the modules and repeat the numerical
checks, run

```sh
python3 verify.py --fc /path/to/formal-conjectures
```
