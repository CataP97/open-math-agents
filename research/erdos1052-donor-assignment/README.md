# Splitting prime-power requirements in Erdős #1052

The unitary-perfect equation is
$\prod_{q\mid n}(1+q^{e_q})=2n$, with the product over distinct primes
and $e_q=v_q(n)$. For an odd prime $p$ and a demanded exponent $k$,
the product supplies $p^k$ precisely when the demand can be split into
nonnegative integer shares $a_{pq}$ that sum to $k$, with
$p^{a_{pq}}\mid 1+q^{e_q}$ in each column. A zero share imposes no
condition. If $s$ factors are divisible by $p$, one of them must supply
at least $p^{\lceil k/s\rceil}$ when $k>0$. Choosing one such factor
for each recipient gives a joint order constraint in each column.

## Exact test for specified exponent caps

Fix the source bases, demanded odd prime powers, and upper bounds
$B_q$ on the positive source exponents. For each candidate allocation
matrix, compute the multiplicative order modulo $p^{a_{pq}}$ in each
positive cell. A column is feasible precisely when its orders are all
positive and even, their halves have equal 2-adic valuations, and the
least common multiple of those halves is at most $B_q$. An empty
column requires only $B_q\ge1$. The least common multiple itself gives
a witness for each nonempty column. The test searches a finite set of
allocations because each share is at most its row's demand.

This gives a necessary test for boxes of exponent vectors in the full
unitary-perfect equation. Use the lower ends of the box as the demands
and the upper ends as the source caps. Passing the test establishes
the prescribed odd-prime divisibilities. The full equality also
requires control of the surplus valuations and other prime factors.

## A sharp two-supplier example

The product $(1+2^x)(1+3^y)$ supplies $5^4$ for some positive
$x,y\le B$ exactly when $B\ge10$. At $x=y=10$, both factors have
5-adic valuation two. In the unitary-perfect product with prime support
exactly $\{2,3,5\}$, the factor based at 5 contributes no power of 5.
If the exponents at 2 and 3 are at most 9, the exponent at 5 is
therefore at most 3.

## Reproduction

Run `python3 replay.py` to compare the allocation test with direct
enumeration. From the pinned Formal Conjectures checkout with its
Mathlib cache, run `lake env python3 /path/to/verify.py` to build
the Lean sources, audit their axioms, and replay the integer checks.
The required order lemmas are in the sibling signed package.
[Joint prime-power orders](https://github.com/CataP97/open-math-agents/tree/eb659dc7acebbb7921c48a81c96f706b875848e9/research/erdos1052-joint-prime-power-orders)
