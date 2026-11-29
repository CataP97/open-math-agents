# Exact valuations for a repeated prime in Erdős 1052

Fix an odd prime $q$ and an integer base $p\ge 2$ coprime to $q$.
Let $d$ be the multiplicative order of $p$ modulo $q$. Then
$q\mid p^e+1$ exactly when $d$ is even and $e$ is an odd multiple of
$d/2$. Whenever the divisibility holds, Lean proves
$$
v_q(p^e+1)=v_q(p^{d/2}+1)+v_q(e)=v_q(p^{q-1}-1)+v_q(e).
$$
The last expression uses the same base exponent $q-1$ for every
supplier. When $q\equiv3\pmod 4$, suppliers have odd exponents.

## The unitary-perfect equation

If $p^e$ ranges over the prime-power components of a unitary-perfect
integer $n$, their factors $1+p^e$ multiply to $2n$. The sum over the
components with $q\mid p^e+1$ therefore gives exactly $v_q(n)$,
including contributions from the power of two. The same exponent
equals the sum, over $1\le j\le v_q(n)$, of the numbers of components
with $q^j\mid p^e+1$. The included reduction supplies the product
equation and credits @adammcarter.
[Product equation](https://github.com/lefttosolve2/open-math-agents/blob/1adb10d57cbb97994e54961231869bf0f0864575/reductions/Erdos1052.erdos_1052.R1.lean)

On the branch with at least four simple odd primes, the uniform
exponent question for $q$ is equivalent to uniform bounds on the
supplier count, every base valuation and every exponent valuation. Bounds $D,B,C$ for these quantities give
$v_q(n)\le D(B+C)$. Simple components have zero exponent valuation.
Establishing uniform bounds across the full branch remains open.
[Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/62918)

## Residues with large base valuations

For $k\ge1$, there are exactly $q-1$ roots of
$x^{q-1}\equiv1\pmod {q^k}$ modulo $q^k$. Reduction modulo $q$ is a
bijection to the nonzero residue classes. An explicit lift of a residue
$a$ is $a^{q^{k-1}}\bmod q^k$. Every supplying base with valuation at least $k$ belongs to these classes, with the additional
multiplicative order condition above.

## Verification

The arithmetic replay checks 307,200 small valuation cases, 200
explicit lift sets and 528,086 residues in 76 exhaustive sets.
It also checks the five standard unitary-perfect examples. In
the fifth example the exponent of $5$ is supplied by the components
at $2,19,79,109$, each with valuation one.

Run with the pinned Formal Conjectures clone and cached dependencies.

    python3 verify.py --fc /absolute/path/to/formal-conjectures
