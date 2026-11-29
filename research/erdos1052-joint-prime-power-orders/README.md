# Joint prime-power requirements on one supplier in Erdős #1052

The unitary divisor identity has a factor $1+q^e$ for a prime $q$ whose
exponent is $e$. Given finitely many requested odd prime powers $p_i^{k_i}$,
ask which exponents allow that one factor to supply all of them.

Let $O_i$ be the multiplicative order of $q$ modulo $p_i^{k_i}$, with
order zero allowed when the residue has no finite multiplicative order.
The condition is feasible precisely when every $O_i=2d_i$ with $d_i>0$
and the $d_i$ all have the same 2-adic valuation. If it is feasible,
set $L=\operatorname{lcm}_i d_i$. The complete set of exponents is

$$\{ L u : u \text{ positive and odd}\}.$$

In particular $L$ is the least possible exponent.

## Lean arguments

`PrimePowerOrder.lean` checks the prime-power order criterion. In
$\mathbb Z/p^k\mathbb Z$, any square root of one is one or minus one.
Indeed $(x-1)(x+1)=0$, and at least one of the two factors is a unit
since $p$ is odd. This leaves the order condition $O\mid 2e$ and
$O\nmid e$ with $O>0$.

`JointOrder.lean` verifies the single and joint equivalences and
`least_joint_exponent`. The condition on one recipient is that $e$ be
an odd multiple of its half-order. Odd multiplication preserves the
2-adic valuation. The valuation of the least common multiple is the
maximum of the valuations, which proves both directions of the joint
criterion.

`LiftOrder.lean` computes the requirement at every requested power
from the order at the prime alone. If $\operatorname{ord}_p(q)=2d$ and
$h=v_p(1+q^d)$, then $p^k\mid 1+q^e$ holds exactly when $e$ is an odd
multiple of $d p^{\max(0,k-h)}$ for $k\ge1$. Lifting the exponent uses
$v_p(1+q^{du})=h+v_p(u)$ for odd $u$. The factor added to $d$ is odd,
so raising a requested prime power preserves the compatibility test
and can increase the least common exponent.

`Examples.lean` gives two exact applications.

- For $q=2$, simultaneous divisibility by $25$ and $169$ requires
  an odd multiple of $390$. The orders modulo those prime powers are
  $20$ and $156$.
- For $q=3$, the orders modulo $5$ and $7$ are $4$ and $6$. The
  first requires an even exponent and the second an odd exponent,
  so one factor cannot supply both.

The criterion concerns requirements assigned to a single supplier.
The unitary-perfect problem also requires control of which suppliers
can be assigned and of their total number.

## Reproduction

Run `python3 replay.py` for the independent modular arithmetic checks.
In the pinned Formal Conjectures checkout with its Mathlib cache, run
`lake env python3 /path/to/verify.py` to rebuild the Lean sources and
repeat the axiom audit and integer replay.
[Registered problem](https://lefttosolve.com/p/Erdos1052.erdos_1052)
