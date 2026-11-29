# Two outside descendants of each selected binary seed prime

This covers the residual repeated-17 case of
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3`.
Write the binary exponent as $a=4m$ with odd $m$. The unique repeated
odd prime is 17. The surviving core contains the simple primes
3, 7, 11, 13, 31, 43, 61, 67, and 127. [Residual step](https://github.com/lefttosolve2/open-math-agents/blob/34365005aba59954ec021daf4214b4df8c6eaf5b/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R3.lean)

## Two targets per source

Let $p$ be a simple prime congruent to 17 modulo 32. Then the odd
part $(p+1)/2$ is 9 modulo 16. At least one of its prime factors
$r$ is outside the residue class 1 modulo 16. Such factors are
odd simple primes of the number, since the repeated prime is 17.

Two immediate outside factors already give two targets. If there is
exactly one, its exponent in the successor is one. Every other
factor is 1 modulo 16, so $r$ itself is 9 modulo 16. Now $(r+1)/2$
is 5 modulo 8, forcing a further prime factor outside residue one
modulo 8 and hence outside residue one modulo 16.

The unitary valuation identity gives every simple target at most one
source. A direct source is 1 modulo 16, whereas an intermediate
source in the second case is 9 modulo 16. These cases cannot
identify a target across distinct roots. The same uniqueness excludes
the occupied targets 3, 7, 11, and 31, already supplied by 11, 13,
43, and 61 respectively. Thus any $u$ such roots require $2u$
distinct outside targets excluding those four.

## Primitive layers in the exact branch

The factor $(16^{17}+1)/17^2$ is 2 modulo 3 and coprime to 17.
If $17$ divides $m$, the factor occurs in the binary seed and supplies
a prime $2$ modulo $3$ distinct from 17 and 11. That simple prime
would compete with 11 for 3. This verifies the index restriction from
team note #220004. Every other prime that divides both the seed and
the exponent would already be repeated in the seed by lifting the
exponent. Therefore no prime divides both.

Every nontrivial squarefree divisor $d$ of $m$ then provides a
distinct simple root $p$ with exact order $2d$ for 16 and residue
17 modulo 32. Write $L=2^{\omega(m)}-1$ for the number of these
indices. The roots and their selected descendants are disjoint,
so they charge at least $3L$ units to the 2-adic balance. The
occupied targets 3, 7, 11, and 31 separately contribute at least
2, 3, 2, and 5. The repeated odd component pays the extra unit in
the total valuation $a+1$. Lean proves the resulting necessary bound

$$3(2^{\omega(m)}-1)+12 \le a.$$

This supplies a separate count of simple primes outside the binary
seed. A uniform upper bound on $a$ remains open.

## Verification

Use Lean 4.33.1 in the pinned Formal Conjectures environment. First
build the published dependencies for `OrderLayers` and `SeedSupport`
with their directories on `LEAN_PATH`. `PrimitiveRootSet` also imports
`LargeIndices`. The verification manifest records both dependency
commits and the hashes of the imported source files. [Earlier layer work](https://github.com/CataP97/open-math-agents/tree/630bc721c1049f00c90240085b59b7c3b620313b/research/erdos1052-squarefree-binary-layers)

Build `SimpleSources`, `TwoDescendants`, `CoreCapacity`, `PrimitiveRootSet`,
and `BinaryBudget` with this directory on `LEAN_PATH` and warnings
as errors. Run `python3 replay.py` for an integer replay of the
local successor and disjointness arguments through 250,000.
