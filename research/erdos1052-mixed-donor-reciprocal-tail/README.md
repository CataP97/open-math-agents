# Uniform reciprocal tails for mixed donors in Erdős 1052

Let `S(n)` be the simple odd primes of a unitary perfect number
`n`. Let `T(n)` consist of those `p∈S(n)` for which `p+1`
has a simple odd prime divisor. The mixed donors `A(n)` are the
members of `T(n)` for which `p+1` also has a repeated odd prime
divisor. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/91c34a51375f26e838d4e768df8ac725c79856ae/reductions/Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.lean)

For each `ε>0` there is a cutoff `B` such that, simultaneously over
all unitary perfect `n`,
[
sum_{substack{pin T(n)\pge B}}rac1p<arepsilon .
]
This gives the same bound for mixed donors, and their abundance
factor above `B` is less than `exp ε`. The registered uniform count
of mixed donors remains open.

## Charging to a simple prime divisor

Pick a simple odd prime divisor `r(p)` of `p+1` for each `p∈T(n)`.
These choices are injective. The unitary divisor product supplies
exactly one copy of a simple odd prime, so it cannot divide two such
shifts. Write `p+1=m(p)r(p)`. Since `p` and `r(p)` are odd,
`m(p)≥2`. The registered reduction proves
`sum_{r∈S(n)} 1/r < 1`.

Fix `D ≥ 2` and consider parents `p ≥ D R`.
When `m(p)>D` we have `p≥D r(p)`. Their reciprocals sum to at
most `1/D` by injectivity. When `2≤m(p)≤D`, we have
`r(p)≥R`. Each such `r` is a prime and `m(p)r-1` is prime,
giving the estimate
[
sum_{substack{pin T(n)\pge D R}}rac1p
le rac1D+
sum_{m=2}^D sum_{substack{rge R\r,;mr-1 {
m prime}}}rac1r.
]
The cutoff is independent of `n`. For the product bound use
`1+x ≤ exp x`.

## The two-linear-form estimate

For fixed even `m≥2`, the forms `r` and `mr-1` have nonzero
determinant. Modulo a prime dividing `m` they have one combined
root. At every other prime there are two, and those primes are odd.
They therefore satisfy the local admissibility condition for the
dimension-two upper-bound sieve. For odd `m`, any pair must have
`r=2`, since `mr-1` would otherwise be even and greater than two.
The standard fixed-form estimate is `O_m(X/(log X)^2)`. In
particular, for suitable `C_m` the interval
`[2^j,2^(j+1))` contains at most
`C_m 2^j/(j+1)^2` pairs. [Green and Tao, equation (1.8)](https://emis.de/ft/45072)

The reciprocal mass of that interval is at most `C_m/(j+1)^2`.
For `J≥1` its sum over `j≥J` is at most `C_m/J` by comparison
with the telescoping series `sum_{j≥J} 1/(j(j+1))`. At
`R=2^J`, the parent bound therefore takes the form
`1/D + (sum_{m=2}^D C_m)/J`. First increase `D`, then increase
`J` for that fixed finite set of multipliers.

## Consequence for limits with a bounded repeated-prime count

Suppose there are at most `C` repeated odd primes. If a simple odd
prime is terminal, every odd prime in its shift is repeated,
because every prime of `p+1` divides the unitary divisor product.
Thus `p+1=2^b prod_{q∈R(n)} q^e(q)`, with `b≥1` and
`e(q)≥0`. The shift determines its tuple of exponents. For
`p≥B≥1`, use `1/p ≤ 2/(p+1) ≤ 2/(sqrt B sqrt(p+1))`.
Summing over all tuples bounds the terminal reciprocal tail by
[
rac{2}{sqrt B(sqrt2-1)}
left(1-rac1{sqrt3}
ight)^{-C}.
]
Together with the result for nonterminal primes and the elementary
bound by `sum_{p≥B} 1/p²` for repeated components, this gives
uniformly vanishing tails in the logarithm of the total abundance.

An infinite sequence of distinct unitary perfect numbers with a
common repeated-prime cap therefore has a subsequence with infinitely
many persistent simple odd primes. To see this, pass diagonally to a
subsequence on which each prime exponent is eventually constant or
tends to infinity. The uniformly small tails preserve total
abundance two in the limit. If only finitely many positive finite
exponents persisted, their factors would already multiply to two
and would all occur exactly in every sufficiently late member.
Every additional prime would increase the product, so the sequence
would eventually be constant. The repeated-prime cap then forces
infinitely many of the persistent primes to be simple. The bound on
the number of odd prime factors by `v_2(n)+1` makes `v_2(n)` tend
to infinity along this subsequence.

## Verification

The Lean files verify the charging estimate, the deduction from the
dyadic pair-count bound to summability, and the exact unitary
application including the product bound. The published upper-bound
sieve is supplied as the dyadic counting hypothesis in Lean. The
terminal estimate and the compactness argument above are written
proofs.

Build the registered ancestor and put its compiled modules on the
Lean path. With the environment pinned in `verification.json`,
compile `ReciprocalTail`, `DyadicSieveBridge`, `UnitaryTail`, and `LiteratureBridge`.
Run `python3 replay.py` for exact rational checks of the cutoff
and the unitary product at five examples.
