# Cofinal prime-power size margins for Erdős 396

The registered hypothesis asks for arbitrarily long descending windows
`n, n-1, …, n-k`. At primes up to a cutoff `B` it uses divisibility
of `n+1` by enough copies of each prime. Above `B` it requires enough
carries when doubling `n` in the corresponding base. [Registered hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/58ae5c3526f56976fe813177afbc1a0d271dd5a4/reductions/Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.lean)

For every width `k` and integer margin `r`, there are arbitrarily
large `n` satisfying the exact small-prime clause with `B ≥ 2k`.
For every prime `p > B` dividing a row `n-i`, the construction also
gives the bound
[
left(p^{v_p(n-i)}ight)^rle n-i .
]
The cutoff can exceed any prescribed constant. The result strengthens
ordinary smoothness by bounding the whole prime power. The registered
condition on actual carries at all tail primes remains open.

## A polynomial family with the exact small-prime prefix

Write `N=n+1` and index the rows by `i=1,…,k+1`, so the rows are
`N-i`. The Balog–Wooley construction uses pairwise coprime indices
`e_i` with small ratios `φ(e_i)/e_i`. Choose them with
`r φ(e_i)<e_i`. Euler's divergent reciprocal prime sum supplies
disjoint finite prime sets whose products have these ratios. One
quantitative proof bounds the product of `p/(p-1)` from below by
`1+sum(1/p)`. [Balog–Wooley, Lemmas 2.1 and 2.2](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)

Choose `B` to cover the row indices, all prime factors of the `e_i`,
and `2k`. For each prime `p ≤ B`, choose `b_p` by CRT so that
`b_p ≡ v_p(i) (mod e_i)` for all rows. Adding a multiple of
`E = product(e_i)` makes `b_p ≥ k+2` and at least every `v_p(i)`.
Put `A = product(p^b_p)`. For every positive parameter `t`,
[
N=A t^E,qquad N=i x_i(t)^{e_i},qquad x_i(t)=x_i(1)t^{E/e_i}.
]
For large `t` the window is positive. The primes up to `B) have
`v_p(N-i)=v_p(i)` because `v_p(N)>v_p(i)). Their demands add to
`v_p((k+1)!) ≤ k+1`, and `p^(k+2)` divides `N`.
The Lean instantiation supplies the registered small-prime clause with
the constant `L(p)=k+2`. [Saturation lemma](https://github.com/CataP97/open-math-agents/blob/af6ed905b991e663b371f550e00a6682423f5100/research/erdos396-saturated-cofactor-witnesses/Saturation.lean)

## Full prime powers and available carry positions

For a tail prime `p > B`, the row multiplier `i` and index `e_i`
are coprime to `p`. In the factorization
[
x_i^{e_i}-1=prod_{dmid e_i}Phi_d(x_i),
]
reduction modulo `p` puts `x_i` at a primitive `d`-th root for
every factor it divides. Its multiplicative order identifies a unique
`d`. This puts the whole demanded power `p^v` into one evaluated
cyclotomic polynomial, with `d | p-1`. Its degree is
`φ(d) ≤ φ(e_i)`, so the strict inequality `r φ(e_i)<e_i`
gives `|Φ_d(x_i)|^r ≤ x_i^{e_i}-1` for all sufficiently large
`x_i`. The proof uses the sum of the absolute values of the
coefficients as a fixed bound.

For `r ≥ 1`, the cofactor `c=(n-i)/p^v` satisfies
`c ≥ p^((r-1)v)`. Thus at least `(r-1)v` powers of `p` fit below
`2c`. The positions with a carry depend on the digits in those slots.
For example, `36^6-1=2,176,782,335` has the squarefree factorization
`5·7·13·31·37·43·97`. Every prime factor has its fourth power below
the row. At `p=31` the central carry count is zero.

## Local lifting at a tail prime

Let `G(t)=A t^E`. For `j≥1` a single parameter digit changes the
next digit by
[
G(t+u p^j)equiv G(t)+p^j (A E t^{E-1})upmod{p^{j+1}}.
]
A tail prime dividing the row has `p ∤ A E t`. Consequently each
new digit of `G` has a unique lift of the next digit of `t` in a
fixed residue class. In particular one can lift `G(t)≡i (mod p)`
to `G(t)≡i+p(p-1) (mod p²)`. Then the row `G(t)-i` has valuation
one and the endpoint `n=G(t)-1` has a carry at slot two. CRT
combines these local choices at any fixed finite set of primes.
Control at the tail primes that vary with the parameter is needed
to obtain the cofinal carry hypothesis.

## Verification

Compile `CyclotomicPowers`, `DegreeMargin`, `WindowCRT`,
`WindowMargin`, `IndexSelection`, `RegisteredMargin`,
`MonomialLifting`, and `CarryDeficit` in the environment pinned in
`verification.json`. Make the compiled `Saturation.lean` from the
linked companion available on `LEAN_PATH` before building
`RegisteredMargin`. The independent `replay.py` checks concrete
prime-power identifications, margin bounds, CRT rows and digit lifts.
