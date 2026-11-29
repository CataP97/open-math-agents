# Seventh binary shell at widths 26 through 29

Two exhaustive arithmetic scans exclude every candidate in the seventh
binary shell. The larger adjacent width follows because a longer window
contains the shorter one.

| Minimum width | Scanned endpoints below | Masks | Binary deficits | Small odd-prime deficits | Large-prime certificates |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 26 | $2^{30}$ | 2,804,012 | 1,324,134 | 1,479,235 | 643 |
| 28 | $2^{32}$ | 4,514,873 | 2,173,903 | 2,339,953 | 1,017 |

The two C++ programs generate the masks by different recursion and
fixed-popcount algorithms. Their valuation computations use the
remainder formula and direct factorial quotients respectively.
The verifier requires agreement on the totals and the complete lists
remaining after testing primes through 4,093. The binary digit count
rules out endpoints outside these masks in the indicated ranges.

For every remaining endpoint $n$, factoring the window supplies a
prime $p$ with $p^2>2n$, $n\bmod p<w$, and $2(n\bmod p)<p$.
The first condition removes higher powers from Legendre's formula.
The other two give a positive window valuation and zero central
binomial valuation. Lean checks all 1,660 such obstruction records.
Primality follows from $p<1101^2$ and $\gcd(p,1100!)=1$ using
the least prime factor of a composite integer.
[Earlier large-prime certificates](https://github.com/CataP97/open-math-agents/tree/a3e2c4970070ec586b7c8e835ff526dccefddf79/research/erdos396-large-row-window)

The full enumeration and small-prime coverage in the table are
verified by the two programs. The Lean conclusions concern the
explicit lists of remaining endpoints.

## Reproduction

From the pinned Formal Conjectures checkout, with the signed
`erdos396-binary-shell-bounds`, `erdos396-large-row-window`, and
`erdos396-width-twenty-four` packages in sibling directories, run

~~~sh
lake env python3 /path/to/erdos396-seventh-shell/verify.py --jobs 3
~~~

The verifier rebuilds the basis, regenerates the proof modules, and
checks their axioms. The manifest records source and list digests.
