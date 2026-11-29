# Seed residues with five as the sole repeated odd prime

Let $n$ be unitary perfect. Assume five is its only repeated
odd prime, write $a=v_2(n)$, and suppose $a\equiv2\pmod4$ and
$5\nmid a$. Define the seed $B=1+2^a$.

## Restrictions on every seed prime

The unitary product makes $B$ divide $n$. The residue table
modulo 25 gives exactly one copy of five in $B$. Every other
prime factor of $B$ is simple in $n$, so $B$ is squarefree.

Each simple odd prime $p\equiv2\pmod3$ supplies a factor three
through $1+p$. The three-adic ledger allows at most one such
prime because three can occur in $n$ at most once. Since
$B/5\equiv1\pmod3$ and its factors are simple, the number of
its primes of residue two modulo three is even. Thus no
such prime occurs in $B/5$. The earlier seed restriction
modulo four now gives $r\equiv1\pmod{12}$ for each prime
$r\ne5$ dividing $B$.

## A separate prime for each odd exponent divisor

For an odd prime $q$ dividing $a/2$, the block
$1+4^q$ divides $B$. Its quotient by five is $5$ modulo eight.
All its prime factors are $1$ modulo four, and at least one
must be $5$ modulo eight. That prime, denoted $r$, is
$13$ modulo 24. The multiplicative order of $-4$ modulo $r$
equals $q$. An order of one would imply $r=5$, which the
valuation of the seed excludes. Distinct exponent primes
therefore produce distinct seed primes. For $q\ge7$, the
order and the residue modulo 12 imply $r\ge12q+1$.

## Finite exclusions

Conversely, a prime $r\equiv5\pmod{12}$ other than five with
$(-4)^q\equiv1\pmod r$ rules out an odd divisor $q$ of $a/2$.
For prime $q$, the order condition allows a search over
prime divisors of $(r-1)/4$. This avoids factoring the
integers $1+4^q$.

Searching witness primes up to 2,000,000 and exponent primes
from 421 gave 6,079 excluded exponent primes. Of these,
5,860 exceed 4,000. The shortest reported witness for $q=4007$
is $r=32057$. The proof file checks this pair using modular
squaring. The Python verifier independently checks primality
and both modular forms for every recorded pair. The uniform
upper bound for all exponent primes remains open.

Run `python3 sieve.py --list` to print the pairs, or change the
limits with `--prime-limit` and `--minimum`.

## Lean reproduction

Use the pinned formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Build the
ordinary dependencies of the submitted seed reduction and
make its Lean module available as
`OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R1`.
Also compile the earlier `SourceBudgets.lean` on the
reference path. [Seed reduction source](https://github.com/lefttosolve2/open-math-agents/pull/48882/files) · [Earlier valuation module](https://github.com/CataP97/open-math-agents/blob/d1d59d3bc1a1620ac81e8577cc47b1c41aa4fd5f/research/erdos1052-sink-budgets/SourceBudgets.lean)

With those modules on `LEAN_PATH`, set `proof_dir` to this
directory and run

```sh
for module in SeedResidues CyclotomicResidues ExampleCertificates; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
```
