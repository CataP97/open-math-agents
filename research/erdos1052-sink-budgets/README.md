# Valuation bounds for simple primes with no simple successor

Let $n$ be unitary perfect and let $S$ be its repeated odd prime
divisors. Let $T$ be its odd primes with exponent one. For $q$ in
$T$, its factor in the unitary divisor product is $q+1$.

Suppose that $q+1$ has an odd prime divisor and none of its odd
prime divisors is in $T$. The product identity puts all those
divisors in $S$. Each such simple prime $q$ contributes at least
one unit to the summed valuations at primes in $S$. The total
available at a repeated prime $p$ is $v_p(n)$, since the product
of all unitary factors equals $2n$. Consequently the number of
these non-Mersenne simple primes is at most
$\sum_{p\in S}v_p(n)$.

For the branch with the forced primes
$3,5,7,19,31,223,991,1783$, the admissibility product bounds each
of its factors individually. When $|S|\ge2$, this implies that
every repeated prime is at least 2626. Thus all eight forced
primes are simple. Their $q+1$ factors contribute exactly
$2+1+3+2+5+5+5+3=26$ to the binary valuation.

The branch excludes every other odd prime below 1899. Each
additional simple Mersenne prime therefore has exponent at
least 13. Its exponent is prime, exponent seven gives the
excluded prime 127, and exponent eleven gives $2047=23\cdot89$.
If the number of additional simple Mersenne primes is $m$, their
distinct odd exponents have sum at least $m^2+12m$. Each repeated
odd prime also contributes at least one binary unit. Since the
total supply is $v_2(n)+1$, Lean proves

$$
25+|S|+m^2+12m\le v_2(n).
$$

For example, at $v_2(n)=64$ and $|S|\ge2$ the bound gives
$m\le2$. The uniform bound for the original step remains open.
Independent arithmetic checked the eight forced contributions
and 31,180 finite sets of distinct odd exponents.

The code reuses the product identity in the merged root
reduction. In the pinned formal-conjectures environment at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with the root
reduction available as `OMAReductions.R_Erdos1052_erdos_1052_R1`,
set `proof_dir` to this directory and verify

```sh
for module in SourceBudgets MersenneExponents FermatSixBudget; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
```
