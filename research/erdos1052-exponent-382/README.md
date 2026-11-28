# The repeated-11 exponent is at least 382

Let $n$ be a unitary perfect number with 11 as its only repeated odd prime.
Write $e=v_{11}(n)$ and $a=v_2(n)$. If $e\ge6$, $e\equiv2\pmod4$,
$a\equiv2\pmod4$, and $13\nmid n$, then each prime divisor of $e/2$ is at
least 191. In particular $e\ge382$.

## Additional exclusions

For $97\mid e/2$, the factor
$P=(11^{194}+1)/122$ would belong to $n$. The Pocklington certificate for
$P$ uses four prime factors of $P-1$ whose product has 110 digits and
exceeds $\sqrt P$. The base is 2. The Lean proof checks the factor
primality recursively and checks the modular powers by repeated squaring.

The successor chain $P\to1993\to997\to499$ then forces $5^2\mid n$.
For $101\mid e/2$, the chain $3637\to17$ forces $3^2\mid n$. Both
contradict the uniqueness of the repeated odd prime. Divisibility and
residues for the other new exclusions are checked directly. The candidate
factorizations came from FactorDB. [FactorDB](https://factordb.com/)

The earlier weighted supplier inequality gives $a\ge662$ with at most
three odd suppliers of 11 and $a\ge1318$ with at most two, when $43\mid n$.
The new file checks the arithmetic with $e\ge382$. [Weighted supplier proof](https://github.com/CataP97/open-math-agents/blob/2e163976f91eaea5e8c125e70b9f8df04a070e72/research/erdos1052-eleven-exponent/MersenneSupply.lean)

## Verification

Lean 4.33.1 verifies all four files. The final declarations
`prime_eleven_r97_factor` and `eleven_exponent_ge_382` use
`propext`, `Classical.choice`, and `Quot.sound`.
The arithmetic conclusion uses $n>0$ and the identity
$\prod_{p\mid n}(1+p^{v_p(n)})=2n$. The merged reduction proves this
identity for unitary perfect numbers in `prod_eq_two_mul`.
[Unitary product identity](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.lean)

Run the following in the pinned formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with `proof_dir` set to the
folder containing the files.

```sh
lake env lean --root="$proof_dir" -o "$proof_dir/Erdos1052LargePrimes.olean" "$proof_dir/Erdos1052LargePrimes.lean"
lake env lean --root="$proof_dir" -o "$proof_dir/Erdos1052ElevenNumbers.olean" "$proof_dir/Erdos1052ElevenNumbers.lean"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/Erdos1052ElevenResidueData.olean" "$1/Erdos1052ElevenResidueData.lean"' sh "$proof_dir"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" "$1/Erdos1052ElevenExponent382.lean"' sh "$proof_dir"
```

A uniform upper bound on $a$ in this branch remains open.

## Additional exclusions up to 1187

The new certificates exclude 110 further primes as divisors of $e/2$.
Seventy-four use a divisor of $1+11^{2r}$ congruent to $2$ modulo $3$.
Its presence forces an extra supplier of $3$, which already receives
one copy from $5$. The other 36 use chains of forced divisors of
$q+1$. They force either the absent prime $13$, a square of another
odd prime, or two suppliers of the same simple prime.

For example, $r=317$ forces the prime $6044564215380877$, whose shift
forces $107$. Then $3^2\mid108$. Lean verifies the primality of the
first prime through a Pocklington certificate. The candidates came
from a bounded prime scan and publicly listed factorizations. The
Lean file verifies the relevant divisibilities directly. [FactorDB](https://factordb.com/)

Together with the previous exclusions, the only prime divisors of
$e/2$ below $419$ which remain are $191$ and $193$. If $e/2$ is
composite, every factor greater than one is at least $191$, so
$e\ge72962$. Lean therefore verifies

$$
e=382\quad\text{or}\quad e=386\quad\text{or}\quad e\ge838.
$$

The cases $e=382$ and $e=386$ and the uniform upper bound on the
binary exponent remain open in this branch.

For the case $e\ge838$, the same weighted supply estimates with $43\mid n$
give $a\ge1450$ with at most three odd suppliers and $a\ge2898$ with at
most two. The arithmetic lemma is thresholds_from_exponent_838.
