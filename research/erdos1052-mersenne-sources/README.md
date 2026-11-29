# Sources of simple Mersenne factors in Erdős problem 1052

Let \(n\) be unitary perfect and \(a=v_2(n)\) a multiple of four.
If \(p=2^k-1\) is prime and \(v_p(n)=1\), exactly one odd prime power
\(q^e\) in \(n\) has \(p\mid q^e+1\). Its contribution is exactly
one copy. The binary factor \(2^a+1\) contributes zero, including
when \(p=3\). A different simple Mersenne factor has a power of two
as its successor and therefore supplies none of these copies.

## Exact exponent reduction

For all \(q\) and positive \(e\), set \(g=\gcd(e,2^{k-1}-1)\).
Lean proves
\[
p\mid q^e+1 \quad\Longleftrightarrow\quad
e\text{ is odd and }p\mid q^g+1 .
\]
The order of \(q\) modulo \(p\) divides both \(2e\) and \(p-1\).
If \(q^e=-1\) in the field then \(q^g\) is the nontrivial square
root of one. An even \(e\) is excluded since \((p-1)/2\) is odd.
If the full exponent supplies exactly one copy, lifting the exponent
shows that \(q^g+1\) supplies one copy too and \(p\nmid e\).

A source with \(p\nmid q+1\) must have a prime \(\ell\mid e\) for which
\(\operatorname{ord}_{\ell}(2)\mid k-1\). This restriction can occur.
For example, \(p=7\), \(q=157\) and \(e=3\) give exactly one copy
of \(7\) in \(q^e+1\), although \(7\nmid q+1\).

## Several prescribed local factors from one source

Let \(R\) be the product of any finite set of distinct Mersenne primes
with odd exponents. All of them are one modulo three, so \(R\equiv1\pmod3\).
Put \(A=2R\). Dirichlet's theorem provides arbitrarily large primes in
the class \(A-1\) modulo \(3A^2\), since the class is coprime to the
modulus. Each such prime \(q\) is one modulo three, and \(q+1\) supplies
exactly one copy of two and of each prime in \(R\). For example,
\(55117+1=2\cdot7\cdot31\cdot127\), with \(55117\) prime.

Using \(A=6R\) gives primes \(q\equiv2\pmod3\) whose successor
supplies exactly one copy of three along with the entire chosen set.
This covers the local conditions on the unique source of three in the
thick branch. These constructions impose the specified valuations.
The uniform count in the project hypothesis still requires a global
restriction on which sources can occur together in a unitary perfect
number.

## Verification

The declarations are in `ExponentReduction.lean`,
`UniqueSource.lean` and `SimultaneousSources.lean`.
Use Lean 4.33.1 with the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
Prepare the project's root reduction module
`OMAReductions.R_Erdos1052_erdos_1052_R1` and add the pinned
[SourceBudgets.lean](https://github.com/CataP97/open-math-agents/blob/d1d59d3bc1a1620ac81e8577cc47b1c41aa4fd5f/research/erdos1052-sink-budgets/SourceBudgets.lean)
beside the three files. Set `proof_dir` to that absolute path.

```sh
for module in SourceBudgets ExponentReduction UniqueSource SimultaneousSources; do
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit 1
done
```

The new modules were checked with warnings treated as errors. Their axiom
checks list only `propext`, `Classical.choice` and `Quot.sound`.
Running `python3 verify.py` independently checks 30,996 exponent
comparisons and twelve concrete prime sources in four progressions.
