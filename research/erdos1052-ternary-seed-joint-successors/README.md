# Joint successors of the binary and ternary roots at exponent 764

Consider the branch of Erdős 1052 in which $n$ is unitary perfect,
its only repeated odd prime is $3$, and $v_3(n)=764$. Write
$a=v_2(n)>0$ and assume $a$ is even. The registered branch asks
for a uniform bound on $a$ and supplies a successor for each prime
dividing $2^a+1$.
[Registered branch](https://github.com/lefttosolve2/open-math-agents/pull/42095) · [Merged subdivision](https://github.com/lefttosolve2/open-math-agents/pull/47219)

## Successors of the ternary roots

Let $q$ be an odd prime dividing $3^{764}+1$. For $q=41$, the
factor $7$ of $q+1$ supplies a successor. Every other $q$ has
multiplicative order $1528$ for the base $3$, so $q\equiv1\bmod1528$.
If $q+1$ has no prime factor greater than $3$, then $q+1=2\cdot3^e$.
The valuation budget at $3$ gives $1\le e\le764$. The congruence
$3^e\equiv1\bmod764$ reduces the possibilities to $190,380,570,760$.
Lean checks that none of the corresponding values $2\cdot3^e-1$
divides the ternary seed.

The binary and ternary roots have disjoint prime support. Every
successor chosen from a prime factor greater than $3$ of $q+1$
then lies outside both root families. Equal successors from two
different roots would force the successor's square to divide $n$.
Thus the binary hypothesis extends to one injective assignment
on the union of both root families.

## A weighted binary budget

The 363-digit cofactor in $3^{764}+1=82C$ fails the base-two Fermat
test. Lean checks the remainder with verified binary modular
powering. Every odd prime dividing the ternary seed is simple in
the unitary-perfect branch, so $C$ is squarefree. Since $C$ is composite and coprime to $82$,
there are at least three odd roots of the ternary seed.

Each root and each of its distinct successors uses one binary
unit in the product of constituent sums. The simple prime $7$
is forced by $41$ and spends three units. In total,
$$
a\ge 2\,\omega(2^a+1)+8.
$$
Here $\omega$ counts distinct primes. In particular the branch
hypotheses exclude $a=8$. A uniform upper bound on $a$ remains open.

## Verification

The integer replay checks all 764 positive pure ternary exponents
up to the budget and the exact Fermat remainder. It also screens
one million primitive-order candidates, excluding every additional
prime factor at most $1\,528\,000\,001$. The cofactor's full
factorization remains unavailable in the public record.
[FactorDB record](https://factordb.com/index.php?id=1000000000016446597)

Run with the pinned Formal Conjectures clone and its cached dependencies.

    python3 verify.py --fc /absolute/path/to/formal-conjectures
