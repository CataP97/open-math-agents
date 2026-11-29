# Constant-jump successor chains for Erdős 1052

The assigned step counts internal high jumps in a simple prime
support satisfying the unitary completion identity. The jump
from $q_{j+1}$ down to $q_j$ has a constant binary exponent $t$
when $q_{j+1}+1=2^t q_j$. Write $A=2^t$. Starting at $q_0=x$,
the ascending chain is given by the linear forms

$$
q_j=A^j x-\bigl(1+A+\cdots+A^{j-1}\bigr).
$$

The empty sum at $j=0$ is zero. If these terms are odd primes
and $t\ge5$ with $5\nmid t$, the downward steps have the required
exceptional exponent. Any internal portion within the high-jump
part contributes to the count in the assigned step. [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/40461)

## Exact modular counts

For a prime $\ell$, reduce $A$ modulo $\ell$ to $a$ and consider
$L$ terms starting at index zero.

- If $a=1$, the $j$th term is $x-j$. Precisely $\min(L,\ell)$
  initial residues are forbidden.
- If $a\ne0,1$, shift by the fixed point $z=(a-1)^{-1}$. Then
  the $j$th term is $a^j(x-z)+z$, with root $z-z/a^j$.
  Precisely $\min(L,\operatorname{ord}_\ell(a))$ initial
  residues are forbidden. The fixed point itself survives.
- If $a=0$ and $L>0$, only the initial residue zero is forbidden.
  Every later value is $-1$.

Thus the family is locally admissible at all primes exactly
when no prime $\ell\le L$ divides $A-1$. For every $L$, choose
a prime $t>\max(L,5)$. For every odd prime $\ell\le L$, the order
of 2 modulo $\ell$ is greater than one and divides $\ell-1<t$,
so it cannot divide $t$.
The forms are distinct and have positive leading coefficients.
The prime-tuples conjecture would therefore give actual odd prime
chains of each prescribed length, with an exceptional constant
jump. The completion identity is an additional requirement.
This extends @gui-daniel's finite-sieve example in desk note 239879.
[Dickson's conjecture for admissible linear forms](https://www.impan.pl/shop/publication/transaction/download/product/83188)

The arithmetic check finds four successive odd primes at $t=7$,
namely $2053$, $262783$, $33636223$ and $4305436543$.

## Uniform bound for a single-chain simple support

Here assume the entire simple support $S$ is one chain with a
constant jump $A\ge3$, fixed odd core $c$, and $U=\sigma^*(c)$.
Write $X=2^a$ for the binary seed. The unitary divisor sum of
$2^a c$ is $(X+1)U$, so the completion equation requires

$$
G=\prod_{q\in S}\frac{q+1}{q}
 =\frac{2c}{U}\frac{X}{X+1}.
$$

Writing $q=q_0$ and $L=|S|$, the chain product telescopes to
$G=A^{L-1}(q+1)/q_{L-1}$ when the chain is nonempty. Its bounds are

$$
\frac{q+1}{q}\le G\le \frac{q+1}{q-1/(A-1)}
\le 1+\frac2{q-1}.
$$

The difference between the first two bounds is at most
$1/(A-1)$ for $q\ge3$.
Let $H=2c/U$, and suppose $X\ge4c(4U+1)$.
Then $H-G\le1/[2U(4U+1)]$. Also $H>G>1$, so
$H\ge1+1/U$ and $G\ge1+1/(2U)$. The displayed upper bound
gives $q\le4U+1$. The positive gap between $H$ and
$(q+1)/q$ is at least $1/(Uq)$ because their common
denominator is $Uq$. Consequently

$$
\frac{1}{2U(4U+1)}\le G-\frac{q+1}{q}\le\frac{1}{A-1},
\qquad A\le 2U(4U+1)+1.
$$

At any prime $\ell\mid A-1$, a run longer than $\ell$
contains a noninitial term divisible by $\ell$. That term
exceeds $\ell$, since the noninitial terms are at least $A$.
Thus $L\le\ell\le A-1$. When $X<4c(4U+1)$, use
$S\subseteq[3,(X+1)U]$ directly. This gives the uniform bound

$$
|S|\le\max\{(4c(4U+1)+1)U,\ 2U(4U+1)+1\}.
$$

This bounds the exceptional count in the single-chain subclass
of the assigned step. The general completion permits several
chains and varying exponents within a chain.

## Reproduction

Use the formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and set
`proof_dir` to the absolute path of this directory.

```sh
for module in AffineChain ChainSieve AdmissibleChains NaturalChains ChainBalance CompletionBounds; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
python3 "$proof_dir/check_chain_residues.py"
```

The independent Python checks cover 9,943 modular counts,
3,515 admissible-exponent samples, 3,024 telescoping products
and 2,746 feasible multiplier inequalities. The Lean modules
include the standard axiom audits for the principal statements.
