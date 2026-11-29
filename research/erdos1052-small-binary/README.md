# Small binary exponents with two repeated odd primes

Let $n$ be unitary perfect and $a=v_2(n)>0$. The unitary product
identity gives the exact odd abundance ratio

\[
\prod_{p\text{ odd},\ p^e\parallel n}(1+p^{-e})
=\frac{2^{a+1}}{1+2^a}.
\]

The sum of the binary valuations of the odd components
$1+p^e$ is $a+1$. Also, $v_p(1+2^a)\le e$ for each odd
prime $p$, because its supply in the even component is part
of the total unitary product.

## Rational bound

Choose $R\ge1$ and $0<Q\le1$. For a small odd prime $p$,
take a local bound on the abundance factor divided by
$R^{v_2(1+p^e)}Q^{[e\ge2]}$. The three available choices
are absence, exponent one, and exponent at least two.
The minimum exponent supplied by $1+2^a$ rules out any
incompatible choice. For the repeated case,
$v_2(1+p^e)\ge1$ and $1+p^{-e}\le1+p^{-2}$.

For $p\ge53$ the same quotient is at most one, provided
$R\ge1+1/53$ and $RQ\ge1+1/53^2$. The binary valuation
sum fixes the exponent of $R$. If at least two odd
primes repeat, their total factor in $Q$ is at most
$Q^2$. The resulting exact comparisons are as follows.

| $a$ | $R$ | $Q$ | Upper bound | Required ratio |
| ---: | ---: | ---: | ---: | ---: |
| 2 | $9/8$ | $9/10$ | $200/147$ | $8/5$ |
| 6 | $19/18$ | $19/20$ | $351360/187187$ | $128/65$ |
| 10 | $29/28$ | $31/32$ | $15501312/7858675$ | $2048/1025$ |

Lean proves each upper bound is strictly below the
required ratio. Thus the branch with $a\equiv2\pmod4$
and at least two repeated odd primes must have $a\ge14$.
The uniform upper bound in that branch remains open.
The companion reduction separates the sources of five.
[Reduction #48882](https://github.com/lefttosolve2/open-math-agents/pull/48882)

## Reproduction

Use the pinned formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
The source imports the merged root reduction as
`OMAReductions.R_Erdos1052_erdos_1052_R1`. Set
`proof_dir` to this directory, with the root reduction
built and available on `LEAN_PATH`.

```sh
for module in SmallBinaryCertificate SmallBinaryExclusions; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
python3 "$proof_dir/selfcheck.py"
```

Independent exact arithmetic checked the three rational
values and 2,997 local comparisons. The same script checks
the related seed congruences through 2,000 exponents.
