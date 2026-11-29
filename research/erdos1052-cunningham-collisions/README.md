# Small odd exponent exclusions in Erdős #1052

Write $a=v_2(n)$. Suppose $n$ is unitary perfect, 3 is its only
repeated odd prime, and $v_3(n)=11$. This package uses the product
identity to exclude every odd multiple of 62 additional divisors.
It incorporates three earlier exclusions, for a total of 65.
[Earlier signed proof](https://github.com/CataP97/open-math-agents/tree/67943f8e988c10386ebf57806d25ac01fed00a15/research/erdos1052-odd-exponent-409)

The seven formerly allowed divisors from 269 through 383 are
all excluded. If $a$ is odd and satisfies the registered guards for
divisors up to 400, any prime divisor of $a$ in that range belongs to
$\{3,5,7,11,13\}$. The large cases for 311 and 313 share one prime.
Set $R=(2^{311}+1)/(3\cdot64067)$. An odd multiple of 311 forces
$R$ directly. For an odd multiple of 313, the binary factor
first forces the prime $(2^{313}+1)/3$, whose successor is
$4\cdot64067\cdot R$. The successor of $R$ is divisible by 125,
contradicting the required exponent one at 5. The Pocklington
certificates independently establish both prime claims.

The complete list in `cases.json` gives 27 prime-square
obstructions, 31 duplicate supplies and four collisions with
the fixed contribution from $3^{11}+1$. The table and the
factoring database supplied candidates. The certificate proofs check
all powers, divisibilities and primality claims.
[Cunningham table 2+(odd)](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt) · [FactorDB](https://factordb.com/)

## Consequence for the registered branch

Lean proves $a\ge1433$ when $a\ge262$, $a\equiv1\pmod8$ and the
existing centred-divisor guards hold. Only 25 of the earlier listed
classes, the condition at 401 and the original guards up to 400
are used. The finite lookup contains one excluded divisor for
each of the 146 eligible values from 265 through 1425. The
remaining problem asks for a uniform upper bound.
[Registered parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/7d429b0f01f0ca7291cb5a60b86cdf7ef7bf5aa8/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R4.H1.R1.H1.R1.lean)

## Reproduction

Run `python3 replay.py` to verify the arithmetic and the precise
relationship between the old and new guards. From the pinned
Formal Conjectures checkout with the Mathlib cache, run
`lake env python3 /path/to/verify.py`. It rebuilds the pinned
reductions, the preceding package and the new modules. The
verifier also reproduces the generated Lean source and audits each
named theorem.
