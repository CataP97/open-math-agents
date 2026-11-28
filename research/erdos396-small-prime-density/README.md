# Relative small-prime density for quadratic endpoints

Let $f(t)=At^2+Bt+C$ with natural coefficients and $A>0$.
Fix a window width $W$ and a finite set of primes $S$. For a proportion
tending to one of the parameters $t$, simultaneously for all $p\in S$,
the valuation of $\binom{2f(t)}{f(t)}$ is at least that of
$\prod_{i=0}^{W-1}(f(t)-i)$. The same holds within every fixed positive-step
arithmetic progression of parameters. The failure estimate counts
parameters $t<N$ directly.

The finite-residue proof for unrestricted endpoints also applies to a
sequence whose reduction modulo $p^b$ has uniformly bounded fibers.
For $g(t)=C+p^s(At^2+Bt)$ with $p\mid A$ and $p\nmid B$, the difference
$g(x)-g(y)$ is $p^s(x-y)(A(x+y)+B)$. The last factor is a $p$-adic unit,
so equality of outputs modulo $p^b$ fixes the input modulo
$p^{\max(b-s,0)}$. Each output has at most $p^s$ inputs.

For a general quadratic, subdivide parameters into classes modulo $p^k$.
On a class $r$ where $e=v_p(2Ar+B)<k$, the sequence $f(r+p^kt)$ has the
preceding form at scale $p^{k+e}$. The exceptional classes have
$p^k\mid 2Ar+B$. Their number is at most $p^{v_p(2A)}$, so their fraction
can be made arbitrarily small. The finite class bounds and the
finite-prime union bound give the relative estimate.

Lean also checks the application to the reflected family
$210u^2-13u+1$ with $u=673+2310t$. For that family and the general
quadratic, a positive upper density of parameters passing every
remaining large-prime comparison would give a full window witness.
That large-prime density is an additional hypothesis.

The argument reuses the finite carry and valuation estimates in
`SmallPrimeDensity.lean`. Compile that module to
`SmallPrimeDensity.olean` in the source directory, then verify
`QuadraticPrimeDensity.lean` with the directory on `LEAN_PATH` in
the pinned formal-conjectures environment. Lean 4.33.1 checks the
principal declarations with only `propext`, `Classical.choice` and
`Quot.sound`.
