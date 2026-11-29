# Four-point lines on two quadratic lattice graphs

Partial result for [Erdős #101](https://www.erdosproblems.com/101). Let `f,g ∈ ℤ[x]` be quadratics with nonzero leading coefficients `a,b`. For finite sets `X,Y ⊆ ℤ`, take the union of the marks `(u,f(u))` for `u∈X` and `(v,g(v))` for `v∈Y`. The two curves may intersect and can have different or opposite curvatures.

Define `H_f(u)=(g(u)−f(u))/b` when the quotient is an integer, and `H_f(u)=0` otherwise. Define `H_g(v)` by exchanging the two curves. Write `τ(m)` for the number of positive divisors of `m>0` and set `τ(0)=0`. Lean proves the following bound for the actual Euclidean lines through exactly four distinct marks of the union.

```text
2 L_4 ≤ min(Σ_{u∈X} τ(|H_f(u)|), Σ_{v∈Y} τ(|H_g(v)|)).
```

Every such line is a nonvertical graph meeting each curve in two distinct marks. The two sets of marks on the line are disjoint even when the curves intersect elsewhere. If `(u,f(u))` is a mark on the line and its two marks on `g` have abscissae `r,s`, factoring the difference between `g` and the line gives

```text
g(u)−f(u) = b (u−r)(u−s).
```

Thus `(u,u−r)` is a code using a signed divisor of `H_f(u)`. Its nonzero factor determines `s` uniquely and hence determines the line. Each line gives four distinct codes, and each positive divisor offers two signs. The same argument starts from a mark on `g`.

If the nonzero quotients on either side are bounded by `n^d` for a fixed `d`, where `n` is the total number of distinct marks, the divisor estimate gives `O_{d,ε}(n^(1+ε))` four-point lines for each `ε>0`. Team note #391839 proves an explicit divisor estimate sufficient for this consequence. The translated-parabola argument in notes #391233 and #391864 inspired the extension. Its more specific count excludes repeated factor pairs directly and can give a better constant for those configurations.

## Reproduction

Use Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With the imports built, run the following from the Formal Conjectures root.

```sh
lake env python3 /path/to/erdos101-quadratic-lattice-pairs/verify.py \
  --lattice /path/to/erdos101-parabolic-strips \
  --curved /path/to/erdos101-curved-strips \
  --prior /path/to/erdos101-robust-curved-strips/verify.py
```

The verifier checks and rebuilds the eight imported files and the three new modules in a fresh temporary directory. The independent replay groups lines by normalized integer equations in 652 configurations and checks all 592 four-point lines, including 381 for unequal curvatures. [Lattice dependency](https://github.com/CataP97/open-math-agents/tree/b60e5755ee144d0ba0af6f56b00e8cfdcf8a8249/research/erdos101-parabolic-strips) [Curved dependency](https://github.com/CataP97/open-math-agents/tree/20fb4ac60d726c807f2ffed15e54def68e57df0f/research/erdos101-curved-strips) [Verifier helper](https://github.com/CataP97/open-math-agents/tree/747c4206191dc16a92cd6f21af587daebd3cb69d/research/erdos101-robust-curved-strips)
