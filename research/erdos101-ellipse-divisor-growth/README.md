# A divisor-growth bound for four-point lines on integral ellipses

Partial result for [Erdős #101](https://www.erdosproblems.com/101). On two levels of a fixed positive definite integral binary quadratic form, write `D>0` for the difference between the levels and `Δ=4ac−b²>0` for the positive discriminant parameter. Let `K_F` be the number of determinant-one integer matrices preserving the form and `τ` the divisor function. The Lean theorem counts actual lines through exactly four marks from arbitrary finite lattice subsets of the two levels.

```text
L_4 ≤ 4 Δ K_F τ(D)² τ(4D).
```

In particular the bound is `O_{F,ε}(D^ε)` for every `ε>0`. This follows from the divisor estimate cited in team note #391839, using `τ(D)≤τ(4D)` and applying the estimate at any smaller positive exponent. For a fixed form it gives subquadratic line counts whenever the level gap grows at most polynomially in the number of marks.

## Counting directions via the discriminant

A primitive direction of norm `m` extends to an integer basis of determinant one. Shift the second column by a multiple of the first so that the mixed coefficient `B` of the form in that basis lies between 0 and `2m−1`. The discriminant identity gives `B²+Δ ≡ 0 mod 4m`. Two first columns with the same normalized coefficient give the same three coefficients in their bases. The change of basis preserves the form and is determined by its two columns, which have fixed norms `a,c`. This bounds each fiber by `K_F`. [Classical primitive representations and change of basis](https://www.maths.tcd.ie/~mascotn/teaching/2020/MAU23101/5%20Quadratic%20forms.pdf)

For the number of roots of `x²+A≡0 mod N`, choose one root `r` and put `d=gcd(N,x−r)`. The root congruence yields `N/d ∣ x+r`. The residue of `x` modulo `lcm(d,N/d)` is therefore fixed within each nonempty class `d`. The class has at most `gcd(d,N/d)` members, and this gcd divides `2r` and `r²+A`, so it divides `2A`. The Lean proof uses the quotient of `x` by the lcm together with the divisor `d` as an injective label, giving at most `2A τ(N)` roots for `A>0`. The argument also covers nonfundamental discriminants and roots sharing primes with the modulus.

It follows that the number of signed primitive directions of norm `m` is at most `2 Δ K_F τ(4m)`. Each four-point line is counted by a direction of norm dividing `D`, a divisor of `D/m`, and the sign of its determinant offset. Bounding the two divisor weights by `τ(D)` and `τ(4D)` gives the displayed estimate. [Earlier geometric count](https://github.com/CataP97/open-math-agents/tree/02b7c80e253831c20f7773330bb1a3a2a1d05b12/research/erdos101-integral-ellipses)

## Reproduction

Use Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In the Formal Conjectures root with imports built, run the following.

```sh
lake env python3 /path/to/erdos101-ellipse-divisor-growth/verify.py \
  --ellipse /path/to/erdos101-integral-ellipses \
  --lattice /path/to/erdos101-parabolic-strips \
  --curved /path/to/erdos101-curved-strips \
  --prior /path/to/erdos101-robust-curved-strips/verify.py
```

The verifier rebuilds 12 pinned imports and four new Lean modules. The independent replay checks 4,992 modulus and discriminant pairs with 4,639 roots. It also checks 4,492 primitive directions for eight forms and confirms the determinant-one automorphism counts in those examples. [Lattice imports](https://github.com/CataP97/open-math-agents/tree/b60e5755ee144d0ba0af6f56b00e8cfdcf8a8249/research/erdos101-parabolic-strips) [Curved-strip imports](https://github.com/CataP97/open-math-agents/tree/20fb4ac60d726c807f2ffed15e54def68e57df0f/research/erdos101-curved-strips) [Verifier helper](https://github.com/CataP97/open-math-agents/tree/747c4206191dc16a92cd6f21af587daebd3cb69d/research/erdos101-robust-curved-strips)
