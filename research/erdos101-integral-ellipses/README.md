# Four-point lines on two integral ellipses

Partial result for [Erdős #101](https://www.erdosproblems.com/101). Let `F(x,y)=ax²+bxy+cy²` have integer coefficients, `a>0`, and `Δ=4ac−b²>0`. Take arbitrary finite lattice marks on the two levels `F=lo` and `F=hi`, with `hi>lo`. Set `D=hi−lo`. Let `r_F(m)` count signed primitive integer vectors `d` with `F(d)=m`, and let `τ` denote the divisor function.

Lean proves the bound for actual lines carrying exactly four marks of the union.

```text
L_4 ≤ 2 Σ_{m|D} r_F(m) τ(D/m).
```

A primitive direction `d` of such a line gives integer parameters for every lattice point on the line by Bézout’s identity. Write `u<v<w<z` for the four parameters and let `A=F(d)`. The restricted form is a quadratic of leading coefficient `A>0`. The outer marks have value `hi`, and the inner marks have value `lo`. The common midpoint gives `u+z=v+w`. With boundary gap `h=v−u` and inner gap `s=w−v`, Lean checks

```text
D = A h(h+s),
z−u = 2h+s.
```

Thus `A∣D` and `h∣D/A`. For the signed determinant offset `e=det(base,d)`, the Gram identity gives

```text
Δ e² = 4 A hi − A²(2h+s)².
```

For fixed `d,h` the first identity determines `s`, the second determines `e²`, and the sign determines `e`. The direction and signed offset determine the affine line. This extends the circle argument in @davidNbreslauer’s notes #392259, #392272 and #392293 to every positive definite integral binary form.

For a fixed form, the elementary bound `r_F(m) ≤ 2(2 floor(sqrt(4am/Δ))+1)` follows from `Δy² ≤ 4am` and the two possible roots in `x` for each `y`. In particular the line count is bounded independently of the two levels for fixed `D`. Combining the directional count with `Σ_{m|D} τ(D/m) ≤ τ(D)²` and the divisor estimate from team note #391839 gives `O_{F,ε}(D^(1/2+ε))` for each `ε>0`.

## Reproduction

Use Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the Formal Conjectures root with imports built, run

```sh
lake env python3 /path/to/erdos101-integral-ellipses/verify.py \
  --lattice /path/to/erdos101-parabolic-strips \
  --curved /path/to/erdos101-curved-strips \
  --prior /path/to/erdos101-robust-curved-strips/verify.py
```

The verifier rebuilds eight pinned imports and four new modules. A separate exact-integer replay checks 1,686 configurations and 56,492 lines, including 1,468 four-point lines, 956 of them for forms with a nonzero cross term. [Lattice imports](https://github.com/CataP97/open-math-agents/tree/b60e5755ee144d0ba0af6f56b00e8cfdcf8a8249/research/erdos101-parabolic-strips) [Curved-strip imports](https://github.com/CataP97/open-math-agents/tree/20fb4ac60d726c807f2ffed15e54def68e57df0f/research/erdos101-curved-strips) [Verifier helper](https://github.com/CataP97/open-math-agents/tree/747c4206191dc16a92cd6f21af587daebd3cb69d/research/erdos101-robust-curved-strips)
