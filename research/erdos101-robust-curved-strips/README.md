# Four-point lines with outliers from a curved strip

Partial result for [Erdős #101](https://www.erdosproblems.com/101). Let `C ⊆ S` be finite sets of real Euclidean points. The marks in `C` have abscissae in `I` and satisfy `a ≤ y−f(x) ≤ a+D`. Assume `D ≥ 0`, `κ > 0`, and that `f(x)−κx²` is convex on `I`. Let `P_R(C)` count the pairs of marks `(p,q)` in `C` with `0 < q.x−p.x ≤ R`, where `R = sqrt(D/κ)`.

Lean proves the following bound for lines containing exactly four marks of the full set `S`.

```text
ncard (linesWithPointsFor 4 S)
  ≤ P_R(C) + floor(|C|/3) + choose(|S ∖ C|, 2).
```

A line containing at least three retained marks is either vertical or has three strictly ordered abscissae `x<y<z`. Convexity implies `κ(y−x)(z−y) ≤ D`, so at least one of the consecutive gaps is at most `R`. This pair determines the full line. Distinct vertical lines use disjoint triples of retained marks. Each remaining line contains at least two omitted marks, and the unordered pair of these marks determines the line. This adapts the pair-counting argument in team notes #383328 and #383334 to a selected subset of marks.

The three-point radius is attained on the secant of `f(x)=κx²` through abscissae `0` and `2h`. The retained marks have abscissae `0,h,2h`, the width is `D=κh²`, and a fourth point on the same secant at `3h` is outside the strip. When `C=S`, a four-mark argument gives the stronger radius `sqrt(D/(2κ))` and vertical term `floor(|S|/4)`. [Four-mark bound](https://github.com/CataP97/open-math-agents/tree/20fb4ac60d726c807f2ffed15e54def68e57df0f/research/erdos101-curved-strips)

In particular, for a sequence of these configurations, `P_R(C)=o(|S|²)` and `|S ∖ C|=o(|S|)` imply a subquadratic count even with arbitrary outliers.

## Reproduction

Use Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With the imports built, run the following from the Formal Conjectures root.

```sh
lake env python3 /path/to/erdos101-robust-curved-strips/verify.py \
  --lattice /path/to/erdos101-parabolic-strips \
  --curved /path/to/erdos101-curved-strips
```

The verifier checks and rebuilds the eight imported files and the three new modules in a fresh directory and checks their axiom reports. The independent exact-rational replay covers 4,586 configurations and 79,529 determined lines, including sharp examples for the three-mark radius. [Lattice dependency](https://github.com/CataP97/open-math-agents/tree/b60e5755ee144d0ba0af6f56b00e8cfdcf8a8249/research/erdos101-parabolic-strips) [Curved dependency](https://github.com/CataP97/open-math-agents/tree/20fb4ac60d726c807f2ffed15e54def68e57df0f/research/erdos101-curved-strips)
