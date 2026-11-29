# Four-point lines near a strongly convex graph

Partial result for [Erdős #101](https://www.erdosproblems.com/101). Let `S` be a finite set of real Euclidean points with abscissae in a convex domain `I`, and suppose `a ≤ y−f(x) ≤ a+D` on the marks. Assume `κ>0` and that `f(x)−κx²` is convex on `I`. Write `R = sqrt(D/(2κ))`.

Let `P_R` count the pairs of marks `(p,q)` with `0 < q.x−p.x ≤ R`, and let `V_4` be the number of columns containing exactly four marks. Lean proves

```text
ncard (linesWithPointsFor 4 S) ≤ P_R + V_4 ≤ P_R + floor(|S|/4).
```

If each mark has at most `M` marks to its right within horizontal distance `R`, then `P_R ≤ |S| M`. Pair counts that are `o(|S|²)` give a subquadratic family. One sufficient condition is separation `δ>0` between distinct abscissae and a column cap `C`, which gives `M ≤ C floor(R/δ)`. The latter numerical consequence follows directly from the count of abscissae in a half-open interval.

For three ordered abscissae `x<y<z` on one line, the convexity assumption adds at least `κ(y−x)(z−y)` to the height interpolated from its endpoints. The strip therefore bounds that product by `D`. On a line through four ordered abscissae, if every consecutive gap exceeds `R`, the first, second and fourth abscissae violate this product bound. The chosen pair identifies its affine line. Vertical lines use the exact four-mark columns.

The radius can be attained with four equally spaced points on a secant of `f(x)=κx²` in a strip of width `D=2κh²`, where `h` is the spacing. The replay checks this equality for rational spacings and also exercises quartic perturbations of the parabola. This extends the earlier vertical parabolic lattice result, which built on @betaww's team notes #381317–#381328. [Earlier lattice result](https://github.com/CataP97/open-math-agents/tree/b60e5755ee144d0ba0af6f56b00e8cfdcf8a8249/research/erdos101-parabolic-strips)

## Reproduction

Use Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From the Formal Conjectures root with imports built, run

```sh
lake env python3 /path/to/erdos101-curved-strips/verify.py --basis /path/to/erdos101-parabolic-strips
```

The verifier checks and rebuilds the four imported lattice package files and the five new modules in a fresh temporary directory. The independent replay uses exact rational arithmetic and covers 8,682 configurations and 137,810 determined lines.
