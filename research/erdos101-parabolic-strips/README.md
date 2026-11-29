# Four-point lines in a lattice parabolic strip

Partial result for [Erdős #101](https://www.erdosproblems.com/101). This extends @betaww's parabolic-layer approach in the project's team notes #381317–#381328 to arbitrary finite occupation of the integer columns.

Let `S` be a finite set of integer points with `a ≤ y − x² ≤ a+D`, let `n = |S|`, and let `M` bound the number of points in a column. For the standard Euclidean embedding, Lean proves

```text
ncard (linesWithPointsFor 4 (carrier S))
    ≤ n * floor(sqrt(D/2)) * M + floor(n/4).
```

Each column has at most `D+1` points. In particular this gives a linear bound at fixed width, and the four-point count is `o(n²)` along any sequence where `n → ∞` and `M sqrt(D) = o(n)`. The latter holds for arbitrary occupation if `D = o(n^(2/3))`, and for uniformly occupied columns with `N` distinct abscissae if `D = o(N²)`. These asymptotic statements are elementary consequences of the formal finite bound.

## Geometry and counting

Along a nonvertical line, write `h(t) = mt+b−t²`. For three abscissae `x<y<z` the height at `y` exceeds the linear interpolation from the endpoints by exactly `(y−x)(z−y)`. Thus this product is at most `D`. For integer abscissae the extreme points of any line with at least three occupied points are at most `D+1` apart. Four points at abscissae `0,1,D,D+1` on `y=(D+1)x` attain this diameter for every integer `D≥2`.

For four ordered abscissae, if the three consecutive positive gaps are all at least `g`, the first, second and fourth abscissae give `2g²≤D`. Hence every nonvertical line with at least four occupied points supplies a pair with gap at most `floor(sqrt(D/2))`. The replay checks sharpness with abscissae `0,g,2g,3g` on `y=3gx` at width `2g²`.

Each chosen pair determines just one line. For each first point there are at most `M` possible partners in each subsequent column within the gap bound. Vertical four-point lines use disjoint groups of four points. `AffineStrip.lean` carries these counts to `EuclideanGeometry.linesWithPointsFor`, which counts affine lines containing exactly four points.

The argument applies to integer points of the strip. The unrestricted real-plane problem remains open.

## Reproduction

Use the project's Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. From the Formal Conjectures root with imports built, run

```sh
lake env python3 /path/to/erdos101-parabolic-strips/verify.py
```

The verifier rebuilds six modules in a fresh temporary directory and checks their declared axiom reports. The independent integer replay reconstructs each line from a primitive integer equation. It checks 4,096 exhaustive subsets, 300 seeded sparse strips and 200 sharp examples, covering 141,788 determined lines in total.
