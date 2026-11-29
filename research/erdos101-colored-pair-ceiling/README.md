# The colored-pair density bound in Erdős 101

Write `n` for the size of the point set, `t` for the size of the marked triple family and `n₀,n₁,n₂` for its three color-class sizes. The registered step gives three distinct colors on each marked line, and its line injection ensures a pair of distinct points can belong to at most one of those lines. Each marked line has four points. One pair lies within a color and five pairs lie between colors. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/091e259f4199d6bd129ce153ba80464500b70368/reductions/Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.lean)

The Lean proof therefore gives `10t + n₀² + n₁² + n₂² ≤ n²`. Since the three sizes sum to `n`, it also gives

```text
30t + (n₀−n₁)² + (n₁−n₂)² + (n₂−n₀)² ≤ 2n².
```

Thus `t ≤ n²/15`, and when `t ≥ (1/15−ε)n²` the sum of the three squared differences is at most `30εn²`. Exact saturation requires `15 | n`. The theorem `registered_from_small_density` proves the registered H2 from its restriction to `0 < μ ≤ 1/15`. The gain-incidence estimate in that remaining range is open.

## Sharpness for colored blocks

On `Fin 3 × Fin 5`, the block indexed by `(i,j)` contains `(i,j),(i,j+1),(i+1,j+2),(i+2,j+2)`. Indices in each coordinate use their indicated modulus. This gives 15 pair-disjoint blocks on 15 points. Over a finite field of odd characteristic and order `q`, replace the four entries by copies labelled `u,v,u+v,u+2v`. Any two coordinates determine the two field parameters, so the lifted family still shares at most one point per pair of blocks. Lean verifies the resulting equality for `15q` vertices and `15q²` blocks.

## The Desargues obstruction for this design

Suppose the 15 base labels represented distinct real points, each block was collinear, and five collinear points were forbidden. Two distinct blocks would determine distinct lines, since their union has at least seven points. The triangles with ordered vertices `[(1,2),(1,1),(2,0)]` and `[(2,2),(0,4),(1,3)]` are noncollinear. In each triangle, the block through its first two vertices contains four points and omits its third vertex.

The three lines joining corresponding vertices pass through `(0,0)` in connector blocks `(0,0),(0,4),(1,3)`. The side intersections are as follows.

| Corresponding sides | First block | Second block | Intersection |
| --- | --- | --- | --- |
| First and second vertices | `(1,1)` | `(2,2)` | `(2,3)` |
| First and third vertices | `(2,0)` | `(2,1)` | `(2,1)` |
| Second and third vertices | `(2,4)` | `(1,2)` | `(2,4)` |

Desargues' theorem makes these three intersections collinear. The block indexed by `(2,3)` already contains `(2,3),(2,4),(0,0),(1,0)`. Its line would therefore also contain the fifth point `(2,1)). Every field enlargement contains this base pattern on its zero copies. The Lean theorem `desargues_data` checks the finite memberships and distinctness used by this written projective argument. [Desargues' theorem in the real projective plane](https://math.osu.edu/sites/math.osu.edu/files/DesarguesTheorem.pdf)

## Reproduce

```sh
python3 verify.py --project /path/to/open-math-agents --fc /path/to/formal-conjectures
```

The script checks the registered source digest, compiles against the pinned Lean 4.33.1 dependencies, and audits the axioms of eleven theorems. The integer replay checks the base design, four finite-field sizes and their restrictions to unequal class sizes.
