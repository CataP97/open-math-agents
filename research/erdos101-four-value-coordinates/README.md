# Four-point lines with at most four values per coordinate

Let (Ssubseteqmathbb R^d) be a finite set of (n) points. Suppose each
coordinate assumes at most four values on (S). The lists of values may
vary across coordinates. If (L) is the number of distinct affine lines
containing four points of (S), then
[
2Lle nlfloorsqrt n
floor .
]

Every affine line has at most four marks, since projection along any
coordinate on which its direction is nonzero is injective. The estimate
also holds for the broader combinatorial model with four allowed values at
each coordinate and the local patterns below. The general Erdős problem
remains open. [Registered Erdős 101 statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/101.lean)

## Binary encoding

Replace the coordinate values by their ranks (0,1,2,3). On a line, order
the four points by an affine parameter. Every coordinate then contributes
a constant word, the word (0123), or its reverse (3210). Encode each
rank by a pair of bits according to
[
0mapsto(0,0),quad 1mapsto(0,1),quad
2mapsto(1,1),quad 3mapsto(1,0).
]
The ordered points become
[
(a,b),quad(a,c),quad(d,c),quad(d,b),
qquad a+d=b+cquad	ext{in }(mathbb F_2)^d.
]
Here (a
e d). The bit word (b) is coordinatewise at most (c) and
strictly smaller at some active coordinate, so its Hamming weight is
smaller. Reversing a line swaps (a,d) and retains (b,c). All four
encoded points determine the ordered word, and every line contributes
two such words.

## Counting oriented rectangles

Put (k=lfloorsqrt n
floor). A row is light if it contains at most
(k) encoded points. There are at most (k) heavy rows, since every heavy
row contains at least (k+1) points and (n<(k+1)^2).

If the first row (a) is light, encode the rectangle by the ordered pair
(((a,b),(a,c))). If only the other row (d) is light, use
(((d,c),(d,b))). The order of the second-bit weights distinguishes the
two cases, and (a+d=b+c) recovers the missing row. These rectangles
number at most (k) times the number of points in light rows.

If both rows are heavy, encode an oriented rectangle by (((a,b),d)).
The diagonal relation recovers (c), and the heavy row count is at most
(k). These rectangles number at most (k) times the number of points
in heavy rows. Adding and using both orientations proves the bound.

For the full equally spaced grid ({0,1,2,3}^d), all (6^d-4^d)
nonconstant oriented words give lines, so (L=(6^d-4^d)/2). The exponent
of that family is (log_4 6).

## Verification

Lean proves the rectangle count, the coordinate encoding, the affine
rank reduction, and the bound for a finite collection of distinct affine
lines presented as sets. The final theorem is
`Erdos101FourAlphabet.four_alphabet_affine_lines`. It counts supports
from actual line parameters and uses two-point uniqueness to ensure
distinct lines give distinct supports.

Run with the pinned Formal Conjectures checkout and its cached dependencies.

```sh
python3 verify.py --fc /absolute/path/to/formal-conjectures
```

The independent integer verifier checks arithmetic and nonuniform
alphabets, full grids, and random subsets in dimensions one through four.
It computes actual line keys independently of the rank encoding, then
checks the two orientations and the bound. The replay result records the
configuration counts and the axioms reported for each Lean theorem.
