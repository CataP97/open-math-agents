# Four-point lines with at most four values per coordinate

Let $S$ be a finite set of $n$ points in $\mathbb R^d$. Each
coordinate assumes at most four real values, with its own list of
values. If $L$ counts the distinct affine lines containing four points
of $S$, then
$$
n+2L\le n^{108/73}.
$$
This is a bound for the four-value model. The registered Erdős 101
problem allows arbitrary planar point sets.
[Problem statement](https://www.erdosproblems.com/101)

## Proof in Lean

@gdyan2022 proved the entropy inequality with coefficient $73/27$
by covering the collision graph with two stars and, separately, two
four-cycles. The proof at a single coordinate concerns the four
constant patterns and the increasing and decreasing patterns.
[Entropy argument](https://github.com/gdyan2022/open-math-agents/blob/96e9660cdd38ba5370cbe1e11ce0b25b7bfa848d/research/erdos101-four-letter-entropy/README.md)

`EntropyLoss.lean` proves those star and square estimates.
`SixRowBound.lean` assembles the local entropy inequality, using a
binary entropy chord evaluated at $1/3$. `EntropyToForm.lean`
passes from the local entropy inequality to a multilinear inequality
for nonnegative real weights.

`TensorBound.lean` proves that a finite multilinear inequality
with constant one persists on every finite coordinate product.
`WordCount.lean` applies this fact to indicator functions and
counts each all-constant word and both orientations of every affine
line. It uses the rank and orientation arguments from the earlier
four-value result. The final theorem is
`Erdos101FourAlphabet.four_alphabet_108_over_73`.
[Earlier four-value bound](https://github.com/CataP97/open-math-agents/tree/c4bec234ae466d1078e308b6aa6dafcbe1610183/research/erdos101-four-value-coordinates)

## A direct lower construction

`BlockConstruction.lean` realizes $2^{4m}-1$ distinct four-point
lines with at most $4\cdot2^{3m}$ points in $\{0,1,2,3\}^{4m}$.
The coordinates come in four blocks. In block $j$, allow the constant
pattern $jjjj$ and the increasing pattern $0123$. Each output
position is fixed in its own block and has two choices elsewhere.
Every nonempty mask of increasing patterns gives an actual affine
line, and its active coordinates determine the mask. A stronger
lower exponent follows from the separate multinomial construction.
[Multinomial construction](https://github.com/gdyan2022/open-math-agents/blob/96e9660cdd38ba5370cbe1e11ce0b25b7bfa848d/research/erdos101-four-letter-entropy/Capacity.md)

## Replay

Run the following with the pinned Formal Conjectures clone and cached
dependencies. The verifier checks source hashes, the Lean theorem
axioms and a separate integer enumeration. The latter checks
$(n+A)^{73}\le n^{108}$, where $A$ counts the nonconstant
admissible arrays, and verifies the lower construction through
dimension twelve.

```sh
python3 verify.py --fc /absolute/path/to/formal-conjectures
```
