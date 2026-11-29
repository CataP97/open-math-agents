# A subquadratic bound with bounded coordinate alphabets

For each $B$, Lean proves that there are constants $K_B>0$ and
$1<\alpha_B<2$ with the following property. Let $S$ be a finite set
in $\mathbb R^d$ with at most $B$ values in each coordinate. Then
every finite family $T$ of distinct affine lines containing at
least four points of $S$ satisfies
\[
|T|\le K_B |S|^{\alpha_B}.
\]
The coordinate alphabets may differ. The constants are independent
of $d$ and of the real values in the alphabets. The general planar
problem allows unbounded coordinate alphabets and remains open.
[Erdős Problem 101](https://www.erdosproblems.com/101)

## Proof

For fixed distinct parameters, two entries of an affine row
determine all four. Gibbs's inequality shows that equality in the
sum of the pair-entropy bounds would make every pair independent.
In a support with at least two rows, three pair projections cannot
all fill their Cartesian products. One of the row entries lies
strictly between the two endpoint parameters. The row with lowest
values at both endpoints has the least interior value, which then
cannot be paired with a larger endpoint value.

Near a point mass with off-atom mass $u$, each other row differs
in at least three positions. The marginal entropies therefore
sum to at least $3u\log(1/u)$. The row entropy is at most
$u(\log(1/u)+|R|)$ for row relation $R$. Compactness gives a
strict gap away from the point masses. Finitely many labelled
relations yield one entropy coefficient $r_B>2$ for each $B$.

Finite entropy duality and tensorization bound the number of
tuples with fixed parameters. To handle changing parameters,
split by the first coordinate. A crossing tuple meets four
distinct fibers, whose first-coordinate values fix its
parameters. The product of the fiber-size bounds is absorbed
by the decrease in the sum of the within-fiber powers. Induction
takes $\alpha_B=4/r_B$. The least varying coordinate orients each
tuple, and two of its points recover the line.

The entropy duality, norm identity and line recovery build on
the previous four-value package. The numerical exponent for
that specific model is a separate question.
[Earlier Lean package](https://github.com/CataP97/open-math-agents/tree/98eed640a8dd136e568e0fda21d8c9eaa3ccf42b/research/erdos101-four-alphabet-entropy-bound)
[Four-letter exponent research by gdyan2022](https://github.com/gdyan2022/open-math-agents/tree/acfe43677f3677fd92071e1ad0d7e8eb5528db0a/research/erdos101-four-letter-entropy)

## Verification

The final theorem is
`Erdos101FiniteAlphabet.bounded_alphabet_affine_lines`.
The manifest pins the source hashes and the library revisions.
The independent replay tests 222,473 supports, 311,624 candidate
quadruples and 66,666 candidate tuples across different fibers.

```sh
python3 verify.py --fc /path/to/formal-conjectures
```
