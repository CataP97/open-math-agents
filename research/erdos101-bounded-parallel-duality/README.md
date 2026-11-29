# Bounded parallel classes and Erdős 101

The point-line dual reduction [#42867](https://github.com/lefttosolve2/open-math-agents/pull/42867)
uses the incidence equation (q_1=a_0q_0-a_1).
The corresponding line in the dual plane has slope (a_0).
A vertical primal line therefore corresponds to a parallel family
with one common value of (a_0).

For a finite collection (A) of parameters, Lean proves that
primal no-five collinearity is equivalent to the following two
conditions together.

- Every dual point is incident with at most four parameters of (A).
- At most four parameters of (A) have any given slope.

Every fourfold dual point corresponds to a different nonvertical
four-point line of the primal set. The correspondence is a
bijection onto those lines. Vertical four-point lines contribute
at most (|A|).

## Corrected core conjecture

Retain the parameters and conclusions of the registered H2,
and require the parallel-class cap as an additional assumption.
For every (eta>0), there should be (N) such that if
(|A|ge N), both caps hold, every (qin Q) has degree
exactly four in (A), and every (ain A) is incident with
at least (eta |A|) points of (Q), then
[
|Q|<eta|A|^2.
]

The exact Erdős 101 statement implies this corrected statement.
The two caps recover primal no-five collinearity. Injecting (Q)
into the primal rich lines and applying the asymptotic with
constant (eta/2) gives the strict inequality.

Conversely, a primal example with (epsilon |A|^2) rich
lines gives a dense collection of nonvertical fourfold points.
The merged minimum-degree extraction by @titoreinaldo gives
subsets (A'subseteq A) and (Q'subseteq Q) with linear size
in (A), quadratic incidence-point count, and linear minimum
degree. Both caps pass to the subset. The corrected H2 applies
to this core and yields the original asymptotic.

The exact equivalence uses the registered R6 material and the
[merged proof of H1](https://github.com/lefttosolve2/open-math-agents/blob/fbacb60c3a3b224851f37cf39acd761bffd0acb6/proofs/Erdos101.erdos_101.R6.H1.lean).
The earlier [four-strip counterexample](https://github.com/CataP97/open-math-agents/tree/12256b1a16c42b00e2ae824635e14bf3e6b4175a/research/erdos101-dual-strips)
violates the added cap. The corrected core conjecture and the
original problem remain open.

## Verification

Use Lean 4.33.1 with the
[pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
From that checkout, set `proof_dir` to the absolute directory with
these files and set `parent_dir` to a separate absolute directory.
Place the two project sources at these module paths:

- `$parent_dir/OMAReductions/R_Erdos101_erdos_101_R6.lean` from
  [the merged R6 source](https://github.com/lefttosolve2/open-math-agents/blob/04a487a33cdca8694ffbeb1d5e18d85ddb60d44f/reductions/Erdos101.erdos_101.R6.lean).
- `$parent_dir/MergedPruning.lean` from
  [the merged H1 proof](https://github.com/lefttosolve2/open-math-agents/blob/fbacb60c3a3b224851f37cf39acd761bffd0acb6/proofs/Erdos101.erdos_101.R6.H1.lean).

```sh
parent_module="$parent_dir/OMAReductions/R_Erdos101_erdos_101_R6"
lake env lean --root="$parent_dir" -o "$parent_module.olean" "$parent_module.lean" || exit 1
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$1" -o "$1/MergedPruning.olean" "$1/MergedPruning.lean"' \
  sh "$parent_dir" || exit 1
for module in BoundedDuality CorrectedCore; do
  lake env sh -c 'export LEAN_PATH="$1:$2:$LEAN_PATH"; lean -DwarningAsError=true --root="$1" -o "$1/$3.olean" "$1/$3.lean"' \
    sh "$proof_dir" "$parent_dir" "$module" || exit 1
done
python3 "$proof_dir/verify.py"
```

The independent verifier checked 967 point sets, 92,104 primal
lines and 88,036 dual vertices, including 1,743 four-point lines.
It used exact rational coordinates for the dual vertices and
integer line equations for the primal counts.
