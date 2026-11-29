# Explicit asymptotics for Erdős #643(i)

For fixed positive rank $t$, the forcing threshold has the following asymptotics.

| Rank | Asymptotic threshold |
| --- | --- |
| $t=1$ | $n$ |
| $t=2$ | $n^{3/2}/2$ |
| $t\ge3$ | $\binom{n}{t-1}$ |

At rank one, the forcing threshold is exactly $n+1$. At rank two,
a family of pairs is a simple graph. Two distinct disjoint pairs
of edges with the same union give a four-cycle. The two opposite
edge pairs of any four-cycle give the forbidden configuration in
the reverse direction. The edge-count correspondence gives the exact
identity $\operatorname{forcingThreshold}(n,2)=\operatorname{ex}(n,C_4)+1$.
An independent enumeration checked both predicates on 33,868 labelled
graphs through six vertices.

Lean verifies the unconditional theorem `parts_i_explicit`. The rank-two
asymptotic uses the formal proof of Erdős #765 by Aristotle and Jeremy Tan,
with the prime number theorem dependency supplied by the pinned proof
library. The rank-three and higher-rank cases are combined by the
merged reduction of part (ii). [Four-cycle formalization](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos765.lean#L21) · [Part (ii) reduction](https://github.com/lefttosolve2/open-math-agents/pull/3939) · [Rank-three proof](https://github.com/lefttosolve2/open-math-agents/pull/6881) · [Higher-rank proof](https://github.com/lefttosolve2/open-math-agents/pull/40530)

`ValueSubmission.lean` gives the explicit function and proves the
exact formal-conjectures statement under the equality with its
designated answer placeholder. The local project axiom audit
checks the solution with only that placeholder skipped.

## Exact thresholds for small vertex sets

For $n<2t$, two $t$-edges cannot be disjoint, so all
$\binom{n}{t}$ edges can be kept. At $n=2t$ with $t>0$,
every disjoint pair consists of complementary edges. A family can
take one edge from every pair and both edges from at most one pair.
To attain that bound, take all edges through a fixed vertex and
the complement of one such edge. This gives

$$
\operatorname{forcingThreshold}(n,t)=
  \begin{cases}
    \binom{n}{t}+1,& n<2t,\\
    \frac12\binom{2t}{t}+2,& n=2t>0.
  \end{cases}
$$

`Boundary.lean` verifies both formulas. An independent enumeration
tested 1,082,510 candidate families on up to six vertices.

## Verification

From the formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1,
set `proof_dir` to the absolute path to this directory and run

```sh
lake build 'FormalConjectures.ErdosProblems.«643»'
lake env python3 "$proof_dir/verify.py"
lake env lean "$proof_dir/Boundary.lean"
```

The script obtains the pinned source dependencies into a temporary
directory, compiles them with the same Mathlib checkout, and checks
the axioms of the combined theorem. The rank-two and higher-rank
proofs are used through their public declarations. The two merged
part (ii) proof sources use the same declaration name, so the script
gives them distinct local names before importing them together.
Lean reports only `propext`, `Classical.choice`, and `Quot.sound`.
