# Erdős #643(i) through the two small ranks

At rank one, the forcing threshold is exactly $n+1$. At rank two,
a family of pairs is a simple graph. Two distinct disjoint pairs
of edges with the same union give a four-cycle. The two opposite
edge pairs of any four-cycle give the forbidden configuration in
the reverse direction. The edge-count correspondence gives the exact
identity $operatorname{forcingThreshold}(n,2)=operatorname{ex}(n,C_4)+1$.
An independent enumeration checked both predicates on 33,868 labelled
graphs through six vertices.

The explicit asymptotic expression is $n$ at rank one, $n^{3/2}/2$
at rank two, and $inom n{t-1}$ at rank $tge3$. Lean checks
`parts_i_from_cycle_and_high_ranks` with the established four-cycle
asymptotic and the statement of part (ii) as hypotheses. The graph
asymptotic has a separate formalization that uses its own prime
number theorem library. Part (ii) is assembled from merged reductions
on Left to Solve. A single kernel check importing both complete
developments remains to be done. [Four-cycle formalization](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos765.lean#L24) · [Part (ii) reduction](https://github.com/lefttosolve2/open-math-agents/pull/3939) · [Rank-three proof](https://github.com/lefttosolve2/open-math-agents/pull/6881)

From the formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, set `proof_dir` to
this directory and run

```sh
lake build 'FormalConjectures.ErdosProblems.«643»'
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/RankTwo.olean" "$1/RankTwo.lean"' sh "$proof_dir"
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" "$1/Answer.lean"' sh "$proof_dir"
```
