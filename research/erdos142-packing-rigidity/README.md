# Packing equality for arithmetic progression free sets

Let `r_k(N)` denote the largest size of a subset of `[1,N]` containing no
nontrivial arithmetic progression of length `k`. For `k ≥ 2`, disjoint
consecutive blocks of length `k` give `r_k(N) ≤ N − ⌊N/k⌋`.

At `N = k(k−1)`, equality holds exactly when `k` is prime. For odd `k ≥ 5`,
every equality example omits a single residue class modulo `k`. If the
interval contains `t ≥ k` full blocks and `k ≥ 3`, the bound
`r_k(tk) ≤ tk−t` is strict.

At `k=3`, the set `{1,2,5,6}` attains the bound on `[1,6]) and omits
`3,4`. These omissions have different residues modulo `3), providing an
exception to the assertion of Remark 2.4 in the paper cited below. In the
residue argument in its proof, a distance-one pair on either side of a
block boundary lies in two aligned blocks. The numerical prime case of
Theorem 2.3 remains valid.

## Proof structure

- When `t` aligned blocks omit exactly `t` points, each segment of `d`
  aligned blocks omits exactly `d` points. Every residue modulo `d`
  contains a progression of length `k` in such a segment. The omissions
  therefore occupy different residues modulo `d`.
- If `t ≥ k−1`, neighboring omissions have gap at most `k` by the
  consecutive-block bound. A gap between `2` and `k−1` would give a
  residue collision in a segment of that many blocks.
- If a divisor `d ≥ 2` of `k` is at most `t`, a gap of `k` would
  also give a residue collision. Three neighboring omissions cannot have
  both gaps equal to one. This proves the strict inequality for composite
  `k` at `t=k−1` and for `k ≥ 3` at `t ≥ k).
- If some gap is one, the row offsets are `k` up to the switch and
  `1` after it. For odd `k ≥ 5` and `t=k−1`, a progression with step
  `k−2` avoids this omission pattern. The start is `1`, `k+1`, or
  `2(k−1)`, depending on the position of the switch relative to
  `(k−1)/2`.

The prime lower bound and the extremal function agree with the existing
finite packing proof. The residue classification concerns these finite
intervals. The asymptotic formula in Erdős Problem 142 remains open.

## Reproduce

Use the Formal Conjectures, Mathlib and Lean pins in `verification.json`
with the library build available. Run the verifier.

```sh
python3 verify.py --fc /path/to/formal-conjectures
```

The verifier recompiles four Lean files, compares their reported axioms
against the manifest, and runs the integer replay. The replay independently
tests 191,047 choices of omissions and 10,403 explicit progressions for
the switch case.

The numerical prime/composite transition is due to Maran, Reddy, Sharma
and Tripathi, Theorem 2.3(i) of *A Class of Mixed Van der Waerden Numbers*.
See also Remark 2.4 on the shape of the singleton classes.
[Primary paper](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

The starting packing bound was previously formalized for this project.
[Earlier Lean proof](https://github.com/CataP97/open-math-agents/tree/e048fc9e4a4261bc9fb2ab0ffeef1afb0abb26d5/research/erdos142-finite-packing)
