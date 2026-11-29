# The exactly-one branch of the exponent-five residual balance

This proof establishes the full first hypothesis of the four-way split
in PR #81546, with uniform bound zero. The hypothesis assumes that
exactly one of 37 and 43 divides the number. All other assumptions
are kept verbatim in `PreparedH1.lean`. [Four-way split](https://github.com/lefttosolve2/open-math-agents/pull/81546)

AlfredMelson supplied the original frontier proof. It excluded both
cases through a common search, and its hosted check reached the
30-minute limit. The present file specializes the search to the
known absent prime in each branch and starts from the large binary
root assumption already present in the first hypothesis. It retains
22 of the 167 computational certificates along the 37 branch and
all 11 of the separate 43 branch certificates. Independent replay
visits 28,206 states in these certificates. [Original proof and hosted run](https://github.com/lefttosolve2/open-math-agents/pull/69280)

Lean checked the full formula of H1 in a local pinned environment in
311 seconds. The only reported axioms were `propext`,
`Classical.choice`, and `Quot.sound`. The project checker also
accepted the exact file `PreparedH1Exact.lean` with the pinned
parent reduction imported as a library module. The parent pull
request passed its hosted check and is awaiting merge.

## Reproduce

Build the pinned merged base reduction `R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1`
for the pinned Formal Conjectures toolkit. Put the directory containing
its compiled `OMAReductions` folder on Lean's module path and invoke
`lake env lean` on `PreparedH1.lean`. Run the independent replay with

```sh
python3 replay_frontier.py PreparedH1.lean
```

The immutable source and build pins are listed in
`verification.json`.
