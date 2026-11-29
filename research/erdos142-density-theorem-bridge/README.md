# The public density theorem and the little-o variant of Erdős #142

The public Lean library defines `QuantitativeDensityTheorem` as follows.
For fixed $k\ge3$ there are $C,c,\eta>0$ such that for $N\ge3$,

$$
r_k(N)\le CN\exp\left(-c(\log\log N)^{1+\eta}\right).
$$

The theorem `OAI.Erdos3.manuscriptQuantitativeDensityTheorem` is the first
projection of the conjunction proved in the published source. The
comparator for the release selects the reciprocal-sum projection.
[Proved conjunction and projections](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean#L24) · [Exact density predicate](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Model.lean#L29)

The adapter verifies these steps in Lean.

- `ExtremalIdentification.lean` shows that indexed positive-difference
  progressions give exactly the relevant finite-set predicate for
  $k\ge2$. The two extremal numbers are equal.
- `CofinalDensity.lean` takes $A=1+\eta$ and $D=c/2$. The factor $C$
  is absorbed for all sufficiently large $N$ because
  $\log C\le (c/2)(\log\log N)^A$ eventually. The result has the exact
  type of the registered cofinal hypothesis. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/b26aad664eb8bd183339ab788f83b0ea42964495/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H2.R3.lean)
- `LowerVariant.lean` compares lengths using monotonicity. If
  $t=\log\log N$, then $D t^A\ge2t$ eventually, and the ratio to
  $N/\log N$ is at most $\exp(-t)$. This gives the exact little-o
  variant for every $k>1$ from the public density theorem. [Registered statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/142.lean#L50)

## Verification

The local kernel check uses Lean 4.33.1 and the same Formal Conjectures
and Mathlib pins as the project. It builds the public model and basic
lemmas from their original source. Both final implications take
`QuantitativeDensityTheorem` as an explicit argument.

The published proof of that premise uses Lean 4.34.1. Its transitive
source imports contain 4,136 modules from the progression library.
This local verification covers the adapter and keeps the upstream
premise explicit. [Upstream toolchain](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/lean-toolchain)

From the pinned Formal Conjectures checkout, build the registered
reduction module
`OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3`
with its ancestors and run `lake env python3 /path/to/verify.py`.
The script fetches the two pinned public source files, verifies their
hashes, compiles the adapter, and checks the reported axioms.
