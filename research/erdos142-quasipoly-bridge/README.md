# Quantitative bridge to the cofinal Erdős 142 hypothesis

Theorem 1.1 of the September 23, 2026 preprint states that for every fixed $k\ge3$ there are positive constants $C,c,\varepsilon$ such that for $N\ge2$,

$$r_k(N)\le CN\exp\bigl(-c(\log N)^\varepsilon\bigr).$$

The paper's interval is $\{1,\ldots,N\}$, the interval used by the Lean definition of $r_k(N)$. [Preprint, Theorem 1.1](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf) · [Pinned Lean definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean#L218)

## Conversion of the bound

Set $t=\log\log N$. For every fixed $A>0$ and $D>0$, the ratio $\exp(\varepsilon t)/t^A$ tends to infinity. For large $t$ it is at least $(D+\max(0,\log C))/c$, and $t^A\ge1$. It follows that

$$\log C+D t^A\le c\exp(\varepsilon t)=c(\log N)^\varepsilon.$$

After exponentiating and multiplying by $N$, the preprint bound yields

$$r_k(N)\le N\exp\bigl(-D(\log\log N)^A\bigr)$$

for all sufficiently large $N$. This holds for each $k\ge3$ and every fixed choice of $A>0$ and $D>0$. The registered cofinal step follows with $k=\max(K,5)$, $A=2$ and $D=1$. [Registered hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/b26aad664eb8bd183339ab788f83b0ea42964495/reductions/Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H2.R3.lean)

## Formal scope

`QuantitativeInput` records Theorem 1.1 as an explicit premise. The Lean declarations prove the analytic comparison, the statement for each fixed length, and its implication to the exact registered `H2`. The selected public Lean theorem accompanying the preprint certifies its reciprocal-sum consequence. A formal proof of the quantitative input would complete this route to `H2`. [Public formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/159.md)

Build the registered parent reduction in the pinned formal-conjectures environment. Then compile `DecayComparison` followed by `RegisteredBridge` with the source directory on `LEAN_PATH`. The verification manifest records the toolchain, source pins and allowed axioms.
