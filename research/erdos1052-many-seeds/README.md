# Several seed primes from one unitary component

Let `n` be unitary perfect. Let `S` be its odd prime divisors occurring
with exponent at least two, and assume that its prime divisors congruent
to 2 modulo 3 have even exponents. In the component at a prime `q`,
write `v_q(n) = c k` with `k` odd and `q^c ≡ 1 mod 3`. Let `U`
be a set of odd prime divisors of `q^c + 1` congruent to 2 modulo 3.
Lean proves

\[
 |U|+\sum_{p\in U} v_p(k)+\mathbf 1_{q\in S}\le |S|.
\]

Each stage of a seed prime `p` contributes a prime congruent to 2
modulo 3 that divides the current odd power sum and no earlier one.
All such primes are in `S` by component closure and the even-exponent
hypothesis. For distinct seed primes the stage exponents are coprime.
If a prime divides two corresponding odd power sums, the order of
`-q^c` modulo that prime divides both exponents and is one. That prime
already divides `q^c + 1`, so the new primes are disjoint. The component
prime itself is outside every successor factor.

The same bound counts the increase in the supplied valuations. For
each `p ∈ U`, LTE gives
`v_p(1 + q^(c k)) = v_p(1 + q^c) + v_p(k)`.
For example, the repeated component at 13 with exponent `2k` starts
with `13² + 1 = 2 · 5 · 17`. Its supplied valuations at 5 and 17,
plus one for 13 itself, are at most `|S|`. If `|S| ≤ 3`, neither
5 nor 17 divides `k` in this case. This is a conditional support
constraint for Erdős #1052.

The proof reuses the primitive-stage construction in
[PR #46397](https://github.com/lefttosolve2/open-math-agents/pull/46397).
The earlier
[even-component count](https://github.com/CataP97/open-math-agents/tree/d127a3f21c852076e7cede0ed067cb6cb4f3c973/research/erdos1052-fermat-kernel)
uses disjoint stages in the simultaneous Fermat setting. The current
count applies to an arbitrary prime component and keeps track of
whether that component itself lies in `S`.

Lean 4.33.1 checks `component_many_seed_support`,
`component_seed_valuation_budget`, and
`supplier_thirteen_valuation_budget` with only `propext`,
`Classical.choice`, and `Quot.sound`. Verification used the exact
signed [#46397 source](https://github.com/CataP97/open-math-agents/blob/7362c58217461058d2f4831dbf55b25dcf997df5/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R1.H3.R1.lean)
compiled as `AnySeedAmplification.lean`, followed by
`ManySeedSupport.lean` and `SeedValuationBudget.lean`, with the
source directories on `LEAN_PATH` in the formal-conjectures
environment at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
Independent arithmetic checked 208 coprime-stage gcds and 1,000
valuations for the example component.
