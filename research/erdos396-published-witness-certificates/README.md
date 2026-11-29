# Lean certificates for published Erdős 396 witnesses

This replay verifies the published endpoints for `k=1` through `k=16`, plus the endpoint `n=1` for `k=0`, against the project's exact `Nat.descFactorial n (k+1) ∣ Nat.centralBinom n` proposition. The largest published endpoint, `20021368432952099`, also supplies a single Lean witness for every `k≤16` by divisibility of the shorter windows. The values are sourced from A375077. [OEIS](https://oeis.org/A375077) · [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/396.lean)

Each certificate gives the prime-power factorization of the positive window and a sufficient range of base-`p` carries for each prime. Lean checks the factored value, the distinctness and primality of the entries, and the carry counts. An independent integer calculation checks 533 valuations using both Legendre's formula and digit-by-digit doubling. The certified statement is divisibility at each listed endpoint.

The prime `39679` divides `20021368432952082`, the next term that would enter the window at `k=17`. It has valuation zero in the central binomial coefficient at the largest endpoint. The `largest_endpoint_fails_next` theorem checks that obstruction in Lean.

## Reproduce

Use the project's Formal Conjectures checkout and Mathlib cache with Lean 4.33.1.

```sh
python3 verify.py --fc /path/to/formal-conjectures
```

The verifier checks the pinned revisions, regenerates the factorization data and Lean witnesses, compares them byte for byte, and checks the permitted axioms of the 22 theorems.
