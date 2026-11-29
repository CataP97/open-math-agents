# The fourth binary shell at widths 24 and 25

Partial result for [Erdős #396](https://www.erdosproblems.com/396). For either `w = 24` or `w = 25`, Lean proves

```text
n.descFactorial w ∣ n.centralBinom → 2^26 ≤ n.
```

The lower bound is 67,108,864. The theorem excludes endpoints below that bound. It does not assert that the bound is attained or resolve the existence question.

The binary valuation gives `popcount(n) ≥ w − popcount(w) = 22`. Below `2^26`, this leaves exactly 17,902 masks with at most four zero bits. The certificate picks an obstructing prime for every mask at width 24. Width 25 includes the whole width-24 window. Both widths have the same binary demand.

Two masks need a prime above 4,093. At `n = 64,683,519` use `p = 21,561,173` and the row at offset 0. At `n = 66,053,119` use `p = 180,473` and the row at offset 1. Both rows demand one factor of their designated prime while the central binomial coefficient has valuation zero. Four Lucas certificates check the two primes and their supporting primes.

The earlier fourth-shell arithmetic search found these two obstructions. This package checks the full set of masks in Lean by splitting the certificate into 15 parts according to the high bits. `Width24Bound.lean` combines the parts using the same checked recursion that covers every possible binary mask.

## Reproduction

Use Lean 4.33.1 with the project's Formal Conjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The verifier checks the hashes of the eight imported files from the earlier signed packages. [First shell](https://github.com/CataP97/open-math-agents/tree/e59e838cb5d61bf0d490b78202a2b71ff9d886b1/research/erdos396-binary-shell-bounds), [third shell](https://github.com/CataP97/open-math-agents/tree/e51031eb2c4c117859fbbad4b1b7934c00845b2d/research/erdos396-third-binary-shell), [fourth shell](https://github.com/CataP97/open-math-agents/tree/edaaf7b05bca80e8f43d4b66b6872d68956b3897/research/erdos396-fourth-binary-shell)

From the Formal Conjectures root with Mathlib built, run

```sh
lake env python3 /path/to/erdos396-width-twenty-four/verify.py
```

The three bases default to sibling directories. Use `--first`, `--third` and `--fourth` to supply other paths. The verifier regenerates all certificate sources byte for byte, checks the selected primes again with an independent valuation replay, builds the imports and proof modules in a fresh directory, and audits the axioms.
