# Uniform interval certificates for Erdős #396

For a prime power `q=p^j`, write `r=n mod q`. The contribution to the descending-window valuation minus the central-binomial valuation is

```text
floor(w/q) + [r < w mod q] − [q ≤ 2r].
```

Lean proves this expression is nonincreasing in `r`. On an interval `[lo,hi]` of endpoints, the largest possible remainder modulo `q` is `hi mod q` if the quotient is constant and `q−1` otherwise. Summing the contributions at these upper remainders gives a uniform lower bound on the deficit for the whole interval.

At `p=2`, removing set bits from `n` decreases every remainder modulo a power of two. Thus a binary valuation obstruction at one endpoint excludes its entire family of submasks that can accommodate the window. The Lean proofs include the fast equivalent test `2*popcount(n) < w+popcount(n−w)`.

A branch with `b` low bits and at most `s` more removals has maximal total removal `2^b−2^(b−s)`. The package proves this bound, proves how to join the two child certificates, and reduces a lower bound on the original endpoint to a certified root. The uniform interval theorem works for any prime and the binary theorem applies to branches whose low bits are all initially set.

## Sixth-shell examples

| Width | Prime | Endpoint | Allowed low bits | Further removals | Endpoints certified by one interval |
| --- | ---: | ---: | ---: | ---: | ---: |
| 26 | 3 | 536,838,143 | 12 | 5 | 1,586 |
| 28 | 3 | 1,610,481,663 | 17 | 4 | 3,214 |

The two examples have proved lower deficits of one. The numerical probe uses the two pruning rules in the whole sixth-shell search. Across 1,564,265 masks, grouping reduces the count to 503,582 branch or individual certificates. This includes 277,346 individually checked endpoints. The Lean package verifies the two example branches and the general criteria. The complete sixth-shell exclusion is available by exact-integer scan, and the 235 large-prime cases have separate Lean proofs. [Sixth-shell integer scan](https://github.com/CataP97/open-math-agents/tree/2ff6f31875453dff31a68d93484c9dc885edf7c8/research/erdos396-widths-26-29), [large-prime proofs](https://github.com/CataP97/open-math-agents/tree/a3e2c4970070ec586b7c8e835ff526dccefddf79/research/erdos396-large-row-window)

## Reproduction

Use Lean 4.33.1 with the pinned Formal Conjectures and Mathlib libraries. Starting in the Formal Conjectures root, run

```sh
lake env python3 /path/to/erdos396-prefix-interval-sieve/verify.py --first /path/to/erdos396-binary-shell-bounds
```

The verifier checks the basis hashes, rebuilds every Lean module, replays the basic residue and interval calculations independently, and regenerates the recorded compression counts. It uses the earlier verifier helper from the sibling width-24 package, with an alternate location available through `--prior`. [Signed Legendre basis](https://github.com/CataP97/open-math-agents/tree/e59e838cb5d61bf0d490b78202a2b71ff9d886b1/research/erdos396-binary-shell-bounds)
