# Erdős 1052 odd indices and the exponent-seven case

Under the hypotheses of the registered odd-index step, the exponent-seven case forces the binary index `a = v₂(n)` to avoid divisibility by **9, 11, 13, 21 and 23**. The final Lean statement is `SepticNine.septic_odd_divisor_exclusions`. The uniform bound for the remaining odd indices is open. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/2aeec003bcc3d4355c9a2e1c8fd7578b2222aae7/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.lean)

The stripped balance requires the product of `(p+1)/p` to be at least `36/19` for `a ≥ 9`. If `9 | a`, the seed contributes `3³ · 19`. The support must contain 5, supplied by 19, and the seed is the unique supplier of 19. This leaves at most two factors of 3 for the support. Explicit minimum suppliers along the paths starting at 7, 11, 31 and 127 give the upper bound `536870912/284502295`, about 1.88705.

For indices divisible by 11 or 13, the seed supplies 683 or 2731. Removing 683 and any 2731 reduces the support's ternary budget to two. The removed prime 683 was the unique supplier of 19, so the two-unit bound applies to the retained support. Restoring both abundance factors gives the upper bound `77309411328/40893461455`, about 1.89051, still below `36/19`.

An index divisible by 21 or 23 forces both 43 and 5419, which require 5, 11 and 17 in the support. In either case the seed and forced primes together require six factors of 3. The stripped balance provides five.

## Reproduce

The replay uses Lean 4.33.1 and the project's pinned Formal Conjectures and Mathlib revisions. Pass the two project checkouts with the Mathlib cache already available.

```sh
python3 verify.py --project /path/to/open-math-agents --fc /path/to/formal-conjectures
```

The verifier checks the project revisions, fetches the immutable source of the forest lemmas, verifies its SHA-256, compiles the registered dependencies and checks the axioms of nine named theorems. The independent arithmetic replay checks 20 small supplier candidates, 72 compatible anchor membership cases and both six-unit costs. Pass `--forest-source` to use a local copy of the pinned PR file. [Forest lemmas at the checked PR head](https://github.com/lefttosolve2/open-math-agents/blob/9eddc3861ee91327e626757fae7f6d72a03b8765/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R2.lean)
