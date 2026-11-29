# Using the same digits across scales in Erdős #396

The earlier interval bound minimizes each prime-power contribution separately. This can underestimate the deficit because the minimizing residues need to come from the same endpoint. A base-`p` digit table handles that dependence.

After reading the first `j` digits of an endpoint `n` from the least significant end, keep four bits:

- Whether `n mod p^j < w mod p^j`.
- Whether `2(n mod p^j) ≥ p^j`.
- Whether `n mod p^j < lo mod p^j`.
- Whether `hi mod p^j < n mod p^j`.

For each new digit `d`, the comparisons use that digit first and break ties with the previous comparison. The doubling carry becomes `[2d + oldCarry ≥ p]`. The contribution at the new power is `floor(w/p^(j+1)) + widthBorrow − doublingCarry`, using the updated bits. The terminal table admits the states with both interval comparison bits false. Minimizing over the digit choices gives the minimum deficit among the represented endpoints in the interval.

Lean proves the transitions and that the computed value is a lower bound for every endpoint in the interval. A positive value certifies failure of the descending-window divisibility, with prime and power bounds included in the theorem. The two concrete examples below also have endpoint witnesses attaining the stated value.

| Width | Prime | Interval | Old lower bound | Verified minimum | Sixth-shell masks in the branch |
| --- | ---: | --- | ---: | ---: | ---: |
| 26 | 3 | [536799359, 536800255] | 0 | 1 | 176 |
| 28 | 7 | [2144796559, 2144796671] | 0 | 1 | 64 |

The numerical replay compares the digit minima with direct floor sums on 48,000 intervals. Across the 1,564,265 sixth-shell masks, the number of branch or individual certificates drops from 503,582 to 494,093. Reusing the established fourth-shell bounds also skips 48,695 masks in two whole branches. With both improvements, the count is 481,047, including 265,819 individual endpoints. The general interval theorem and the two concrete branches are checked in Lean. The complete sixth-shell count remains an exact-integer computation. [Previous interval proof](https://github.com/CataP97/open-math-agents/tree/8e4f80f70ac92d16e9e70708bc2cbea29c4fe7d2/research/erdos396-prefix-interval-sieve) [Fourth-shell bounds](https://github.com/CataP97/open-math-agents/tree/2ff6f31875453dff31a68d93484c9dc885edf7c8/research/erdos396-widths-26-29)

## Reproduction

Use Lean 4.33.1, Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, Python 3 and a C++20 compiler. Starting at the Formal Conjectures root with the imports built, run the verifier.

```sh
lake env python3 /path/to/erdos396-digit-interval-minimum/verify.py \
  --first /path/to/erdos396-binary-shell-bounds \
  --interval /path/to/erdos396-prefix-interval-sieve \
  --prior /path/to/erdos396-width-twenty-four/verify.py
```

The verifier regenerates the explicit suffix tables, reproduces the independent probe, hashes the imported sources and rebuilds all Lean modules in a fresh temporary directory. [First-shell imports](https://github.com/CataP97/open-math-agents/tree/e59e838cb5d61bf0d490b78202a2b71ff9d886b1/research/erdos396-binary-shell-bounds) [Verifier helper](https://github.com/CataP97/open-math-agents/tree/645f65bde6add3e00cb52d58e1939badb24a627d/research/erdos396-width-twenty-four)
