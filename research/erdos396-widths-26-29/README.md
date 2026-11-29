# Fourth binary-shell bounds at widths 26–29

Partial result for [Erdős #396](https://www.erdosproblems.com/396). Here a width `w` solution means `n.descFactorial w ∣ n.centralBinom`. Lean proves the following lower bounds on its endpoint.

| Width | Required lower bound for `n` | Masks checked per width | Largest witness prime |
| --- | ---: | ---: | ---: |
| 26 or 27 | `2^27 = 134,217,728` | 20,854 | 2,557 |
| 28 or 29 | `2^29 = 536,870,912` | 27,841 | 2,617 |

The binary valuation gives `popcount(n) ≥ w−popcount(w)`. Below the stated endpoint bounds this leaves at most four missing bits. Each tested mask has a selected prime at which the falling factorial has greater valuation than the central binomial coefficient. The intervals at widths 27 and 29 contain those at widths 26 and 28, respectively. These paired widths also have equal binary demand.

The shared Lean module proves the prefix join and the passage from the checked masks to each width bound. There are 12 prefix checks for width 26 and 17 for width 28. The previous arithmetic scan already identified the fourth-shell obstruction at these widths. This package supplies the complete kernel certificates and checks the source generation byte for byte. [Fourth-shell scan](https://github.com/CataP97/open-math-agents/tree/edaaf7b05bca80e8f43d4b66b6872d68956b3897/research/erdos396-fourth-binary-shell), [widths 24–25](https://github.com/CataP97/open-math-agents/tree/645f65bde6add3e00cb52d58e1939badb24a627d/research/erdos396-width-twenty-four)

The separate exact-integer scan reaches the sixth shell. It excludes all 621,616 binary candidates below `2^29` at width 26 and all 942,649 below `2^31` at width 28. For the 50 and 185 endpoints that passed the small-prime test, it factors every row of the window and finds a prime `p` with `p²>2n` and `r=n mod p < w < p/2`. The row `n−r` requires a factor of `p`. The central binomial coefficient has valuation zero since doubling the last digit makes no carry and higher powers exceed `2n`. The numerical bounds transfer to widths 27 and 29 by window inclusion.

## Reproduction

Use Lean 4.33.1, Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. With those imports built, run from the Formal Conjectures root

```sh
lake env python3 /path/to/erdos396-widths-26-29/verify.py
```

The earlier signed package directories default to siblings of this package. The options `--prior`, `--first`, `--third` and `--fourth` accept alternate locations. The verifier checks the exact imported hashes, reconstructs all chosen valuations independently, and rebuilds each Lean proof and its dependencies in a fresh directory.

To reproduce the numerical extension, run

```sh
python3 /path/to/erdos396-widths-26-29/binary-shell-probe.py --slack 6
```

Use `--slack 5` for the preceding shell. The recorded output gives a witness prime for each endpoint that needed a prime above 4,093. Run `audit-probe.py` to enumerate the masks independently using combinations and check all recorded valuations.
