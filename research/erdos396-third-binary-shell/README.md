# The third binary shell of Erdős #396

For width $w$, put $m=w-s_2(w)=v_2(w!)$. Every possible endpoint $n$ for
the divisibility has at least $m$ ones in its binary expansion. In the
interval $[2^{m+2},2^{m+3})$ its highest bit is set. Starting from
$2^{m+3}-1$, we therefore clear at most three positions among the lower
$m+2$ bits. This lists all candidates in the interval.

The integer replay excludes all 649,156 candidates for widths 19 through
64. At prime two it excludes 131,643 endpoints. Odd primes at most 257
exclude another 516,119, and primes through 4,093 exclude another 1,119.
The 275 remaining endpoints have explicit prime-factor certificates.
The largest obstruction prime is 73,784,724,340,405,698,559.
The replay checks both the digit inequalities and the independent
Legendre floor sums, including the endpoints excluded at two.

Combining these intervals with the previous two shell replays gives
$n\ge2^{m+3}$ for every width from 19 through 64. This is a finite
exclusion and the endpoint ranges above it remain open.
[First and second shells](https://github.com/CataP97/open-math-agents/tree/e59e838cb5d61bf0d490b78202a2b71ff9d886b1/research/erdos396-binary-shell-bounds)

## Lean

`ExactShell.lean` verifies the smaller mask list when the highest
bit is fixed. It gives a cardinality bound
$\sum_{j\le t}\binom{m+t-1}{j}$ for every shell with slack $t$.
`FastDigitSieve.lean` verifies a digit sum evaluated by primitive
recursion on the number of digits. It transfers the numerical conditions
to the previously proved divisibility obstructions.
`MaskChecks.lean` verifies a recursive traversal of the masks. At each
bit it checks the possibilities of keeping the bit or clearing it when
the remaining budget allows that choice. The procedure uses no endpoint
deduplication. `MaskedWidths.lean` checks the entire interval below
$2^{19}$ at width 19 and below $2^{21}$ at widths 20 and 21.
Width 21 inherits the width-20 result because the binary demands agree
and the shorter descending product divides the longer one.

The signed basis is included in the sibling
`erdos396-binary-shell-bounds` directory. Run `python3 third_replay.py`
for an independent integer replay. From the pinned Formal Conjectures
checkout with its Mathlib cache, run
`lake env python3 /path/to/verify.py` to rebuild the necessary Lean
modules, audit their axioms, and replay the arithmetic.
