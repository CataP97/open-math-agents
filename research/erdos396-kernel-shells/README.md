# Fifth binary-shell bounds at widths 26 through 29

For a solution of $n.\mathrm{descFactorial}(w)\mid n.\mathrm{centralBinom}$,
Lean proves the following endpoint bounds.

| Window width | Lower bound on the endpoint | Masks in the shared proof |
| ---: | ---: | ---: |
| 26 or 27 | $2^{28}=268{,}435{,}456$ | 122,438 |
| 28 or 29 | $2^{30}=1{,}073{,}741{,}824$ | 174,437 |

The binary valuation requires at least $w-\operatorname{popcount}(w)$
one bits. Below each endpoint bound this leaves at most five missing
bits. The proof checks the complete mask tree at widths 26 and 28.
The width-27 and width-29 bounds follow because the larger window
contains the smaller one and the binary demand is unchanged.
[Earlier fourth-shell bounds and numerical scan](https://github.com/CataP97/open-math-agents/tree/2ff6f31875453dff31a68d93484c9dc885edf7c8/research/erdos396-widths-26-29)

A proposed witness at every leaf is evaluated in the Lean kernel.
It supplies a binary digit deficit, an odd-prime digit deficit, or
membership in the certified list of exceptional endpoints. The two
widths use 10 and 13 exceptional endpoints respectively. They are
subsets of the already checked sixth-shell large-prime lists.
[Large-prime obstruction certificates](https://github.com/CataP97/open-math-agents/tree/a3e2c4970070ec586b7c8e835ff526dccefddf79/research/erdos396-large-row-window)

The prime lists for the ordinary witnesses are certified using the
primes up to 63 and exact gcd computations with $63!$. A composite
integer at most 4,093 has a prime divisor at most 63, so the gcd test
supplies a kernel-checked primality certificate for each larger entry.

The C++ search only proposes witnesses. The Python generator
independently checks the Legendre quotients and packs the witnesses
into small prefix tapes. Lean reads the tapes in its own recursive
mask order, checks every entry and joins the prefix proofs. The bounds
cover the fifth shell.

## Reproduction

Use the pinned Formal Conjectures and Mathlib checkouts from the
manifest, with the signed dependencies available in sibling
directories. From Formal Conjectures, run

~~~sh
lake env python3 /path/to/erdos396-kernel-shells/verify.py --slack 5 --jobs 4
~~~

The verifier can rebuild the whole basis, regenerate all proof modules
and check their axioms. The manifest contains a source digest for every
generated Lean module. The recorded run reused the completed rebuild
of the pinned basis and compiled both residual aggregates and every
new module against it. The two aggregate conclusions are
`shell5_width_26` and `shell5_width_28`, with adjacent-width
corollaries in the same modules.
