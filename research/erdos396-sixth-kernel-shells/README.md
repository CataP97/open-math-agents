# Sixth binary-shell bounds at widths 26 through 29

Lean proves the following bounds for a solution of
$n.\mathrm{descFactorial}(w)\mid n.\mathrm{centralBinom}$.

| Width | Lower bound on the endpoint | Masks in the shared proof |
| ---: | ---: | ---: |
| 26 or 27 | $2^{29}=536{,}870{,}912$ | 621,616 |
| 28 or 29 | $2^{31}=2{,}147{,}483{,}648$ | 942,649 |

The binary valuation requires at least $w-\operatorname{popcount}(w)$
one bits, leaving at most six holes below the claimed endpoints.
For widths 26 and 28, Lean checks the witness at every mask leaf and
joins the prefix proofs. The adjacent widths contain the smaller
window and have the same binary demand.

A mask is ruled out by a binary digit deficit, an odd-prime digit
deficit, or membership in the checked list of exceptional endpoints.
The 50 and 185 exceptional endpoints for the two widths were verified
using large-prime valuation witnesses.
[Exceptional endpoint certificates](https://github.com/CataP97/open-math-agents/tree/a3e2c4970070ec586b7c8e835ff526dccefddf79/research/erdos396-large-row-window)

The byte lookup used for binary witnesses checks every one of its 256
entries in Lean. Every mask, odd-prime witness and final join is
verified by the kernel in the pinned environment.

From that Formal Conjectures checkout, rebuild with the verifier in
the signed fifth-shell package and its documented dependencies.

~~~sh
lake env python3 /path/to/erdos396-kernel-shells/verify.py --slack 6 --jobs 4
~~~

The manifest gives the generator and source digests and the recorded
axiom audits. The two aggregate conclusions are `shell6_width_26`
and `shell6_width_28`, with the adjacent-width corollaries in the same
generated modules.
[Signed generators and verifier](https://github.com/CataP97/open-math-agents/tree/2222719eeabb9f6e8758b4920ff4acb2bd474e99/research/erdos396-kernel-shells)
