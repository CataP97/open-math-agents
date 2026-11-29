# Four excluded depths in the thin 7933 branch of Erdős 1052

Let (S) denote the repeated odd prime divisors of the putative unitary
perfect number (n). Write (k=v_2(v_{65537}(n))). The registered
squarefree-window case requires every repeated prime divisor of
(65537^{2^k}+1) to be congruent to 1 modulo (2^{k+16}).
[Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/56769)

When (k) is 4, 7, 8 or 9, the certificates give a prime
(pmid 65537^{2^k}+1) outside that congruence class, together with a
forbidden small prime (qmid p+1).

| (k) | (p) | (q) |
| ---: | ---: | ---: |
| 4 | 4,365,089 | 17 |
| 7 | 14,379,237,889 | 83 |
| 8 | 2,478,250,459,649 | 163 |
| 9 | 70,657 | 103 |

The unitary divisor product forces (pmid n). The window condition
forces its exponent to equal one. Applying the product identity again
gives (qmid n), contrary to the allowed small supports. The original
hypotheses already exclude depths below 4 and depths 5 and 6, leaving
(kge 10). The residual question in the proposed reduction is a
uniform bound on (v_2(n)) in this high-depth case.

The exact Lean files use the definitions from cole-dexter's registered
reduction. The Lucas certificate for 14,379,237,889 also appears in
proxical's reduction. [Earlier Lucas certificate](https://github.com/lefttosolve2/open-math-agents/pull/51039)

## Further restrictions

The later-depth file excludes 11, 12 and 15. Each has a certified
low-window prime congruent to 2 modulo 3. Such a prime would be
simple and would supply a second factor of 3 alongside the
simple 5 component, contradicting the simple exponent of 3.

At depth 10, the simple component at 341,114,881 contributes
exactly one factor of 170,557,441. The latter prime has even
positive exponent, since an odd exponent would force 11 into
the support. The order computation for 2 excludes supply from
the binary component when (v_2(n)\equiv16\pmod{32}). A second
odd component must therefore supply 170,557,441. Lean checks
all these consequences in `Followup.lean`, which can be rebuilt
with `lake env lean Followup.lean` from the pinned library with
the registered ancestor modules available.

## Verification

The two files keep their project-relative paths under `reductions` and
`proofs`. The manifest records the source digests, the pinned owner
checkout and both project checker verdicts. In a checkout against the
base in the manifest, run `tools/check.sh` on the reduction and then on
the H1 proof. The arithmetic file records the independent modular
checks and the factorizations used for the Lucas certificates.
