# The fourth binary shell of Erdős #396

For a width $w$, let $m=v_2(w!)=w-s_2(w)$. A possible endpoint $n$
must have at least $m$ set bits. If $2^{m+3}\le n<2^{m+4}$, its
highest bit is fixed. Clearing at most four of the remaining
$m+3$ bits produces every candidate.

The exact integer replay excludes all 8,480,452 candidates at widths
19 through 64. The binary test excludes 2,105,598. Odd primes through
257 exclude 6,352,506, with 6,184,523 excluded by prime 3 alone.
Primes above 257 and at most 4,093 exclude another 17,180. The 5,168
remaining endpoints have explicit large-prime factors and exact
primality certificates. The largest obstruction prime is
147,573,882,195,162,431,471.

The small-prime sieve tracks carries in doubling and borrows in
subtracting $w$. Each reported obstruction is also checked with
independent Legendre floor sums. The larger prime certificates are
checked with both Legendre floor sums and digit sums. Combined with
the earlier certified shells, the new finite bound is
$n\ge2^{v_2(w!)+4}$ throughout widths 19 through 64.

## Lean

`MaskSlack.lean` gives the soundness theorem for any nonnegative mask
slack and transfers a bound between increasing widths when their
binary demands agree. The three numerical modules check every mask
below the new bound at widths 19, 20 and 22. At widths 20 and 22
the evaluator reads one proposed prime per mask and checks it. The
soundness theorem transfers that evaluation to the same generic
mask bound. The resulting Lean
bounds are $n\ge2^{20}$ for width 19, $n\ge2^{22}$ for widths 20 and
21, and $n\ge2^{23}$ for widths 22 and 23. The remaining widths in
the stated range use the exact integer certificates.

## Reproduction

Run `python3 fourth_replay.py` with a C++17 compiler that supports
128-bit unsigned integers, such as Clang or GCC. It verifies the
prime certificates, rebuilds the sieve, checks every small-prime
obstruction by both arithmetic methods and verifies the representative
widths using an independent Python mask enumeration. From the
pinned Formal Conjectures checkout with its Mathlib cache, run
`lake env python3 /path/to/verify.py` to also rebuild the Lean
modules and audit their axioms.
[Previous verified shell](https://github.com/CataP97/open-math-agents/tree/e51031eb2c4c117859fbbad4b1b7934c00845b2d/research/erdos396-third-binary-shell)
