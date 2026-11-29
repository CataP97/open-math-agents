# Squarefree cyclotomic layers of the binary seed

This research accompanies
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3`.
Write the binary exponent as `a = 4m` with `m` odd and write
`F = 16^m + 1`. The branch assumes that every repeated odd prime of
the unitary perfect number `n` that divides `F` is at most `B`. It also
has a unique odd-exponent prime congruent to 2 modulo 3, of exponent
at least 5.

For any squarefree divisor `d` of `m` with largest prime factor above
`B`, the layer `Phi_(2d)(16)` gives a prime `p` satisfying

- `p > B`, `p = 17 mod 32`, and `ord_p(16) = 2d`.
- `16d | p - 1`, so `p >= 16d + 1`.
- `p` is a simple prime of `n`, congruent to 1 modulo 12, with no odd
  incoming supply. It belongs to the exact filtered product in H3.
- The odd part `(p+1)/2` has a prime divisor `r` congruent to a
  residue other than 1 modulo 16. This `r` divides `n` and lies
  outside `F`.

Distinct indices give distinct primes by the order formula. For any
finite set `D` of these indices, the target product is at least
`prod_{d in D} (16d+1)`. The exact valuation identity also gives

    |D| <= sum_{r odd, r | n, r not | F, r != 1 mod 16} v_r(n).

This counts separate incoming contributions even when two selected
primes share the same destination. Taking all qualifying indices yields

    2^omega(m) - 2^omega_{<=B}(m)
      <= sum_{r odd, r | n, r not | F, r != 1 mod 16} v_r(n),

where `omega_{<=B}` counts distinct prime factors at most `B`.

The residue comes from the cyclotomic expansion identity when adjoining
an index prime. At 16 modulo 32 the expanded argument is zero, and the
value at zero is 1. The previous residue 17 is its own inverse. Prime
divisors of the seed are 1 modulo 16. An imprimitive layer prime comes
from stripping that prime from the index. The order of the resulting
layer would be too large for its field if the stripped prime were
smaller than the largest index prime. Stripping the largest prime
violates the repeat threshold by lifting the exponent.

The remaining difficulty is to extract a uniform bound on `a`, or
establish the registered upper bound `C * 2^(a/2)`. The valuation sum
above can grow under the bounds currently available.

## Verification

Lean 4.33.1 and the repository-pinned Formal Conjectures and Mathlib
revisions were used with warnings treated as errors. The imported
project module is the registered root reduction `OMAReductions.R_Erdos1052_erdos_1052_R1`.
The two earlier research modules `SquarefreeExponent` and
`OrderLayers` come from the signed [squarefree successor work](https://github.com/CataP97/open-math-agents/tree/692bc774c41f12e3863d85ad917b1137aae391ac/research/erdos1052-squarefree-successor-orders).
Build those two in that order with their output directory on
`LEAN_PATH`. Then build `LayerResidues`, `PrimitiveLayers`, `SeedSupport`,
`LargeIndices`, and `LayerCapacity`, adding this directory to
`LEAN_PATH`. The manifest records source hashes and the kernel axiom
reports.

Run `python3 replay.py` for an independent integer and modular replay.
It evaluates the layer residues through index 401 and tests selected
primitive primes through 250,000, including pairs of indices in a common
exponent. The replay uses modular examples with no assumption that the
numbers are unitary perfect.
