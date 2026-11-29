# The prime 127 is forced in the 47 residual row

Let `R` be a finite set of primes at least 53 excluding
`7,17,23,31,47,67,83,331,661`. Suppose `p>20000` is prime with
`p=2 mod 3` and

```text
(2^p+1) ∏_{r∈R}(r+1) = 2^(p−15) · 34263 · ∏_{r∈R} r.
```

Lean proves that `127∈R` and that no member of `R` divides
`127+1`. This narrows the 47 row of the prior singleton reduction.
The uniform exponent bound for this row remains open.
[Prior reduction](https://github.com/lefttosolve2/open-math-agents/pull/81371)

The fixed numerator is `34263=3^6·47`. The binary seed and a
large prime divisor of the seed use two ternary units. The terminal
primes left over can use at most four. Each terminal that spends no
odd unit has a power-of-two successor. If 127 is absent, these
successors start at exponent thirteen, so they have a small geometric
reciprocal sum. An even-multiplier check gives tighter charges for
five small terminals. The two largest bonuses consume three and
two ternary units, so they cannot both occur. The sum of the allowed
charges is strictly below the required normalized reciprocal sum.

The proof reuses the transport and pure-tail lemmas from the
merged parent and credits the sibling proof of unique suppliers.
`ExactAudit.lean` contains the checked prior reduction and its
axiom query. The arithmetic replay checks the small terminal list,
the refined charges and the exact gap.

## Reproduce

Use the pinned Lean and Formal Conjectures environment and build the
required `OMAReductions` modules from the repository commit in
`verification.json`. Supply the directory containing that
`OMAReductions` source folder and the directory containing the
compiled `OMAReductions` folder.

```sh
python3 verify.py --fc /path/to/formal-conjectures \
  --modules-src /path/to/lean/package \
  --modules-olean /path/to/lean/build/lib/lean
```

The verifier checks all imported reduction source hashes and rebuilds
the six proof modules in a temporary directory.
