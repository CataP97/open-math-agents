# Successor obstructions for the repeated primes 17 and 257

This treats the two cases of [merged reduction #43821](https://github.com/lefttosolve2/open-math-agents/pull/43821)
in which the unique repeated odd prime (z) is 17 or 257.
Write (a=v_2(n)) and (e=v_z(n)). The problem premises give
(5mid n), (3
mid1+z^e), and either (z=17, aequiv4mod8)
or (z=257, aequiv8mod16).

## Conditions proved in Lean

| Repeated prime | Divisibility of (e) | Additional excluded dyadic valuations of (e) |
| ---: | ---: | --- |
| 17 | (256mid e) | (12,13) |
| 257 | (1024mid e) | (11,12,14,15,16,18) |

The binary exponent also satisfies (3
mid a) in both cases.
If (3mid a), the first case forces (241mid2^a+1)
because (241mid2^{12}+1) and (a/12) is odd.
Then (241+1=2cdot11^2) would give a second repeated prime.
The second case instead forces (97mid2^a+1) from the
odd multiple of 24, and (97+1=2cdot7^2) gives the contradiction.

More generally, the following values of (d) in each row
forbid (aequiv dpmod{2d}).

| Repeated prime | Forbidden binary half-periods (d) |
| ---: | --- |
| 17 | 12, 20, 44, 52, 68, 124, 196, 236, 244, 316, 332, 412, 436, 452 |
| 257 | 24, 88, 136, 152, 200, 232, 248, 344, 424, 520, 712, 776, 808, 824, 856, 904, 920 |

There are 21 values in this binary table beyond the merged
parent and the draft table from @MechaNuggan in desk note #250295.
Of the exact core exclusions, the same comparison gives one
new half-period for (z=17), namely 4096, and six for (z=257),
namely 64, 128, 4096, 32768, 65536 and 262144.

The proof uses the unitary product equation. A prime power
dividing (s^d+1) contributes to the source at (s) whenever
its exponent is an odd multiple of (d).
For each simple odd source (q) this gives the exact successor
(q+1); either a new prime square in one successor or a common
odd simple target in two successors contradicts uniqueness of
the repeated prime. The known simple prime 5 already supplies 3.
The core exponent is even by its (3
mid1+z^e) condition.
The low dyadic certificates then double its required divisor
up to the two bounds in the first table.

These conditions give separate sharper cutoff problems for
17 and 257. The uniform upper bound on (a) remains open.

## Verification

Use Lean 4.33.1 and the
[pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
Place the
[merged R1 source](https://github.com/lefttosolve2/open-math-agents/blob/cd02117ddb4a4018c4781b066c77ebb8e6884cc5/reductions/Erdos1052.erdos_1052.R1.lean)
at `$parent_dir/OMAReductions/R_Erdos1052_erdos_1052_R1.lean`.
Set `proof_dir` to the absolute path of this directory and run
the following commands from the formal-conjectures checkout.

```sh
parent_module="$parent_dir/OMAReductions/R_Erdos1052_erdos_1052_R1"
lake env lean --root="$parent_dir" -o "$parent_module.olean" "$parent_module.lean" || exit 1
for module in SimpleSupply Certificates Arithmetic; do
  lake env sh -c 'export LEAN_PATH="$1:$2:$LEAN_PATH"; lean -DwarningAsError=true --root="$1" -o "$1/$3.olean" "$1/$3.lean"' \
    sh "$proof_dir" "$parent_dir" "$module" || exit 1
done
python3 "$proof_dir/verify.py"
```

The data can be regenerated with
`python3 search.py --bound 100000000 --output core-scan-final.json`,
`python3 search.py --binary --bound 2500000 --output binary-scan.json`,
and `python3 generate.py`. The independent verifier checks
the primality and paths as well as 1,856 modular values across
odd multiples of the stated half-periods.
