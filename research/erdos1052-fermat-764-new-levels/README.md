# Thirteen symbolic Fermat-level obstructions in Erdős 1052

This extends the [exponent-764 branch of #40280](https://github.com/lefttosolve2/open-math-agents/pull/40280).
Write (a=v_2(n)=2^t u) with (u) odd and (tge13).
The branch assumes that 3 is the only odd prime repeated in (n).
For the 13 periods below, the Fermat number (F_t=2^{2^t}+1)
must be composite whenever the period divides (t).
Eight periods use (v_3(n)equiv4pmod8), which includes 764.
Five periods follow from an internal collision and need no residue
condition on the exponent at 3.

## Certificate mechanism

If (F_t) were prime, it would divide (2^a+1) and occur simply in
(n). It would then supply the odd prime factors of
[
F_t+1=2left(2^{2^t-1}+1ight).
]
For a fixed period (k), the congruences (2^kequiv1pmod d) and
(2^dequiv-1pmod r), with (d) odd, force (r) to divide this
successor whenever (kmid t). Every simple prime (q) in (n)
must in turn supply each odd prime factor of (q+1).
If two distinct simple primes supply the same odd prime (p
e3),
the unitary product equation would force (p^2mid n).
That contradicts the branch assumption.

When (v_3(n)equiv4pmod8), the factor (3^{v_3(n)}+1) supplies
(41), since (3^4+1=82). The successor of (41) supplies 7.
The eight fixed-seed certificates find a second source for 7.
The five internal certificates find two sources for 5 within a
single Fermat successor tree.

| Period (k) | Odd divisor (d) | First prime (r) | Colliding sources | Target |
| ---: | ---: | ---: | --- | ---: |
| 34 | 131073 | 262147 | 41 and 83 | 7 |
| 47 | 4513 | 153443 | 41 and 13 | 7 |
| 74 | 669 | 247531 | 41 and 181 | 7 |
| 82 | 83 | 1163 | 41 and 97 | 7 |
| 86 | 1293 | 43963 | 29 and 379 | 5 |
| 106 | 107 | 643 | 41 and 643 | 7 |
| 111 | 1561 | 502643 | 41 and 41887 | 7 |
| 123 | 93569 | 187139 | 187139 and 3119 | 5 |
| 131 | 263 | 1579 | 1579 and 79 | 5 |
| 146 | 1317 | 13171 | 89 and 19 | 5 |
| 158 | 8061 | 64489 | 64489 and 6449 | 5 |
| 166 | 499 | 163673 | 41 and 163673 | 7 |
| 178 | 537 | 13963 | 41 and 97 | 7 |

The earlier [PR #49287](https://github.com/lefttosolve2/open-math-agents/pull/49287)
reports the periods (4,5,6,7,9,11,23,29).
Each period in this table lies outside their divisibility classes.
The union with the old classes gains about 3.056 percentage
points in natural density of integer levels. The uniform upper
bound on (a) in the registered hypothesis remains open.

## Verification

Use Lean 4.33.1 with the
[pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
Place the [merged product-formula source](https://github.com/lefttosolve2/open-math-agents/blob/2dc572d4529d3dbd078c24e20bbd7c38304933e3/reductions/Erdos1052.erdos_1052.R1.lean)
at `$parent_dir/OMAReductions/R_Erdos1052_erdos_1052_R1.lean`.
Set `proof_dir` to the absolute path of this directory and run
from the formal-conjectures checkout.

```sh
parent_module="$parent_dir/OMAReductions/R_Erdos1052_erdos_1052_R1"
lake env lean --root="$parent_dir" -o "$parent_module.olean" "$parent_module.lean" || exit 1
for module in FermatSuccessors CertifiedPeriods RegisteredBranch; do
  lake env sh -c 'export LEAN_PATH="$1:$2:$LEAN_PATH"; lean -DwarningAsError=true --root="$1" -o "$1/$3.olean" "$1/$3.lean"' \
    sh "$proof_dir" "$parent_dir" "$module" || exit 1
done
python3 "$proof_dir/verify.py"
```

To regenerate the certificate list, use
`python3 search.py --output candidates.json` and then
`python3 generate.py`. The independent verifier checks
primality and every edge in the table's source paths,
plus 832 modular checks on multiples of the periods.
