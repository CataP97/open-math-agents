# Source valuations in the fixed-five branch of Erdős 1052

The registered cutoff in [merged reduction #45541](https://github.com/lefttosolve2/open-math-agents/pull/45541)
asks for a uniform bound on a repeated prime (p) dividing (2^a+1),
where (aequiv2pmod4) and the branch has designated odd-exponent
source (5). The lemmas here give exact data for splitting the cutoff
according to whether (2^a+1) supplies one copy of (p) or more.

## Valuations and exact orders

For an odd prime (p), integers (qge2) and (e>0), if (pmid q^e+1), then
[
v_p(q^e+1)=v_p(q^{p-1}-1)+v_p(e).
]
Since (p
mid q^e-1), its left side equals (v_p(q^{2e}-1)).
Apply lifting the exponent to (q^{2e(p-1)}-1) first with exponent
(p-1) and then with exponent (2e). This proves the formula,
including the cases where (p) divides (e).
In particular, a source gives exactly one copy iff
(p^2
mid q^{p-1}-1) and (p
mid e).

Every source exponent is an odd multiple of the exact half-order
of (q) modulo (p). For the binary factor with (a=2u) and (u)
odd, this gives a divisor (dmid u) such that
(operatorname{ord}_p(2)=4d), (4dmid p-1), and (pmid 2^{2d}+1).
The two possibilities for a second binary copy are (pmid a)
or (p^2mid2^{p-1}-1). The pairs ((13,78)) and ((1093,182)),
written as ((p,a)), exhibit these two possibilities separately.

## Incoming odd sources

Write (e_q=v_q(n)) for a unitary perfect number (n).
Applying factorization to (prod_{qmid n}(1+q^{e_q})=2n) gives
[
e_p=sum_{substack{qmid n mathrm{prime}\pmid q^{e_q}+1}}
      igl(v_p(q^{p-1}-1)+v_p(e_q)igr)
]
for every odd prime (p). If (p) receives one copy from 2,
the remaining sum is exactly (e_p-1). When each odd source gives
one copy, its number of odd sources is the remaining exponent.

For (pequiv1pmod4), an odd source exponent requires (q)
to be a square modulo (p). If (pequiv5pmod8), an even
source exponent must be (2pmod4), and its base is a
quadratic nonresidue modulo (p). Quadratic reciprocity forces
(pequiv1) or (4pmod5) when (q=5) supplies an odd power.
In the fixed-five branch a different supplier (qequiv2pmod3)
has even exponent by the existing uniqueness assumption.

These local restrictions allow arbitrarily large (p).
Choose (pequiv53pmod{120}) prime and (a=(p-1)/2).
The supplementary law of quadratic reciprocity gives
(pmid2^a+1). Use a square root of (-1) modulo (p) and
Dirichlet's theorem to choose a prime (q>p) with
(qequiv2pmod3) and (pmid q^2+1). This realizes the
even-exponent source pattern with the exclusion of 5. The first
example is \(p=53, a=26, q=659\), with one copy from each source.
A uniform cutoff needs additional constraints from the global
unitary-perfect equation.

## Verification

Use Lean 4.33.1 with the
[pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
Place `reductions/Erdos1052.erdos_1052.R1.lean` from merged revision
`6c72a8751f7a552b1b21263a7b8fca7cc28100a4` at
`$parent_dir/OMAReductions/R_Erdos1052_erdos_1052_R1.lean`.
Set `proof_dir` to the absolute directory with these files and run
from the formal-conjectures checkout.

```sh
parent_module="$parent_dir/OMAReductions/R_Erdos1052_erdos_1052_R1"
lake env lean --root="$parent_dir" -o "$parent_module.olean" "$parent_module.lean" || exit 1
for module in SourceValuation SourceOrder SupplierBalance LocalFamilies; do
  lake env sh -c 'export LEAN_PATH="$1:$2:$LEAN_PATH"; lean -DwarningAsError=true --root="$1" -o "$1/$3.olean" "$1/$3.lean"' \
    sh "$proof_dir" "$parent_dir" "$module" || exit 1
done
python3 "$proof_dir/verify.py"
```

The independent checks cover 10,331 nonzero source valuations,
198 binary orders, 20 balance sums on five classical unitary perfect
examples, 30 local witnesses, and the two distinct square cases.
