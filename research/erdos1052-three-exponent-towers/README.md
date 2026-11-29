# Prime factors forced by the exponent of three in Erdős problem 1052

The branch of [merged reduction #44851](https://github.com/lefttosolve2/open-math-agents/pull/44851)
under consideration has \(v_3(n)=2u\), where \(u\) is odd and none of
\(3,5,7,11,13,17,19\) divides \(u\). The factor supplied by the
prime three in the unitary divisor product is \(9^u+1\).

## A new prime at every prime-power level

For each prime \(\ell\mid u\) and each \(1\le j\le v_\ell(u)\),
there exists a prime \(p_{\ell,j}\) dividing \(9^u+1\) such that
\[
\operatorname{ord}_{p_{\ell,j}}(3)=4\ell^j .
\]
This gives distinct odd primes for distinct pairs \((\ell,j)\).
The theorem in Lean is elementary and uses no general primitive
divisor theorem.

Set \(x=9^{\ell^{j-1}}\). The odd exponent \(\ell\) gives
\(x+1\mid x^\ell+1\), and the quotient is greater than one.
Both numbers are two modulo four, so their quotient is odd.
Frobenius modulo \(\ell\) gives \(x^\ell+1\equiv10\pmod\ell\).
Here \(\ell\ge23\), so a prime of the quotient differs from
\(\ell\). Lifting the exponent shows that this prime is absent
from \(x+1\). Its order at 3 consequently contains the entire
power \(\ell^j\) and has exact two-part four. Since \(u/\ell^j\)
is odd, the prime divides \(9^u+1\). The source at three also
supplies the prime five.

The Lean count places these forced primes and five in the odd support
of \(n\) via the exact unitary product identity. Three belongs to the
support as a separate prime. Each odd prime in the support contributes
at least one binary valuation unit. In particular
\(1+\sum_{\ell\mid u}v_\ell(u)\le v_2(n)\).

On paper, Bang–Zsigmondy gives a prime of order \(4d\) for every
\(d\mid u\). Indeed \(3^{4d}-1\) is in no exceptional case, and
a primitive factor must divide \(3^{2d}+1\). This gives at least
\(\tau(u)\) distinct odd factors of \(9^u+1\).
[Zsigmondy](https://doi.org/10.1007/BF01692444)

## The small-prime consequences

Lean checks that every odd prime factor other than five is at
least 149. Its order at 3 has the form \(4d\) with \(1<d\mid u\).
A prime divisor \(\ell\) of \(d\) is at least 23 and \(4\ell\mid p-1\).
If \(p<149\), this would force \(p=4\ell+1\) with
\(\ell\in\{23,29,31\}\). The corresponding integers 93, 117 and
125 are composite. The local value 149 is attained at \(u=37\).

The source at three supplies exactly one copy of five. If five is
repeated in \(n\), a source other than three and five must supply a
further copy. This source must be odd when \(v_2(n)\) is different
from two modulo four. The listed 25 congruence vetoes on \(2u\)
already follow from the stated restrictions on \(u\).

These conditions constrain the support and the exact factorization
of the successor at three. The uniform upper bound on \(v_2(n)\)
in the registered step remains open.

## Verification

Use Lean 4.33.1 with the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
Prepare the project's `OMAReductions.R_Erdos1052_erdos_1052_R1` module.
Place the pinned
[ExponentReduction.lean](https://github.com/CataP97/open-math-agents/blob/6c712586216d083dbf9c2e883a5d46079516ed8d/research/erdos1052-mersenne-sources/ExponentReduction.lean)
and
[SourceBudgets.lean](https://github.com/CataP97/open-math-agents/blob/d1d59d3bc1a1620ac81e8577cc47b1c41aa4fd5f/research/erdos1052-sink-budgets/SourceBudgets.lean)
alongside the four files here and set `proof_dir` to that directory.

```sh
for module in ExponentReduction SourceBudgets \
    TowerPrime TowerCounting SupportThreshold UnitaryTransfer; do
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit 1
done
```

The new modules passed with warnings treated as errors. Their
axiom checks use only `propext`, `Classical.choice`, and
`Quot.sound`. The independent script `verify.py` checks
48,334 exponent/prime comparisons and ten explicit prime-power
witnesses.
