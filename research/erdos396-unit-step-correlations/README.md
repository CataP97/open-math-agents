# Centered correlations for Erdős problem 396

Write \(B(n)=\binom{2n}{n}\) and \(G=\{m\ge1:m\mid B(m)\}\).
For every \(F\subseteq\{0,\ldots,w-1\}\) and \(n\ge w\), compare
\(\prod_{i\in F}(n-i)\mid B(n)\) with \(n-i\in G\) for all \(i\in F\).
The symmetric difference below \(N\) has size \(O_w(N^{1-\eta_w})\)
for some \(\eta_w>0\). A single exceptional set works for all \(F\)
in the width and for restrictions to any subset of \([0,N)\).

## Prime-by-prime comparison

A prime \(p>2w\) divides at most one term, say \(n-i=pq\). Since adding
\(i\) changes only the lowest base-\(p\) digit and \(2i<p\), the valuations
of \(B(pq+i)\) and \(B(pq)\) are equal. This gives the exact equivalence
for the same \(p\), including every demanded power. For the remaining
primes it suffices that the full window and each translated single
point pass their valuation tests. The sum of their exceptional counts
bounds all disagreements.

This comparison formalizes Lemma 1 of Blake Stone's paper and
adds a power-saving estimate. The positive density known for \(G\)
alone is the one-point theorem of Ford and Konyagin.
[Stone, Lemma 1](https://github.com/blakestone-x/math/blob/2ee94791811549c64d219ac15e047a046bdfe179/Erdos-396-windows/windows.pdf)
[Ford and Konyagin, Theorem 1](https://www.ford126.web.illinois.edu/wwwpapers/binomial.pdf)

## A power saving for each fixed prime

Give each base-\(p\) digit weight 1 if it equals \(p-1\) and weight 2
otherwise. Over the complete interval \([0,p^b)\) the total product
weight is \((2p-1)^b\). Every top digit forces a carry when adding \(n\)
to itself. Consequently
\[
2^{b-k}\#\{n<p^b:v_p(B(n))<k\}\ \le\ (2p-1)^b
\qquad (0\le k\le b).
\]

If the window of width \(w\) demands more than \(wa\) copies of \(p\),
some offset \(i<w\) has \(p^a\mid n-i\). With \(w\le p^a\) this selects
at most \(w\) residue classes modulo \(p^a\). Set \(M=(2p-1)(w+1)\) and
\(N_*=p^{Ma}\). Bernoulli's inequality gives
\(2(2p-1)^{2p-1}\le(2p)^{2p-1}\).
Taking \(k=wa\) therefore bounds the low-supply contribution by
\(N_*/2^a\), and the residue classes cost at most \(wN_*/2^a\).
Lean checks the combined inequality
\[
2^a\#\{w\le n<N_*:v_p(B(n))<v_p(n^{\underline w})\}
\ \le\ (w+1)N_*.
\]
For arbitrary sufficiently large \(N\), take \(a=\lceil\log_p(N)/M\rceil\).
Then \(N_*\le p^M N\) and \(2^{-a}\le N^{-\log_p(2)/M}\).
The minimum of these exponents over the finite list of small primes
and the two demand widths \(1,w\) gives the stated power saving.
The finite inequalities and the density-zero comparison are
kernel-checked. The real-exponent conversion above is a paper argument.

## Exact width-18 consequence

Lean proves that the exact second hypothesis of reduction #41708
holds if and only if the endpoints of 18 consecutive members of \(G\)
have positive upper density. This uses the earlier checked equivalence
between the moving-cutoff radical test and positive upper density of the
full windows. The outstanding lower bound is for the unit-step correlation
of length 18. [Merged reduction #41708](https://github.com/lefttosolve2/open-math-agents/pull/41708)

## Verification

Use Lean 4.33.1 with formal-conjectures at
[9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
Prepare the project's reduction module
`OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3` from #41708.
Put the following dependencies in the proof directory alongside the five
Lean files here.

- [PrimePowerBlocks.lean](https://github.com/CataP97/open-math-agents/blob/f95fdc7649f7a062df4c5625164adb2c33eb0da7/research/erdos396-prime-power-blocks/PrimePowerBlocks.lean)
  under the module filename `Erdos396PrimePowerBlocks.lean`.
- [ModeratePrimeTails.lean](https://github.com/CataP97/open-math-agents/blob/304d2d1843d035047ed1653acc7d03357db7e940/research/erdos396-moderate-prime-tails/ModeratePrimeTails.lean).
- [Erdos396CompatibilityDensity.lean](https://github.com/CataP97/open-math-agents/blob/304d2d1843d035047ed1653acc7d03357db7e940/research/erdos396-moderate-prime-tails/Erdos396CompatibilityDensity.lean).

From the pinned checkout, with `proof_dir` set to that absolute directory:

```sh
for module in Erdos396PrimePowerBlocks ModeratePrimeTails Erdos396CompatibilityDensity \
    PrimeTransfer PatternDensity MovingCutoff WeightedSupply PowerExceptions; do
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit 1
done
```

The new modules passed with warnings treated as errors. The declarations
listed by their axiom checks use only `propext`, `Classical.choice` and
`Quot.sound`. Running `python3 verify.py` checks 10,300 pattern comparisons
with explicit binomial coefficients, 79,386 large-prime supply comparisons
using Legendre's formula, 22,247 digit weights and 583,333 window counts.
