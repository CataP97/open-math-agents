# Thinning by translated intersections for Erdős 142

Let $A\subseteq[1,N]$ and $S\subseteq[1,M]$ be finite nonempty
sets of integers. Put $B_t=A\cap(S+t)$ for integer shifts
$1-M\le t\le N-1$. Each pair in $A\times S$ gives exactly one
point in one intersection, so $\sum_t|B_t|=|A||S|$.

Write $T_d(X)$ for the number of starts of three-term
progressions of positive step $d$ in $X$, and let
$Q_m(X)=\sum_{1\le d\le N,\ m\mid d}T_d(X)$. For each $d$,
the starts in $B_t$ are the intersection of the starts in
$A$ with the translated starts in $S$. The same pair count
therefore gives the exact identity

\[
\sum_t Q_m(B_t)=\sum_{1\le d\le N,\ m\mid d} T_d(A)T_d(S).
\]

Let $D$ count the shifts with $B_t\ne\varnothing$. Jensen's
inequality for the cube gives
$\sum_t|B_t|^3\ge (|A||S|)^3/D^2$. Comparing the sums of
the numerator and denominator gives a nonempty intersection
$B$ satisfying

\[
\frac{|B|+Q_m(B)}{|B|^3}\le
\frac{D^2}{(|A||S|)^3}
\left(|A||S|+\sum_{1\le d\le N,\ m\mid d}T_d(A)T_d(S)\right).
\]

The assigned step uses the ratio on the left multiplied by
$|A|^3 9^k$, with $1\le m\le12^k$. The bound applies even
when the two sets share some progression steps. If there are
no shared positive steps divisible by $m$, every translated
intersection has $Q_m(B_t)=0$. For instance,
$A=\{1,2,3,8,9,10\}$ and $S=\{1,3,5,6\}$ both contain
three-term progressions, with disjoint sets of positive steps.

## An explicit density range

Choose a largest three-term-progression-free $S$ in $[1,N]$,
set $m=1$ and $k=0$, and select an intersection of largest
cardinality. Lean proves the exact requested inequality with
$L=4$ whenever $N|A|\le r_3(N)^2$. The formalized Behrend
bound gives the explicit sufficient condition

\[
|A|\le N\exp(-8\sqrt{\log N}).
\]

The full thinning step at higher densities remains open.
[Assigned step](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2)
[Behrend formalization](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean)

## Reproduction

Use the pinned formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with
`proof_dir` set to this directory.

```sh
for module in TranslateThinning SpectralThinning SparseThinning; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
python3 "$proof_dir/selfcheck.py"
```

Independent arithmetic covered all nonempty pairs of subsets
of intervals up to length seven, with 61,009 shift comparisons
and 244,036 modular overlap and ratio comparisons.
