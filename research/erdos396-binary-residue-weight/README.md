# Binary weights in residue classes for Erdős 396

Write $s_2(n)$ for the number of ones in the binary expansion of
$n$. For an odd positive modulus $M$, choose $b>0$ with
$2^b\equiv1\pmod M$. On the residues modulo $M$, put an edge from
$r$ to $r+2^j$ for each $0\le j<b$.

## Exact attainable weights

Lean proves that $k$ is an attainable weight at a residue $r$
exactly when a walk of length $k$ goes from zero to $r$. Folding
the positions of the ones modulo $b$ gives the walk. A walk
with exponents $j_0,\ldots,j_{k-1}$ lifts to the integer
$\sum_{i=0}^{k-1}2^{bi+j_i}<2^{bk}$, with one bit in each
block. The same residue and weight occur at arbitrarily large
integers for any nonempty walk, by shifting all the bits by a
multiple of $b$.

Each residue has a smallest positive attainable weight, found by
breadth-first search started at the outgoing edges of zero. Every
greater weight is also attainable. Replace an edge of exponent
$j$ by two steps of exponent $j-1$ modulo $b$, using the period
when $j=0$. The residue zero additionally has weight zero at
the integer zero. For example, its minimum positive weight is
five modulo 31.

## Two-adic demand in a descending window

Write $n=\ell+2^s h$ with $0\le\ell<2^s$ and let $w$ be the
length of the descending window. If $\ell\ge w$, Lean proves
that the valuation of its product is exactly the valuation of
$\ell(\ell-1)\cdots(\ell-w+1)$. The central binomial coefficient
supplies $s_2(n)=s_2(\ell)+s_2(h)$ copies of two. Combining the
formulas gives a direct test on the length of the residue walk
and the finite bound $n<2^{s+bk}$ for a lifted endpoint.

When $\ell<w\le2^s$ and $h>0$, the demand instead equals
\[
v_2(\ell!)+s+v_2(h)+
v_2\left((2^s-1)(2^s-2)\cdots(2^s-w+\ell+1)\right).
\]
The last product has $w-\ell-1$ factors and is one when empty.
Only the term $2^s h$ depends on the high part in the demand
calculation. The supply formula still applies.

For $w=18$, $s=5$, $\ell=18$, and $h\equiv3\pmod{31}$, the
least $h$ of weight 14 is 146943. The resulting endpoint
4702194 has demand and supply both equal to 16. This
calculation establishes the comparison at two. A full
eighteen-factor witness remains open.

## Reproduction

Compile the files in dependency order from the pinned
formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with
`proof_dir` set to this directory.

```sh
for module in BinaryResidueWeight BinaryResidueTail BinaryWindow BinaryWindowBorrow; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
python3 "$proof_dir/selfcheck.py"
```

The Python program uses the finite block bound and a dynamic
program over bit positions, weight, and residue to find the
least representative of an exact weight. Once a qualifying
integer appears, all future representations that use a higher
bit exceed it. The independent checks cover 26,344 residue and
least-value comparisons, and 47,125 window valuations.
