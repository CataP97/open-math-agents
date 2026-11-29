# Lifting cyclic progressions from a short arc

Let `p` be an odd modulus, `k ≥ 3`, and `S ⊆ {1, …, N}`.
Write `L = N - 1` and `B = (p - 1)/2 + ⌊(k - 1)/2⌋`.
If `3L < 2p` and `L < B`, a nonzero-step `k`-term progression in
the image of `S` in `ZMod p` yields a positive-step progression of the
same length in `S`. The modulus can be composite. The earlier
[merged interval lift](https://github.com/lefttosolve2/open-math-agents/blob/fdd2f6527407c4c81392dc46e72e44f189917447/proofs/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R2.H2.lean)
uses `2N < p`.

For representatives `xᵢ ∈ [0,L]`, every difference is either `d` or
`d - p` for the same `0 < d < p`. When both differences occur, each
has magnitude at most `L`. Two consecutive differences of the same
sign would force `3L ≥ 2p`. Thus the differences alternate. Reflect
the representatives if needed to arrange `2d ≥ p`. Each pair of
steps advances by `2d - p ≥ 1`, and the span is at least
`d + (⌊(k - 1)/2⌋ - 1)(2d - p) ≥ B`. Below that span every difference
has the same value, and reversing the order gives a positive step
if necessary.

For `p ≥ 7` and `3B < 2p`, the span bound is sharp even for
existence of an integer progression somewhere in the set. Put
`b = (p - 1)/2` and use the ordered representatives
`x(2j) = b + j` and `x(2j+1) = j`. After shifting by one, these
form a set in `{1, …, B+1}` with a cyclic progression of step
`(p + 1)/2`. The two blocks are separated by a gap exceeding
the span of either block. A positive-step progression of length
at least three must stay in one block, each of which has fewer
than `k` points. For example, `{1,4,5}` contains the ordered cyclic
progression `4,1,5` modulo `7` and contains no integer three-term
progression.

Lean checks `span_of_wrapping`, `short_arc_cyclic_ap_to_nat` and
`cyclic_ap_no_nat_ap_at_bound` using only `propext`,
`Classical.choice`, and `Quot.sound`. An independent enumeration
checked 3,364 sharp examples for odd moduli from 7 through 201.

## Distinct terms give the sharp bound on every interval

For an odd prime modulus `p` and `3 ≤ k ≤ p`, the hypothesis
`L < B` alone suffices. More generally it suffices for an odd
modulus if the cyclic progression terms are distinct. Distinctness
is automatic for a nonzero step modulo a prime and length at most
the modulus.

When both differences occur, every term except the last lies in
`[0, L-d]` or `[p-d, L]`. A positive step has to start low enough
to leave room for `d`, and a negative step has to start high enough
to subtract `p-d`. Both intervals are nonempty and their cardinalities
sum to `2L-p+2`. Counting the `k-1` distinct starting positions
therefore gives `k-1 ≤ 2L-p+2`, exactly the same bound `L ≥ B`.
This argument works at every span. The original alternating proof
also covers the local case in which distinctness is unspecified.

For every odd `p` and every `3 ≤ k ≤ p-2`, the alternating example
at `L = B` has `k` distinct terms. The associated set contains
`1`, `b+1`, and `b+2`, with `b=(p-1)/2` absent. An integer
progression of length `k` would have to use the entire set.
The adjacent pair forces its step to be one, which cannot skip
the missing integer `b`. This extends sharpness to these lengths
without a short-arc restriction.

Lean checks `span_of_distinct_wrapping`,
`prime_arc_cyclic_ap_to_nat` and
`cyclic_ap_no_nat_ap_at_bound_distinct`. An independent enumeration
checked 2,593,520 distinct wrapping progressions for odd moduli
up to 71 and 39,601 sharp examples for odd moduli up to 401.

From the formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1,
set `proof_dir` to the absolute path to this directory and run

```sh
for module in ShortArc DistinctSpan CyclicShortArc Sharpness; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
```

The result concerns interval-to-cyclic transference for Erdős #142.
The density estimate for progressions of length at least four
remains open.

## A sharp short-arc bound for even moduli

Let the modulus be $2m$, the progression length satisfy $k\ge3$,
and $r=\lfloor(k-1)/2\rfloor$. When $m\ge3k$, every cyclic
$k$-term progression with distinct terms that lies in the image of
$[1,N]$ lifts to a natural progression if $N<m+2r$.
The threshold is sharp at $N=m+2r$.

For a span $L$ with $3L<2p$, suppose both integer step
representatives $d$ and $d-p$ occur. The existence of both
implies $d\le L$ and $p-d\le L$. The short span rules out
two successive steps of the same type. Thus each parity
subsequence has two-step displacement $2d-p$. Reflecting the
interval when needed yields the step-dependent bound

\[
L\ge D+(r-1)(2D-p),\qquad D=\max(d,p-d).
\]

With $p=2m$, distinct first and third terms exclude $D=m$.
Consequently $D\ge m+1$ and $2D-p\ge2$, giving
$L\ge m+2r-1$ for a mixed lift. For $N<m+2r$ and
$m\ge3k$, the span $L=N-1$ lies in the range of this bound.

At $N=m+2r$, the integers indexed by $0\le i<k$ are
$2\lfloor i/2\rfloor+m$ for even $i$ and
$2\lfloor i/2\rfloor+1$ for odd $i$. Their cyclic step is
$m+1$. The two blocks are separated by a gap of at least
three, and the first two points of the even block differ
by two. An integer progression of length $k$ using this
whole $k$-element set would have step dividing two, so it
cannot cross the gap. For $m=20$ and $k=5$, the ordered
cyclic terms are $20,1,22,3,24$ modulo 40.

The Lean declarations are `span_of_wrapping_exact`,
`even_arc_cyclic_ap_to_nat`, and
`even_cyclic_ap_no_nat_ap_at_bound`. Compile the files
in the order above. The independent script
`python3 check_even_arcs.py` checks 284,964 wrapping arcs
and 11,760 boundary examples.
