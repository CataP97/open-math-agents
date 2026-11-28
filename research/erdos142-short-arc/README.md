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

From the formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1,
set `proof_dir` to the absolute path to this directory and run

```sh
for module in ShortArc CyclicShortArc Sharpness; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
```

The result concerns interval-to-cyclic transference for Erdős #142.
The density estimate for progressions of length at least four
remains open.
