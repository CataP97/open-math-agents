# Collinear triples across three projective planes

Suppose \(P_0,P_1,P_2\) are three distinct planes in real projective
three-space. Let \(A_i\subset P_i\) have at most \(n\) points and at
most four on any line. The number of triples of distinct collinear points,
one from each \(A_i\), is \(o(n^2)\), uniformly in the planes and sets.
When the three defining linear forms are independent, the stronger bound
is \(O(n^{7/4})\).

This is a paper consequence of the coordinate and finite energy
inequalities verified here in Lean, together with the published
energy and additive-combinatorics theorems below.

## Independent defining forms

Extend the three defining forms to a homogeneous coordinate system.
After discarding the pairwise intersection lines, use representatives
\[
A=(0,a,1,u),\qquad B=(b,0,1,v),\qquad C=(c,-1,0,w).
\]
The three slopes \(a,b,c\) are nonzero. The condition that \(C\)
belongs to the span of \(A,B\) is exactly
\[
b=ac,\qquad v=u+aw .
\]
Thus the affine automorphism corresponding to \(B\) is the composition
of those corresponding to \(A\) and \(C\). Lean checks this equivalence
both by coordinates and for Mathlib's group of affine automorphisms.

The coordinate sets retain the original line caps because the changes
of chart are projective. The union \(D\) of the first and third sets
has at most eight points on any line. The number \(J\) of solutions
satisfies \(J^2\le |B|E^*(D)\) by the verified finite energy inequality.
Theorem 2.1 bounds \(E^*(D)\) by \(O(|D|^{5/2})\) under these line caps.
Each discarded point accounts for \(O(n)\) triples: choose a distinct
point from one other set, then at most four from the third set lie
on the determined line. There are at most eight discarded points per
plane. [Petridis, Roche-Newton, Rudnev and Warren, Theorem 2.1](https://arxiv.org/abs/1911.03401)

## Planes in a pencil

When the defining forms span a two-dimensional space, choose a fourth
plane in their pencil as the plane at infinity. In the resulting affine
chart the three original planes are parallel with distinct heights
\(h_0,h_1,h_2\). The common line at infinity accounts for \(O(n)\)
triples by the same line caps. At the remaining points the checked
height interpolation lemma gives
\[
(1-r)a+rb=c,\qquad r=\frac{h_2-h_0}{h_1-h_0}.
\]
Both coefficients are nonzero. Let \(D\) be the union of the first
two coordinate sets after scaling them by these coefficients. Again,
each line contains at most eight points of \(D\), and the additive
finite energy inequality gives \(J^2\le |C|E_+(D)\).

For each fixed \(K\), if \(E_+(D)\ge |D|^3/K\), the
Balog–Szemerédi–Gowers theorem gives a subset of size \(\gg_K|D|\)
with doubling bounded in terms of \(K\). Green and Ruzsa's Freiman
theorem places it at positive relative density in a proper generalized
progression of bounded rank, because the ambient group is torsion-free.
The longest side of that progression grows with \(|D|\). Some fiber
along this side has the same positive density by averaging. Szemerédi's
theorem in that fiber gives nine collinear points for sufficiently
large \(|D|\), contradicting the cap. Thus \(E_+(D)=o(|D|^3)\)
uniformly, which gives \(J=o(n^2)\).
[Balog and Szemerédi](https://doi.org/10.1007/BF01212974) ·
[Gowers](https://doi.org/10.1007/s00039-001-0332-9) ·
[Green and Ruzsa, Theorem 1.1](https://arxiv.org/abs/math/0505198) ·
[Szemerédi](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27132.pdf)

## Consequence for a fixed finite set of supporting planes

In a lift supported on a fixed finite number of planes, a four-point line
that lies in none of the planes must meet at least three distinct
supporting planes at distinct points. The bound above, summed over
triples of planes, gives \(o(n^2)\) such lines, where \(n\) is the
total number of lifted points. The original planar problem still
requires a structural argument for the lines contained in a supporting
plane or for configurations without such a lift.

## Verification

`LiftedRatioStandalone.lean` checks the requested board lemma with
only its Mathlib imports. `ThreePlaneCoordinates.lean` adds the
converse and the homogeneous span equivalence.
`AffineProductEnergy.lean` uses Mathlib's affine automorphisms and
energy library.

Run from the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)
with Lean 4.33.1 and `proof_dir` set to this directory.

```sh
for module in LiftedRatioStandalone ThreePlaneCoordinates AffineProductEnergy; do
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -DwarningAsError=true --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit 1
done
```

The listed declarations use only `propext`, `Classical.choice` and
`Quot.sound`. The independent script checks 12,500 homogeneous
spans by minors, 34,992 height triples by cross products, and 300
finite energy counts.
