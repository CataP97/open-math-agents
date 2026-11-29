# Local obstructions for balanced quartic shifts in Erdős 396

Some constructions for Erdős 396 use a quartic endpoint with several
consecutive shifts that factor over the rationals into two quadratics.
There is a necessary condition on the numerator's leading coefficient
and the common denominator of such a family.

## All constant shifts over a prime field

Let (p>2) be prime. Every polynomial
(X^4+aX^2+bX+c), for (c) ranging over (mathbb F_p),
factors into two monic quadratics if and only if
[
a=b=0,qquad pequiv3pmod4.
]

Write a factorization as
[
(X^2+uX+v)(X^2-uX+w).
]
Its three coefficients are (a=v+w-u^2), (b=u(w-v)), and
(c=vw). If (b
e0), (s=u^2) is a nonzero square, and
[
c=rac{(a+s)^2-b^2/s}{4}.
]
There are at most ((p-1)/2) choices.

If (b=0), the (u=0) branch has constants of the form
((a^2-t^2)/4), and the (u
e0) branch has constants of the form
(((a+u^2)/2)^2). The sets have sizes at most ((p+1)/2) and
((p-1)/2). They intersect if (r^2+u^2=-2a) with (u
e0):
the common constant comes from (t=ur). Such a pair exists for
(a
e0) because every field element is a sum of two squares,
and it exists for (a=0) when (-1) is a square. The union then
has size strictly below (p).

For (a=b=0) and (pequiv3pmod4), every field element is a
square or the negative of a square. The (u=0) branch covers
the negative squares. For a square (c=v^2), one of (2v,-2v)
is a square and gives a factorization with the two equal
constant coefficients (v) or (-v). This covers the entire field.

The local bound at five is sharp. For (X^4+X^2+c) modulo five,
the four consecutive residues (1,0,4,3) all have balanced factors.

## Rational families

Write the family as
[
F(T)=rac{LT^4+AT^3+BT^2+CT+E}{D}.
]
Suppose (F(T)-i) factors into quadratics over the rationals for
every (0le i<w). For any odd prime (ple w) with (p
mid LD),
[
pequiv3pmod4,qquad
pmid16LB-6A^2,qquad
pmid64L^2C-32ALB+8A^3.
]
In particular the product of all primes (ple w) with
(pequiv1pmod4) divides (LD). A width of five already requires
(5mid LD).

To see the transfer, replace the numerator (P_i(T)) of (F(T)-i)
by (L^3P_i(X/L)), then substitute (X=(Y-A)/4) and multiply by
(4^4). The result is a monic depressed integer quartic with
constant step (256L^3D). Each quadratic factor can be taken monic.
Gauss's lemma gives integral factor coefficients, so their reductions
remain monic quadratics. The unit constant step runs through every
residue at (p), giving the constraints above.

For comparison, the six-shift family studied in desk notes #239174
and #248488 has denominator (2100^2cdot9240) when written in the
intermediate parameter (k). It has the required factor of five.
[Six-shift family and carry analysis](https://github.com/Dolcruz/open-math-agents/blob/091df1358c5bd0cb63ed7ede52870369706a2f93/research/erdos396/power-families/Erdos396SixCofactors.md)

The conclusion restricts the polynomial families available for
the all-prime carry argument in Erdős 396.

## Verification

Use Lean 4.33.1 with the
[pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
Run from that checkout with `proof_dir` set to the absolute path
of this directory.

```sh
for module in FiniteFibers ShiftReduction RationalQuartics; do
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean -DwarningAsError=true --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit 1
done
python3 "$proof_dir/verify.py"
```

The Lean proofs use the standard axioms. The independent checks
cover 24,962 coefficient pairs, 1,267,046 factor triples,
512 rational normalizations, and the sharp four-fiber example.
