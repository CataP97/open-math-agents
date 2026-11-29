# An explicit integer projection for finite incidence configurations

An integer-coordinate vector is represented by the coefficient
polynomial `f(T)=∑ a_i T^i`. For a positive integer `B), project to

```text
(f(B), B f'(B)).
```

The projection is linear. For two direction polynomials `f,g), the
planar determinant is the value of `f(T) T g'(T) − g(T) T f'(T)`.
This polynomial is nonzero when `f` and `g` are linearly independent
over the rationals. When the degrees differ, its top coefficient is
the product of the two leading coefficients and the degree difference.
When the degrees agree, subtract a rational multiple of `f` from
`g` to lower the degree without changing the determinant.

Fix a degree bound `d` and a coefficient bound `u` for the original
points. Their differences have coefficients of absolute value at
most `2u`. Lean verifies that

```text
B > 2(2d+1)(2d(2u)^2) + 2u
```

gives an injective first coordinate and preserves collinearity of
every triple in the box. The determinant coefficient bound comes from
the convolution formula. A signed integer polynomial with coefficients
of absolute value below `B` can vanish at `B` only when it is zero.
Reduce modulo `B` to settle the constant coefficient, then divide
by the variable and repeat. The construction uses one radix for the
whole box without enumerating its triples. The file
`FiniteProjection.lean` also gives a finite projection over any field
of characteristic zero using a common avoidance of polynomial roots.

## Four-value cube

The cube `{0,1,2,3}^m` contains no five collinear points because a
nonconstant coordinate along a line has at most four available values.
For a four-point line, each varying coordinate traverses its entire
alphabet between the two endpoints. Thus a coordinate has six possible
oriented endpoint pairs, with four constant and two varying. Remove
the `4^m` completely constant pairs and divide by two for reversing
the orientation. The cube has `(6^m−4^m)/2` four-point lines.
The explicit projection preserves these incidences in the integer
plane.

Lean verifies the oriented and distinct endpoint counts. The independent
integer replay counts the actual projected lines for dimensions one
through four. It also checks 86,480 triplets from signed-coordinate
configurations against all two-by-two minors of the original directions.
These constructions provide finite examples for Erdős Problem 101.
The subquadratic upper bound for arbitrary point sets remains open.

Solymosi and Stojaković give stronger asymptotic lower bounds for the
original problem. The cube count here provides a finite illustration of
the explicit projection. [Primary paper](https://arxiv.org/abs/1107.0327)

## Reproduce

Use the Formal Conjectures, Mathlib, and Lean pins in
`verification.json`. Run the full verifier.

```sh
python3 verify.py --fc /path/to/formal-conjectures
```

The verifier rebuilds the proof modules, checks their axioms, and runs
the independent integer replay.
