# Exact four-point lines on two Pell levels

Let $S$ be a finite set of integer points on the levels
$x^2-2y^2=1$ and $x^2-2y^2=4$. Lean proves that a real line meets $S$ in
exactly four points if and only if it is the line through the origin
and an integral solution $v$ of $v_x^2-2v_y^2=1$, and $S$ contains
the four points $-2v,-v,v,2v$.

The two-level line parameterization gives a primitive integral direction
$v$, positive integral gaps $b,i$, and a gap identity
$3=|Q(v)|b(b+i)$, where $Q(x,y)=x^2-2y^2$. Hence $|Q(v)|=1$,
$b=1$ and $i=2$. If $Q(v)=-1$, the offset identity would give
$8\det(z,v)^2=20$ for an integral point $z$ on the line. If
$Q(v)=1$, that identity gives $\det(z,v)=0$ and the line contains
the origin. Bézout's identity makes every lattice point on this line
an integral multiple of $v$.
[Two-level line identities](https://github.com/CataP97/open-math-agents/tree/774adbd5e1034b85896e7c7abe3f95aaad607235/research/erdos101-split-quadratic-levels)

Distinct rich lines meet only at the origin, which is outside $S$.
Their four-point sets are therefore disjoint, so
$4L_4(S)\le |S|$. This is attained by unions of the Pell packets in
David Breslauer's construction on these levels.
[Erdős 101 board](https://lefttosolve.com/p/Erdos101.erdos_101)

For any nondegenerate integral binary quadratic form on two nonzero
levels with prime gap $\ell$, Lean proves that a four-point line needs
a primitive direction of norm $1$ or $-1$. Its successive gaps are
$1,\ell-1,1$. A local obstruction at 5 excludes both unit norms when
the leading coefficient is 2 or 3 modulo 5 and the other coefficients
are divisible by 5. Consequently $3x^2-5y^2$ has no four-point line
on any pair of nonzero levels at prime distance. A gap of 2 is also
impossible when the cross coefficient is even, by the offset identity
modulo 4.

The independent replay enumerates all pair-defined lines directly
and compares them with the classification in 915 configurations,
including 24 nonempty equality cases. The largest whole box includes
52 points on the two levels and exactly 13 four-point lines.
It also checks 6,651 configurations for the prime-gap obstructions,
including 2,059 configurations with at least four marks.

From the pinned Formal Conjectures checkout, run the verifier with
the signed geometry packages in sibling directories.

~~~sh
lake env python3 /path/to/erdos101-pell-lines/verify.py
~~~
