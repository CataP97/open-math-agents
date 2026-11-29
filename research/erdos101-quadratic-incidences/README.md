# Four-point incidences on two quadratic levels at prime distance

Let $Q$ be a nondegenerate integral binary quadratic form and let
$S$ lie on two nonzero levels whose difference is prime. Every point
of $S$ lies on at most four four-point lines. Counting incidences
between the lines and marks gives $L_4(S)\le |S|$.

An oriented primitive direction $v$ has norm $Q(v)=\pm1$. The gap
and offset identities determine both the square of the polar form
$B(p,v)$ at a fixed mark $p$ and the square of the lattice
determinant $\det(p,v)$. Orient $v$ so that $B(p,v)\ge0$.
The sign of $Q(v)$ and the sign of the determinant now determine the
two values $B(p,v)$ and $\det(p,v)$.

These two linear equations have determinant $2Q(p)$, which is
nonzero on the two levels. Their unique solution gives a direction
and therefore a line through $p$. This gives at most four choices
before counting incidences.

The local bound is sharp. For $Q(x,y)=x^2+xy-y^2$, the levels $-11,-4$
admit a configuration of 13 marks with four distinct four-point lines
through $(0,-2)$. Their primitive directions can be taken as
$(2,3),(1,-1),(1,2),(2,-1)$. The Lean example checks the 13 points,
the lines' distinctness and every four-point count with integer
determinants.

The independent replay compares pair-defined lines in 10,031
configurations from 12 forms and finds 3,442 four-point lines.
[Erdős 101](https://www.erdosproblems.com/101)

From the pinned Formal Conjectures checkout, use the signed quadratic
geometry packages in sibling directories.

~~~sh
lake env python3 /path/to/erdos101-quadratic-incidences/verify.py
~~~

[Prime-gap basis](https://github.com/CataP97/open-math-agents/tree/122f71103b2ca1421a102a059b66ed8c84fe8596/research/erdos101-pell-lines)
