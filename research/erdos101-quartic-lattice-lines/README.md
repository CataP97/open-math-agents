# Four-point lines on an integral quartic graph

Let $f(x)=ax^4+bx^3+cx^2+dx+e$ have integer coefficients and $a\ne0$.
For any finite set of integer abscissae, Lean bounds the number of
four-point lines on its graph by

$$2\binom{\max(0,R-2)}{2},\qquad
R=\left\lfloor\sqrt{\max\left(0,\frac{3b^2-8ac}{a^2}\right)}\right\rfloor.$$

The bound depends only on $a$, $b$ and $c$. There is no four-point line
if $3b^2-8ac<20a^2$, or if $a$ fails to divide either $b$ or $c$.
[Erdős problem 101](https://www.erdosproblems.com/101)

For four increasing integer abscissae $u,v,w,z$, write $s_j$ for
their elementary symmetric sums. The points are on one line exactly
when $as_1=-b$ and $as_2=c$. In that case the line has slope
$d+as_3$ and intercept $e-as_4$. Subtracting that line factors the
quartic as $a(x-u)(x-v)(x-w)(x-z)$.

Put $U=w+z-u-v$, $V=v+z-u-w$, $W=u+z-v-w$. The integer triple
satisfies $a^2(U^2+V^2+W^2)=3b^2-8ac$, with $U\ge V+2$ and $V\ge2$.
The two-element set $\{V-1,U-2\}\subseteq\{1,\ldots,R-2\}$ determines
the first two coordinates. The sign of $W$ then determines $W$, and
the three coordinates and the known sum determine the abscissae.
Counting two-element sets and signs gives the stated bound.

The cutoff is attained. For $f(x)=x^4-6x^3+11x^2$, the line $y=6x$
meets the graph at $0,1,2,3$ and the coefficient expression is 20.
The bound for integral quartic graphs depends only on the three leading
coefficients. For general algebraic curves of fixed degree without line
components, Raz, Sharir and de Zeeuw bound the number of distinct
collinear quadruples by $O_d(n^{11/6})$. [Corollary 6.3](https://arxiv.org/pdf/1504.05012#page=30)

## Reproduction

Run from the pinned Formal Conjectures checkout with the signed
geometry basis and verifier helpers in sibling directories.

~~~sh
lake env python3 /path/to/erdos101-quartic-lattice-lines/verify.py
~~~

The independent replay compares pairwise enumeration to the symmetric
sum conditions for 856 forms on four lattice domains. It checks
3,187 four-point lines across 3,424 configurations, including 1,314
with negative leading coefficient and 22 at the cutoff.
