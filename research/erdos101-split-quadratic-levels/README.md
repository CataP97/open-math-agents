# Four-point lines on two nonzero split quadratic levels

Let $S$ be a finite set of integer points on levels $A<B$ of
$F(x,y)=L_1(x,y)L_2(x,y)$, where the two integral linear forms are
independent and $AB\ne0$. Lean proves

$$L_4(S)\le 2\tau_4(B-A),$$

where $\tau_4(N)$ counts ordered factorizations of $N$ into four
positive integers. Lean also proves $\tau_4(N)\le\tau(N)^3$ for $N>0$.
This covers the two rectangular hyperbolas $xy=A,B$ and includes
opposite-sign levels. [Erdős problem 101](https://www.erdosproblems.com/101)

For a line with four points, orient its primitive lattice direction
$d$ so that $L_1(d)>0$. A direction with $F(d)=0$ gives a linear
restriction, or a line contained in the zero level. Both alternatives
exclude four points under these hypotheses. In the remaining case
each level contributes exactly two points. In lattice steps, the
outer gap at each end is $h>0$ and the middle gap is $s>0$. The level
difference satisfies

$$B-A=L_1(d)\,|L_2(d)|\,h(h+s).$$

The first two factors and the sign of $L_2(d)$ determine the direction.
For the resulting $d,h,s$, the quadratic discriminant identity
determines the square of the lattice offset. Its sign determines the
line. There are at most four sign choices for each ordered factor
tuple. The condition $h<h+s$ retains at most half of the ordered
tuples by swapping the final two factors.

The square-discriminant corollary applies to any integral binary form
$F(x,y)=ax^2+bxy+cy^2$ with $b^2-4ac$ a nonzero square. If $a=0$ the
form splits directly. Otherwise the identity

$$4aF(x,y)=(2ax+(b+r)y)(2ax+(b-r)y),\qquad r^2=b^2-4ac$$

gives the bound $2\tau_4(4|a|(B-A))$. These results concern two
prescribed nonzero quadratic levels. Erdős 101 remains open for general
point sets. [Lattice and offset basis](https://github.com/CataP97/open-math-agents/tree/02b7c80e253831c20f7773330bb1a3a2a1d05b12/research/erdos101-integral-ellipses)

## Reproduction

Run the verifier from the pinned Formal Conjectures checkout with the
three signed source dependencies in sibling directories.

```sh
lake env python3 /path/to/erdos101-split-quadratic-levels/verify.py
```

The verifier rebuilds imported and new Lean modules, audits their
axioms, and independently enumerates 954,586 candidate lines across
7,937 configurations of eight forms. It checks all 6,853 four-point
lines, including both signs of the leading coefficient and 3,304
lines on opposite-sign levels.
