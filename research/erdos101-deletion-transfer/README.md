# Deletion bounds for four-point lines

Write $L_4(S)$ for the number of lines meeting a finite plane set $S$
in exactly four points. For any retained subset $C\subseteq S$,
Lean proves

$$L_4(S)\le L_4(C)+|S\setminus C|\left\lfloor\frac{|S|-1}{3}\right\rfloor.$$

Every line counted on the left either survives with all four points
in $C$ or contains a deleted point. For a fixed deleted point, the
three remaining points on distinct four-point lines through it form
disjoint triples. The bound is attained when a centre and three
further points on each of $m$ lines through it form the entire set,
the further points have no other collinear triples, and only the
centre is deleted.

Lean also checks a subquadratic transfer theorem for families $S_n$
with $|S_n|\le n$. It suffices that for every $\epsilon>0$, all
sufficiently large $n$ admit a retained subset $C$ with
$|S_n\setminus C|\le\epsilon n$ and $L_4(C)\le\epsilon n^2$.
The retained subset may depend on $\epsilon$ and $n$.
[Erdős problem 101](https://www.erdosproblems.com/101)

For example, suppose all but $o(n)$ points of a no-five-collinear
family lie on an algebraic curve of uniformly bounded degree.
Its line components contribute only a bounded number of further
deletions. The retained points on the union of the remaining
components satisfy the
$O_d(n^{11/6})$ collinear-quadruple bound in Corollary 6.3 of
Raz, Sharir and de Zeeuw. The deletion inequality transfers this
bound to the original family at the scale $o(n^2)$.
[Corollary 6.3](https://arxiv.org/pdf/1504.05012#page=30)

## Reproduction

Run the verifier from the pinned Formal Conjectures checkout with the
signed Euclidean geometry and curved-strip bases available in
sibling directories.

~~~sh
lake env python3 /path/to/erdos101-deletion-transfer/verify.py
~~~

The arithmetic replay enumerates four-point lines before and after
deletion in 504 configurations, including 24 exact equality examples
that delete the common centre.
