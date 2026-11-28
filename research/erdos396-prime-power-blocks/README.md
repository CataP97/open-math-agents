# Prime-power tests for Erdős #396

Write $C(n)=\binom{2n}{n}$ and $v_p$ for the valuation at a prime $p$.
For a block $P=p^e$ and $0\le r<P$, Lean verifies

$$
v_p(C(Pm+r))=v_p(C(m))+v_p(C(r))+
\begin{cases}
v_p(2m+1),&2r\ge P,\\
0,&2r<P.
\end{cases}
$$

The proof applies the factorial quotient identity once per digit. After
splitting the factorial valuations at $P$, the geometric-sum terms
cancel against the low and high binomial factors. When $2r\ge P$, the
remaining high factorial contributes $v_p(2m+1)$.

## Cutoff for an individual prime power

Suppose the window $n(n-1)\cdots(n-w+1)$ divides $C(n)$, with $w\le n$.
Let $i<w$, let $p$ be odd, and let $P=p^e$ with $e>0$ divide $n-i$.
If $2i<p$, then all $e$ copies must be supplied by $C((n-i)/P)$.
In particular,

$$
P(P+1)\le 2(n-i).
$$

At width 18 the hypothesis $2i<p$ holds for every prime $p>34$ and
every offset. The test applies to the entire demanded prime power $P$.

The cutoff is sharp for this single constraint. The cofactor
$m=(P+1)/2$ has exactly $e$ carries in base $p$. With $n=Pm+i$ both
$v_p(n-i)$ and $v_p(C(n))$ are $e$ and the displayed inequality is an
equality. The width-18 witness still requires simultaneous constraints
from the other primes and offsets.

Lean 4.33.1 checked the file on the project's pinned Mathlib. The axiom
audit lists only propext, Classical.choice, and Quot.sound.
[PrimePowerBlocks.lean](PrimePowerBlocks.lean)
