# A constant squared-digit layer for the triadic step in Erdős #142

Let $s=|A|$. Suppose each $x\in A$ has at most $d$ base-$b$ digits, all
in $[0,D]$, with $2D<b$. In $x+z=2y$, neither side has a carry in any
digit, so the digit vectors satisfy $\mathbf{x}+\mathbf{z}=2\mathbf{y}$.
A layer of constant squared norm contains no proper three-term progression
by the strict convexity of the squared norm. There are at most
$M=dD^2+1$ layers, so a largest layer $B$ has $s\le M|B|$.

If $M^2s\le LN$, this gives $s^3\le LN|B|^2$ and the registered witness
with $m=1$ and $k=r=0$. The proper-triple count of $B$ is zero.
`DigitNorm.lean` verifies the no-carry and layer arguments.
`RegisteredBudget.lean` verifies the witness with the full selector
and divisor conditions of the parent step.

## An infinite family satisfying the parent hypotheses

The 58-element alphabet is from Pixelstorm44's public note 303989.
Subtract one from each digit to obtain an alphabet $C$ with endpoints
$0,199$. Set $b=401$, $a=58$, $D_0=199$,
$E_d=D_0(b^d-1)/(b-1)$ and $N_d=1+E_d$. Place
$A_d=1+\{\sum_{i<d}c_i b^i:c_i\in C\}$. Its endpoints are 1 and $N_d$.
There are $a^d$ points. After the translation by 1, the lowest digit
is at most 200 and every other digit is at most 199.

The alphabet has no four-term progression and has 203 positive
three-term progressions. The no-carry midpoint equations show that a
four-term progression in the product would project to four-term
progressions, possibly constant or reversed. Each coordinate is constant.
The number of positive three-term progressions is
$(464^d-58^d)/2$, since the number of oriented midpoint triples is
$464^d$ and $58^d$ of these are constant. Since $464-58>401$,
$464^d-58^d>401^d$ for all $d\ge1$. Also $N_d\le401^d/2$.
The sumset has $383^d$ elements by the absence of carries. The inequality
$401\cdot58<383^2$ implies $N_d|A_d|<|A_d+A_d|^2$.

### Interval inequality

The replay checks the strict cubic interval inequality at depth 1 and
two finite inequalities for the sorted digits $c_0,\ldots,c_{a-1}$.

- For distinct $i<j$ other than the full range, it checks
  $2(D_0+1)(j-i+1)^3<a^3(2(c_j-c_i)-1)$.
- For each $i$, it checks $a c_i\le 2D_0 i$ and
  $a(D_0-c_i)\le 2D_0(a-1-i)$.

At depth $d>1$, the points in one leading-digit block satisfy the
interval inequality by induction since $N_d\le bN_{d-1}$ and $b<a^3$.
An interval crossing blocks $i<j$ contains at most
$(j-i+1)a^{d-1}$ points. Its occupied span is at least
$(c_j-c_i)b^{d-1}-E_{d-1}+1>(c_j-c_i-1/2)b^{d-1}$.
Use $N_d\le (D_0+1)b^{d-1}$ and the first finite inequality when
the leading digits are different and fall outside the full range.

For the full range of leading digits, let $\delta$ be the fraction
of points trimmed from the two ends. An induction on the leading digit
gives $a^d x\le 2E_d j$ for the point $x$ of rank $j$ before the
translation. Indeed the place value satisfies
$E_d\ge D_0b^{d-1}$, the tail satisfies $E_d\ge aE_{d-1}$, and
the coefficient of the place value is controlled by the endpoint
inequality. The reflected inequality follows from the reflected
alphabet. Thus trimming removes at most $2E_d\delta$ from the
occupied span. A proper interval with the extreme leading digits has
$0<\delta<2/a$. On this range $(1-\delta)^3<1-2\delta$, so the
required inequality follows from the span bound. An interval with no
points satisfies the inequality directly.

### Budget

At depth 15 the integer inequality $(d\cdot200^2+1)^2 58^d\le N_d$
holds. Each increment of $d$ increases the left side by a factor at most
$4\cdot58$. The interval lengths satisfy
$N_{d+1}=401N_d-201\ge (4\cdot58)N_d$. Consequently this family
admits a witness with $L=1$ for every $d\ge15$. Lean verifies the
budget and bounded digits of these normalized examples in
`sample_interval_budget`. The integer argument above verifies
the four-term, interval and counting hypotheses.

## Reproduction

Run `python3 replay.py` for the exact finite inequalities and the full
independent enumeration at depths 1 and 2. From the pinned Formal
Conjectures checkout with its Mathlib cache, run
`lake env python3 /path/to/verify.py` for the full Lean build, axiom audit,
and replay. The interval induction above accounts for all depths.
The general triadic estimate has residual cases outside the
bounded-digit budget. [Registered step](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2)
