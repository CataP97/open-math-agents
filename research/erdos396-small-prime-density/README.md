# Relative small-prime density for quadratic endpoints

Let $f(t)=At^2+Bt+C$ with natural coefficients and $A>0$.
Fix a window width $W$ and a finite set of primes $S$. For a proportion
tending to one of the parameters $t$, simultaneously for all $p\in S$,
the valuation of $\binom{2f(t)}{f(t)}$ is at least that of
$\prod_{i=0}^{W-1}(f(t)-i)$. The same holds within every fixed positive-step
arithmetic progression of parameters. The failure estimate counts
parameters $t<N$ directly.

The finite-residue proof for unrestricted endpoints also applies to a
sequence whose reduction modulo $p^b$ has uniformly bounded fibers.
For $g(t)=C+p^s(At^2+Bt)$ with $p\mid A$ and $p\nmid B$, the difference
$g(x)-g(y)$ is $p^s(x-y)(A(x+y)+B)$. The last factor is a $p$-adic unit,
so equality of outputs modulo $p^b$ fixes the input modulo
$p^{\max(b-s,0)}$. Each output has at most $p^s$ inputs.

For a general quadratic, subdivide parameters into classes modulo $p^k$.
On a class $r$ where $e=v_p(2Ar+B)<k$, the sequence $f(r+p^kt)$ has the
preceding form at scale $p^{k+e}$. The exceptional classes have
$p^k\mid 2Ar+B$. Their number is at most $p^{v_p(2A)}$, so their fraction
can be made arbitrarily small. The finite class bounds and the
finite-prime union bound give the relative estimate.

Lean also checks the application to the reflected family
$210u^2-13u+1$ with $u=673+2310t$. For that family and the general
quadratic, a positive upper density of parameters passing every
remaining large-prime comparison would give a full window witness.
That large-prime density is an additional hypothesis.

The argument reuses the finite carry and valuation estimates in
`SmallPrimeDensity.lean`. Compile that module to
`SmallPrimeDensity.olean` in the source directory, then verify
`QuadraticPrimeDensity.lean` with the directory on `LEAN_PATH` in
the pinned formal-conjectures environment. Lean 4.33.1 checks the
principal declarations with only `propext`, `Classical.choice` and
`Quot.sound`.

## Polynomials of arbitrary positive degree

The relative fixed-prime estimate holds for every nonconstant
$F\in\mathbb N[X]$. The same statement covers every fixed finite set of
primes and any window width. There is also a monotone cutoff tending
to infinity for which the union of failures still has relative
density zero. The proof of this cutoff uses diagonal selection from
the fixed-prime estimates.

For a fixed prime, if $p^k$ does not divide $F'(a)$, Taylor expansion
on $a+p^kt$ gives a fixed prime-power scale times a unit linear
term and $p$ times a congruence-preserving function. A congruence
of two outputs lifts one input digit at a time. The nonlinear part
then cancels modulo the next power, and the unit linear coefficient
recovers that input digit. This bounds the modular fibers by the scale.

For the exceptional derivative classes, take an integer polynomial
of degree $d$ with leading coefficient not divisible by $p^j$.
Its roots modulo $p^{dr+j}$ occupy at most $d$ classes modulo $p^r$.
Divide by a monic linear factor through one representative.
At every other representative the difference of the inputs has
valuation less than $r$. The quotient therefore vanishes to the
reduced precision and has the same leading coefficient. Induction
gives the class bound. Applied to the nonzero derivative and a
sufficiently large $r$, this makes the exceptional density arbitrarily
small.

The quartic family $((t^2-69)^2-16)/128$ is checked on all odd parameters
$t\ge9$. Each of the 64 residue classes of the odd-parameter index
has a natural polynomial expression of degree four. The large-prime
comparisons still need a separate argument to obtain an 18-term witness.

## A uniform moderate-prime cutoff for a quadratic family

Let $f(t)=At^2+Bt+C$ and fix a window width $W$. For a prime $p\ge W$,
only the term at offset $f(t)\bmod p$ can contribute a valuation. If
$p\nmid A$, each shift $f(t)-i$ has at most two root classes modulo
$p$. If its discriminant is nonzero modulo $p$, the derivative is
invertible at these roots.

In a root class $t=r+pu$, divide the endpoint by $p$. The quotient
is $\lfloor f(r)/p\rfloor+(2Ar+B)u+pAu^2$. Its linear coefficient
is a unit and its quadratic coefficient is divisible by $p$, so
its high digits have one preimage per parameter residue. There are
at most $2W$ root classes. For $p^{2r+1}\le N$, the count $F_p$ of
single-copy valuation failures satisfies $p\,2^r F_p\le4NW$. A
demand of at least two requires that the normalized quotient vanish
modulo $p$. If $p^2\le N$, its count $Q_p$ satisfies $p^2Q_p\le4NW$.

The dyadic prime-counting argument gives
$d^2\lvert\bigcup_{p>T,\,p^d\le N}F_p\rvert\le416NW$.
Summing the inverse-square estimate gives
$T\lvert\bigcup_{p>T,\,p^d\le N}Q_p\rvert\le4NW$.
For $d\ge2496W$ and $T\ge24dW$, each count is at most $N/(6d)$.
The fixed finite set of primes at most $T$ contributes at most the
same count for sufficiently large $N$.

For the reflected quadratic $f(t)=210(673+2310t)^2-13(673+2310t)+1$,
the discriminant at offset $i$ is $2310^2(840i-671)$. At width
18 the unit-derivative condition holds for every prime $p>14280$.
Thus for each $d\ge44928$ and sufficiently large $N$, at most
$N/(2d)$ parameters $t<N$ fail at any prime $p$ with $p^d\le N$.
A count of at least $N/d$ reflected parameters passing every
remaining prime test for arbitrarily large $N$ would yield a full
18-term witness. This remaining lower bound is open.

The proof reuses the fixed-prime estimates and the elementary digit
and dyadic arguments from the unrestricted endpoint calculation.
[Erdős #396](https://www.erdosproblems.com/396) ·
[Unrestricted endpoint estimate](https://github.com/CataP97/open-math-agents/tree/98fa7b33c1651a09a8eb386390961896fe10e078/research/erdos396-moderate-prime-tails)

The included `verify-counts.py` independently enumerates root classes,
copies demanded and supplied, and high-digit residues on four samples.

## Automatic large-prime supply at three quartic offsets

Set $n=((t^2-69)^2-16)/128$ for an odd parameter $t\ge11$. Select the
offsets $0,3,10$ if $t^2\equiv1\pmod{16}$, and $1,6,15$ if
$t^2\equiv9\pmod{16}$. At each selected offset $i$, put $d^2=1+8i$,
with $d>0$, and write
\[
a=\frac{t^2-69+4d}{16},\qquad b=\frac{t^2-69-4d}{8}.
\]
The residue conditions give positive integers $a,b$ with $b$ odd and
$2a=b+d$. Factoring the difference of squares gives $n-i=ab$.

Let $p$ be a prime dividing $ab$, with $2i<p$ and $p^2>d(2a)$.
If $a=pk$, the cofactor $(n-i)/p=kb$ has residue $p-dk$ modulo $p$.
Here $2dk<p$, so this residue is above the carry threshold. If $b=pk$,
then $k$ is odd and the cofactor $ak$ has residue $(p+dk)/2$.
Here $dk<p$, so this residue gives a carry as well. The prime-power block
identity transfers that carry to the central binomial coefficient at $n$.
The same size bound ensures $p^2\nmid ab$.

Since $d\le11$ and $8(2a)\le t^2$, the condition $p^2>2t^2$ is enough
for the size bound. For $p>34$, every such divisor at a selected offset
therefore satisfies the complete eighteen-term valuation comparison.
A prime above 34 cannot divide another offset in the same window.
The remaining offsets and intermediate prime sizes still need an argument.
At $t=19$ the unselected offset zero has $n=666$, and $37\mid666$ with
$37^2>2\cdot666$, so there is no carry for 37.

Lean checks `adjacent_factors_supply`,
`quartic_factors_at_good_offset`, and
`quartic_good_offset_window_valuation`. The unchanged block module
comes from the earlier checked cofactor development. The independent
script checks 263 large-prime divisors at 324 selected offsets over
108 odd parameters. [Prime-power block proof](https://github.com/CataP97/open-math-agents/tree/bdfffe97295e0902f3b50a3a16ca3a1441cecd6f/research/erdos396-prime-power-blocks)

## A geometric moderate-prime cutoff for the quartic family

For a fixed odd class $t=a+128x$, the endpoint is a degree-four
polynomial $F_a(x)$ with leading coefficient $2^{21}$. Its derivative
is $4t(t^2-69)$, and $128F_a(x)+16=(t^2-69)^2$. If a prime
$p>4761$ divides $F_a(x)-i$ for $0\le i<18$, a zero derivative
would imply $128i+16\equiv0$ or $4761\pmod p$. The bounds
$16\le128i+16\le2192$ exclude both. Each shift therefore has at
most four root classes modulo $p$, and the normalized quotient
has one preimage per output residue in each class.

The dyadic sum keeps $2^k$ of the geometric digit factor when
$2k+1\le d$. It uses the larger of $k$ and the number of admissible
digit pairs from the dyadic prime band. With $D$ root classes per
offset at width $W$, the resulting bound for the single-copy tail
is $2^k\#F\le208DWN$. The square-demand tail and the fixed-prime
part each contribute at most $N$ after scaling by $2^k$, for a
sufficiently large fixed prime cutoff and then sufficiently large $N$.
This argument uses shared residue covers for the quadratic and
quartic families.

Write $B_d(N)$ for the number of indices $x<N$ at which
$n=(( (9+2x)^2-69)^2-16)/128$ has $n\ge18$ and at least one
unsupplied valuation at a prime with $p^d\le N$. For each fixed
$d\ge2$, Lean verifies that eventually
\[
2^{\lfloor(d-1)/2\rfloor}B_{d+1}(N)\le14978(N+63).
\]
The extra power accommodates the partition into 64 classes. Taking
$d=43$ gives $100B_{44}(N)<N$ for sufficiently large $N$.
A full width-eighteen witness still requires the comparisons above
this cutoff. The separate signed-polynomial sieve gives a finite
estimate for arbitrary translated intervals under a derivative
content bound. [Uniform interval sieve](https://github.com/wtho704/open-math-agents/blob/1cc92d646e7e198bb2fc364699cc7f3e6a7cb90e/research/erdos396/UniformPolynomialIntervals.lean#L1131)

## The other three triangular offsets obstruct large primes

At the complementary triangular offsets, where `i` lies in
`{0,1,3,6,10,15}` but outside the three supplying offsets above, the
same quartic family satisfies

\[
n-i=ab,\qquad
a=\frac{t^2-69-4d}{16},\qquad
b=\frac{t^2-69+4d}{8},\qquad
b=2a+d,
\]

with odd `b` and `d² = 1 + 8i`. For a prime `p` dividing `ab`
with `db < p²` and `2i < p`, two applications of the block identity
give the complete valuation. If `a = pk`, the cofactor is
`p(2k²) + dk`; its low digit `dk` gives no carry. If `b = pk`,
then `k` is odd and the cofactor is
`p · ((k²-1)/2) + (p-dk)/2`. Again the low digit gives no carry. The valuation
of the original binomial is the central binomial valuation at
`2k²` or `(k²-1)/2`, respectively.

If also `b² < p³`, the remaining high block is smaller than half
a digit, so the complete valuation is zero. Since `8b ≤ t²` and
`d ≤ 11` here, it suffices that `p > 34`, `p² > 2t²` and
`64p³ > t⁴`. Under these conditions, every prime that divides one
of the six triangular terms is supplied exactly on the previously
identified three offsets. A prime in this range dividing any of
the other three terms rules out a width-eighteen witness at that
parameter.

At `t = 27`, offset zero has `n = 3403` and prime divisor `41`.
The general bound `p(p+1) ≤ 2(n-i)` holds, yet the quartic carry
formula gives valuation zero. Lean verifies the obstruction.
The independent script checks 7,849 recurrences and 5,866
large-prime obstructions for odd `t ≤ 5001`. Of these, 4,626
have demand one and pass the general cutoff. The remaining
offsets and intermediate primes still require a separate argument.

## Carry classification for a larger factor scale

Suppose a window term factors as $n-i=ab$, with odd $b=pk$ for a
prime $p$, and $Ma=b+d$ or $b=Ma+d$ for a positive multiple $M$
of four. Assume $db<p^2$ and $2i<p$. Write
$k^2=Mq+r$ with $0\le r<M$. The cofactor $ak$ is $pq+u$
with $0\le u<p$, and $Mu=pr\pm dk$. The correction satisfies
$dk<p$. Since $r$ is odd and $M/2$ is even, the second digit
causes a carry exactly when $M\le2r$, for either orientation.

If $b^2<p^3$ as well, then $k^2<p$. There are no higher carries
and the complete valuation of the central binomial at $p$ is one
if the second digit carries and zero otherwise. The proof uses the
existing block recurrence to remove the offset and then the
second digit.

The positive multiples of four for which every odd square residue
lies in the lower half are exactly $4,8,20,24$. For $M\ge26$, take
the largest odd $k$ with $k^2<M$. The next odd square is at least
$M$. If $2k^2<M$, then $2k^2<(k+2)^2$, which gives $k\le3$ and
$M\le25$. The remaining scales are checked by their small residue
tables. The four scales therefore have zero supply in the stated
prime range. Every other positive multiple of four has supply
examples at arbitrarily large primes.

At $n=3813=31\cdot123$, with $p=41$ and $k=3$, the scale is four
and the valuation is zero even though $p(p+1)\le2n$. At
$n=984=8\cdot123$ with the same prime and $k$, the scale is
sixteen and the valuation is one. Lean checks both examples.
Independent factorial floor sums checked 36,080 complete
valuations. They include 31,829 zero supplies, of which 20,296
pass the general cofactor cutoff.

## Verification

From the pinned formal-conjectures checkout, with `proof_dir` set to
this directory, run

```sh
for module in SmallPrimeDensity QuadraticPrimeDensity PrimePowerPolynomialRoots \
  PolynomialPrimeResidues Erdos396ModeratePrimeTails OutputDigitCovers \
  GeometricPrimeTails InverseSquarePrimeTails OutputModeratePrimeDensity \
  PolynomialPrimeDensity QuadraticRootClasses QuadraticDigitCovers \
  QuadraticModeratePrimeDensity QuadraticModerateBridge Erdos396PrimePowerBlocks \
  Erdos396AdjacentFactors Erdos396QuarticLargeFactors \
  Erdos396ReversedAdjacentFactors Erdos396QuarticObstructions \
  OddSquareResidues ScaledOddFactor; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
python3 "$proof_dir/verify-counts.py"
python3 "$proof_dir/verify-quartic-pairs.py"
python3 "$proof_dir/verify-opposite-offsets.py"
```
