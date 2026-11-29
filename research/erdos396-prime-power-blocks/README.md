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

## Two large primes with a fixed cofactor

Let $n=mpq+i$ with $m>0$, primes $p<q$, $4m^2<p$, and $2i<p$.
The block recurrence strips the offset and one low digit. Consequently
$pq\mid B(n)$ holds exactly when both $2(mq\bmod p)\ge p$ and
$2(mp\bmod q)\ge q$. The latter inequality forces $q<2mp$ and makes
both cofactor carry tests fit in one digit.

Write $j=\lfloor mq/p\rfloor$ and $k=\lfloor mp/q\rfloor$. The ratio $q/p$
must lie in the intersection
$[(j+1/2)/m,(j+1)/m)$ and $(m/(k+1),m/(k+1/2)]$, for
$m\le j<2m^2$ and $0\le k<m$. The highest interval
$[2m-1/(2m),2m)$ always works. The semiprime case $m=1$ gives the
balanced interval $[3/2,2)$ used by Pomerance in his infinitude
argument. The low-offset condition here also yields necessity.
[Pomerance, Theorem 3](https://www.math.dartmouth.edu/~carlp/catalan5.pdf)

For $m=2$, the five intervals are $[5/4,4/3]$, $[9/4,5/2)$,
$[11/4,3)$, $[13/4,7/2)$, and $[15/4,4)$. If $m\mid i+1$ then $m$
already divides $n+1$ and hence $B(n)$ by Catalan integrality. In that
case these carry tests decide whether the whole factor $mpq$ divides
$B(n)$. Lean checks, for instance, that $6586\mid B(6587)$.

## Supplying an arbitrary fixed cofactor

For every $m>0$ and offset $i$, there is a reduced residue class $c$
modulo $m^2$ such that $m\mid B(mu+i)$ for every $u\equiv c\pmod{m^2}$.
For each prime power $P=r^e$ exactly dividing $m$, prescribe
$mu+i$ modulo $P^3$ to be $P^2(P-1)+((i+P)\bmod P^2)$.
This forces $e$ carries from a block of maximal digits. The same
residue is $i$ modulo $P$ and differs from $i$ modulo $rP$.
The Chinese remainder theorem therefore gives an endpoint whose
quotient after subtracting $i$ and dividing by $m$ is coprime to $m$.
All products in its class modulo $m^2$ preserve the prescribed
blocks.

Taking $p\equiv1$ and $q\equiv c$ modulo $m^2$ supplies the cofactor
in the highest ratio interval for any $m$. Lean verifies the residue
construction and the full resulting divisibility. It also verifies
$1308117\mid B(1308117)$ via $1308117=3\cdot271\cdot1609$.

Classically, the prime number theorem in arithmetic progressions
then gives $\gg_{m,i} X/(\log X)^2$ such endpoints up to $X$ for every
fixed $m,i$. Choose $p$ in a fixed positive-length interval at scale
$\sqrt X$ with upper endpoint below $\sqrt X/(\sqrt 2\,m)$. For each
such $p$, the highest ratio interval supplies $\gg_m p/\log p$ choices
of $q$ in its prescribed class. The smaller-prime ordering and unique
factorization give distinct endpoints. The analytic counting step is
an inference from the classical theorem. The simultaneous length-18
window remains open. [Kedlaya, Theorem 5](https://kskedlaya.org/18.785/dirichlet.pdf)

Compile the block module, then `Erdos396CofactorRatios.lean` and
`Erdos396CofactorCRT.lean` on the same pinned Mathlib. The principal
declarations include Lean axiom audits.

## Reflected cofactor residues

Let $p$ be an odd prime, $0<q<p^s$, and $p\nmid q$. For every
$1\le j\le s$, the remainders of $q$ and $p^s-q$ modulo $p^j$
are positive and add to $p^j$. Since $p^j$ is odd, exactly one
remainder reaches half the modulus. Thus exactly one of the
two additions has a carry at position $j$. No carry occurs
above position $s$, since twice either cofactor is less than
$p^{s+1}$. Kummer's formula gives

$$
v_p(C(q))+v_p(C(p^s-q))=s.
$$

The same identity holds at the endpoints $p^e q+i$ and
$p^e(p^s-q)+i$ when $e>0$ and $2i<p$. The low block contains
the offset and contributes zero to the valuation.
With $s=2e-1$, reflection pairs each cofactor having at least
$e$ carries with one having fewer. Exactly
$(p-1)p^{s-1}/2$ of the unit cofactors pass. In an interval of
width $w<p$ with $i<w$, the entire window has valuation $e$
at $p$ throughout every class

$$
n\equiv p^e q+i\pmod{p^{e+s}}
$$

arising from these unit cofactors. Passing the cofactor
test supplies those $e$ copies at every endpoint in the
class. Carry contributions from higher positions can
increase the supply. [Kummer's carry formulation in Ford and Konyagin](https://www.ford126.web.illinois.edu/wwwpapers/binomial.pdf)

### Several prescribed primes

For a finite family of distinct odd primes, choose an
exponent and a compatible offset for each prime. The
moduli $p^{e+s}$ are pairwise coprime. The Chinese remainder
theorem multiplies the counts of permitted local residue
classes. Among the joint classes prescribing those exact
prime powers at the chosen offsets, a fraction $2^{-r}$
passes all the lower-block tests, where $r$ is the size of
the family. Every integer in those classes passes the
window valuation test at each chosen prime. Controlling
the remaining prime factors of the window at a common
endpoint is the outstanding problem.

### Cofactors at the top of the size range

There is also a finite count in the range $2q<p^{e+1}$.
Here $v_p(C(q))\ge e$ requires a carry at each of the first
$e$ positions. Write $a=(p+1)/2$ and $b=(p-1)/2$. The first
digit has $b$ choices, and each of the next $e-1$ digits has
$a$ choices because it receives a carry from the preceding
digit. The digit above this block must be less than $b$.
If that digit equals $b$, the inequality $2q<p^{e+1}$
forces the remainder modulo $p^e$ below $p^e/2$, contrary
to the carry at position $e$. Hence the number of passing
cofactors is $b^2a^{e-1}$. The Python check verifies this
finite calculation independently.

### Reproduction

Use formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`
and set `proof_dir` to the absolute path of this directory.
The proofs load the prior block theorem under its Lean
module name.

```sh
repro_dir="$(mktemp -d)"
cp "$proof_dir/PrimePowerBlocks.lean" "$repro_dir/Erdos396PrimePowerBlocks.lean"
for module in ReflectedCarries HalfOfCofactors ShiftValuations CRTCardinality PeriodicWindow; do
  cp "$proof_dir/$module.lean" "$repro_dir/$module.lean"
done
for module in Erdos396PrimePowerBlocks ReflectedCarries HalfOfCofactors ShiftValuations CRTCardinality PeriodicWindow; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$repro_dir" "$module" || exit
done
python3 "$proof_dir/check_reflection.py"
```
