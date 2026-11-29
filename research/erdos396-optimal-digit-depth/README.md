# Optimal finite digit depth for Erdős 396

The digit step R5 charges a prime $p$ the cost
$$C_{T,p}(R)=\bigl(\lfloor T/p^{R+1}\rfloor+1\bigr)\lfloor(p+1)/2\rfloor^R.$$
Here $T$ is the number of progression parameters and $R$ is the
number of extra digits used in the count. The checked optimum is
attained at one of two consecutive depths
$$\max(\lfloor\log_p T\rfloor-1,0),\qquad \lfloor\log_p T\rfloor.$$
For $T=0$ use depth zero.

Write $b=\lfloor(p+1)/2\rfloor$, $q=\lfloor T/p^{R+1}\rfloor$,
and $m=\lfloor q/p\rfloor$. While $m\ge1$, the inequality
$b(m+1)\le pm+1\le q+1$ shows that another digit cannot
increase the cost. Once the quotient is zero, the remaining costs
are powers of $b$ and are nondecreasing. The one transition between
these ranges gives the two choices. The usual last-complete-block
depth always costs at most twice the exact optimum.

For $p^2>T$ the optimal cost is exactly
$$\min\{\lfloor T/p\rfloor+1,\lfloor(p+1)/2\rfloor\}.$$
For odd primes with $p^2>2T$, the first term is the minimum.
Consequently a proposed cutoff $Y$ must pay the full unrefined sum
over primes $B<p\le Y$ with $p^2>2T$, in addition to the square
loss. Lean checks the example with window width 4, $M=5$, $B=13$,
$T=500$, and $Y=47$. The square loss is 356 and the wide-band
digit cost alone is 200. Their sum exceeds 500.

The optimized digit loss removes the function $R$ from the exact
fixed-progression statement R5.H3. A uniform-in-$M$ version is
equivalent to R2.H2. The reverse transfer uses the merged digit
lemmas and R5's `digit_step`, and the forward transfer chooses
$Y=B$. The remaining input is a set of compatible parameters
large enough to exceed the optimized finite loss. [R5 source](https://github.com/lefttosolve2/open-math-agents/blob/843984aab214b6feaebc7e47c6ea32eebdccdc67/reductions/Erdos396.erdos_396.R5.lean)

## Verification

Use the pinned Lean 4.33.1 Formal Conjectures environment.
Run `python3 prepare-deps.py <project checkout> <dependency directory>`
to extract the two original reductions and the merged proofs of R5.H1
and R5.H2. The script verifies their source hashes and gives the two
proof declarations distinct names for joint import. With the
dependency directory on `LEAN_PATH`, compile the two `OMAReductions`
modules, followed by `DigitH1` and `DigitH2`.

Build `DepthMinimum.lean` and then `Frontier.lean` with warnings
as errors and both directories on `LEAN_PATH`. Save the module
outputs as the corresponding `.olean` files and the axiom messages
as the corresponding `.log` files. Run `python3 replay.py` to check
the finite costs independently.
