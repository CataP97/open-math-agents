# Packing bound for simple shifts with an odd square factor

This contribution concerns the [square support in the registered H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R1.H2) of Erdős #1052.

For a unitary perfect integer $n$, let $P$ be the set counted by H2.
It contains the odd primes $p$ whose square divides $q+1$ for a simple odd
prime factor $q$ in the step. Let $D$ contain the simple prime factors $q$
that supply at least one such square. Write $U=\prod_{p\in P}p$,
$Q=\prod_{q\in D}q$, and $a=v_2(n)$. When $P$ is nonempty, put $r=\min P$.

Lean proves

$$
Q\ge 2U^2-1,\qquad
\exists k\text{ odd},\quad k\ge r,\quad 2^a U^2 Qk\mid n .
$$

Consequently $n\ge r\,2^aU^2(2U^2-1)$. With $m=|P|$ and
$L_m=3\cdot5\cdots(2m+1)$ this gives the explicit bound

$$
3\cdot 2^a L_m^2(2L_m^2-1)\le n.
$$

The donor and recipient primes all divide $n$ and are disjoint, so the
number of odd prime factors bounds their joint size. Since the donor set
is nonempty, $m\leq a$. Replacing $2^a$ by $2^m$ gives a numerical bound
on the exact H2 count in terms of $n$ alone. The uniform bound remains open.

## Why the extra factor occurs

Every recipient square divides one of the half-shifts $(q+1)/2$. The
distinct primes make their product of squares divide the product of all
half-shifts. The inequality $(q+1)(t+1)\le 2(qt+1)$ for positive odd
integers gives $2U^2\le Q+1$.

Every $q\in D$ supplies the square of some $p\ge r$, so $q+1\ge2r^2$.
If $v_r(n)\ge3$, an extra factor $r$ is already present. When
$v_r(n)=2$, the separate shift $r^2+1$ has odd part $(r^2+1)/2$. This
odd part is smaller than every donor and is at least $r$. The unitary
product identity allocates it in addition to the recipient squares.
The factors in $D$ are distinct simple primes and are coprime to this
additional odd part.

## Verification

Run the following from a pinned Formal Conjectures checkout with its Mathlib
cache and Lean toolchain, passing the absolute path to this folder.

    lake env python3 /path/to/verify.py
    python3 /path/to/replay.py

The included upstream reduction file fixes the product identity used by
the exact adapter. Its author is adammcarter.
[Product identity source](https://github.com/lefttosolve2/open-math-agents/blob/1adb10d57cbb97994e54961231869bf0f0864575/reductions/Erdos1052.erdos_1052.R1.lean)
