# At least three extra simple odd primes in the thin 7933 branch

Suppose $n$ is unitary perfect, the nine mandatory odd primes
$3,5,7,19,31,223,607,3967,7933$ occur at exponent one, and the set $S$
of repeated odd primes satisfies $p\ge25{,}000$ and
$\prod_{p\in S}(1+5/p)\le5001/5000$.

The product bound gives $\sum_{p\in S}5/p\le1/5000$. Since every
exponent in $S$ is at least two,

$$\sum_{p\in S}p^{-v_p(n)}\le1/625{,}000{,}000.$$

For any finite nonnegative sequence with sum $A$ the product of
the factors $1+x$ satisfies $(1-A)\prod(1+x)\le1$. Applying this
inequality and the exact unitary factorization identity bounds the
contribution of the remaining simple odd primes from both sides.
When $v_2(n)\ge23$, that interval is

$$\frac{1073818813}{1073741824}
  \frac{1-1/625000000}{1+2^{-23}}
  \le \prod_{p\ \mathrm{extra\ simple}}(1+1/p)
  \le \frac{1073818813}{1073741824}.$$

With at most two extra simple primes, their smallest member $p$
must lie from 13,947 through 28,000. The components at the mandatory
primes have already supplied the factors $3,5,7,19,31,3967$.
An odd divisor of $p+1$ is less than $p$ and less than the repeated-prime
floor, so its only possible prime values are $223,607,7933$.
The exact power-of-two table leaves $p=19{,}423$.

The mass of that one prime is too small. A second prime would have to
lie from 49,468 through 49,765. Its odd successor factors could only
belong to $\{223,607,7933,19423\}$. No number in this interval has the
required successor. Thus at least three extra simple odd primes are
needed when $v_2(n)\ge23$.
[Mandatory-prime and reciprocal basis](https://github.com/CataP97/open-math-agents/tree/7641104cb02102d440b07af4a742e85d4392aad6/research/erdos1052-window-successor-support)

The arithmetic replay checks the interval edges and the successor
restrictions independently. It also tests the separate fixed depths
16 through 22 using the sharper depth-specific interval and the
reserved-factor parity rules. Those seven additional checks are
computational.

From the pinned Formal Conjectures checkout, use the signed packages in
sibling directories and the registered root reduction.

~~~sh
lake env python3 /path/to/erdos1052-thin-simple-mass/verify.py \
  --root-reduction /path/to/reductions/Erdos1052.erdos_1052.R1.lean
~~~
