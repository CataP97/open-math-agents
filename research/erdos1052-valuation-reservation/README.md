# Reserving odd-prime valuations in Erdős 1052

Let $n$ be unitary perfect. Its component at a prime divisor $p$ is
$1+p^{v_p(n)}$. Suppose the product from a batch of components is
divisible by $q^d$ for an odd prime $q$. If a disjoint batch $T$ supplies
$q$ once or more from each component, Lean proves

$$d+|T|\le v_q(n).$$

This also counts the members of the other batch with $q\mid p+1$ and
odd exponent $v_p(n)$. If the first batch supplies the full valuation
$q^{v_q(n)}$, no other component can supply $q$. More generally, if
$q\mid p^m+1$ and $v_p(n)=ma$ in the other component, $a$ is even.
[Unitary component basis](https://github.com/CataP97/open-math-agents/tree/7641104cb02102d440b07af4a742e85d4392aad6/research/erdos1052-window-successor-support)

In the thin 7933 branch, the primes 3, 5 and 19 have exponent one.
The component at 5 supplies the whole factor of 3, and the component
at 19 supplies the whole factor of 5. The following constraints apply
to every prime divisor $p$.

- If $p\equiv2\pmod3$ and $p\ne5$, then $v_p(n)$ is even.
- If $p\equiv4\pmod5$ and $p\ne19$, then $v_p(n)$ is even.
- If $p\equiv\pm 2\pmod5$, then $v_p(n)\not\equiv2\pmod4$.
- If $p\equiv2\pmod3$ and $p\equiv\pm2\pmod5$, then $4\mid v_p(n)$.

The third constraint uses that $5\mid p^2+1$ in these residues. An
exponent congruent to 2 modulo 4 would supply a second factor of 5.

From the pinned Formal Conjectures checkout, run the verifier with the
signed support packages in sibling directories.

~~~sh
lake env python3 /path/to/erdos1052-valuation-reservation/verify.py \
  --root-reduction /path/to/reductions/Erdos1052.erdos_1052.R1.lean
~~~
