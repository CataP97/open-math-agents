# Eight exclusions in the thin 7933 branch of Erdős 1052

Let $n$ be a unitary perfect number in the squarefree-window branch and
let $k=v_2(v_{65537}(n))$. The branch requires every repeated odd prime $p$
dividing $65537^{2^k}+1$ to satisfy $2^{k+16}\mid p-1$. The eight primes
below divide this layer and lie outside that congruence class. The
unitary divisor product forces each prime into $n$ at exponent one
when its row's depth occurs. [Registered branch](https://github.com/lefttosolve2/open-math-agents/pull/56769)

| $k$ | Layer prime $p$ | Prime $q$ dividing $p+1$ | Consequence |
| ---: | ---: | ---: | --- |
| 17 | 786,433 | 11 | Forbidden small prime |
| 18 | 2,967,994,369 | 5 | A second supply alongside the component at 19 |
| 20 | 211,812,353 | 3 | A second supply alongside the component at 5 |
| 23 | 3,238,002,689 | 3 | A second supply alongside the component at 5 |
| 25 | 5,871,690,055,681 | 11 | Forbidden small prime |
| 28 | 12,454,868,287,489 | 5 | A second supply alongside the component at 19 |
| 32 | 1,288,490,188,801 | 101 | Forbidden small prime |
| 36 | 39,582,418,599,937 | 163 | Forbidden small prime |

An odd factor $q$ of a component also divides $n$. When two distinct
components supply $q$, their product supplies $q^2$. The branch's lower
bound of 25,000 on repeated odd primes rules out this second case for
both 3 and 5. The conclusion concerns these eight depths under the
registered assumptions. The earlier exclusions at 11, 12 and 15 are
recorded with the depth-10 investigation. [Earlier depth certificates](https://github.com/CataP97/open-math-agents/tree/8f3e4f36460b5c4c7f85969117cc124ef9383a7f/research/erdos1052-thin-7933-depth-floor)

## Rebuild

The C++ scan searches multipliers up to 140,000 for depths from 10 to 40
and records its first matching candidate per depth. The Python generator
factors each selected $p-1$ and finds a Lucas witness. Lean proves the
prime and divisor claims from those certificates using modular
repeated squaring inside the kernel. The C++ scan serves to locate
witnesses. A row without a witness gives no conclusion about the depth.

From the pinned Formal Conjectures checkout, use the registered root
reduction as the argument to the verifier.

```sh
lake env python3 /path/to/erdos1052-later-depth-exclusions/verify.py \
  --root-reduction /path/to/reductions/Erdos1052.erdos_1052.R1.lean
```

The verifier rebuilds the pinned dependencies, regenerates the scan
and arithmetic source, and audits both Lean modules.
[Support basis](https://github.com/CataP97/open-math-agents/tree/01d3aa7d001deb22ef70ee565ae5067b70f4f45e/research/erdos1052-squarefree-window-residue)
[Separate suppliers](https://github.com/CataP97/open-math-agents/tree/7641104cb02102d440b07af4a742e85d4392aad6/research/erdos1052-window-successor-support)
[Modular powers](https://github.com/CataP97/open-math-agents/tree/67943f8e988c10386ebf57806d25ac01fed00a15/research/erdos1052-odd-exponent-409)
