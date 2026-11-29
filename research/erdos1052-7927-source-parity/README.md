# The source of 7927 in the eight-to-ten repeated-prime branch

Let $n$ be unitary perfect and let $S$ be its repeated odd prime divisors. In the registered branch, 7927 divides $n$ to exponent one. The other required odd primes are 3, 5, 7, 19, 31, 223, 991 and 1783. The branch excludes every other odd prime below 1899. With $|S|\ge8$, admissibility gives $2101|S|+6299\le4p$ for each $p\in S$, so every repeated prime is at least 5777. All nine required odd primes are therefore simple.

The unitary product identity gives a unique prime $q$ for which $7927\mid (q^{v_q(n)}+1)$. This source has odd exponent, is different from 2, and is one modulo six. The two source alternatives are

- If $q$ is simple, then $q\ge19{,}278{,}463$. Below $30{,}106{,}745$, the only candidate is $19{,}278{,}463$. Its shift equals $2^7\cdot19\cdot7927$, so it is simultaneously the unique source of 19.
- If $q$ is repeated, then $q^{v_q(n)}\ge7{,}738{,}787{,}715{,}412{,}653{,}271$. Its factor in the repeated-prime abundance product is consequently at most $1+1/7{,}738{,}787{,}715{,}412{,}653{,}271$.

## Source restrictions

The order of 2 modulo 7927 divides the odd number 1321, which excludes the binary source. Since $7927-1=2\cdot3963$, the congruence $q^e=-1$ modulo 7927 forces $e$ to be odd. If $1321\nmid e$, the order of $-q$ divides 3. Its only possible residues for $q$ are 7926, 3760 and 4168. If also $3\nmid e$, only 7926 remains.

The required shifts $5+1$, $19+1$, $223+1$, $991+1$, $1783+1$ and $7927+1$ already supply 3, 5, 7, 31, 223 and 991, respectively. Each of those six primes occurs with exponent one in $n$, so no additional component contains it. The allowable small prime divisors of the source component are 2, 19 and 1783, and $19^2$ is excluded. A base congruent to two modulo three with odd exponent would supply 3. Primality and exclusion of the core imply $q\equiv1\pmod6$.

## Finite bounds

For a simple source below $2\cdot7927\cdot1899-1$, write $q+1=2^t\cdot7927\cdot m$ with $m$ odd. The restrictions give $m\in\{1,19,1783\}$ and $t$ odd with $t<12$. Lean checks the finite cases with explicit composite divisors.

For a repeated source with $1321\nmid e$ and $3\mid e$, both $q+1$ and $q^3+1$ divide $q^e+1$. The three residues and $q\equiv1\pmod6$ give progressions with first terms 15853, 27541 and 27949 and common difference 47562. Every term strictly below 1977991 is composite or has a forbidden factor in one of those two shifts. If $3\nmid e$, the simple-shift bound applies to $q+1$ instead. If $1321\mid e$, the large exponent and the existing base bound $q\ge5777$ give a larger prime power. These cases give the common lower bound $1977991^3$.

The uniform bound on the binary exponent in the registered hypothesis remains open.

## Verification

The application uses the previously checked valuation identity in `UnitaryBalance.lean`. Build that dependency as described in the pinned companion and make its modules available on `LEAN_PATH`. Then compile `Modular`, `ShiftBounds`, `RepeatedBounds` and `Application` in the formal-conjectures environment pinned in `verification.json`. Run `python3 replay.py` to independently verify the modular roots, the composite witnesses and the numerical bounds. [Pinned valuation companion](https://github.com/CataP97/open-math-agents/tree/dc3d55f29ba03887633b5cfd6b3a606a1a89bbea/research/erdos1052-fermat-128-coupled-supply)
