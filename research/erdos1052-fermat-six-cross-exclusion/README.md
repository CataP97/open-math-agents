# Excluding direct transfers between the two Fermat-six factors

Let $a=v_2(n)=64m$ with $m$ odd in the registered thin-kernel branch of Erdős #1052. Write

$$P=274177,\qquad Q=67280421310721,\qquad PQ=2^{64}+1.$$

The branch requires $P$ to be repeated and permits only $2,3,5,7,19,31,223,607,3967,7933$ among primes below 20699. Let $S$ denote the repeated odd primes. The results use the branch's lower product bound $\prod_{r\in S}(1+5/r)>6001/6000$, the floor 25000, and $|S|\le54$. [Registered hypothesis](https://github.com/lefttosolve2/open-math-agents/blob/826ed8685aa8ed3f14dba253852e93eff342af74/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R3.H2.R1.lean) · [Fermat factor record](https://www.fermatsearch.org/factors/faclist.php)

## Both directions force an excluded prime

The order of $P$ modulo $Q$ is $Q-1$ and the order of $Q$ modulo $P$ is $P-1$. A power equal to $-1$ has exponent an odd multiple of the corresponding half-order. For $P$ modulo $Q$, the half-order is $33640210655360=640\cdot52562829149$, and $P^{640}\equiv-1\pmod{14081}$. For $Q$ modulo $P$, the half-order is $137088=896\cdot153$, and $Q^{896}\equiv-1\pmod{10753}$. Therefore

$$Q\mid P^e+1\Longrightarrow14081\mid P^e+1,\qquad
P\mid Q^e+1\Longrightarrow10753\mid Q^e+1.$$

The unitary product identity sends both excluded odd factors into $n$, so both direct transfers are impossible. If $B_r$ is the valuation at $r$ supplied by all components other than $2,P,Q$, lifting the exponent then gives

$$v_P(n)=1+v_P(m)+B_P,\qquad v_Q(n)=1+v_Q(m)+B_Q.$$

## Restricting the two-adic exponent

If any of $3,13,31,23,55$ divides $m$, the binary factor $2^{64m}+1$ respectively contains $769,3329,7937,11777,14081$. This excludes each of these five divisors of $m$ under the small-prime hypothesis.

The components at $3$ and $5$ are simple because of the repeated-prime floor. The successor $5+1$ supplies the entire valuation at $3$. Hence every other prime component congruent to two modulo three has even exponent. This applies to $Q$, so $Q\in S$. Successors at $Q$ also force the forbidden primes 13, 17 and 449 at exponents congruent to 2 mod 4, 4 mod 8 and 16 mod 32 respectively. Exponent 40 forces 401. In particular $8\mid v_Q(n)$.

If $Q^k\mid m$, each of the $k$ noninitial layers of the seed $(2^{64})^{Q^k}+1$ has a fresh prime congruent to two modulo three. Its prime minus one is divisible by the corresponding power of $Q$. Together with $Q$, these give $k+1$ distinct repeated primes at least $Q$. If $k=52$, adjoining $P$ uses all 54 places and contradicts the lower product band, since

$$ (1+5/P)(1+5/Q)^{53}<6001/6000.$$

Thus $v_Q(m)\le51$. If no outside component supplies $Q$, the ledger gives $v_Q(n)=1+v_Q(m)\le52$. The exponent restrictions leave $v_Q(n)\in\{8,24,32\}$, or $v_Q(m)\in\{7,23,31\}$. If $Q$ does not divide $m$, outside components supply at least seven copies of $Q$. Controlling the remaining prime factors of $m$ is still needed for the registered uniform bound on $a$.

## Exclusions from the residue-two reciprocal mass

The branch also limits the total reciprocal mass of repeated primes congruent to two modulo three to less than $1/74991$. Every prime in this class beyond $5$ that divides any component successor enters $S$, since $5+1$ exhausts the valuation at $3$. A member at most $74991$ would by itself violate the mass bound. Thus the binary seed excludes $91,157,181,223,235$ as divisors of $m$, with witnesses $23297,40193,46337,57089,60161$ respectively. Both odd successors also exclude exponents congruent to $16384$ modulo $32768$ because they would force $65537$.

## Verification

Use Lean 4.33.1 with the project's pinned Mathlib and formal-conjectures revisions. Build `Erdos1052Pocklington.lean` and `Erdos1052SeedAmplification.lean` from the companion source. Compile `FermatSixOrders`, `CrossExclusion`, `FermatSixBalance`, `LayerCap`, `RegisteredFermatSix`, and `ResidueMass` in that order. Run `python3 replay.py` for the independent modular and rational checks over 2320 excluded odd primes and 3709 residue-two primes. `build-certificate.py` regenerates the numerical order proofs. [Pinned companion source](https://github.com/CataP97/open-math-agents/tree/dabd2e6d243a559f4e1fa56f90cf768dfd0e9639/research/erdos1052-fermat-kernel)
