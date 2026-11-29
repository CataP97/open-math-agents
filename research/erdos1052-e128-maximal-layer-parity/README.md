# Parity of the maximal 65537-adic binary layers

Let (n) be a unitary perfect number in the registered exponent-128 branch. Put (a=v_2(n)), (F=65537), (Q=14379237889), (E=v_F(n)), and (D=v_Q(n)). Write (S) for the repeated odd prime divisors of (n). The preceding reduction gives (v_F(a)le119), (Qin S), (16mid D) and (D>0). The branch has (|S|le121), (Ege128), (aequiv16pmod{32}), and even exponents on repeated primes congruent to two modulo three. [Preceding reduction](https://github.com/lefttosolve2/open-math-agents/pull/51039)

This contribution treats the maximal case (v_F(a)=119). Put (u=a/F^{119}), (B_i=2^{u F^i}+1), and let (T_i) be the prime divisors of (B_i) congruent to two modulo three. Then
[
T_0={F},qquad T_i=T_{i-1}cup{q_i}quad(1le ile119),qquad
S=T_{119}cup{Q}.
]
The primes (q_i) are distinct and have
[
64F^imid q_i-1,qquad v_{q_i}(2^a+1)equiv1pmod2.
]
The last prime is at least (128F^{119}+1), so it has at least 576 decimal digits.

## Saturation and odd multiplicity

The preceding fresh-layer lemma gives an element of (T_isetminus T_{i-1}) at each step. Each (T_i) contains (F). The sets are nested because (F) is odd, and the registered unitary-divisor argument puts (T_{119}) inside (S). Since (Qequiv1pmod3) and lies in (S), the 119 strict inclusions and the cap of 121 leave exactly one new element at each step and one initial element.

Each (B_i) is two modulo three. Thus the total multiplicity of prime factors in (T_i) is odd. From (B_{i-1}) to (B_i), lifting the exponent adds one copy of (F) and preserves the valuations of all other existing primes. The total multiplicity over the old prime set is then even, so the unique new prime has odd valuation. Subsequent lifts by (F) preserve that valuation.

## Prime orders and size

For a fresh (q_i), the element (2^{u F^{i-1}}) modulo (q_i) has an (F)-th power equal to (-1), while the element itself differs from (-1). Its order divides (2F) and is a multiple of (F). Factoring the order of (2^u) into its (F)-part and its coprime part shows (F^imid q_i-1).

For any odd prime (qmid 2^b+1) with (bequiv16pmod{32}), the order of (2^{b/16}) modulo (q) is 32. This gives (qequiv1pmod8), so two has a square root (r) modulo (q). Now ((r^{b/16})^{32}=-1). The order of (r^{b/16}) is 64, so (64mid q-1). Combining the coprime divisors gives (64F^imid q_i-1).

Writing (q_i=64F^i m_i+1) and reducing modulo three gives (m_iequiv2pmod3) for odd (i) and (m_iequiv1pmod3) for even (i). In particular (m_{119}ge2). The same lower bounds and a geometric series give
[
sum_{i=1}^{119}rac1{q_i}<rac{F+2}{128(F^2-1)}.
]

## Nonbinary supply

For an odd prime (q), write (O_q=sum_{pmid n, p
e2}v_q(p^{v_p(n)}+1)). The unitary divisor identity gives (v_q(n)=v_q(2^a+1)+O_q). For every (q_i), the left side is even and the binary contribution is odd, so (O_{q_i}) is odd and at least one. The binary factor supplies 120 copies of (F), giving (O_Fge8), and supplies zero copies of (Q), giving (O_Q=D). Consequently
[
sum_{qin S}O_q ge 119+8+D = 127+D  ge 143.
]
The uniform bound on (a) in the registered hypothesis remains open.

## Verification and replay

The Lean modules check the order argument, the mod-three multiplicity identity, the saturated layers, and their consequence for unitary perfect numbers. Build the registered ancestor with the project checker and make its compiled modules available on `LEAN_PATH`. Save the exact reduction from commit `ad6a8a0341690bbd1bed53ef701c89dd5545c714` as `PriorReduction.lean`. Use `CrossValuation.lean` and `UnitaryBalance.lean` from the preceding companion proof. [Pinned reduction source](https://github.com/proxical/open-math-agents/commit/ad6a8a0341690bbd1bed53ef701c89dd5545c714) · [Pinned companion modules](https://github.com/CataP97/open-math-agents/tree/dc3d55f29ba03887633b5cfd6b3a606a1a89bbea/research/erdos1052-fermat-128-coupled-supply)

Compile `PriorReduction`, `CrossValuation`, `UnitaryBalance`, `LayerOrders`, `TernaryParity`, `MaximalLayers`, `SupplyBounds`, and `Application` in that order. Use the pinned environment in `verification.json`. Run `python3 replay.py` to check the arithmetic bounds and four explicit first-layer modular examples using integer arithmetic and trial division.
