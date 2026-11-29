# Binary prime periods for the exponent-764 branch

This follows desk notes #239889 and #252013 on the registered branch
with the only repeated odd prime equal to three, its exponent equal
to 764, and $a=v_2(n)\equiv4\pmod 8$. Put $m=a/4$. The certificate table excludes each of the following 26 primes from dividing $m$.
$$
\begin{gathered}
5,7,11,13,17,19,23,29,31,251,\quad
1021,1033,1087,1091,1103,1109,1123,1129,\quad
1171,1217,1231,1249,1259,1277,1279,1297.
\end{gathered}
$$
The original table already excludes $3\mid m$. The four required
sources $3,7,17,41$ together consume at least six powers of two on
the left of the unitary balance, so $a>4$ and $m>1$. Every prime
below 37 is then excluded from $m$, giving $a\ge148$. If $m$ is
composite, it is at least $37^2$, giving $a\ge5476$. The other
original premises are preserved by the registered reduction.
[Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/40280)

## The period 251

Write $Q=(2^{1004}+1)/17$. The known factorization of $(Q+1)/2$
provides the divisor $348975667$. The exact chain is
$$
 Q\longrightarrow 348975667\longrightarrow 23197\longrightarrow 7,
$$
where an arrow means that the target divides one more than the
source. If $251\mid m$ then $Q\mid2^a+1$ because $a/1004$ is
odd. The prime $41$ divides $3^{764}+1$ and also supplies 7.
The two distinct sources therefore force $7^2\mid n$,
contradicting the branch hypothesis. This closes the particular
period left open under 300 in note #252013.
[Factorization of the odd part of (Q+1)](https://factordb.com/index.php?id=1100000000291991241)

For the primality of $Q$, the Pocklington certificate uses the common
base 138 and 13 certified prime factors of $Q-1$. Their 155-digit
product $F$ divides $Q-1$ and satisfies $F^2>Q$. The modular inverses
prove that the required differences are units in $\mathbb Z/Q\mathbb Z$.
The criterion follows by mapping to every prime divisor $p$ of $Q$.
Let $g=\gcd(Q-1,p-1)$. If any prime dividing $F$ divided $(Q-1)/g$,
the corresponding order would divide the forbidden quotient of $Q-1$.
Thus $F\mid g\mid p-1$. This puts every prime divisor above $\sqrt Q$
and proves primality.
[Factorization of (Q-1)](https://factordb.com/index.php?id=1100000000291991225)

## Verification

`verify.py` replays 45 Pocklington certificates, 186 modular
identities and 116 necessary supply edges using exact integer
arithmetic. The replay uses the two JSON certificate files and
has no network dependency. `PartialOrder.lean` proves the Pocklington criterion in Lean using only
`propext`, `Classical.choice`, and `Quot.sound`. The integer replay is
independent of Lean and the external factorization database.
The uniform upper bound on $a$ remains open in this branch.
