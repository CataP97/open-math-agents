# Squared semiprime rows in Erdős #396

For a prime pair \(p<q\), put \(A=(pq)^2\). There are infinitely many pairs for which the two following row conditions hold simultaneously at their respective endpoints:
\[
    A\mid \binom{2(A+5)}{A+5},
    \qquad
    5A\mid \binom{2(5A+1)}{5A+1}.
\]
For example \((p,q)=(113,151)\) works. More precisely, fix \(h=\sqrt{4X/3}/64\). For large \(X\), all the prime pairs in
\[
X\le p\le3X/2,\qquad p\equiv113\pmod{720},\qquad
4p/3<q\le4p/3+h,\qquad q\equiv151\pmod{720}
\]
satisfy both divisibilities, and their number is asymptotic to
\[
\frac{Xh}{2\varphi(720)^2(\log X)^2}.
\]

The two forms come from the seven-row trace window. For odd \(m\), the endpoint \(N=L_{2m}+3\) satisfies \(N-5=L_m^2\) and \(N-1=5F_m^2\). The pair construction treats the two square row shapes with free prime pairs. The relation between \(L_m\) and \(F_m\) at a common index, and the other five rows, remain additional conditions for a full trace-window construction. [Seven-row window](https://github.com/Dolcruz/open-math-agents/blob/4859f362401e6c650e97eff0817bd435236dbc1c/research/erdos396/power-families/Erdos396FibonacciWindow.md)

## Exact carry criterion

Write \(B(n)=\binom{2n}{n}\). For any prime \(p\), \(t\ge1\), and \(2i<p\), the expansion of \(p^t x+i\) has the low block \(i\) followed by the digits of \(x\). Doubling the low block produces no carry. Therefore
\[
v_p(B(p^t x+i))=v_p(B(x)).
\tag{1}
\]
In particular for \(n=c(pq)^2+i\), \(2i<p<q\), the supplies at \(p,q\) are the supplies of \(c q^2\) and \(c p^2\) in their respective bases.

If \(q^2\) divides \(B(n)\), the cofactor \(c p^2\) must supply at least two carries. This forces \(q^2\le2 c p^2\). When \(p>4c^2\), this bound also gives \(2c q^2<p^3\) and \(2c p^2<q^3\). There are only two eligible carry slots in either base. Consequently, under \(p>4c^2\), the exact criterion for \((pq)^2\mid B(n)\) is
\[
\begin{array}{ll}
p\le2(cq^2\bmod p),&p^2\le2(cq^2\bmod p^2),\\
q\le2(cp^2\bmod q),&q^2\le2(cp^2\bmod q^2).
\end{array}
\tag{2}
\]
In the reverse direction, the fourth inequality supplies \(q^2\le2 c p^2\), so the same three-digit cutoff applies.

With \(u=q^2/p^2\), the two second-slot inequalities in (2) say \(\{cu\}\ge1/2\) and \(\{c/u\}\ge1/2\). Their intervals are the intersections
\[
 \left[\frac{2j+1}{2c},\frac{j+1}{c}\right)
 \ \,\cap\,\left(\frac{c}{k+1},\frac{2c}{2k+1}\right],
 \qquad j=\lfloor cu\rfloor,\quad k=\lfloor c/u\rfloor.
\]
For \(c=1\) their exact condition is \(3/2\le u<2\). Checking the first-slot inequalities remains necessary.

## A common pair of progressions

Take \(p\equiv113\pmod{720}\) and \(q\equiv151\pmod{720}\), and put \(d=3q-4p\). Use the sufficient conditions
\[
p>100,\qquad 0\le d,\qquad 50q\le67p,\qquad 10d^2\le p.
\tag{3}
\]
The two identities for the first slots are
\[
\frac{q^2}{p}=\frac{24q-16p}{9}+\frac{d^2}{9p},
\qquad
\frac{p^2}{q}=\frac{24p-9q}{16}+\frac{d^2}{16q}.
\]
The chosen residue classes give fractional parts \(7/9,9/16\) in the uncorrected terms. After scaling by five they give \(8/9,13/16\). The error bounds in (3) keep all four corrected fractional parts in \([1/2,1)\), so the first slots carry.

For the second slots, \(16/9\le u\le4489/2500\). Thus \(u\in[3/2,2)\), \(5u\in[8.5,9)\), and \(5/u\in[2.5,3)\). These give both second slots for \(c=1\) and \(c=5\). Finally \(p\equiv3\pmod5\) and \(q\equiv1\pmod5\), so \(5(pq)^2+1\equiv21\pmod{25}\). This supplies the extra factor five through the second base-five slot. Lean proves both row divisibilities under (3).

## Infinitely many prime pairs

Put \(Y=4X/3\) and \(h=\sqrt Y/64\). In Theorem 1.1 of Koukoulopoulos take \(c=3\), \(\epsilon=1/24\), and the fixed modulus bound \(720\). The unconditional zero-density estimate stated with equation (1.2) in that paper permits \(c=3\). The condition on the modulus bound holds for large \(Y\), since \(1-2/c+\epsilon=3/8\). Thus for any fixed \(C>0\),
\[
\int_Y^{2Y} E(y,h;720)\,dy \ll_C hY/(\log Y)^C.
\]
Here \(E\) bounds the error in the logarithmically weighted prime count in every reduced residue class modulo 720. [Primes in short arithmetic progressions, equation (1.2) and Theorem 1.1](https://dms.umontreal.ca/~koukoulo/documents/publications/shortaps.pdf#page=2)

For each prime \(p\in[X,3X/2]\) in the class \(113\pmod{720}\), put \(y_p=4p/3\). Let \(A(y)\) be the sum of \(\log q\) over primes in \((y,y+h]\) in the class \(151\pmod{720}\). For \(y\in[y_p,y_p+1]\), moving the interval changes \(A(y)\) by \(O(\log X)\), since only a bounded number of integers can cross the two endpoints. The intervals \([y_p,y_p+1]\) are disjoint and lie in \([Y,2Y]\) for large \(X\). If \(P\) is the number of these starting primes, this gives
\[
 \sum_p \left|A(y_p)-\frac{h}{\varphi(720)}\right|
 \ll_C \frac{hX}{(\log X)^C}+P\log X.
\]
The prime number theorem in the class \(113\pmod{720}\) gives \(P\sim X/(2\varphi(720)\log X)\). Both errors are \(o(Ph)\) for \(C>1\), so the weighted pair count is asymptotic to \(Ph/\varphi(720)\). Every eligible \(q\) has \(\log q=\log X+O(1)\), giving the stated unweighted count.

For every counted pair \(0<d=3q-4p\le3h\). Therefore \(10d^2\le90h^2<X\le p\). Also \(q/p\le4/3+h/X<67/50\) for large \(X\). This checks (3) for all the counted pairs.

## Independent audit of the large trace witness

The integer replay reconstructs the index \(m=665\) from the ordinary Fibonacci recurrence, checks 530 Lucas primality certificates, and reconstructs all seven rows separately from the 127 certified primes. Legendre factorial valuations agree with explicit digit addition throughout. The two square rows have 15 and 14 distinct prime factors, with largest prime factors of 54 and 39 digits, respectively. Seven of the 127 valuations are tight. Both one-row extensions pass at these primes and at every prime up to 10,000. Their additional rows still need complete factorization and carry checks. [Original Lean certificate](https://github.com/Dolcruz/open-math-agents/blob/4859f362401e6c650e97eff0817bd435236dbc1c/research/erdos396/power-families/Erdos396FibonacciWitness.lean)

The Lean modules verify (1), (2), the one-coefficient ratio band, and the deterministic common-pair certificate (3) including the example \((113,151)\). The infinitude and asymptotic count use the analytic theorem above. `audit_witness.py` reads the linked Lean certificate as data. `check.py` independently checks the carry tests and the two row conditions.
