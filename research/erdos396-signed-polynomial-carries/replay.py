"""Compare signed block formulas with literal base-p addition and window demand."""
from itertools import product
from math import isqrt
from random import Random
import json


def primes(limit):
    return tuple(p for p in range(2,limit+1) if all(p%d for d in range(2,isqrt(p)+1)))


def carries(n,p):
    carry=count=0
    while n:
        n,digit=divmod(n,p)
        carry=(2*digit+carry)//p
        count+=carry
    return count


def valuation(n,p):
    assert n>0
    count=0
    while n%p==0:
        n//=p
        count+=1
    return count


def quadratics():
    count=0
    signs={"negative":0,"zero":0,"positive":0}
    for p,s,i,c,d in product(primes(71),range(1,6),range(6),range(-6,7),range(1,6)):
        if 2*(i+abs(c)+d)>=p:
            continue
        block=p**s
        n=i+c*block+d*block**2
        expected=s if c<0 else 0
        assert carries(n,p)==expected
        for w in {i,min(p-1,i+4),p-1}:
            if not i<=w<n:
                continue
            needed=sum(valuation(n-j,p) for j in range(w+1))
            assert needed==(s if c else 2*s)
            assert (needed<=expected)==(c<0)
            count+=1
            signs["negative" if c<0 else ("zero" if c==0 else "positive")]+=1
    return count,signs


def polynomials():
    rng=Random(396)
    prime_list=primes(151)
    cases=cuts=sparse=0
    for _ in range(5000):
        degree=rng.randrange(1,10)
        coef=[rng.randrange(-3,4) for _ in range(degree)]+[rng.randrange(1,4)]
        thresh=2*sum(map(abs,coef))
        p=rng.choice([q for q in prime_list if q>thresh])
        s=rng.randrange(1,7)
        t=p**s
        n=sum(a*t**i for i,a in enumerate(coef))
        assert n>0 and 2*n<p**(degree*s+1)
        capacity=0
        has_zero=0 in coef[:-1]
        for j in range(degree):
            lower=sum(coef[i]*t**i for i in range(j+1))
            nz=[a for a in coef[:j+1] if a]
            assert (lower<0)==(bool(nz) and nz[-1]<0)
            capacity+=s*(lower<0)
            for k in range(s*j+1,s*(j+1)+1):
                q=p**k
                assert -q<2*lower<q
                assert n%q==lower%q
                assert (q<=2*(n%q))==(lower<0)
                cuts+=1
        assert capacity==carries(n,p)
        cases+=1
        sparse+=has_zero
    return cases,cuts,sparse


def count_large_factors():
    all_primes=primes(1024)
    checked=0
    for x in range(1,1025,17):
        for b in {isqrt(x),isqrt(x)+3,max(isqrt(x),x//4)}:
            assert x<(b+1)**2
            large=[p for p in all_primes if b<p<=x]
            counted=sum(any(n%p==0 for p in large if p<=n) for n in range(1,x+1))
            assert counted==sum(x//p for p in large)
            checked+=1
    return checked


local,signs=quadratics()
general,cuts,sparse=polynomials()
print(json.dumps({"quadratic_windows":local,"linear_signs":signs,"polynomial_blocks":general,
                  "polynomial_cuts":cuts,"sparse_blocks":sparse,"prime_count_cases":count_large_factors()},indent=2))
