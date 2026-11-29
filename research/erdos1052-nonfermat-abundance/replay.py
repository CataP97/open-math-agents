"""Independent exact checks of the orders, products and denominator gaps."""
from fractions import Fraction as F
from itertools import combinations
from functools import cache
from math import isqrt, prod
import json


def prime(p):
    return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))


@cache
def order_of_two(p):
    u = 1
    for k in range(1,p):
        u = (u*2)%p
        if u==1:
            return k
    raise AssertionError(p)


def progression():
    point_checks = group_checks = 0
    for k in range(3,130):
        limit = 1+F(2,k*(k+2))
        for m in range(1,130):
            p=k*m+1
            upper = (1+F(2,k*(k+2)*m))/(1+F(2,k*(k+2)*(m+1)))
            for e in (2,3,5):
                assert 1+F(1,p**e)<=upper
                point_checks += 1
        for size in range(6):
            for indices in combinations(range(1,10),size):
                factors = [1+F(1,(k*m+1)**(2+i%2)) for i,m in enumerate(indices)]
                assert prod(factors)<=limit
                group_checks += 1
    return point_checks,group_checks


def seed_checks():
    primes = [p for p in range(3,3000,2) if prime(p)]
    seeds = orders = overlap = gaps = 0
    for s in range(1,10):
        K = 2**(s+2) if s>=2 else 4
        F_s = 2**(2**s)+1
        for m in range(1,83,2):
            a=2**s*m
            Q, residue = divmod(2**a+1,F_s)
            assert residue==0
            seeds+=1
            witness=[]
            for p in primes:
                if Q%p:continue
                orders+=1
                if F_s%p==0:
                    overlap+=1
                divisor,residue=divmod(order_of_two(p),2**(s+1))
                assert residue==0 and m%divisor==0
                assert (p-1)%(K*divisor)==0
                witness.append(p)
            w=prod(1+F(1,p**(2+i%3)) for i,p in enumerate(witness))
            assert w<=1+F(2,K*(K+2))
            if s>=2 and m>=3:
                b=1+F(1,2**a)
                assert b*w<=1+F(3,K*K)
                ratio=b*w/2
                A,D=ratio.denominator,ratio.numerator
                assert 2*D==A*b*w and K*K<6*D
                gaps+=1
    assert (2**6+1)//5==13 and order_of_two(13)==12 and (13-1)%8==4
    assert (2**10+1)//5%5==0
    return seeds, orders, overlap, gaps


def successor_checks():
    checks=0
    for k in range(1,71):
        K=4*k
        for j in range(12):
            p=1+K*(1+2*j)
            half=(p+1)//2
            assert half%K==1+K//2 and half%2==1
            r=next(q for q in range(3,half+1,2) if half%q==0 and prime(q) and q%K!=1)
            for e in (1,3,5,11):
                assert (pow(p,e,r)+1)%r==0
                checks+=1
    return checks


def main():
    points,groups=progression()
    seeds,orders,overlap,gaps=seed_checks()
    print(json.dumps({"pointwiseProductChecks":points,"finiteProductChecks":groups,
                      "seedChecks":seeds,"orderChecks":orders,"fermatOverlapChecks":overlap,
                      "denominatorGapChecks":gaps,"successorChecks":successor_checks(),
                      "firstLayerExample":True},indent=2))


if __name__=="__main__":
    main()
