"""Independent integer checks for block valuations and earliest offsets."""
from collections import Counter
from math import comb, isqrt, prod
import json

MAX_N=6500


def val(n,p):
    v=0
    while n and n%p==0:
        n//=p
        v+=1
    return v


def exact_central_binomials(limit):
    c=[1]
    for n in range(limit):
        q,r=divmod(2*(2*n+1)*c[-1],n+1)
        assert r==0
        c.append(q)
    assert all(c[n]==comb(2*n,n) for n in (0,1,17,182,800))
    return c


def first_offset(p,e,s,t,d):
    if p==2:
        assert t==0
        return 2**max(0,d-s)-1 if d<=s+e else None
    if d<=s:
        return 0
    if d<=s+e:
        return (p**(d-s)+1)//2
    if d<=s+e+t:
        return (p**e+1)//2
    return None


def factorial_val(n,p):
    total=0
    while n:
        n//=p
        total+=n
    return total


def full_windows(exact):
    primes=[p for p in range(2,307) if all(p%d for d in range(2,isqrt(p)+1))]
    checks=passed=0
    for n in range(2,304,3):
        for width in sorted(set(range(min(n,14)+1)) | {n//2,n}):
            paid=exact[n]%prod(range(n-width+1,n+1))==0
            good=True
            for p in primes:
                if p>n:
                    break
                P=p**((p+n+width)%3)
                u,r=divmod(n,P)
                v,z=divmod(n-width,P)
                need=(u-v)*factorial_val(P,p)+factorial_val(u,p)-factorial_val(v,p)+factorial_val(r,p)
                offered=factorial_val(z,p)+val(exact[u],p)+val(exact[r],p)
                if 2*r>=P:
                    offered+=val(2*u+1,p)
                good=good and need<=offered
            assert paid==good
            checks+=1
            passed+=paid
    return checks,passed


def main():
    exact=exact_central_binomials(MAX_N)
    stats=Counter()
    for p in (2,3,5,7,11,13):
        vc=[val(x,p) for x in exact]
        fact=[0]
        for n in range(1,MAX_N+1):
            fact.append(fact[-1]+val(n,p))
        for e in range(5):
            P=p**e
            if P>650:
                continue
            assert (p-1)*fact[P]==P-1
            upper=sorted(set(range(22)) | {(p**j-1)//2 for j in range(1,4)})
            for u in upper:
                if P*(u+1)>MAX_N:
                    continue
                s,t=vc[u],val(2*u+1,p)
                actual=[]
                for r in range(P):
                    n=P*u+r
                    actual.append(vc[n])
                    predicted=s+vc[r]+(t if 2*r>=P else 0)
                    assert vc[n]==predicted
                    stats["blockValuations"]+=1
                    for width in {0,1,2,r,r+1,P,P+7,2*P,n}:
                        if width>n:
                            continue
                        v,z=divmod(n-width,P)
                        lhs=fact[n]-fact[n-width]
                        rhs=(u-v)*fact[P]+(fact[u]-fact[v])+fact[r]-fact[z]
                        assert lhs==rhs
                        if n<=128 and n%5==0:
                            assert lhs==val(prod(range(n-width+1,n+1)),p)
                            stats["directWindowProducts"]+=1
                        stats["compressedWindows"]+=1
                    if p>2 and e>0 and u>0 and r<p:
                        d=e+val(u,p)
                        for width in {r+1,p}:
                            assert fact[n]-fact[n-width]==d
                            matched=(d<=s or (d<=s+1 and (p+1)//2<=r))
                            assert (d<=vc[n])==matched
                            stats["isolatedRowWindows"]+=1
                if p!=2 and e==0:
                    continue
                for d in range(max(actual)+3):
                    first=next((r for r,x in enumerate(actual) if d<=x),None)
                    assert first==first_offset(p,e,s,t,d)
                    stats["firstOffsets"]+=1
                    if p==2:
                        stats["binaryFirstOffsets"]+=1
                    if first is None:
                        stats["unpayableDemands"]+=1
                    elif d>s+e:
                        stats["demandsPaidBySpill"]+=1
                        if t>1:
                            stats["multiUnitSpillDemands"]+=1
    assert val(exact[5],3)==2 and val(exact[6],3)==1
    assert val(exact[4],3)==0 and val(exact[14],3)==3
    checks,passed=full_windows(exact)
    stats.update(wholeWindowChecks=checks, divisibleWindows=passed)
    print(json.dumps(dict(stats),indent=2))


if __name__=="__main__":
    main()
