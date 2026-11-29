"""Independently replay the bounds in the 47-row Lean arithmetic tables."""
from fractions import Fraction
from functools import cache
from itertools import combinations
import json
from math import ceil, isqrt, prod
from pathlib import Path
import re

EXCLUDED=frozenset({7,17,23,31,47,67,83,331,661})
FLOOR=20_000
CUT=600
LIMIT=34_263
SCALE=10**6


@cache
def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))


def strip(n,p):
    exponent=0
    while n%p==0:
        n//=p
        exponent+=1
    return n,exponent


def candidates():
    result=[]
    for r in range(53,CUT+1):
        if r in EXCLUDED or not prime(r):
            continue
        odd,_=strip(r+1,2)
        if LIMIT%odd==0:
            result.append(r)
    return tuple(result)


@cache
def potential(budget,depth,r):
    generic=Fraction(2,r-1)
    if depth==0 or FLOOR<=r:
        return generic
    tail=Fraction(2,94*r-2)
    for multiplier in range(2,94,2):
        odd,_=strip(multiplier,2)
        rest,three=strip(odd,3)
        successor=multiplier*r-1
        if rest!=1 or successor in EXCLUDED or not prime(successor):
            continue
        if successor<FLOOR and three>budget:
            continue
        tail=max(tail,potential(budget,depth-1,successor))
    return min(potential(budget,depth-1,r),Fraction(1,r+1)+tail)


def read_table(source):
    rows=re.findall(r"^\s*\|\s+(\d+)\s+=> \[([0-9,]+)\]",source.read_text(),re.M)
    result={int(r):[int(value) for value in values.split(",")] for r,values in rows}
    assert len(result)==len(rows)
    return result


def check(source):
    table=read_table(source)
    primes=candidates()
    assert tuple(sorted(table))==primes
    for r,entries in table.items():
        assert len(entries)==5
        for b,upper in enumerate(entries):
            assert ceil(potential(b,3,r)*SCALE)<=upper,(r,b)
    lower=1-Fraction(2**15,LIMIT)*(1+Fraction(1,2**40))
    checked=0
    worst=(lower,())
    for n in range(len(primes)+1):
        for group in combinations(primes,n):
            three=sum(strip(r+1,3)[1] for r in group)
            forty_seven=sum(strip(r+1,47)[1] for r in group)
            if three>4 or forty_seven>1 or 2**15*prod(r+1 for r in group)>=LIMIT*prod(group):
                continue
            checked+=1
            b=4-three
            bound=sum(Fraction(table[r][b],SCALE) for r in group)
            bound+=Fraction(2*(b+1-forty_seven),CUT)+Fraction(1,1024)+Fraction(1,10_000)
            worst=min(worst,(lower-bound,group))
    assert checked==74 and worst[0]>0
    return {"terminal_candidates":primes,"potential_entries":len(primes)*5,
        "examined_subsets":2**len(primes),"eligible_profiles":checked,
        "worst_profile":worst[1],"strict_gap":str(worst[0])}


if __name__=="__main__":
    source=Path(__file__).with_name("PathProfileData.lean")
    print(json.dumps(check(source),indent=2))
