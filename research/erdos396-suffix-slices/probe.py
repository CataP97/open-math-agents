#!/usr/bin/env python3
"""Compare contiguous and strided odd-prime bounds after the binary test."""

import argparse
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations
import json
from math import comb
from random import Random

ODD = (3,5,7,11,13)
SUFFIX = 5
SLACK = 6


@cache
def size(bits, cap):
    return sum(comb(bits,j) for j in range(min(bits,cap)+1))


def suffixes(width, bits):
    high = bits-SUFFIX
    block = 1<<SUFFIX
    for low in range(block):
        remaining = SLACK-(SUFFIX-low.bit_count())
        if low >= width:
            need = width+(low-width).bit_count()-2*low.bit_count()
            cap = min(remaining,high-need)
            if cap >= 0:
                yield high,cap,block,low
        else:
            need = width+(block+low-width).bit_count()-2*low.bit_count()-1
            for t in range(remaining+1):
                cap = min(remaining-t,high-need-2*t)
                if cap >= 0:
                    yield high-t-1,cap,block<<(t+1),low+(block<<t)


def floor_sum(n,m,a,b):
    total = 0
    while True:
        k,a = divmod(a,m)
        total += n*(n-1)//2*k
        k,b = divmod(b,m)
        total += n*k
        endpoint = a*n+b
        if endpoint < m:
            return total
        n,b = divmod(endpoint,m)
        m,a = a,m


def some_ge(count,modulus,stride,start,threshold):
    if threshold == 0 or count >= modulus:
        return True
    first = start//modulus
    last = (start+stride*(count-1))//modulus
    if first == last:
        return (start+stride*(count-1))%modulus >= threshold
    return floor_sum(count,modulus,stride,start+modulus-threshold) > floor_sum(count,modulus,stride,start)


def scales(p,width,top):
    q = p
    while q <= 2*top:
        whole,rem = divmod(width,q)
        yield q,whole,rem,(q+1)//2
        q *= p


def lower(lo,hi,steps):
    current = 0
    for q,whole,rem,half in steps:
        top,largest = divmod(hi,q)
        if lo//q != top:
            largest = q-1
        current += whole+(largest<rem)-(largest>=half)
    return current


def lower_stride(lo,hi,stride,steps):
    count = (hi-lo)//stride+1
    return sum(whole+1-some_ge(count,q,stride,lo,rem)-some_ge(count,q,stride,lo,half)
               for q,whole,rem,half in steps)


def replay():
    rng = Random(396)
    for _ in range(12000):
        stride = 1<<rng.randrange(1,12)
        mod = 2*rng.randrange(1,115)+1
        n = rng.randrange(1,90)
        start = rng.randrange(1,100000)
        threshold = rng.randrange(mod)
        assert floor_sum(n,mod,stride,start) == sum((start+stride*i)//mod for i in range(n))
        brute = any((start+stride*i)%mod >= threshold for i in range(n))
        assert brute == some_ge(n,mod,stride,start,threshold)
    return 12000


def binary_replay(w,bits,expected):
    top = (1<<bits)-1
    got = 0
    for cap in range(SLACK+1):
        for cleared in combinations(range(bits),cap):
            n = top-sum(1<<j for j in cleared)
            got += 2*n.bit_count() >= w+(n-w).bit_count()
    assert got == expected


def count(width,strided,cut,multi_cap=0):
    bits = width-width.bit_count()+SLACK
    top = (1<<bits)-1
    windows = {p:tuple(scales(p,width,top)) for p in ODD}
    slices = tuple(suffixes(width,bits))
    survivor_count = sum(size(b,k) for b,k,_,_ in slices)
    leaves,nodes = Counter(),Counter()
    largest = {}
    largest_multi = {}

    @lru_cache(maxsize=262144)
    def obstruction(n):
        if 2*n.bit_count() < width+(n-width).bit_count():
            return 2
        for p,rules in windows.items():
            if lower(n,n,rules)>0:
                return p
        return None

    def visit(b,cap,high,stride,offset):
        hi = stride*high+offset
        if hi < cut:
            leaves["earlier"] += size(b,cap)
            nodes["earlier"] += 1
            return
        if b == 0 or cap == 0:
            leaves["single"] += 1
            nodes["single"] += 1
            return
        start = high-((1<<b)-(1<<max(0,b-cap)))
        lo = stride*start+offset
        for p,rules in windows.items():
            basic = lower(lo,hi,rules)
            proof = basic
            if strided and basic <= 0 and lower(lo,lo,rules)>0 and lower(hi,hi,rules)>0:
                proof = lower_stride(lo,hi,stride,rules)
            if proof>0:
                coverage = size(b,cap)
                leaves[str(p)] += coverage
                nodes[str(p)] += 1
                if basic<=0 and coverage>largest.get("masks",0):
                    largest.update(p=p,lo=lo,hi=hi,stride=stride,bits=b,cap=cap,
                                   masks=coverage,basic=basic,strided=proof)
                return
        length = (hi-lo)//stride+1
        if 1 < length <= multi_cap and all(obstruction(x) for x in range(lo,hi+1,stride)):
            coverage = size(b,cap)
            leaves["mixed"] += coverage
            nodes["mixed"] += 1
            if coverage > largest_multi.get("masks",0):
                used = sorted(set(obstruction(x) for x in range(lo,hi+1,stride)))
                largest_multi.update(lo=lo,hi=hi,stride=stride,bits=b,cap=cap,
                                     masks=coverage,intervalTerms=length,primes=used)
            return
        visit(b-1,cap,high,stride,offset)
        visit(b-1,cap-1,high-(1<<(b-1)),stride,offset)

    for b,k,step,r in slices:
        visit(b,k,(1<<b)-1,step,r)
    assert sum(leaves.values()) == survivor_count
    return {"width":width,"strided":strided,"cut":cut,"slices":len(slices),
            "binarySurvivors":survivor_count,"binaryExcluded":size(bits,SLACK)-survivor_count,
            "oddNodes":sum(nodes.values()),"individual":nodes["single"],
            "earlier":leaves["earlier"],"largestNewGroup":largest,"multiCap":multi_cap,
            "mixedNodes":nodes["mixed"],"largestMixedGroup":largest_multi}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--small",action="store_true")
    mode.add_argument("--mixed",type=int,default=0)
    args = ap.parse_args()
    test_count = replay()
    print(json.dumps({"stridedThresholds":test_count,"floorSums":test_count}),flush=True)
    for width,known in ((26,1<<27),(28,1<<29)):
        bits = width-width.bit_count()+SLACK
        binary_replay(width,bits,sum(size(b,c) for b,c,_,_ in suffixes(width,bits)))
        if args.small:
            continue
        if args.mixed:
            print(json.dumps(count(width,True,known,args.mixed)),flush=True)
        else:
            for use_stride in (False,True):
                print(json.dumps(count(width,use_stride,known)),flush=True)


if __name__ == "__main__":
    main()
