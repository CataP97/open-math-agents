"""Search short Fermat-period obstructions using successor-tree collisions."""

import argparse
import json
from functools import lru_cache
from math import isqrt,lcm
from pathlib import Path

OLD = (4,5,6,7,9,11,23,29)


def search(bound, max_period):
    sieve = bytearray(b"\x01") * (bound+1)
    sieve[:2] = b"\x00\x00"
    for p in range(2,isqrt(bound)+1):
        if sieve[p]:
            sieve[p*p::p] = b"\x00" * ((bound-p*p)//p+1)
    primes = [p for p in range(2,bound+1) if sieve[p]]
    small = [p for p in primes if p <= isqrt(bound+1)]

    @lru_cache(maxsize=None)
    def divisors(n):
        found = []
        for p in small:
            if p*p > n:
                break
            if n % p == 0:
                found.append(p)
                while n % p == 0:
                    n //= p
        if n > 1:
            found.append(n)
        return tuple(found)

    def order(a,p):
        k = p-1
        for r in divisors(k):
            while k % r == 0 and pow(a,k//r,p) == 1:
                k //= r
        return k

    # Paths start at the odd prime providing the source. Zero denotes F_t.
    def closure(paths, sources):
        new = dict(sources)
        pending = list(paths)
        while pending:
            path = pending.pop(0)
            p = path[-1]
            if p in (2,3):
                continue
            if p in new:
                if new[p][-2] != path[-2]:
                    return new[p],path
                continue
            new[p] = path
            for r in divisors(p+1):
                pending.append(path+[r])
        return new

    seed_roots = [p for p in primes if p > 3 and pow(3,764,p) == p-1]
    seed = closure(([3,p] for p in seed_roots),{})
    if isinstance(seed,tuple):
        return {"fixed_seeds":seed_roots,"fixed_collision":seed}
    residues = []
    for p in primes:
        if p < 5:
            continue
        k = order(2,p)
        if k % 4 != 2:
            continue
        d = k//2
        v = 1
        for h in range(1,max_period+1):
            v = (2*v) % d
            if v == 1:
                residues.append((h,d,p))
                break

    results = {}
    for t in range(1,max_period+1):
        if any(t % h == 0 for h in OLD):
            continue
        roots = [(p,d,h) for h,d,p in residues if t % h == 0]
        hit = closure(([0,p] for p,d,h in roots),seed)
        if not isinstance(hit,tuple):
            continue
        used = {s[1] for s in hit if s[0] == 0}
        data = [(p,d,h) for p,d,h in roots if p in used]
        period = lcm(*(h for p,d,h in data))
        results.setdefault(period,{"roots":data,"collision":hit})
    return {"fixed_seeds":seed_roots,"fixed_nodes":len(seed),
            "covered":[[h,value] for h,value in sorted(results.items())
                       if not any(h % k == 0 for k in results if k < h)]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--bound",type=int,default=2_000_000)
    parser.add_argument("--period",type=int,default=180)
    parser.add_argument("--output",type=Path)
    args=parser.parse_args()
    result=search(args.bound,args.period)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))
