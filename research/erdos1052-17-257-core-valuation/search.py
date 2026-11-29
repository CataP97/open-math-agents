"""Search bounded exact sources at dyadic repeated-exponent valuations."""

import argparse
import json
from functools import lru_cache
from pathlib import Path


@lru_cache(maxsize=100_000)
def prime_factors(n):
    values = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            values.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d+2
    if n > 1:
        values.append(n)
    return tuple(values)


def is_prime(q):
    return q > 1 and prime_factors(q) == (q,)


def collision(z, roots, source):
    pending = [[source,q] for q in roots]
    providers = {3:[5,3]}
    while pending:
        path = pending.pop(0)
        q = path[-1]
        if q in (2,z):
            continue
        existing = providers.get(q)
        if existing:
            if existing[-2] != path[-2]:
                return {"kind":"collision","paths":[existing,path]}
            continue
        providers[q] = path
        for p in prime_factors(q+1):
            if p != 2:
                if p != z and (q+1) % (p*p) == 0:
                    return {"kind":"square","paths":[path+[p]]}
                pending.append(path+[p])
    return None


def certify(z, source, d, roots):
    for q in roots:
        if q not in (2,z) and pow(source,d,q*q) == q*q-1:
            return {"kind":"root-square","paths":[[source,q]]}
        hit = collision(z,[q],source)
        if hit:
            return hit
    return collision(z,roots,source)


def search_binary(bound_core, bound_base):
    old = (76,116,164,268,284,56,296,536)
    result = {}
    for z,k in [(17,2),(257,3)]:
        cases = []
        for u in range(3,bound_core+1,2):
            d = u<<k
            if any(d % v == 0 and (d//v) % 2 for v in old):
                continue
            if any(d % v["exponent"] == 0 for v in cases):
                continue
            roots = [p for p in range(2*d+1,bound_base+1,2*d)
                     if pow(2,d,p) == p-1 and is_prime(p)]
            hit = certify(z,2,d,roots)
            if hit:
                cases.append({"exponent":d,"roots":roots,"certificate":hit})
        result[str(z)] = cases
    return result


def search_core(bound, start=0):
    result = {}
    for z in (17,257):
        cases = []
        for k in range(start,1+(bound-1).bit_length()):
            d = 1<<k
            stride = 2*d
            if stride >= bound:
                break
            roots = [p for p in range(stride+1,bound+1,stride)
                     if pow(z,d,p) == p-1 and is_prime(p)]
            hit = certify(z,z,d,roots)
            cases.append({"level":k,"roots":roots,"certificate":hit})
        result[str(z)] = cases
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--bound",type=int,default=10_000_000)
    parser.add_argument("--start",type=int,default=1)
    parser.add_argument("--output",type=Path)
    parser.add_argument("--binary",action="store_true")
    args = parser.parse_args()
    result = search_binary(127,args.bound) if args.binary else search_core(args.bound,args.start)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+"\n")
    for z,cases in result.items():
        print(z, "certified candidates",
              [(c.get("level",c.get("exponent")),c["certificate"]) for c in cases if c["certificate"]])
