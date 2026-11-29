"""Search width-19 windows in the optimal anchored classes for primes 2, 3, 5 and 7."""
from collections import Counter
import json
from itertools import product
from math import isqrt, prod
from pathlib import Path
import sys

from factor_tools import carry_count, factor, lucas, v_factorial

WIDTH = 18
PRIMES = (2, 3, 5, 7)
OFFSETS = range(WIDTH+1)
TRIAL_CEILING = 2000


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def central_vp(p, n):
    return v_factorial(p, 2*n) - 2*v_factorial(p, n)


def choices(p):
    e = 1
    while p**e <= WIDTH:
        e += 1
    options = [(max(1, e + v_factorial(p, i) + v_factorial(p, WIDTH-i) - central_vp(p, i)), i)
               for i in OFFSETS]
    best = min(k for k, _ in options)
    return [(p, e, k, i) for k, i in options if k == best]


def crt_rows():
    for choice in product(*(choices(p) for p in PRIMES)):
        moduli = [p**(e+k) for p,e,k,_ in choice]
        modulus = prod(moduli)
        residue = sum((m - p**e+i) * (modulus//m) * pow(modulus//m, -1, m)
                      for (p,e,_,i),m in zip(choice,moduli)) % modulus
        assert residue > WIDTH
        yield choice, residue, modulus


def valuation(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def demand(n, p):
    return sum(valuation(n-i, p) for i in range(n % p, WIDTH+1, p))


def obstruction(n, trial):
    for p in trial:
        if n % p <= WIDTH:
            k = demand(n, p)
            if carry_count(p, n) < k:
                return p, k, True
    for i in OFFSETS:
        for p,k in Counter(factor(n-i)).items():
            if p > TRIAL_CEILING and carry_count(p, n) < k:
                assert p > WIDTH
                return p, k, False
    return None


def search(limit):
    trial = [p for p in range(11, TRIAL_CEILING+1) if prime(p)]
    classes = []
    roots = set()
    rows_tested = 0
    hits = []
    for choice, residue, modulus in crt_rows():
        blockers = []
        for m in range(limit):
            n = residue + m*modulus
            assert n < 2**64
            for p in PRIMES:
                assert carry_count(p, n) >= demand(n, p)
            found = obstruction(n, trial)
            if found is None:
                hits.append(n)
                blockers.append(None)
                continue
            p, k, small = found
            assert demand(n, p) == k and central_vp(p, n) < k
            roots.add(p)
            blockers.append([p,k])
            rows_tested += small
        classes.append({"choices": choice, "residue": residue, "modulus": modulus, "blockers": blockers})
        print(f"Checked {len(classes)} of 8 CRT classes", file=sys.stderr, flush=True)
    certificates = {}
    def emit(p):
        if p <= 200 or p in certificates:
            return
        certificate = lucas(p)
        certificates[p] = certificate
        for q,_ in certificate["factors"]:
            emit(q)
    for p in sorted(roots):
        emit(p)
    return {"offset_max": WIDTH, "limit": limit, "classes": classes, "hits": hits,
            "early_obstructions": rows_tested, "lucas": list(certificates.values())}


if __name__ == "__main__":
    limit = int(sys.argv[1])
    output = Path(sys.argv[2])
    output.write_text(json.dumps(search(limit), separators=(",", ":"))+"\n")
