#!/usr/bin/env python3
"""Independently check the forced ratios, source disjointness, and the cutoffs."""

import json
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path

BASIS = (3, 5, 7, 19, 31, 223, 607, 3967, 7933)
SPENT = (3, 5, 7, 19, 31, 3967)
ALLOWED = (223, 607, 7933)


def odd_part(x):
    return x // (x & -x)


def primes_up_to(n):
    flags = bytearray(b"\1") * (n+1)
    flags[:2] = b"\0\0"
    for d in range(2, isqrt(n)+1):
        if flags[d]:
            flags[d*d:n+1:d] = bytes((n-d*d)//d+1)
    return [d for d, flag in enumerate(flags) if flag]


def factors_of_n(n, primes):
    out = []
    for p in primes:
        if p*p>n:
            break
        if n%p:
            continue
        e = 0
        while n%p == 0:
            n //= p
            e += 1
        out.append((p, e))
    if n > 1:
        out.append((n, 1))
    return out


def main():
    rows = json.loads((Path(__file__).parent / "depth-cuts.json").read_text())
    prime_table = primes_up_to(13946)
    small_bad = prod(p for p in prime_table if p not in ALLOWED)
    ratio = prod(Fraction(p+1, p) for p in BASIS)
    leftover = 2/ratio-1
    assert ratio == Fraction(2147483648, 1073818813)
    assert leftover == Fraction(76989, 1073741824)
    assert Fraction(1,13946) > leftover >= Fraction(1,13947)
    assert Fraction(2,25000) > leftover
    assert prod(SPENT) == 245339115
    assert prod(p+1 for p in BASIS) == 2**31*prod(SPENT)

    disjoint_batches = 0
    for n in (6, 60, 90, 87360):
        components = [1+p**e for p, e in factors_of_n(n, prime_table)]
        assert prod(components) == 2*n
        for assignment in product(range(3), repeat=len(components)):
            A = prod(odd_part(c) for c, label in zip(components, assignment) if label == 1)
            B = prod(odd_part(c) for c, label in zip(components, assignment) if label == 2)
            assert n % (A*B) == 0
            disjoint_batches += 1

    low_layers = 0
    for base in (2, 3, 5, 65537):
        for exp in range(1, 65):
            divisor = base**(exp & -exp) + 1
            assert pow(base, exp, divisor) == divisor-1
            low_layers += 1

    checked = 0
    for row in rows:
        step = 2**(row["depth"]+1)
        limit = row["primeLower"]
        composites = rejected = 0
        assert (limit-1) % step == 0
        for p in range(step+1, limit, step):
            is_composite = any(p%r == 0 for r in prime_table if r*r <= p)
            if is_composite:
                composites += 1
            else:
                assert gcd((p+1)//2, small_bad) > 1
                rejected += 1
            checked += 1
        assert (composites, rejected) == (row["composite"], row["blocked"])
        assert not any(limit%r == 0 for r in prime_table if r*r <= limit)
        half = (limit+1)//2
        assert half == row["halfSuccessor"] and gcd(half, small_bad) == 1
        assert all(half % q**2 for q in ALLOWED)
    assert checked == 567
    print(json.dumps({"disjointBatches":disjoint_batches, "lowLayers":low_layers,
                      "candidateCertificates":checked, "depths":len(rows)}, indent=2))


if __name__ == "__main__":
    main()
