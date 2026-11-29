#!/usr/bin/env python3
"""Factor the surviving window rows and check their exact prime valuations."""

import argparse
from collections import Counter
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path


def primes_through(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            start = p*p
            sieve[start::p] = b"\x00" * ((limit - start) // p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


PRIMES = primes_through(131072)


@lru_cache(maxsize=16384)
def prime_factors(value):
    result = set()
    for p in PRIMES:
        if p*p > value:
            break
        if value % p:
            continue
        result.add(p)
        while value % p == 0:
            value //= p
    if value > 1:
        result.add(value)
    return frozenset(result)


def valuations(n, width, prime):
    demand, capacity = 0, 0
    scale = prime
    while scale <= 2*n:
        q = n // scale
        demand += q - (n - width) // scale
        capacity += (2*n) // scale - 2*q
        scale *= prime
    return demand, capacity


def audit(width, data):
    seen = set()
    stats = Counter(residuals=0, largeSquareCutoff=0, otherValuation=0, solutions=0)
    rows = []
    for n in map(int, data.read_text().splitlines()):
        assert width <= n < 2**33 and n not in seen
        seen.add(n)
        stats["residuals"] += 1
        factors = sorted(set().union(*(prime_factors(n - i) for i in range(width))))
        values = {p: valuations(n, width, p) for p in factors}
        assert all(demand <= capacity for p, (demand, capacity) in values.items() if p <= 4093)
        fast = next((p for p in factors if p > 4093 and 2*n < p*p and n % p < width and 2*(n % p) < p), None)
        witness = fast or next((p for p, (need, cap) in values.items() if need > cap), None)
        if witness is None:
            stats["solutions"] += 1
            rows.append({"endpoint": n, "verifiedValuations": values})
        else:
            need, cap = values[witness]
            assert need > cap
            stats["largeSquareCutoff" if fast else "otherValuation"] += 1
            rows.append({"endpoint": n, "prime": witness, "demand": need, "capacity": cap})
    return {"width": width, **dict(stats), "witnesses": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, choices=(26, 28))
    parser.add_argument("residuals", type=Path)
    args = parser.parse_args()
    print(json.dumps(audit(args.width, args.residuals), indent=2))


if __name__ == "__main__":
    main()
