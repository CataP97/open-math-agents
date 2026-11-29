#!/usr/bin/env python3
"""Replay the successor certificates using trial division and modular orders."""

import json
from math import isqrt


CASES = (
    (17, 25708463418, (5, 29, 89, 137, 1361, 11969, 211889, 2698649)),
    (354689, 239945658568, (353, 1553, 2129, 5441, 6689, 7793, 72353, 1286561)),
    (2879347902817, 64, (257, 3329)),
)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def distinct_prime_factors(n):
    result = []
    for d in range(2, isqrt(n) + 1):
        if n % d:
            continue
        result.append(d)
        while n % d == 0:
            n //= d
    return result + ([n] if n > 1 else [])


def order(q, p):
    assert q % p
    result = p - 1
    assert pow(q, result, p) == 1
    for factor in distinct_prime_factors(result):
        while result % factor == 0 and pow(q, result // factor, p) == 1:
            result //= factor
    assert pow(q, result, p) == 1
    assert all(pow(q, result // r, p) != 1 for r in distinct_prime_factors(result))
    return result


def is_tower_order(o):
    if o % 8:
        return False
    o //= 8
    while o % 17 == 0:
        o //= 17
    return o == 1


def main():
    rows = []
    seen = set()
    for q, d, candidates in CASES:
        for p in candidates:
            assert p not in seen and prime(p) and p % 3 == 2
            seen.add(p)
            assert pow(q, d, p) == p - 1
            half = order(q, p) // 2
            assert pow(q, half, p) == p - 1 and d % (2 * half) == half
            binary = order(2, p)
            assert not is_tower_order(binary)
            assert (p - 1) % (17**2)
            assert pow(2, 136, p) != 1 or (pow(2, 4, p) != p - 1 and pow(2, 68, p) == 1)
            rows.append({"source": q, "requiredResidue": d, "recipient": p,
                         "halfOrderAtSource": half, "orderOfTwo": binary})
    print(json.dumps({"certificates": len(rows), "disjointCaseSizes": [8, 8, 2],
                      "supportIncrements": [10, 10, 18, 4], "rows": rows}, indent=2))


if __name__ == "__main__":
    main()
