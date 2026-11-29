"""Verify the finite CRT exclusions using Lucas certificates and Legendre valuations."""
from collections import Counter
from functools import cache
import gzip
from itertools import product
import json
from math import isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SMALL = (2, 3, 5, 7)
WIDTH = 18


def factorial_value(n, p):
    total = 0
    divisor = p
    while divisor <= n:
        total += n // divisor
        divisor *= p
    return total


def binomial_value(n, p):
    return factorial_value(2*n, p) - 2*factorial_value(n, p)


def value(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def check():
    with gzip.open(ROOT / "crt-scan.json.gz", "rt") as source:
        data = json.load(source)
    assert data["offset_max"] == WIDTH and not data["hits"]
    cert = {row["p"]: row for row in data["lucas"]}
    assert len(cert) == len(data["lucas"])

    @cache
    def prime(p):
        if p <= 200:
            return p > 1 and all(p % d for d in range(2, isqrt(p)+1))
        row = cert[p]
        a = row["base"]
        fs = row["factors"]
        assert 1 < a < p and len({q for q,k in fs}) == len(fs)
        assert all(1 < q < p and k > 0 and prime(q) for q,k in fs)
        assert prod(q**k for q,k in fs) == p-1
        assert pow(a, p-1, p) == 1
        assert all(pow(a, (p-1)//q, p) != 1 for q,k in fs)
        return True

    options = []
    for p in SMALL:
        e = next(e for e in range(1, WIDTH) if p**e > WIDTH)
        cost = {
            i: max(1, e + factorial_value(i,p) + factorial_value(WIDTH-i,p) - binomial_value(i,p))
            for i in range(WIDTH+1)
        }
        options.append([(p,e,k,i) for i,k in cost.items() if k == min(cost.values())])
    expected = set(product(*options))
    assert len(expected) == len(data["classes"]) == 8
    assert type(data["limit"]) is int and data["limit"] == 2048
    roots = set()
    endpoints = set()
    counts = Counter()
    for row in data["classes"]:
        choice = tuple(map(tuple, row["choices"]))
        expected.remove(choice)
        a, modulus = row["residue"], row["modulus"]
        assert modulus == prod(p**(e+k) for p,e,k,i in choice)
        assert WIDTH < a < modulus
        for p,e,k,i in choice:
            assert (a-i) % p**(e+k) == p**(e+k) - p**e
        assert len(row["blockers"]) == data["limit"]
        for parameter, cert_row in enumerate(row["blockers"]):
            n = a + modulus*parameter
            assert n not in endpoints and n < 2**64
            endpoints.add(n)
            window = prod(range(n-WIDTH, n+1))
            for p in SMALL:
                assert value(window, p) <= binomial_value(n, p)
            p, demand = cert_row
            assert p > 7 and prime(p)
            assert 0 < demand == value(window, p)
            assert binomial_value(n, p) < demand
            roots.add(p)
            counts["trial_bound"] += p <= 2000
            counts["prime_square_above_binomial_argument"] += p*p > 2*n
            counts["prime_cube_above_binomial_argument"] += p**3 > 2*n
            counts["single_copy"] += demand == 1
    assert not expected
    assert counts["trial_bound"] == data["early_obstructions"]
    assert all(prime(p) for p in cert)
    return {"endpoints": len(endpoints), "minimum_endpoint": min(endpoints),
            "maximum_endpoint": max(endpoints), "classes": len(data["classes"]),
            "distinct_obstructions": len(roots), "lucas_certificates": len(cert),
            **counts}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
