#!/usr/bin/env python3
"""Replay all first-shell exclusions and the large-prime certificate."""

from collections import Counter
import json
from math import isqrt, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SMALL = (3, 5, 7, 11, 13, 43, 53, 71)
MIN_WIDTH = 19
MAX_WIDTH = 512


def prime_small(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def digit_sum(n, p):
    s = 0
    while n:
        n, d = divmod(n, p)
        s += d
    return s


def blocks_digits(n, width, p):
    return 3*digit_sum(n, p) < width+digit_sum(2*n, p)+digit_sum(n-width, p)


def blocks_factorials(n, width, p):
    a, b, c = n, n-width, 2*n
    need = have = 0
    while c >= p:
        a //= p
        b //= p
        c //= p
        need += a-b
        have += c-2*a
    return have < need


def verified_primes(data):
    certified = set(data["small_primes"])
    assert all(prime_small(p) for p in certified)
    for row in sorted(data["pratt_nodes"], key=lambda x: x["p"]):
        p, a, rows = row["p"], row["base"], row["factors"]
        assert len({q for q, _ in rows}) == len(rows)
        assert all(q in certified and e > 0 for q, e in rows)
        assert prod(q**e for q,e in rows) == p-1
        assert pow(a, p-1, p) == 1
        assert all(pow(a, (p-1)//q, p) != 1 for q,e in rows)
        certified.add(p)
    return certified


def large_certificate():
    data = json.loads((ROOT/"exception.json").read_text())
    certified = verified_primes(data)
    p, n, w, i, quotient = (data[name] for name in ("prime","n","width","offset","quotient"))
    assert p in certified and n-i == p*quotient
    assert 0 <= i < w <= n and p*p > 2*n and 2*i < p
    assert blocks_digits(n, w, p) and blocks_factorials(n, w, p)
    return (n, w, p), len(certified)


def scan():
    special, prime_nodes = large_certificate()
    assert all(prime_small(p) for p in SMALL)
    binary_failed = width_failed = checked = 0
    counted = Counter()
    used_special = 0
    for w in range(MIN_WIDTH, MAX_WIDTH+1):
        m = w-w.bit_count()
        top = (1 << (m+1))-1
        values = [top] + [top-(1<<j) for j in range(m+1)]
        assert len(set(values)) == m+2
        for n in values:
            checked += 1
            if n < w:
                width_failed += 1
                continue
            binary_bad = 2*n.bit_count() < w+(n-w).bit_count()
            if checked <= 800:
                assert binary_bad == blocks_factorials(n,w,2)
            if binary_bad:
                binary_failed += 1
                continue
            p = next((p for p in SMALL if blocks_digits(n,w,p)), None)
            if p is None:
                assert (n,w) == special[:2]
                p = special[2]
                used_special += 1
            assert blocks_factorials(n,w,p)
            counted[p] += 1
    assert used_special == 1
    return {
        "first_width": MIN_WIDTH,
        "last_width": MAX_WIDTH,
        "raw_shell_candidates": checked,
        "width_failures": width_failed,
        "binary_failures": binary_failed,
        "odd_prime_failures": sum(counted.values()),
        "failure_counts_by_prime": dict(sorted(counted.items())),
        "primality_certificate_primes": prime_nodes,
    }


if __name__ == "__main__":
    print(json.dumps(scan(), indent=2))
