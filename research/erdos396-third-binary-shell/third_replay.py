#!/usr/bin/env python3
"""Replay every candidate in the third binary shell using exact integers."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
BASIS = ROOT.parent / "erdos396-binary-shell-bounds"
if not BASIS.is_dir():
    BASIS = ROOT.parent / "erdos396-first-binary-shell" / "package"
sys.path.insert(0, str(BASIS))
from replay import blocks_digits, blocks_factorials, prime_small, verified_primes

FIRST_WIDTH = 19
LAST_WIDTH = 64
SIEVE_MAX = 4093


def certified_exceptions():
    data = json.loads((ROOT / "third-shell-exceptions.json").read_text())
    assert not data["positive_candidates"]
    certified = verified_primes(data)
    exceptions = {}
    for item in data["records"]:
        w, n, i, p, q = (item[key] for key in ("width", "n", "offset", "prime", "quotient"))
        assert FIRST_WIDTH <= w <= LAST_WIDTH and 0 <= i < w <= n
        assert p > SIEVE_MAX and p in certified and n-i == p*q
        assert blocks_digits(n, w, p) and blocks_factorials(n, w, p)
        assert (w, n) not in exceptions
        exceptions[w, n] = p
    return exceptions, len(certified)


def scan():
    witnesses, certified_count = certified_exceptions()
    sieved_primes = [p for p in range(3, SIEVE_MAX + 1, 2) if prime_small(p)]
    used = Counter()
    counted = Counter()
    special = set()
    for w in range(FIRST_WIDTH, LAST_WIDTH + 1):
        m = w - w.bit_count()
        top = (1 << (m + 3)) - 1
        bits = tuple(1 << i for i in range(m + 2))
        for zero_count in range(4):
            for omitted in combinations(bits, zero_count):
                n = top - sum(omitted)
                assert n >> (m + 2) == 1 and n.bit_count() >= m and n >= w
                counted[w] += 1
                if 2 * n.bit_count() < w + (n-w).bit_count():
                    assert blocks_factorials(n, w, 2)
                    used[2] += 1
                    continue
                prime = next((p for p in sieved_primes if blocks_digits(n, w, p)), None)
                if prime is None:
                    prime = witnesses[w, n]
                    special.add((w, n))
                assert blocks_factorials(n, w, prime)
                used[prime] += 1
    assert special == witnesses.keys()
    assert sum(used.values()) == sum(counted.values())
    return {
        "firstWidth": FIRST_WIDTH,
        "lastWidth": LAST_WIDTH,
        "thirdShellCandidates": sum(counted.values()),
        "binaryExclusions": used[2],
        "oddPrimeExclusions": sum(used.values()) - used[2],
        "prime3Exclusions": used[3],
        "oddPrimesThrough257": sum(v for p, v in used.items() if 3 <= p <= 257),
        "primesBetween257And4093": sum(v for p, v in used.items() if 257 < p <= SIEVE_MAX),
        "largePrimes": len(special),
        "largestObstructionPrime": max(used),
        "primalityCertificateNodes": certified_count,
        "widthCounts": dict(sorted(counted.items())),
    }


if __name__ == "__main__":
    print(json.dumps(scan(), indent=2))
