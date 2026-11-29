#!/usr/bin/env python3
"""Replay the Lean tapes using window valuations and ordinary combinations."""

from collections import Counter
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
import re


def masks(bits, slack, endpoint):
    missing = sorted(sum(1 << j for j in group)
                     for count in range(slack + 1)
                     for group in combinations(range(bits), count))
    return [endpoint - removed for removed in missing]


def prime(p):
    return p >= 2 and all(p % d != 0 for d in range(2, isqrt(p) + 1))


def valuation(n, p):
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result


def capacity(n, p):
    power = p
    result = 0
    while power <= 2 * n:
        result += (2 * n) // power - 2 * (n // power)
        power *= p
    return result


def read_tape(source):
    lists = dict(re.findall(r"private def (tape\w+) : List ℕ :=\s*\[([\d,\s]+)\]", source))
    expression = re.search(r"apply width24_tape_sound \(tape :=\s*([\w\s+]+)\)", source)[1]
    keys = [name.strip() for name in expression.split("++")]
    assert len(keys) == len(lists) and set(keys) == set(lists)
    return [int(p) for key in keys for p in lists[key].split(",")]


def main():
    root = Path(__file__).resolve().parent
    data = json.loads((root / "certificate.json").read_text())
    bit_count, slack, width = (data[key] for key in ("bits", "slack", "width"))
    assert (bit_count, slack, width) == (26, 4, 24)
    assert width - width.bit_count() == (width + 1) - (width + 1).bit_count()
    seen = {}
    counts = Counter()
    primes = {int(p) for p in data["witnessHistogram"]}
    assert all(prime(p) for p in primes)

    for part in data["parts"]:
        tape = read_tape((root / f"{part['module']}.lean").read_text())
        endpoints = masks(part["bits"], part["slack"], part["endpoint"])
        assert len(tape) == len(endpoints) == part["count"]
        for n, p in zip(endpoints, tape, strict=True):
            assert n not in seen and p in primes and n > width
            need = sum(valuation(n - j, p) for j in range(width))
            have = capacity(n, p)
            assert have < need
            assert have < need + valuation(n - width, p)
            seen[n] = p
            counts[p] += 1

    assert set(seen) == set(masks(bit_count, slack, (1 << bit_count) - 1))
    assert len(seen) == data["endpointCount"]
    assert counts == {int(p): count for p, count in data["witnessHistogram"].items()}
    large = sorted((n, p) for n, p in seen.items() if p > 4093)
    assert large == sorted(map(tuple, data["largeWitnesses"]))
    small_primes = [p for p in range(2, 4094) if prime(p)]
    for n, _ in large:
        assert all(capacity(n, p) >= sum(valuation(n - i, p) for i in range(width))
                   for p in small_primes)
    deficits = [
        {"endpoint": n, "prime": p, "capacity": capacity(n, p),
         "demand": sum(valuation(n - i, p) for i in range(width))}
        for n, p in large
    ]
    print(json.dumps({
        "checkedWidths": [width, width + 1],
        "minEndpoint": 1 << bit_count,
        "distinctMasksPerWidth": len(seen),
        "distinctWitnessPrimes": len(primes),
        "binaryWitnesses": counts[2],
        "prefixChecks": len(data["parts"]),
        "largeWitnesses": deficits,
    }, indent=2))


if __name__ == "__main__":
    main()
