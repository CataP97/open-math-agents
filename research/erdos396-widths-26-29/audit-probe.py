#!/usr/bin/env python3
"""Audit the numerical extension using combinations and independent valuations."""

import argparse
from itertools import combinations
import json
from math import comb
from pathlib import Path

from generate import PRIOR_DIR, WIDTHS, load_prior


def check(row, digits, replay, primes):
    width, slack, bits = (row[key] for key in ("width", "slack", "bits"))
    assert bits == width - width.bit_count() + slack
    assert not row["solutions"]
    residuals = {entry["endpoint"]: entry for entry in row["largePrimeWitnesses"]}
    assert len(residuals) == row["largePrimeBlocked"]
    met = set()
    blocked = 0
    top = (1 << bits) - 1
    for size in range(slack + 1):
        for missing in combinations(range(bits), size):
            n = top - sum(1 << j for j in missing)
            if 2 * n.bit_count() < width + (n - width).bit_count():
                blocked += 1
                continue
            if any((p <= width or n % p < width) and
                   3 * digits(n, p) < width + digits(2 * n, p) + digits(n - width, p)
                   for p in primes):
                blocked += 1
                continue

            witness = residuals[n]
            p, need, available = (witness[key] for key in ("prime", "demand", "capacity"))
            assert p > 4093 and replay.prime(p)
            assert p * p > 2 * n and n % p < width and 2 * (n % p) < p
            assert need == sum(replay.valuation(n - j, p) for j in range(width))
            assert available == replay.capacity(n, p) == 0 < need
            met.add(n)

    assert met == residuals.keys()
    assert blocked == row["smallPrimeBlocked"]
    assert blocked + len(met) == row["cases"] == sum(comb(bits, i) for i in range(slack + 1))
    return {"width": width, "slack": slack, "lowerBound": 1 << bits,
            "cases": row["cases"], "largeWitnessEndpoints": len(met)}


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prior", type=Path, default=here.parent / PRIOR_DIR)
    args = parser.parse_args()
    generator = load_prior(args.prior, "generate")
    replay = load_prior(args.prior, "replay")
    primes = [p for p in range(3, 4094, 2) if replay.prime(p)]
    audits = []
    for slack in (5, 6):
        rows = json.loads((here / f"probe-slack-{slack}.json").read_text())
        assert tuple(row["width"] for row in rows) == WIDTHS
        assert all(row["slack"] == slack for row in rows)
        audits.extend(check(row, generator.digit_sum, replay, primes) for row in rows)
    print(json.dumps(audits, indent=2))


if __name__ == "__main__":
    main()
