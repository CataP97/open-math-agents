#!/usr/bin/env python3
"""Check a finite binary shell at widths 26 and 28 by exact factorization."""

import argparse
from collections import Counter
import json
from pathlib import Path

from generate import PRIOR_DIR, WIDTHS, load_prior


def local_deficit(n, width, p):
    n0, below, double = n, n - width, 2 * n
    deficit = 0
    while double >= p:
        n0 //= p
        below //= p
        double //= p
        deficit += 3 * n0 - below - double
    return deficit


def scan(width, slack, generator, replay, primes):
    bits = width - width.bit_count() + slack
    root = generator.Mask(bits, slack, (1 << bits) - 1)
    small = 0
    residuals = []
    exact_solutions = []
    for n in root.endpoints():
        if 2 * n.bit_count() < width + (n - width).bit_count():
            small += 1
            continue
        if any((p <= width or n % p < width) and local_deficit(n, width, p) > 0 for p in primes):
            small += 1
            continue
        factors = Counter()
        for j in range(width):
            for p, e in generator.factors(n - j):
                factors[p] += e
        obstructions = []
        for p, need in sorted(factors.items()):
            available = replay.capacity(n, p)
            if need > available:
                obstructions.append((p, need, available))
        if obstructions:
            p, need, available = next(row for row in obstructions if row[0]**2 > 2 * n)
            assert p > 4093 and available == 0
            residuals.append({"endpoint": n, "prime": p, "demand": need, "capacity": available})
        else:
            exact_solutions.append({"endpoint": n, "factors": sorted(factors.items())})
    assert small + len(residuals) + len(exact_solutions) == root.size()
    return {
        "width": width, "slack": slack, "bits": bits, "cases": root.size(), "smallPrimeBlocked": small,
        "largePrimeBlocked": len(residuals), "solutions": exact_solutions, "largePrimeWitnesses": residuals,
    }


def main():
    stage = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prior", type=Path, default=stage.parent / PRIOR_DIR)
    parser.add_argument("--slack", choices=(5, 6), type=int, required=True)
    args = parser.parse_args()
    gen = load_prior(args.prior, "generate")
    replay = load_prior(args.prior, "replay")
    primes = [p for p in range(3, 4094, 2) if replay.prime(p)]
    print(json.dumps([scan(w, args.slack, gen, replay, primes) for w in WIDTHS], indent=2))


if __name__ == "__main__":
    main()
