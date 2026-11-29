"""Find and independently replay forbidden prime paths in the 8p binary block."""

import argparse
from functools import lru_cache
import json
from math import isqrt
from pathlib import Path

FORCED = frozenset({7, 11, 17, 43, 67, 83, 257, 331, 661})


@lru_cache(maxsize=None)
def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def odd_prime_factors(n):
    while n % 2 == 0:
        n //= 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 2
    if n > 1:
        yield n


@lru_cache(maxsize=None)
def forbidden_path(q):
    if q in FORCED:
        return (q,)
    for child in odd_prime_factors(q + 1):
        if child > 3 and (suffix := forbidden_path(child)):
            return (q, *suffix)
    return ()


def search(lower, upper, multiplier_cap):
    exclusions = {}
    roots_examined = primes_in_branch = 0
    for p in range(lower + (1 - lower) % 6, upper + 1, 6):
        if not is_prime(p):
            continue
        primes_in_branch += 1
        for delta in range(1, multiplier_cap + 1):
            q = 16 * p * delta + 1
            if pow(2, 8 * p, q) != q - 1 or not is_prime(q):
                continue
            roots_examined += 1
            path = forbidden_path(q)
            if path:
                exclusions[p] = path
                break
    return {
        "minimum_p": lower, "maximum_p": upper, "maximum_multiplier": multiplier_cap,
        "branch_primes": primes_in_branch, "primitive_roots_examined": roots_examined,
        "excluded": [{"p": p, "path": list(path)} for p, path in exclusions.items()],
    }


def verify(records):
    found = set()
    for entry in records["excluded"]:
        p, path = entry["p"], entry["path"]
        assert is_prime(p) and p % 3 == 1 and p not in found
        assert records["minimum_p"] <= p <= records["maximum_p"]
        found.add(p)
        assert all(is_prime(q) and q > 3 for q in path)
        q = path[0]
        assert q != 257 and (q - 1) % (16 * p) == 0
        assert 1 <= (q - 1) // (16 * p) <= records["maximum_multiplier"]
        assert (2 ** (8 * p) + 1) % (257 * q) == 0
        assert all((parent + 1) % child == 0 and child < parent for parent, child in zip(path, path[1:]))
        assert path[-1] in FORCED
    return len(found)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--search", nargs=3, type=int, metavar=("FROM", "TO", "MULTIPLIER"))
    modes.add_argument("--replay", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    records = search(*args.search) if args.search else json.loads(args.replay.read_text())
    print(json.dumps({"exclusions_verified": verify(records), "branch_primes": records["branch_primes"],
                      "primitive_roots_examined": records["primitive_roots_examined"]}))
    if args.output:
        args.output.write_text(json.dumps(records, indent=2) + "\n")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions for certificate replay")
    main()
