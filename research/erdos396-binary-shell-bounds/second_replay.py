#!/usr/bin/env python3
"""Replay the new second-shell endpoints of widths 19 through 64."""

from collections import Counter
from itertools import combinations
import json

from replay import ROOT, blocks_digits, blocks_factorials, prime_small, verified_primes


def load_exceptions():
    data = json.loads((ROOT/"second-shell-exceptions.json").read_text())
    certified = verified_primes(data)
    rows = {}
    for record in data["records"]:
        w, n, i, p, q = (record[k] for k in ("width","n","offset","prime","quotient"))
        assert 0 <= i < w <= n and p in certified and n-i == p*q
        assert blocks_digits(n,w,p) and blocks_factorials(n,w,p)
        assert (w,n) not in rows
        rows[w,n] = p
    return rows, len(certified)


def scan():
    rare, nodes = load_exceptions()
    seen = set()
    p_candidates = [p for p in range(3, 258, 2) if prime_small(p)]
    tested = valid = 0
    counts = Counter()
    for w in range(19,65):
        m = w - w.bit_count()
        top = (1 << (m+2)) - 1
        first_upper = 1 << (m+1)
        for missing in range(3):
            for holes in combinations(range(m+2), missing):
                n = top - sum(1 << j for j in holes)
                if n < first_upper:
                    continue
                tested += 1
                assert n >= w
                if 2*n.bit_count() < w+(n-w).bit_count():
                    continue
                valid += 1
                p = next((p for p in p_candidates if blocks_digits(n,w,p)), None)
                if p is None:
                    assert (w,n) in rare
                    seen.add((w,n))
                    p = rare[w,n]
                assert blocks_factorials(n,w,p)
                counts[p] += 1
    assert seen == rare.keys()
    return {"first_width":19, "last_width":64, "new_second_shell_candidates":tested,
            "binary_failures":tested-valid, "odd_prime_failures":valid,
            "small_prime_failures":valid-len(seen), "large_prime_failures":len(seen),
            "most_frequent_blocker":counts.most_common(1)[0], "primality_certificate_primes":nodes}


if __name__ == "__main__":
    print(json.dumps(scan(), indent=2))
