"""Audit every proposed period and every edge of its contradiction."""

import json
from collections import Counter
from fractions import Fraction
from math import isqrt, lcm
from pathlib import Path

from search import OLD


def prime(n):
    return n > 1 and all(n % d for d in range(2,isqrt(n)+1))


def union_density(periods):
    terms = Counter()
    for p in periods:
        change = Counter({p:1})
        for d,m in terms.items():
            change[lcm(p,d)] -= m
        terms.update(change)
        terms = Counter({d:m for d,m in terms.items() if m})
    return sum((Fraction(m,d) for d,m in terms.items()),Fraction(0))


def main():
    rows = json.loads(Path(__file__).with_name("candidates.json").read_text())["covered"]
    checked_multiples = 0
    internal = []
    for period, row in rows:
        assert all(period % k for k in OLD)
        roots = {p:(d,k) for p,d,k in row["roots"]}
        for p,(d,k) in roots.items():
            assert prime(p) and p < 2_000_000 and d % 2 == 1
            assert period % k == 0 and pow(2,k,d) == 1
            assert pow(2,d,p) == p-1
            for i in range(1,65):
                level = period*i
                e = (pow(2,level,p-1)-1) % (p-1)
                assert pow(2,e,p) == p-1
                checked_multiples += 1
        first, second = row["collision"]
        assert first[-1] == second[-1] and first[-1] not in (2,3)
        assert first[-2] != second[-2]
        for path in (first,second):
            if path[0] == 0:
                assert path[1] in roots
            else:
                assert path[:2] == [3,41] and pow(3,764,41) == 40
            assert all(prime(p) and p not in (2,3) for p in path[1:])
            assert all((q+1) % p == 0 for q,p in zip(path[1:],path[2:]))
        if first[0] == second[0] == 0:
            internal.append(period)
    levels = [k for k,_ in rows]
    additional = union_density((*OLD,*levels))-union_density(OLD)
    print(f"{len(levels)} periods, {len(internal)} internal conflicts, "
          f"{checked_multiples} modular checks on multiples")
    print(f"New period classes add {100*float(additional):.6f} percentage points "
          "to the density of levels in the previous list.")


if __name__ == "__main__":
    main()
