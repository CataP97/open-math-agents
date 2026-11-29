"""Independently check the supplier tables and the two rational bounds."""

from collections import deque
from fractions import Fraction
from itertools import product
import json
from math import isqrt, prod


ANCHORS = {5,7,11,13,19,31,43,61,103,127}
SUPPLIER_FLOORS = {7:41, 11:65, 13:181, 31:123, 43:257, 61:487, 103:617, 127:761}
SUPPLIER_IN_SUPPORT = {7:13, 11:43, 13:103, 31:61}


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factor(n):
    factors = {}
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            factors[divisor] = factors.get(divisor, 0) + 1
            n //= divisor
        divisor += 1
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def forced_ternary_cost(index):
    seed = factor(2**index + 1)
    count = seed.get(3, 0)
    pending = deque(p for p in seed if p > 3)
    visited = set()
    while pending:
        prime = pending.popleft()
        if prime in visited:
            continue
        visited.add(prime)
        factors = factor(prime + 1)
        count += factors.get(3, 0)
        pending.extend(p for p in factors if p > 3)
    return count, sorted(visited)


def main():
    tested = 0
    for q, limit in SUPPLIER_FLOORS.items():
        for i in range(1, limit // (2 * q) + 1):
            candidate = 2 * q * i - 1
            assert not is_prime(candidate) or candidate in ANCHORS
            tested += 1

    optional = sorted(ANCHORS - {5, 19})
    caps = []
    for bits in product((False, True), repeat=len(optional)):
        present = {5, 19} | {p for p, has_prime in zip(optional, bits) if has_prime}
        if any(parent in present and child not in present
               for child, parent in SUPPLIER_IN_SUPPORT.items()):
            continue
        anchored = Fraction(1)
        for prime in present:
            anchored *= Fraction(prime + 1, prime)
            limit = SUPPLIER_FLOORS.get(prime)
            if limit is not None and SUPPLIER_IN_SUPPORT.get(prime) not in present:
                anchored *= Fraction(limit + 1, limit - 1)
        remaining = 2 - sum(factor(p + 1).get(3, 0) for p in present)
        caps.append(anchored * Fraction(2048, 2047) * Fraction(24, 23)**remaining)
    cap = max(caps)
    extended = cap * Fraction(684, 683) * Fraction(2732, 2731)
    assert len(caps) == 72
    assert cap == Fraction(536870912, 284502295)
    assert extended < Fraction(36, 19) == Fraction(243 * 512, 128 * 513)

    assert factor(2**9 + 1) == {3: 3, 19: 1}
    assert factor(2**11 + 1) == {3: 1, 683: 1}
    assert factor(2**13 + 1) == {3: 1, 2731: 1}
    assert factor(684)[3] == 2 and factor(2732) == {2: 2, 683: 1}
    costs = {index: forced_ternary_cost(index) for index in (21, 23)}
    assert all(count == 6 for count, _ in costs.values())
    print(json.dumps({
        "supplierCandidatesChecked": tested,
        "anchorMembershipCases": len(caps),
        "twoUnitCap": str(cap),
        "longerPathCap": str(extended),
        "requiredAtLeast": "36/19",
        "forcedTernaryCosts": costs,
    }, sort_keys=True))


if __name__ == "__main__":
    main()
