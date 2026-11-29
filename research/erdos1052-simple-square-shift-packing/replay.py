#!/usr/bin/env python3
"""Replay the integer packing inequalities and the known-number checks."""

from itertools import combinations
import json
from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def odd_square_factors(n):
    return {p for p in range(3, isqrt(n) + 1, 2) if prime(p) and n % p**2 == 0}


def integer_packing():
    donors = [q for q in range(3, 258, 2) if prime(q) and odd_square_factors(q + 1)]
    checked = 0
    nonempty = 0
    tight = 0
    for size in range(len(donors) + 1):
        for group in combinations(donors, size):
            checked += 1
            recipients = set().union(*(odd_square_factors(q + 1) for q in group))
            u = prod(recipients)
            q_prod = prod(group)
            half_prod = prod((q + 1) // 2 for q in group)
            assert half_prod % u**2 == 0
            assert 2 * half_prod <= q_prod + 1
            assert 2 * u**2 - 1 <= q_prod
            tight += 2 * u**2 - 1 == q_prod
            if not recipients:
                continue
            nonempty += 1
            assert recipients.isdisjoint(group)
            r = min(recipients)
            extra_half = (r**2 + 1) // 2
            assert extra_half >= r and extra_half % 2 == 1
            assert all(2 * r**2 - 1 <= q and extra_half < q for q in group)
            assert prod(range(3, 2 * len(recipients) + 2, 2)) <= u
            # The packed template with no additional odd factor cannot balance.
            odd_product = u**2 * q_prod
            odd_shifts = prod(q + 1 for q in group) * prod(p**2 + 1 for p in recipients)
            for a in (1, 2, 6, 18, 32):
                assert (2**a + 1) * odd_shifts != 2**(a + 1) * odd_product
    assert odd_square_factors(450) == {3, 5} and prime(449) and 449 == 2 * (3 * 5)**2 - 1
    return checked, nonempty, tight


def verify_known_numbers():
    factors = (
        {2: 1, 3: 1},
        {2: 2, 3: 1, 5: 1},
        {2: 1, 3: 2, 5: 1},
        {2: 6, 3: 1, 5: 1, 7: 1, 13: 1},
        {2: 18, 3: 1, 5: 4, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1,
         79: 1, 109: 1, 157: 1, 313: 1},
    )
    observed = []
    for factorization in factors:
        assert all(prime(p) for p in factorization)
        powers = [p**e for p, e in factorization.items()]
        n = prod(powers)
        assert prod(q + 1 for q in powers) == 2 * n
        assert not any(odd_square_factors(q + 1) for q, e in factorization.items()
                       if q != 2 and e == 1)
        observed.append(n)
    assert observed == [6, 60, 90, 87360, 146361946186458562560000]
    return observed


if __name__ == "__main__":
    groups, nonempty, tight = integer_packing()
    print(json.dumps({
        "donor_groups": groups,
        "nonempty_supports": nonempty,
        "tight_product_bounds": tight,
        "packed_templates_tested": nonempty * 5,
        "unitary_perfect_examples": verify_known_numbers(),
        "two_recipient_tight_donor": 449,
    }, indent=2))
