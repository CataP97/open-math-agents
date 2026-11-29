"""Check the descent inequalities and the budget in concrete unitary examples."""
from math import prod
import json


def factors(n):
    result = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            result[d] = result.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def floor_log(base, n):
    power = 0
    while n >= base:
        n //= base
        power += 1
    return power


def largest_parent(p):
    r = max(factors(p+1))
    assert 2*r <= p+1 and r < p
    return r


def replay():
    primes = [p for p in range(3, 50_001, 2) if factors(p) == {p: 1}]
    for p in primes:
        largest_parent(p)

    fifth = 2**18 * 3 * 5**4 * 7 * 11 * 13 * 19 * 37 * 79 * 109 * 157 * 313
    chain_count = vertices = valuations = crossed_count = 0
    for n in (6, 60, 90, 87360, fifth):
        support = factors(n)
        assert prod(p**e+1 for p, e in support.items()) == 2*n
        kernel = {p for p, e in support.items() if p != 2 and e >= 2}
        cap = max(kernel, default=0)
        for s in support:
            if s == 2 or support[s] != 1:
                continue
            chain_count += 1
            p = s
            crossed = []
            while True:
                if p in kernel:
                    crossed.append(p)
                vertices += 1
                if crossed:
                    crossed_count += 1
                    assert p <= crossed[-1] <= cap
                elif p != 2:
                    assert support[p] == 1
                for q, actual in factors(p+1).items():
                    valuations += 1
                    local = support.get(2, 0)+1 if q == 2 else support[q] if q in kernel else 1
                    assert actual <= max(floor_log(q, cap+1), 1, local)
                    if actual >= 2 and q != 2 and q not in kernel:
                        assert crossed and actual <= floor_log(q, crossed[-1]+1)
                        if len(kernel) == 1:
                            assert q*q <= cap+1
                if p == 2:
                    break
                p = largest_parent(p)
    assert 257**2 > 65537+1
    return {"odd_primes_checked": len(primes), "simple_source_chains": chain_count,
            "vertices": vertices, "vertices_after_crossing": crossed_count,
            "valuation_checks": valuations, "unitary_examples": 5}


if __name__ == "__main__":
    print(json.dumps(replay(), sort_keys=True, indent=2))
