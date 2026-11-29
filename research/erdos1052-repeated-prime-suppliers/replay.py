"""Replay valuations, residue lifts, and the five standard examples."""
from math import isqrt, prod
import json


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def valuation(n, q):
    assert n > 0
    count = 0
    while n % q == 0:
        n //= q
        count += 1
    return count


def order(p, q):
    residue = p % q
    for d in range(1, q):
        if residue == 1:
            return d
        residue = residue * p % q
    raise AssertionError((p, q))


def supplier(q, p, e):
    actual = valuation(p**e + 1, q)
    if p % q == 0:
        assert actual == 0
        return 0, 0
    period = order(p, q)
    available = period % 2 == 0 and e % period == period // 2
    assert available == (actual > 0)
    if q % 4 == 3 and e % 2 == 0:
        assert not available
    if not available:
        return 0, 0
    base = valuation(p**(period // 2) + 1, q)
    lift = valuation(e, q)
    assert base == valuation(p**(q - 1) - 1, q)
    assert actual == base + lift
    return base, lift


def check_small(primes):
    cases = suppliers = lifts = 0
    for q in primes:
        for p in range(2, 130):
            for e in range(1, 97):
                base, lift = supplier(q, p, e)
                cases += 1
                suppliers += base > 0
                lifts += lift > 0
    return {"valuation_cases": cases, "suppliers": suppliers, "positive_lifts": lifts}


def check_residues(primes):
    exhaustive = explicit = tested = 0
    for q in primes:
        for k in range(1, 9):
            modulus = q**k
            roots = {pow(a, q**(k - 1), modulus) for a in range(1, q)}
            assert {x % q for x in roots} == set(range(1, q))
            assert all(pow(x, q - 1, modulus) == 1 for x in roots)
            explicit += 1
            if modulus <= 80_000:
                found = {x for x in range(modulus) if pow(x, q - 1, modulus) == 1}
                assert found == roots
                exhaustive += 1
                tested += modulus
    return {"explicit_lift_sets": explicit, "exhaustive_sets": exhaustive,
            "residues_enumerated": tested}


def check_unitary():
    examples = [{2: 1, 3: 1}, {2: 2, 3: 1, 5: 1}, {2: 1, 3: 2, 5: 1},
                {2: 6, 3: 1, 5: 1, 7: 1, 13: 1},
                {2: 18, 3: 1, 5: 4, 7: 1, 11: 1, 13: 1, 19: 1, 37: 1,
                 79: 1, 109: 1, 157: 1, 313: 1}]
    results = []
    for factors in examples:
        assert all(is_prime(p) for p in factors)
        components = {p: p**e + 1 for p, e in factors.items()}
        n = prod(p**e for p, e in factors.items())
        assert prod(components.values()) == 2*n
        check = {}
        for q in factors:
            if q == 2:
                continue
            charges = {str(p): supplier(q, p, e) for p, e in factors.items()
                       if components[p] % q == 0}
            by_layer = [sum(value % q**j == 0 for value in components.values())
                        for j in range(1, factors[q] + 1)]
            assert sum(map(sum, charges.values())) == sum(by_layer) == factors[q]
            check[str(q)] = {"charges": charges, "layer_counts": by_layer}
        results.append({"n": n, "odd_budgets": check})
    assert results[-1]["odd_budgets"]["5"] == {
        "charges": {"2": (1, 0), "19": (1, 0), "79": (1, 0), "109": (1, 0)},
        "layer_counts": [4, 0, 0, 0],
    }
    return results


def main():
    primes = [q for q in range(3, 102) if is_prime(q)]
    print(json.dumps({**check_small(primes), **check_residues(primes),
                      "unitary_examples": check_unitary()}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
