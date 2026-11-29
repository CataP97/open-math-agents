"""Check reflected valuations and exact counts using factorial quotients."""

from math import prod


def factorial_valuation(n, prime):
    count = 0
    while n:
        n //= prime
        count += n
    return count


def supply(n, prime):
    return factorial_valuation(2*n, prime)-2*factorial_valuation(n, prime)


def valuation(n, prime):
    assert n > 0
    value = 0
    while n % prime == 0:
        value += 1
        n //= prime
    return value


def check_reflection():
    checks = 0
    for prime in (3, 5, 7, 11, 13):
        for stages in range(1, 5):
            modulus = prime**stages
            for q in range(1, modulus):
                if q % prime:
                    assert supply(q, prime) + supply(modulus-q, prime) == stages
                    checks += 1
    return checks


def check_window_counts():
    checks = 0
    for prime in (3, 5, 7, 11):
        for exponent in range(1, 4 if prime <= 7 else 3):
            stages = 2*exponent-1
            modulus = prime**stages
            offset = (prime-1)//2
            width = offset+1
            passed = 0
            for q in range(1, modulus):
                if q % prime == 0:
                    continue
                endpoint = prime**exponent*q+offset
                window = prod(endpoint-j for j in range(width))
                demand = valuation(window, prime)
                assert demand == exponent
                assert supply(endpoint, prime) == supply(q, prime)
                passed += supply(endpoint, prime) >= demand
                checks += 1
            assert 2*passed == (prime-1)*prime**(stages-1)
    return checks


def check_top_band():
    checks = 0
    for prime in (3, 5, 7, 11, 13):
        lower, upper = (prime-1)//2, (prime+1)//2
        for exponent in range(1, 4):
            modulus = prime**(exponent+1)
            cases = 0
            for q in range(1, (modulus+1)//2):
                if q % prime:
                    cases += supply(q, prime) >= exponent
                    checks += 1
            assert cases == lower**2*upper**(exponent-1)
    return checks


def check_joint_residues():
    checked = 0
    for specs in (((3, 1, 0), (5, 1, 1), (7, 1, 0)),
                  ((3, 2, 1), (5, 1, 0)),
                  ((5, 1, 1), (7, 1, 0), (11, 1, 1))):
        period = prod(p**(3*e-1) for p, e, _ in specs)
        allowed = passing = 0
        for n in range(period):
            checked += 1
            cofactors = [divmod(n % p**(3*e-1), p**e) for p, e, _ in specs]
            if not all(r == i and q % p for (p, _, i), (q, r) in zip(specs, cofactors)):
                continue
            allowed += 1
            if all(supply(q, p) >= e for (p, e, _), (q, _) in zip(specs, cofactors)):
                passing += 1
                for endpoint in (n, n+period, n+3*period):
                    for p, e, _ in specs:
                        assert valuation(endpoint*(endpoint-1), p) == e
                        assert supply(endpoint, p) >= e
        assert 2**len(specs)*passing == allowed
    return checked


if __name__ == "__main__":
    print(f"Reflected cofactor pairs checked: {check_reflection():,}")
    print(f"Unique-offset window valuations checked: {check_window_counts():,}")
    print(f"Top-band cofactor checks: {check_top_band():,}")
    print(f"Joint residue classes checked: {check_joint_residues():,}")
