"""Independently replay the local extremal formula and the aligned CRT example."""
from math import factorial, prod


def carries(base, value, depth=None):
    positions = []
    power = base
    index = 1
    limit = 2 * value if depth is None else base**depth
    while power <= limit:
        if power <= 2 * (value % power):
            positions.append(index)
        power *= base
        index += 1
    return positions


def valuation(base, value):
    copies = 0
    while value % base == 0:
        copies += 1
        value //= base
    return copies


def merge_congruence(a, m, b, n):
    adjustment = ((b - a) * pow(m, -1, n)) % n
    return a + m * adjustment, m * n


def check_formula():
    residue_count = 0
    short_count = 0
    cases = 0
    for p in (3, 5, 7, 11, 19, 23, 29):
        e = 1
        while (power := p**e) <= 50000:
            cases += 1
            first = (power + 1) // 2
            successes = [q for q in range(power) if len(carries(p, q, e)) == e]
            h = (p - 1) // 2
            assert len(successes) == h * (h + 1) ** (e - 1)
            assert min(successes) == first
            residue_count += power
            for q in successes:
                row = power * q
                assert valuation(p, row) == e
                assert carries(p, row, 2 * e) == list(range(e + 1, 2 * e + 1))
            for q in range(1, first):
                row = power * q
                if q % p:
                    assert len(carries(p, row)) < e
                    short_count += 1
            e += 1
    return cases, residue_count, short_count


def check_propagation():
    row = 23**3 * ((23**3 + 1) // 2)
    assert carries(23, row) == [4, 5, 6]
    endpoint = row + 1
    positions = [i for i in range(1, 6) if 23 <= 2 * ((endpoint // 23**i) % 23)]
    assert positions == [3]


def check_aligned():
    width = 19
    primes = ((23, 3, 1), (29, 2, 17), (31, 2, 19))
    endpoint, modulus = 0, factorial(width) ** 2
    for p, e, offset in primes:
        power = p**e
        residue = offset + power * ((power + 1) // 2)
        endpoint, modulus = merge_congruence(endpoint, modulus, residue, power**2)
    assert endpoint > width and endpoint % factorial(width)**2 == 0
    assert modulus == factorial(width)**2 * prod(p ** (2 * e) for p, e, _ in primes)
    for p, e, offset in primes:
        row = endpoint - offset
        assert valuation(p, row) == e
        assert carries(p, row, 2 * e) == list(range(e + 1, 2 * e + 1))
    return endpoint, modulus


if __name__ == "__main__":
    cases, residues, shorter = check_formula()
    check_propagation()
    endpoint, modulus = check_aligned()
    print(f"Checked {cases} base/depth pairs, {residues} quotient residues and {shorter} smaller exact-valuation rows.")
    print(f"Width-19 endpoint {endpoint} modulo {modulus} passes the three selected primes.")
