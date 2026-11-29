"""Exact independent arithmetic checks for the five Dickson shifts."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, gcd, prod


def add(a, b):
    result = [0] * max(len(a), len(b))
    for p in (a, b):
        for i, c in enumerate(p):
            result[i] += c
    return result


def mul(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            result[i + j] += c * d
    return result


def exact_quotient(a, b):
    """Long division of integer polynomials by a monic polynomial."""
    assert b[-1] == 1
    result = [0] * (len(a) - len(b) + 1)
    remainder = a[:]
    for i in reversed(range(len(result))):
        result[i] = remainder[i + len(b) - 1]
        for j, c in enumerate(b):
            remainder[i + j] -= result[i] * c
    assert not any(remainder), (a, b)
    return result


def divisors(n):
    return [i for i in range(1, n + 1) if n % i == 0]


@cache
def cyclotomic(n):
    p = [-1] + [0] * (n - 1) + [1]
    for d in divisors(n)[:-1]:
        p = exact_quotient(p, cyclotomic(d))
    return p


@cache
def trace_factor(n):
    if n == 1:
        return [-2, 1]
    if n == 2:
        return [2, 1]
    phi = cyclotomic(n)
    degree, rem = divmod(len(phi) - 1, 2)
    assert rem == 0 and phi == phi[::-1]
    rest = phi[:]
    result = [0] * (degree + 1)
    for k in range(degree, -1, -1):
        result[k] = rest[degree + k]
        for j in range(k + 1):
            rest[degree + k - 2 * j] -= result[k] * comb(k, j)
    assert not any(rest)
    return result


def check_trace_factors(through):
    previous, current = [2], [0, 1]
    checks = 0
    for m in range(1, through + 1):
        expected_max = (len(cyclotomic(6 * m)) - 1) // 2
        max_degree = 0
        for j, order in enumerate((2, 3, 4, 6, 1)):
            actual = add(current, [2 - j])
            predicted = [1]
            degree_choices = {0}
            for d in divisors(order * m):
                if d // gcd(d, m) != order:
                    continue
                q = trace_factor(d)
                max_degree = max(max_degree, len(q) - 1)
                multiplicity = 2 if j in (0, 4) and d > 2 else 1
                for _ in range(multiplicity):
                    predicted = mul(predicted, q)
                    if j == 2:
                        degree_choices |= {degree + len(q) - 1 for degree in degree_choices}
            if j == 2:
                power_of_two = m & -m
                assert all(degree % power_of_two == 0 for degree in degree_choices)
                assert m % 2 or (m // 2) not in degree_choices
            assert actual == predicted, (m, j)
            checks += 1
        assert max_degree == expected_max, m
        if m == 6:
            assert current == [-2, 0, 9, 0, -6, 0, 1]
            assert trace_factor(36) == [-3, 0, 9, 0, -6, 0, 1]
        previous, current = current, add([0] + current, [-c for c in previous])
    return checks


def check_sextic_fibers():
    p = 5
    values = list(product(range(p), repeat=3))
    constants = {}
    for (a, b, c), (d, e, f) in product(values, repeat=2):
        if (c + f) % p:
            continue
        coeffs = ((a*e + b*d) % p, (a*f + b*e + c*d) % p,
                  (a + b*f + c*e + d) % p, (b + c*f + e) % p)
        constants.setdefault(coeffs, set()).add(a*d % p)
    full = sorted(coeffs for coeffs, seen in constants.items() if len(seen) == p)
    assert full == [(1, 3, 4, 4), (2, 3, 2, 1), (3, 3, 3, 1), (4, 3, 1, 4)]
    assert all(a1 or a3 for a1, _, a3, _ in full)
    return len(values)**2, full


if __name__ == "__main__":
    print("Exact shift factorizations:", check_trace_factors(75))
    p = [5, 7, 11, 13, 17, 19, 23]
    assert p == [i for i in range(5, 24) if all(i % d for d in range(2, i))]
    first_six = prod(Fraction(q - 1, q) for q in p[:-1])
    first_seven = prod(Fraction(q - 1, q) for q in p)
    assert first_seven < Fraction(1, 2) < first_six
    assert prod(p) == 37_182_145
    print("Cutoff:", prod(p), "with ratios", first_six, first_seven)
    pairs, full = check_sextic_fibers()
    print("Cubic pairs:", pairs, "complete depressed fibers:", full)
