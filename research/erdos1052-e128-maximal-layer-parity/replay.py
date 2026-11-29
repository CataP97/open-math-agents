from fractions import Fraction
from math import isqrt

F = 65_537
Q = 14_379_237_889
LAYERS = 119


def is_prime(value):
    if value < 2:
        return False
    if value % 2 == 0:
        return value == 2
    return all(value % divisor for divisor in range(3, isqrt(value) + 1, 2))


assert is_prime(F) and F == 2**16 + 1
assert Q % 3 == 1
assert pow(2, 28_084_449, Q) == 1

examples = ((560, 146_802_881), (1424, 373_298_753),
            (2096, 549_462_209), (2480, 650_127_041))
for u, q in examples:
    assert u % 32 == 16 and is_prime(q) and q % 3 == 2
    assert (q - 1) % (64 * F) == 0
    assert pow(2, u, q) != q - 1
    assert pow(2, u * F, q) == q - 1
    assert pow(2, u * F, q**2) != q**2 - 1

lower_bounds = []
for i in range(1, LAYERS + 1):
    modulus = 64 * F**i
    multiplier = next(m for m in range(1, 4) if (modulus * m + 1) % 3 == 2)
    assert multiplier == (2 if i % 2 else 1)
    lower_bounds.append(modulus * multiplier + 1)

assert lower_bounds[-1] == 128 * F**LAYERS + 1
assert 10**575 <= lower_bounds[-1] < 10**576
assert sum(Fraction(1, q) for q in lower_bounds) < Fraction(F + 2, 128 * (F**2 - 1))
assert 119 + (128 - (LAYERS + 1)) + 16 == 143
print("Verified 4 fresh-layer examples, 119 size bounds, and the exact arithmetic.")
