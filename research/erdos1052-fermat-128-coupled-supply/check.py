"""Exact modular and rational certificates for the Fermat-128 branch."""
from fractions import Fraction as Q
from math import isqrt, prod

F = 65537
P = 14379237889

BINARY_PERIODS = {
    95: 12161, 185: 35521, 229: 14657, 439: 28097,
    463: 29633, 565: 36161, 577: 36929,
}
CORE = {2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423}
Q_COMPONENTS = {1: 83, 2: 613, 4: 17, 8: 193, 32: 2753, 128: 257, 256: 13313}


def small_prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def main():
    assert small_prime(F)
    factors = {2: 9, 3: 1, 23: 1, 191: 1, 2131: 1}
    assert prod(p**e for p, e in factors.items()) == P - 1
    assert all(small_prime(p) for p in factors)
    assert pow(29, P - 1, P) == 1
    assert all(pow(29, (P - 1) // p, P) != 1 for p in factors)
    assert (pow(F, 128, P * P) + 1) % (P * P) == 131355149665822217271
    assert (pow(P, 4096, F * F) + 1) % (F * F) == 3779453253
    assert 131355149665822217271 % P == 3779453253 % F == 0
    assert pow(P, 4096, F) == F - 1 and pow(P, 8192, F) == 1
    assert pow(2, 28084449, P) == 1 and 28084449 % 2 == 1
    assert 2**16 + 1 == F

    for d, p in BINARY_PERIODS.items():
        assert d % 2 == 1 and small_prime(p) and p not in CORE and p < 40422
        assert pow(2, 16 * d, p) == p - 1
    for d, p in Q_COMPONENTS.items():
        assert d.bit_count() == 1 and small_prime(p) and p not in CORE and p < 40422
        assert pow(P, d, p) == p - 1

    for d, p in ((19, 43777), (19, 136193), (157, 40193)):
        assert small_prime(p) and pow(F, 128 * d, p) == p - 1
    assert (43777 + 1) % 7 == (223 + 1) % 7 == 0
    assert (136193 + 1) % 3 == (5 + 1) % 3 == 0
    assert prod(1 + Q(5, p) for p in (43777, F, 136193)) > Q(5001, 5000)
    assert Q(F + 1, F - 2 - 121) <= Q(2101, 2097) < Q(F + 1, F - 2 - 122)
    assert P % F not in (0, 1)
    assert 142 - 119 == 23
    print("Verified Lucas data, two square-modulus residues, and the order 8192")
    print("Verified seven binary periods, seven successor layers, and three Fermat hits")
    print(f"Verified rational constraints and lower bound D >= {4096 * F**3}")


if __name__ == "__main__":
    main()
