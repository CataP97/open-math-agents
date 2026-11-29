"""Integer replay of the excluded residue classes and proof constants."""
from fractions import Fraction
from math import gcd, isqrt

P, Q = 274177, 67280421310721
EXCEPTIONS = {2, 3, 5, 7, 19, 31, 223, 607, 3967, 7933}
BINARY_WITNESSES = {769: 3, 3329: 13, 7937: 31, 11777: 23, 14081: 55}


def prime_small(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def factor_primes(n):
    factors = []
    for p in range(2, isqrt(n) + 1):
        if p * p > n:
            break
        if n % p == 0:
            factors.append(p)
            while n % p == 0:
                n //= p
    if n > 1:
        factors.append(n)
    return factors


def multiplicative_order(base, p):
    result = p - 1
    assert pow(base, result, p) == 1
    for ell in factor_primes(result):
        while result % ell == 0 and pow(base, result // ell, p) == 1:
            result //= ell
    return result


assert P * Q == 2**64 + 1
assert prime_small(P)
# Pocklington with the already factored portion of Q - 1.
certified = 373 * 2998279
assert (Q - 1) % certified == 0 and certified**2 > Q
assert pow(P, Q - 1, Q) == 1
for d in (373, 2998279):
    assert prime_small(d) and gcd(pow(P, (Q - 1) // d, Q) - 1, Q) == 1

for sender, receiver, excluded, half in ((P, Q, 14081, 640), (Q, P, 10753, 896)):
    d = multiplicative_order(sender, receiver)
    assert d == receiver - 1
    assert pow(sender, d // 2, receiver) == receiver - 1
    assert d // 2 % half == 0 and (d // 2 // half) % 2 == 1
    assert pow(sender, half, excluded) == excluded - 1

for prime in (P, Q):
    assert (2**64 + 1) % prime == 0 and (2**64 + 1) % prime**2 != 0
for e, witness in ((2, 13), (4, 17), (16, 449), (40, 401)):
    assert prime_small(witness) and witness < 20699 and witness not in EXCEPTIONS
    assert pow(Q, e, witness) == witness - 1

small = [p for p in range(3, 20699) if p not in EXCEPTIONS and prime_small(p)]
found = {}
for p in small:
    order = multiplicative_order(2, p)
    if order % 128 == 0 and order % 256 != 0:
        found[p] = order // 128
assert found == BINARY_WITNESSES
residue_two = [p for p in range(7, 74992) if p % 3 == 2 and prime_small(p)]
mass_witnesses = {}
for p in residue_two:
    order = multiplicative_order(2, p)
    if order % 128 == 0 and order % 256 != 0:
        mass_witnesses[p] = order // 128
assert mass_witnesses == {3329: 13, 7937: 31, 11777: 23, 14081: 55, 23297: 91,
                          40193: 157, 46337: 181, 57089: 223, 60161: 235}
assert all(pow(b, 16384, 65537) == 65536 for b in (P, Q))
survivors = [e for e in range(8, 53, 8) if all(pow(Q, e, p) != p - 1 for p in set(small + residue_two))]
assert survivors == [8, 24, 32]
assert (1 + Fraction(5, P)) * (1 + Fraction(5, Q)) ** 53 < Fraction(6001, 6000)
print(f"Scanned {len(small)} excluded odd primes, with exactly five relevant binary order witnesses.")
print(f"Scanned {len(residue_two)} residue-two primes, including five additional binary witnesses.")
print("Both cross orders, both forced forbidden primes, the rational cap, and surviving degrees 8, 24, 32 verified.")
