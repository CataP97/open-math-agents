from math import gcd, isqrt, prod


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def primes_through(limit):
    return [
        p for p in range(2, limit + 1)
        if all(p % d for d in range(2, isqrt(p) + 1))
    ]


def valuation(n, p):
    exponent = 0
    while n % p == 0:
        exponent += 1
        n //= p
    return exponent


def cyclotomic_values(x, index):
    values = {}
    for d in divisors(index):
        prior = prod(value for k, value in values.items() if d % k == 0)
        value, remainder = divmod(x**d - 1, prior)
        assert remainder == 0
        values[d] = value
    assert prod(values.values()) == x**index - 1
    return values


def carries(n, p):
    result = 0
    power = p
    while power <= 2 * n:
        result += 2 * (n % power) >= power
        power *= p
    return result


prime_power_checks = 0
primes = primes_through(211)
for index in range(1, 41):
    for x in range(2, 21):
        values = cyclotomic_values(x, index)
        for p in primes:
            if index % p == 0 or (x**index - 1) % p != 0:
                continue
            hits = [(d, value) for d, value in values.items() if value % p == 0]
            assert len(hits) == 1
            d, value = hits[0]
            assert (p - 1) % d == 0
            assert valuation(x**index - 1, p) == valuation(value, p)
            prime_power_checks += 1

margin_checks = 0
for index in (6, 12, 18, 30, 60, 210):
    phi = sum(gcd(k, index) == 1 for k in range(1, index + 1))
    for x in (10, 30, 100):
        for r in range(2, 5):
            if r * phi >= index:
                continue
            assert all(value**r <= x**index - 1
                       for value in cyclotomic_values(x, index).values())
            margin_checks += 1

indices = (2, 3, 5, 7)
period = prod(indices)
support = primes_through(11)
L = 6
exponents = {}
for p in support:
    residues = [valuation(i, p) for i in range(1, 5)]
    exponent = sum(
        residue * (period // index) * pow(period // index, -1, index)
        for index, residue in zip(indices, residues)
    ) % period
    exponents[p] = exponent + period * (L + sum(residues))

A = prod(p**exponent for p, exponent in exponents.items())
bases = [
    prod(p**((exponent - valuation(i, p)) // index)
         for p, exponent in exponents.items())
    for i, index in enumerate(indices, 1)
]
for t in (1, 2, 4, 13):
    N = A * t**period
    assert all(N % p**L == 0 for p in support)
    for i, (base, index) in enumerate(zip(bases, indices), 1):
        assert N == i * (base * t**(period // index))**index

lift_checks = 0
for p in primes_through(19):
    for j in range(1, 5):
        step = p**j
        modulus = step * p
        for a in range(1, 6):
            for e in (1, 3, 6, 11, 20):
                for t in range(1, 13):
                    if a * e * t % p == 0:
                        continue
                    baseline = a * pow(t, e, modulus)
                    differences = [
                        (a * pow(t + step * u, e, modulus) - baseline) % modulus
                        for u in range(p)
                    ]
                    coefficient = a * e * pow(t, e - 1, p) % p
                    assert differences == [(coefficient * u % p) * step for u in range(p)]
                    assert {diff // step for diff in differences} == set(range(p))
                    lift_checks += 1

selected_primes = (5, 7, 11, 13, 31)
coefficient = 6**6
congruences = {}
for p in selected_primes:
    t0 = pow(6, -1, p)
    modulus = p**2
    target = 1 + p * (p - 1)
    lifts = [t0 + p * u for u in range(p)
             if coefficient * pow(t0 + p * u, 6, modulus) % modulus == target]
    assert len(lifts) == 1
    congruences[modulus] = lifts[0]
period = prod(congruences)
t = sum(residue * (period // modulus) * pow(period // modulus, -1, modulus)
        for modulus, residue in congruences.items()) % period + period
endpoint = coefficient * t**6 - 1
for p in selected_primes:
    assert valuation(endpoint, p) == 1
    assert 2 * (endpoint % p**2) >= p**2

n = 36**6 - 1
factors = (5, 7, 13, 31, 37, 43, 97)
assert n == 2_176_782_335 and prod(factors) == n and (n + 1) % 6 == 0
assert all(p in primes and valuation(n, p) == 1 and p**4 <= n for p in factors)
assert carries(n, 31) == 0
print(f"Verified {prime_power_checks} cyclotomic valuations, {margin_checks} margin rows, "
      f"16 CRT rows, {lift_checks} local digit permutations, a five-prime CRT lift, and the carry deficit.")
