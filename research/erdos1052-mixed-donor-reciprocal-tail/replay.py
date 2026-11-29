from fractions import Fraction
from math import isqrt, prod


def sieve(limit):
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if is_prime[p]:
            is_prime[p * p::p] = b"\x00" * ((limit - p * p) // p + 1)
    return is_prime


def factors(n):
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = result.get(n, 0) + 1
    return result


def reciprocal(values):
    return sum((Fraction(1, p) for p in values), Fraction(0))


known = (6, 60, 90, 87_360, 146_361_946_186_458_562_560_000)
actual_families = []
for n in known:
    fs = factors(n)
    assert prod(p**e for p, e in fs.items()) == n
    assert prod(1 + p**e for p, e in fs.items()) == 2 * n
    simple = {p for p, e in fs.items() if p != 2 and e == 1}
    repeated = {p for p, e in fs.items() if p != 2 and e != 1}
    parents = {
        p: min(child) for p in simple
        if (child := [r for r in simple if (p + 1) % r == 0])
    }
    mixed = {p: r for p, r in parents.items()
             if any((p + 1) % q == 0 for q in repeated)}
    assert len(set(parents.values())) == len(parents)
    assert len(set(mixed.values())) == len(mixed)
    assert reciprocal(simple) < 1
    actual_families.append((simple, parents))
    actual_families.append((simple, mixed))

prime = sieve(250_000)
families = list(actual_families)
for seed in range(32):
    begin = 101 + 13 * seed
    children = [r for r in range(begin, begin + 180) if prime[r]][:25]
    parents = {}
    multipliers = list(range(2, 98, 2))
    for i, r in enumerate(children):
        offset = (13 * seed + 7 * i) % len(multipliers)
        for m in multipliers[offset:] + multipliers[:offset]:
            p = m * r - 1
            if prime[p] and p not in parents:
                parents[p] = r
                break
    families.append((set(children), parents))

checks = 0
for S, children in families:
    assert reciprocal(S) <= 1
    assert len(set(children.values())) == len(children)
    for p, r in children.items():
        assert r in S and (p + 1) % r == 0 and 2 * r <= p + 1
    for D in (4, 8, 16, 32, 64):
        for R in (30, 80, 125, 250, 500):
            cutoff = D * R
            large = []
            small = []
            for p, r in children.items():
                assert prime[p] and prime[r]
                if p < cutoff:
                    continue
                m = (p + 1) // r
                if m > D:
                    assert D * r <= p
                    large.append(p)
                else:
                    assert r >= R
                    small.append(p)
            assert reciprocal(large) <= Fraction(1, D)
            envelope = sum(
                (Fraction(sum(prime[m * r - 1] for m in range(2, D + 1)), r)
                 for r in S if r >= R),
                Fraction(0),
            )
            assert reciprocal(small) <= envelope
            assert reciprocal(p for p in children if p >= cutoff) == (
                reciprocal(small) + reciprocal(large)
            )
            checks += 1

print(f"Verified the unitary identities for {len(known)} numbers and "
      f"{checks} exact cutoff checks across {len(families)} configurations.")
