"""Check the cyclotomic residue and replay finite modular examples."""
from math import isqrt, lcm, prod


def primes_through(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = bytes((limit - p * p) // p + 1)
    return [i for i, flag in enumerate(sieve) if flag]


PRIMES = primes_through(250_000)


def factors(n):
    result = {}
    for p in PRIMES:
        if p * p > n:
            break
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
    if n > 1:
        result[n] = 1
    return result


def order(a, p):
    result = p - 1
    for q in factors(result):
        while result % q == 0 and pow(a, result // q, p) == 1:
            result //= q
    return result


def seed_divisible(m, p):
    return pow(16, m, p) == p - 1


def main():
    layers = {}
    squarefree_count = 0
    for d in range(1, 402, 2):
        # 16^d+1 is the product of Phi_(2e)(16) over e dividing odd d.
        numerator = 16**d + 1
        denominator = prod(value for e, value in layers.items() if d % e == 0)
        layer, remainder = divmod(numerator, denominator)
        assert remainder == 0
        layers[d] = layer
        if all(e == 1 for e in factors(d).values()):
            assert layer % 32 == 17
            squarefree_count += 1

    by_index = {}
    scanned_sources = 0
    for p in PRIMES:
        if p % 32 != 17:
            continue
        twice_d = order(16, p)
        if twice_d % 4 != 2:
            continue
        d = twice_d // 2
        index_factors = factors(d)
        if max(index_factors, default=1) <= 17 or any(e != 1 for e in index_factors.values()):
            continue
        if any(seed_divisible(d, q) for q in index_factors if q > 17):
            continue
        assert (p - 1) % (16 * d) == 0
        assert seed_divisible(d, p)
        if d in layers:
            assert layers[d] % p == 0
        successor = (p + 1) // 2
        assert successor % 16 == 9
        off = [r for r in factors(successor) if r != 2 and r % 16 != 1]
        assert off and all(not seed_divisible(d, r) for r in off)
        by_index.setdefault(d, (p, off[0]))
        scanned_sources += 1

    divisor_count_checks = 0
    for m in range(1, 402, 2):
        prime_support = factors(m)
        for threshold in (2, 17, 41, 149):
            eligible = [
                d for d in range(1, m + 1, 2)
                if m % d == 0 and max(factors(d), default=1) > threshold
                and all(e == 1 for e in factors(d).values())
            ]
            assert len(eligible) == 2**len(prime_support) - 2**sum(
                p <= threshold for p in prime_support
            )
            divisor_count_checks += 1

    # Combine two indices in the same odd exponent. Their different orders
    # still give two distinct primes even if a destination factor is shared.
    joint_checks = 0
    sample = None
    small_indices = sorted(d for d in by_index if d <= 400)
    for i, d in enumerate(small_indices):
        p, r = by_index[d]
        for e in small_indices[i + 1 :]:
            q, s = by_index[e]
            m = lcm(d, e)
            if any(seed_divisible(m, ell) for ell in factors(m) if ell > 17):
                continue
            assert p != q and seed_divisible(m, p) and seed_divisible(m, q)
            assert not seed_divisible(m, r) and not seed_divisible(m, s)
            assert (16 * d + 1) * (16 * e + 1) <= p * q
            joint_checks += 1
            if sample is None:
                sample = (m, d, e, p, q, r, s)

    assert scanned_sources > 0 and joint_checks > 0
    print(
        f"{squarefree_count} squarefree layer residues, {scanned_sources} selected primes, "
        f"{len(by_index)} distinct indices, {joint_checks} shared-exponent pairs, "
        f"{divisor_count_checks} divisor-count checks. "
        f"First (m, d, e, p, q, r, s) = {sample}."
    )


if __name__ == "__main__":
    main()
