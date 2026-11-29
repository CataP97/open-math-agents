"""Check the local two-descendant argument on finite prime data."""
from collections import Counter
from math import gcd, isqrt


OCCUPIED = {3: 11, 7: 13, 11: 43, 31: 61}


def factors(n):
    counts = Counter()
    d = 2
    while d * d <= n:
        while n % d == 0:
            counts[d] += 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        counts[n] += 1
    return counts


def primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = bytes((limit - p * p) // p + 1)
    return (p for p, bit in enumerate(sieve) if bit)


def odd_factors_of_successor(p):
    return {r: k for r, k in factors(p + 1).items() if r != 2}


def admissible_row(p):
    fs = odd_factors_of_successor(p)
    if any((r in OCCUPIED or r % 3 != 1 or k > 1) and r != 17 for r, k in fs.items()):
        return None
    return set(fs) - {17}


def main():
    quotient = 1_021_273_028_302_258_913
    assert 17**2 * quotient == 16**17 + 1
    assert quotient % 17 == 1 and quotient % 3 == 2
    for odd_multiple in range(1, 200, 2):
        assert pow(16, 17 * odd_multiple, quotient) == quotient - 1

    branched = unary = discarded = 0
    examples = {}
    candidates = []
    for p in primes(250_000):
        if p <= 17 or p % 32 != 17 or p % 3 != 1:
            continue
        assert ((p + 1) // 2) % 16 == 9
        row = admissible_row(p)
        if row is None:
            discarded += 1
            continue
        first = sorted(r for r in row if r % 16 != 1)
        assert first
        rows = {p: row}
        if len(first) >= 2:
            receivers = set(first[:2])
            branched += 1
            examples.setdefault("two immediate", (p, sorted(receivers)))
        else:
            [q] = first
            assert q % 16 == 9 and ((q + 1) // 2) % 8 == 5
            second = admissible_row(q)
            if second is None or row & second:
                discarded += 1
                continue
            s = min(r for r in second if r % 8 != 1)
            assert s != q and s % 16 != 1
            receivers = {q, s}
            rows[q] = second
            unary += 1
            examples.setdefault("two levels", (p, [q, s]))
        assert len(receivers) == 2 and all(r % 16 != 1 and r not in OCCUPIED for r in receivers)
        candidates.append((p, receivers, rows))

    # A synthetic collection of independently admissible rows retains one owner
    # per simple target. These rows test the counting argument without claiming
    # that their prime support satisfies the unitary perfect identity.
    owners = OCCUPIED.copy()
    roots = set()
    receivers = set()
    for p, chosen, rows in candidates:
        trial = owners.copy()
        for source, targets in rows.items():
            for target in targets:
                if trial.setdefault(target, source) != source:
                    break
            else:
                continue
            break
        else:
            owners = trial
            roots.add(p)
            assert receivers.isdisjoint(chosen)
            receivers.update(chosen)
    assert len(receivers) == 2 * len(roots)
    charged = roots | receivers | set(OCCUPIED) | {17}
    assert len(roots | receivers) == 3 * len(roots)
    assert sum(factors(p + 1)[2] for p in charged) >= 3 * len(roots) + 13
    assert all((source + 1) % target == 0 for target, source in OCCUPIED.items())
    assert sum(factors(p + 1)[2] for p in OCCUPIED) == 12
    assert branched and unary and roots and gcd(17, quotient) == 1
    print(f"{branched} roots with two immediate factors, {unary} with two levels, {discarded} discarded local rows.")
    print(f"{len(roots)} compatible roots with {len(receivers)} distinct outside descendants. Examples {examples}.")


if __name__ == "__main__":
    main()
