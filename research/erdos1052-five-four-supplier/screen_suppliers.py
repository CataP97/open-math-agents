"""Exact rational bounds on a five-four unitary-perfect support with a known supplier of 3."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt


def smallest_factors(limit):
    least = list(range(limit + 1))
    for prime in range(2, isqrt(limit) + 1):
        if least[prime] == prime:
            for n in range(prime * prime, limit + 1, prime):
                if least[n] == n:
                    least[n] = prime
    return least


def factorize(n, least):
    exponents = Counter()
    while n > 1:
        prime = least[n]
        exponents[prime] += 1
        n //= prime
    return exponents


def naive_bound(prime):
    return F(prime + 1, prime - 1)


def abundance(prime):
    return F(prime + 1, prime)


def lower_weight(forced):
    result = F(626, 625)
    for prime in forced:
        result *= abundance(prime)
    return result


def screen(supplier, raw, cutoff, minimum_a, seed_reserve, included=(), excluded=()):
    """Greedily bound every ascent with table entries for possible parents."""
    forced = {supplier, 3, 79, 157, 313, *included}
    todo = list(forced)
    source = {3: supplier, 79: 157, 157: 313, 313: None}
    while todo:
        p = todo.pop()
        if p not in raw or p in excluded:
            return None
        _, simple = raw[p]
        for child in simple:
            if child in source and source[child] != p:
                return None
            source[child] = p
            if child not in forced:
                forced.add(child)
                todo.append(child)
    reserve = sum(raw[p][0] for p in forced if raw[p][1])
    if reserve + seed_reserve > 4 or lower_weight(forced) >= 2:
        return None

    candidates = {}
    for p, (e5, simple) in raw.items():
        if p in excluded or (p % 3 == 2 and p != supplier) or (p not in forced and e5 + reserve + seed_reserve > 4):
            continue
        if any(c % 3 == 2 and c != supplier for c in simple):
            continue
        if any(c in source and source[c] != p for c in simple):
            continue
        if any(c not in candidates for c in simple):
            continue
        candidates[p] = (e5, simple)

    if not forced.issubset(candidates):
        return None

    weights = {}
    parent_max = {}
    mersennes = []
    other_leaves = []
    for p in reversed(candidates):
        e5, simple = candidates[p]
        if p in source:
            parent = source[p]
            if parent is None:
                rest = F(1)
            elif parent not in weights:
                return None
            else:
                # A fixed supplier can advance this path only if the child is minimal.
                rest = weights[parent] if candidates[parent][1][0] == p else F(1)
        else:
            rest = max(parent_max.get(p, F(1)), naive_bound(max(cutoff + 1, 2 * p - 1)))
        weight = abundance(p) * rest
        weights[p] = weight
        if simple:
            child = simple[0]
            parent_max[child] = max(parent_max.get(child, F(1)), weight)
        elif e5:
            other_leaves.append((p, e5, weight))
        else:
            mersennes.append((p, weight))

    # Mersenne primes not in the table start at a power of 2 above cutoff.
    smallest_large_mersenne = 2 ** (cutoff + 1).bit_length() - 1
    top = F(smallest_large_mersenne + 1, smallest_large_mersenne - 3)
    for _, weight in mersennes:
        top *= weight

    budget = 4 - reserve - seed_reserve
    # Any generalized leaf outside the table costs at least one 5.
    options = [naive_bound(cutoff + 1) ** used for used in range(budget + 1)]
    forced_leaf_weight = F(1)
    for p, e5, weight in other_leaves:
        if p in forced:
            forced_leaf_weight *= weight
            budget -= e5
        else:
            for used in range(len(options) - 1, e5 - 1, -1):
                options[used] = max(options[used], options[used - e5] * weight)
    if budget < 0:
        return None
    upper = top * (F(1) + F(1, 2 ** minimum_a)) * F(626, 625) * forced_leaf_weight * options[budget]
    return upper


def make_table(cutoff):
    least = smallest_factors(cutoff + 1)
    raw = {}
    for p in range(3, cutoff + 1, 2):
        if least[p] != p or p == 5:
            continue
        pieces = factorize(p + 1, least)
        pieces.pop(2)
        e5 = pieces.pop(5, 0)
        if all(e == 1 for e in pieces.values()) and e5 <= 4:
            raw[p] = (e5, tuple(sorted(pieces)))
    return raw


def main():
    cutoff = 20000
    raw = make_table(cutoff)
    candidates = [p for p in raw if p <= 758 and p % 3 == 2]
    for reserve in (0, 1):
        remaining = []
        for q in candidates:
            upper = screen(q, raw, cutoff, 128, reserve)
            if upper is not None and upper >= 2:
                remaining.append((q, float(upper)))
        print(f"seed 5-adic reserve {reserve}: {len(remaining)} of {len(candidates)} survive: {remaining}")


if __name__ == "__main__":
    main()
