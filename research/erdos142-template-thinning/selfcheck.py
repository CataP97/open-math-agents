"""Check the shift identities and bounds on small intervals."""

from collections import Counter
from itertools import combinations
from fractions import Fraction


def nonempty_subsets(width):
    values = range(1, width + 1)
    return [frozenset(items)
            for length in values
            for items in combinations(values, length)]


def steps(values):
    return Counter(y - x for x, y, z in combinations(sorted(values), 3)
                   if x + z == 2 * y)


def check():
    sets = {n: [(items, steps(items)) for items in nonempty_subsets(n)]
            for n in range(1, 8)}
    pairs_checked = 0
    ratios_checked = 0
    for n, left in sets.items():
        for m, right in sets.items():
            for a, steps_a in left:
                for template, steps_template in right:
                    slices = [(a & {x + shift for x in template})
                              for shift in range(1 - m, n)]
                    nonempty = [(len(b), steps(b)) for b in slices if b]
                    pair_count = len(a) * len(template)
                    assert sum(size for size, _ in nonempty) == pair_count
                    assert max(size for size, _ in nonempty) * (n + m - 1) >= pair_count
                    pairs_checked += 1
                    for modulus in range(1, 5):
                        overlap = sum(count * steps_template[d] for d, count in steps_a.items()
                                      if d % modulus == 0)
                        costs = [(size, size + sum(count for d, count in counts.items()
                                                  if d % modulus == 0))
                                 for size, counts in nonempty]
                        assert sum(cost - size for size, cost in costs) == overlap
                        exact_bound = Fraction(len(nonempty)**2 * (pair_count + overlap),
                                               pair_count**3)
                        local_best = min(Fraction(cost, size**3) for size, cost in costs)
                        assert local_best <= exact_bound
                        if not overlap:
                            assert all(cost == size for size, cost in costs)
                        ratios_checked += 1
    return pairs_checked, ratios_checked


if __name__ == "__main__":
    pairs, ratios = check()
    print(f"Shift cardinality comparisons: {pairs:,}")
    print(f"Modular overlap and ratio comparisons: {ratios:,}")
