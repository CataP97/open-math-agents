"""Exact small test for the potential equations of a fixed ordered family."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations


def interpolate(x, y, ratio):
    return tuple((1 - ratio) * a + ratio * b for a, b in zip(x, y))


def collinear(x, y, z):
    return (y[0] - x[0]) * (z[1] - x[1]) == (y[1] - x[1]) * (z[0] - x[0])


def potentials(constraints):
    """An edge (x,y,gain) requires potential[y] = gain * potential[x]."""
    adjacent = defaultdict(list)
    for x, y, gain in constraints:
        assert gain != 0
        adjacent[x].append((y, gain))
        adjacent[y].append((x, 1 / gain))
    values = {}
    for root in adjacent:
        if root in values:
            continue
        values[root] = F(1)
        pending = [root]
        while pending:
            x = pending.pop()
            for y, gain in adjacent[x]:
                predicted = values[x] * gain
                if y in values:
                    if predicted != values[y]:
                        return None
                else:
                    values[y] = predicted
                    pending.append(y)
    return values


def constraints(triples):
    pairs, ends = [], []
    for x, y, z, t in triples:
        pairs.append((("x", x), ("y", y), (1 - t) / t))
        ends.append((("x", x), ("z", z), 1 - t))
    return pairs, ends


def main():
    first = [(F(0), F(0)), (F(0), F(3))]
    second = [(F(4), F(0)), (F(4), F(4))]
    ratio = [F(1, 2), F(1, 2), F(1, 2), F(1, 3)]
    fourth_ratio = [F(1, 4), F(3, 5), F(2, 5), F(2, 3)]
    support = set(first + second)
    triples = []
    designated = set()
    for index, (x, y) in enumerate((x, y) for x in first for y in second):
        z = interpolate(x, y, ratio[index])
        w = interpolate(x, y, fourth_ratio[index])
        triples.append((x, y, z, ratio[index]))
        support.update((z, w))
        designated.add(frozenset((x, y, z, w)))

    assert len(support) == 12
    lines = {frozenset(z for z in support if collinear(x, y, z))
             for x, y in combinations(support, 2)}
    rich = {line for line in lines if len(line) == 4}
    assert max(map(len, lines)) == 4
    assert rich == designated

    pairs, ends = constraints(triples)
    assert potentials(pairs) is None
    assert potentials(ends) is not None
    for drop in range(len(triples)):
        first_graph, second_graph = constraints(triples[:drop] + triples[drop + 1 :])
        assert potentials(first_graph) is not None and potentials(second_graph) is not None
    print("12 rational points, exactly four 4-rich lines, no 5 collinear.")
    print("The four chosen triples have no first-to-second factorization.")
    print("Each three-triple subfamily admits both factorizations.")


if __name__ == "__main__":
    main()
