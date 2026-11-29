"""Check the cyclic block family and the color budget with integer arithmetic."""

from collections import Counter
from itertools import combinations, product
import json


def instance(order):
    points = set(product(range(3), range(5), range(order)))
    blocks = []
    for color, j, u, v in product(range(3), range(5), range(order), range(order)):
        slots = [(color, j), (color, (j + 1) % 5),
                 ((color + 1) % 3, (j + 2) % 5),
                 ((color + 2) % 3, (j + 2) % 5)]
        values = (u, v, (u + v) % order, (u + 2 * v) % order)
        blocks.append(frozenset((*slot, value) for slot, value in zip(slots, values)))
    return points, blocks


def audit(points, blocks):
    used = set()
    cross = 0
    for block in blocks:
        assert len(block) == 4 and block <= points
        assert {point[0] for point in block} == {0, 1, 2}
        for left, right in combinations(sorted(block), 2):
            assert (left, right) not in used
            used.add((left, right))
            cross += left[0] != right[0]
    colors = Counter(point[0] for point in points)
    budget = len(points)**2 - sum(size**2 for size in colors.values())
    assert 2 * cross == 10 * len(blocks) <= budget
    return {"points": len(points), "blocks": len(blocks), "orderedCrossPairs": 2 * cross,
            "orderedCrossBudget": budget}


def main():
    rows = []
    for order in (1, 3, 5, 7, 11):
        points, blocks = instance(order)
        record = audit(points, blocks)
        assert record["orderedCrossPairs"] == record["orderedCrossBudget"]
        assert 15 * len(blocks) == len(points)**2
        smaller = {p for p in points if p[0] != 0 or p[2] < order // 2}
        induced = [block for block in blocks if block <= smaller]
        record["restricted"] = audit(smaller, induced)
        record["fieldOrderOrBase"] = order
        rows.append(record)
    print(json.dumps(rows, sort_keys=True))


if __name__ == "__main__":
    main()
