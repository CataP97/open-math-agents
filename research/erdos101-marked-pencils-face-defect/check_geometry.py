"""Exact chamber, diagonal, and sampling checks on small real arrangements."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd

from check import expected_weight

P = Q(12, 23)
R_COEFF = Q(8470, 60835)
O_COEFF = Q(5808, 60835)


def vertices_of(points):
    vertices = defaultdict(int)
    for (i, (x, y)), (j, (q, r)) in combinations(enumerate(points), 2):
        a, b = r - y, x - q
        g = gcd(a, b)
        a, b = a // g, b // g
        if a < 0 or (a == 0 and b < 0):
            a, b = -a, -b
        vertices[a, b, -a * x - b * y] |= 1 << i | 1 << j
    assert max(mask.bit_count() for mask in vertices.values()) <= 4
    return vertices


def dual_order(vertices, point):
    return sorted(
        (v for v, mask in vertices.items() if mask & (1 << point)),
        key=lambda v: (v[0] == 0, Q(v[1], v[0]) if v[0] else 0),
    )


def face_key(signs):
    return signs if signs[0] > 0 else tuple(-sign for sign in signs)


def chambers(points, marks, active, vertices, orders):
    """Use interior edge vectors and exact side signs to identify chambers."""
    active_ids = [i for i in range(len(points)) if active & (1 << i)]
    faces, robust = Counter(), []
    for i in active_ids:
        present = [v for v in orders[i] if (vertices[v] & active).bit_count() >= 2]
        assert len(present) >= 2
        for index, v in enumerate(present):
            w = present[(index + 1) % len(present)]
            sign = 1 if index + 1 < len(present) else -1
            a, b, c = (x + sign * y for x, y in zip(v, w))
            sides = []
            for j in active_ids:
                x, y = points[j]
                value = a * x + b * y + c
                assert (value == 0) == (i == j)
                sides.append((value > 0) - (value < 0))
            line_index = active_ids.index(i)
            side_keys = []
            for line_side in (-1, 1):
                sides[line_index] = line_side
                key = face_key(tuple(sides))
                side_keys.append(key)
                faces[key] += 1
            if (not (marks & (1 << i)) and (vertices[v] & marks).bit_count() >= 2
                    and (vertices[w] & marks).bit_count() >= 2):
                robust.append((i, v, w, line_index, side_keys))
    assert min(faces.values()) >= 3
    counts = Counter((mask & active).bit_count() for mask in vertices.values())
    defect = counts[2] - counts[4] - 3
    assert defect == sum(size - 3 for size in faces.values())
    return faces, robust, defect


def check_arrangement(points, marked_ids):
    vertices = vertices_of(points)
    orders = [dual_order(vertices, i) for i in range(len(points))]
    marks = sum(1 << i for i in marked_ids)
    available = [i for i in range(len(points)) if not marks & (1 << i)]
    m, u = len(marked_ids), len(available)
    assert m >= 5
    samples = {}
    for choice in product((False, True), repeat=u):
        active = marks + sum(1 << i for i, keep in zip(available, choice) if keep)
        samples[active] = chambers(points, marks, active, vertices, orders)

    preimages = defaultdict(set)
    numerator_edges = numerator_defect = edge_tests = 0
    for active, (faces, edges, defect) in samples.items():
        new = active.bit_count() - m
        mass = 12**new * 11**(u - new)
        numerator_edges += mass * len(edges)
        numerator_defect += mass * defect
        for i, v, w, position, (left, right) in edges:
            first = face_key(left[:position] + left[position + 1:])
            second = face_key(right[:position] + right[position + 1:])
            assert first == second
            reduced = active ^ (1 << i)
            after = samples[reduced][0][first]
            assert after == faces[left] + faces[right] - 2 >= 4
            key = (reduced, first)
            diagonal = (i, frozenset((v, w)))
            assert diagonal not in preimages[key]
            preimages[key].add(diagonal)
            assert len(preimages[key]) <= min(after * (after - 3) // 2, after)
            edge_tests += 1

    E_edges = Q(numerator_edges, 23**u)
    E_defect = Q(numerator_defect, 23**u)
    assert E_edges <= Q(5, 2) * P / (1 - P) * E_defect
    classes = Counter((mask.bit_count(), (mask & marks).bit_count())
                      for mask in vertices.values())
    R = sum((k - i) * count for (k, i), count in classes.items() if i >= 2)
    O = classes[2, 0]
    B = sum((k - i) * count for (k, i), count in classes.items()
            if i < 2 and (k, i) != (2, 0))
    assert E_edges >= P * (1 - P) * ((1 + P) * (R - u - B) - 2 * P * O)
    assert E_defect >= R_COEFF * (R - B - u) - O_COEFF * O
    assert E_defect + 3 == sum(
        count * expected_weight(k, i, Q(1), P) for (k, i), count in classes.items()
    )
    incidences = sum(i * count for (k, i), count in classes.items() if k == 4)
    assert 447539 * incidences + 547515 - 25410 * u <= (
        286699 * comb(m, 2) + 120630 * m * u + 67104 * comb(u, 2)
    )
    return len(samples), edge_tests


def main():
    for k in (2, 3, 4):
        for i in range(k + 1):
            score = -O_COEFF if (k, i) == (2, 0) else (k - i) * R_COEFF * (
                1 if i >= 2 else -1
            )
            w = expected_weight(k, i, Q(1), P) - score
            assert 447539 * (i if k == 4 else 0) + 182505 * w <= (
                286699 * comb(i, 2) + 120630 * i * (k - i) + 67104 * comb(k - i, 2)
            )
    grid = list(product(range(4), repeat=2))
    cases = [
        ([(x, y) for x, y in grid if x < 3 and y < 3], [0, 2, 4, 6, 8]),
        ([(x, y) for x, y in grid if x < 3], [0, 1, 3, 7, 9, 10]),
        (grid, [i for i, (x, y) in enumerate(grid) if (x + y) % 2 == 0]),
        (grid, [1, 3, 5, 6, 8, 10, 12, 15]),
        ([(x, x*x+x) for x in range(9)], [0, 2, 4, 6, 8]),
    ]
    totals = [check_arrangement(points, marked) for points, marked in cases]
    samples, edges = map(sum, zip(*totals))
    assert edges > 0
    print(f"Verified 12 corrected slacks, {samples} samples, and {edges} diagonal deletions")


if __name__ == "__main__":
    main()
