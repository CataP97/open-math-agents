from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random


def cross(u, v):
    x, y, z = u
    a, b, c = v
    return (y * c - z * b, z * a - x * c, x * b - y * a)


def normalize(vector):
    scale = next(value for value in vector if value)
    return tuple(value / scale for value in vector)


def homogeneous(point):
    return (*point, Q(1))


def join(u, v):
    return normalize(cross(homogeneous(u), homogeneous(v)))


def incidence(points):
    lines = defaultdict(set)
    for u, v in combinations(points, 2):
        lines[join(u, v)].update((u, v))
    return lines


def anchor(x, z, a):
    return tuple((z_i - a * x_i) / (1 - a) for x_i, z_i in zip(x, z))


def gain(x, w, z):
    i = next(i for i, (x_i, w_i) in enumerate(zip(x, w)) if x_i != w_i)
    a = (z[i] - w[i]) / (x[i] - w[i])
    assert all(z_i == a * x_i + (1 - a) * w_i for x_i, w_i, z_i in zip(x, w, z))
    return a


def projective_intersection(x, y, u, v):
    return normalize(cross(join(x, y), join(u, v)))


def scale(x):
    return 1 + x[0] / 11 - x[1] / 13


def chart(x):
    return tuple(value / scale(x) for value in x)


rows = ((Q(0), Q(0)), (Q(0), Q(2)))
columns = ((Q(4), Q(1)), (Q(5), Q(4)))
cases = {
    "balanced_finite": ((Q(1, 3), Q(2, 5)), (Q(1, 2), Q(3, 5))),
    "unbalanced": ((Q(1, 3), Q(2, 5)), (Q(1, 2), Q(2, 3))),
    "balanced_infinity": ((Q(1, 3), Q(1, 2)), (Q(1, 3), Q(1, 2))),
}
for name, a in cases.items():
    marks = {(i, j): anchor(rows[i], columns[j], a[i][j])
             for i, j in product(range(2), repeat=2)}
    points = [*rows, *columns, *marks.values()]
    assert len(set(points)) == 8
    support = {(i, j): join(rows[i], columns[j]) for i, j in marks}
    assert len(set(support.values())) == 4
    for (i, j), line in support.items():
        for numerator in range(1, 31):
            t = Q(numerator, 31)
            x = tuple((1 - t) * u + t * v for u, v in zip(rows[i], columns[j]))
            if x in points:
                continue
            candidate = incidence([*points, x])
            if len(candidate[line]) == 4 and max(map(len, candidate.values())) <= 4:
                points.append(x)
                break
        else:
            raise AssertionError("Could not extend the supporting line.")
    lines = incidence(points)
    assert len(points) == 12 and max(map(len, lines.values())) == 4
    assert all(len(lines[line]) == 4 for line in support.values())

    intersections = [projective_intersection(*rows, marks[0, j], marks[1, j])
                     for j in range(2)]
    balanced = a[0][0] * a[1][1] == a[0][1] * a[1][0]
    assert balanced == (intersections[0] == intersections[1])
    assert balanced == (name != "unbalanced")
    if name == "balanced_infinity":
        assert intersections[0][-1] == 0

    observed = {}
    for i, j in marks:
        observed[i, j] = gain(chart(rows[i]), chart(marks[i, j]), chart(columns[j]))
        assert observed[i, j] == a[i][j] * scale(rows[i]) / scale(columns[j])
    assert (observed[0, 0] * observed[1, 1] ==
            observed[0, 1] * observed[1, 0]) == balanced

generator = Random(101)
values = [Q(k, d) for d in range(3, 9) for k in range(1, d)]
energy_cases = 0
for count in range(2, 34):
    gains = [(generator.choice(values), generator.choice(values)) for _ in range(count)]
    labels = []
    for j, (a, b) in enumerate(gains, 1):
        z = (Q(1 + j), Q(j * (j + 1)))
        labels.append(projective_intersection(*rows, anchor(rows[0], z, a),
                                             anchor(rows[1], z, b)))
    balanced_pairs = sum(
        a * d == c * b
        for i, (a, b) in enumerate(gains)
        for j, (c, d) in enumerate(gains) if i != j
    )
    energy = sum(f * (f - 1) for f in Counter(labels).values())
    assert balanced_pairs == energy
    energy_cases += 1

print(f"Verified 3 no-five-collinear configurations and {energy_cases} exact collision counts.")
