"""Check the coordinate identities by minors and cross products."""

from collections import Counter
from itertools import combinations, product
from random import Random


def minor(rows, i, j, k):
    a, b, c = rows
    return (
        a[i] * (b[j] * c[k] - b[k] * c[j])
        - a[j] * (b[i] * c[k] - b[k] * c[i])
        + a[k] * (b[i] * c[j] - b[j] * c[i])
    )


def check_projective():
    checks = 0
    for a, u in product((-2, -1, 1, 2), range(-2, 3)):
        for b, v, c, w in product(range(-2, 3), repeat=4):
            points = ((0, a, 1, u), (b, 0, 1, v), (c, -1, 0, w))
            spans = all(minor(points, *columns) == 0
                        for columns in combinations(range(4), 3))
            assert spans == (b == a*c and v == u+a*w)
            checks += 1
    print(f"{checks:,} homogeneous-span comparisons by determinants")


def check_pencil():
    points = list(product(range(-1, 2), repeat=2))
    checks = 0
    for h0, h1, h2 in product(range(-1, 3), repeat=3):
        if h0 == h1:
            continue
        for a, b, c in product(points, repeat=3):
            left = (b[0] - a[0], b[1] - a[1], h1 - h0)
            right = (c[0] - a[0], c[1] - a[1], h2 - h0)
            collinear = all(left[i] * right[j] == left[j] * right[i]
                            for i, j in combinations(range(3), 2))
            interpolation = all((c[i] - a[i])*(h1 - h0) == (b[i] - a[i])*(h2 - h0)
                                for i in range(2))
            assert collinear == interpolation
            checks += 1
    print(f"{checks:,} pencil comparisons by cross products")


def check_energy():
    generator = Random(101)
    samples = list(product((-3, -2, -1, 1, 2, 3), range(-5, 6)))
    for operation in (lambda a, b: (a[0]*b[0], a[1]+a[0]*b[1]),
                      lambda a, b: (a[0]+b[0], a[1]+b[1])):
        for _ in range(150):
            a, b, c = [set(generator.sample(samples, generator.randrange(1, 15)))
                       for _ in range(3)]
            total = sum(operation(x, y) in b for x, y in product(a, c))
            counts = Counter(operation(x, y) for x, y in product(a | c, repeat=2))
            assert total**2 <= len(b)*sum(k**2 for k in counts.values())
    print("300 finite energy comparisons")


if __name__ == "__main__":
    check_projective()
    check_pencil()
    check_energy()
