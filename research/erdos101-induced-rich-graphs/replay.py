"""Construct and audit finite integer instances of the prescribed graph."""
from collections import defaultdict
from itertools import combinations
from math import gcd


def line(a, b):
    u = a[1] - b[1]
    v = b[0] - a[0]
    divisor = gcd(u, v) * (-1 if u < 0 or (u == 0 and v < 0) else 1)
    u, v = u // divisor, v // divisor
    return u, v, u * a[0] + v * a[1]


def fresh_witness(points, determined, a, b):
    target = line(a, b)
    dx, dy = b[0] - a[0], b[1] - a[1]
    banned = set()
    for forbidden in determined:
        if forbidden == target:
            continue
        u, v, c = forbidden
        numerator, denominator = c - u * a[0] - v * a[1], u * dx + v * dy
        if denominator and numerator % denominator == 0:
            banned.add(numerator // denominator)
    for x, _y in points:
        if (x - a[0]) % dx == 0:
            banned.add((x - a[0]) // dx)
    t = next(t for t in range(2, len(banned) + 3) if t not in banned)
    return a[0] + t * dx, a[1] + t * dy


def verify_graph(order, edges):
    anchors = [(i, i * i) for i in range(order)]
    points = anchors.copy()
    target_lines = set()
    determined = {line(a, b) for a, b in combinations(points, 2)}
    for a, b in sorted(edges):
        u, v = anchors[a], anchors[b]
        target_lines.add(line(u, v))
        for _ in range(2):
            witness = fresh_witness(points, determined, u, v)
            determined.update(line(witness, point) for point in points)
            points.append(witness)
    assert len(set(points)) == len(points) == order + 2 * len(edges)
    assert len(target_lines) == len(edges)

    lines = defaultdict(set)
    for a, b in combinations(points, 2):
        lines[line(a, b)].update((a, b))
    assert all(len(hit) == (4 if key in target_lines else 2) for key, hit in lines.items())
    assert all(sum(p in lines[key] for key in target_lines) == 1 for p in points[order:])

    position = {point: i for i, point in enumerate(points)}
    neighbors = defaultdict(set)
    for key in target_lines:
        for a, b in combinations(lines[key], 2):
            neighbors[a].add(b)
            neighbors[b].add(a)
    triangles = set()
    collinear_triangles = 0
    for a, adjacent in neighbors.items():
        for b, c in combinations(adjacent, 2):
            if position[a] < min(position[b], position[c]) and c in neighbors[b]:
                if line(a, b) != line(a, c):
                    triangles.add(frozenset((a, b, c)))
                else:
                    collinear_triangles += 1
    assert collinear_triangles == 4 * len(edges)
    expected = {
        frozenset((anchors[a], anchors[b], anchors[c]))
        for a, b, c in combinations(range(order), 3)
        if {(a, b), (b, c), (a, c)} <= edges
    }
    assert triangles == expected
    return len(points), len(triangles)


def main():
    tested = 0
    total_triangles = 0
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = {edge for i, edge in enumerate(pairs) if mask & (1 << i)}
            _, triangles = verify_graph(n, edges)
            total_triangles += triangles
            tested += 1

    large = []
    for n in (7, 12, 20):
        pairs = set(combinations(range(n), 2))
        points, triangles = verify_graph(n, pairs)
        assert points == n * n and triangles == n * (n - 1) * (n - 2) // 6
        large.append((n, points, triangles))
    print(f"{tested} labelled graphs through five vertices with {total_triangles} rich triangles.")
    print(f"Larger complete graphs (anchors, total points, rich triangles): {large}.")


if __name__ == "__main__":
    main()
