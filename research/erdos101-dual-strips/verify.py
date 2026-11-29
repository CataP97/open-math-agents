"""Check the integer lines and vertices directly by intercept lookup."""

from collections import Counter


def check(m):
    slopes = range(4)
    width = {s: (20 + s*s)*4*m for s in slopes}
    lines = {(s, b) for s in slopes for b in range(-width[s], width[s] + 1)}
    corners = {(x, y) for x in range(m) for y in range(m)}
    sampled = set()
    for s, b in lines:
        origin = (-2 if b >= 0 else 2)*s*4*m
        segment = {(origin + i, s*(origin + i) + b) for i in range(m)}
        assert len(segment) == m
        sampled.update(segment)
    vertices = corners | sampled
    counts = Counter()
    for x, y in vertices:
        hits = {(s, y-s*x) for s in slopes} & lines
        assert len(hits) == 4, (m, x, y)
        counts.update(hits)
    assert min(counts[a] for a in lines) >= m
    assert len(lines) == 752*m + 4
    assert m <= len(lines) <= 1000*m
    assert m*m <= len(vertices)
    assert len(lines)**2 <= 1000000 * len(vertices)
    return len(lines), len(vertices), min(counts.values())


if __name__ == "__main__":
    total = 0
    for m in (1, 2, 3, 5, 8, 13):
        lines, vertices, minimum = check(m)
        total += vertices
        print(f"m={m:2}: {lines:5,} lines, {vertices:6,} vertices, min degree {minimum}")
    print(f"{total:,} independent vertex checks")
