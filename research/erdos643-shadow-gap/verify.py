"""Exact finite checks of the tripartite construction with K5 blocks."""
from itertools import combinations


def construction(prime: int) -> tuple[int, set[tuple[int, ...]]]:
    families: set[tuple[int, ...]] = set()
    for x in range(prime):
        for y in range(prime):
            z = (x + y) % prime
            private = 3 * prime + 2 * (prime * x + y)
            block = (x, prime + y, 2 * prime + z, private, private + 1)
            families.update(combinations(block, 3))
            changed_z = (2 * x + 3 * y) % prime
            defect = (changed_z - z) % prime
            if 0 < defect <= (prime - 1) // 2:
                families.add((x, prime + y, 2 * prime + changed_z))
    return 3 * prime + 2 * prime**2, families


def verify(prime: int) -> None:
    vertices, edges = construction(prime)
    assert len(edges) == 10 * prime**2 + prime * (prime - 1) // 2
    assert len({pair for edge in edges for pair in combinations(edge, 2)}) == 10 * prime**2
    assert {x for edge in edges for x in edge} == set(range(vertices))
    masks = [sum(1 << vertex for vertex in edge) for edge in edges]
    unions = set()
    for left, right in combinations(masks, 2):
        if left & right:
            continue
        union = left | right
        assert union not in unions, f"repeated disjoint union at p={prime}"
        unions.add(union)
    print(f"p={prime}, vertices={vertices}, edges={len(edges)}, shadow={10 * prime**2}, "
          f"unique disjoint unions={len(unions)}")


if __name__ == "__main__":
    for prime in (5, 7, 11):
        verify(prime)
