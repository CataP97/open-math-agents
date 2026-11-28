"""Enumerate the compact prime-field shadow examples and their disjoint unions."""
from itertools import combinations, product


def triples_for_prime(prime: int, *, refine: bool = True) -> set[tuple[int, ...]]:
    inputs = list(product(range(prime), repeat=2))
    table = {(x, y): (x, y, (x + y) % prime) for x, y in inputs}
    inverse_two = pow(2, -1, prime)
    inverse_three = pow(3, -1, prime)

    def changes(x: int, y: int) -> tuple[int, int, int]:
        return (
            (x - 2 * y) * inverse_two % prime,
            (y - x) * inverse_three % prime,
            (2 * x + 3 * y) % prime,
        )

    labels = {}
    for private_part, slope in enumerate((3, 4)):
        base = {u: (u[0] + slope * u[1]) % prime for u in inputs}
        conflicts = {u: set() for u in inputs}
        for missing in range(3):
            old_label = {(base[u], table[u][missing]): u for u in inputs}
            new_label = {(base[u], changes(*u)[missing]): u for u in inputs}
            assert len(old_label) == len(new_label) == prime**2
            for key, u in new_label.items():
                v = old_label[key]
                if u != v:
                    conflicts[u].add(v)
                    conflicts[v].add(u)
        colors: dict[tuple[int, int], int] = {}
        for u in inputs:
            assert len(conflicts[u]) <= 6
            used = {colors[v] for v in conflicts[u] if v in colors}
            colors[u] = next(c for c in range(7) if c not in used) if refine else 0
        labels[slope] = {
            u: 3 * prime + private_part * 7 * prime + 7 * base[u] + colors[u]
            for u in inputs
        }

    edges: set[tuple[int, ...]] = set()
    for u, (x, y, z) in table.items():
        block = (x, prime + y, 2 * prime + z, labels[3][u], labels[4][u])
        edges.update(combinations(block, 3))
        new_z = changes(x, y)[2]
        if 0 < (new_z - z) % prime <= (prime - 1) // 2:
            edges.add((x, prime + y, 2 * prime + new_z))
    return edges


def repeated_union(edges: set[tuple[int, ...]]) -> tuple[int, int]:
    masks = [sum(1 << vertex for vertex in edge) for edge in edges]
    unions = set()
    for left, right in combinations(masks, 2):
        if left & right:
            continue
        union = left | right
        if union in unions:
            return union, len(unions)
        unions.add(union)
    return 0, len(unions)


def verify(prime: int) -> None:
    edges = triples_for_prime(prime)
    assert max(max(e) for e in edges) < 17 * prime
    assert len(edges) == 10 * prime**2 + prime * (prime - 1) // 2
    shadow = {pair for edge in edges for pair in combinations(edge, 2)}
    assert len(shadow) == 10 * prime**2
    witness, count = repeated_union(edges)
    assert witness == 0, f"repeated disjoint union at p={prime}"
    assert repeated_union(triples_for_prime(prime, refine=False))[0] != 0
    print(f"p={prime}, vertices={17 * prime}, used={len({v for e in edges for v in e})}, "
          f"edges={len(edges)}, shadow={len(shadow)}, unique disjoint unions={count}")


if __name__ == "__main__":
    for prime in (7, 11, 13):
        verify(prime)
