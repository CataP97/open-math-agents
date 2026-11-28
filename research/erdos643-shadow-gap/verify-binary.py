"""Check the two-color construction independently by enumerating switches."""

from collections import defaultdict
from itertools import combinations, product


def family(p, *, color=True):
    squares = {x*x % p for x in range(p)}
    assert 2 in squares and 3 not in squares and 5 in squares
    edges = set()
    for x, y in product(range(p), repeat=2):
        d = (x + 2*y) % p
        c = int(d not in squares) if color else 0
        z = (x + y) % p
        a = (x + 3*y) % p
        b = (x + 4*y) % p
        block = (x, p+y, 2*p+z, 3*p+2*a+c, 5*p+2*b+c)
        edges.update(combinations(block, 3))
        if 0 < d <= (p-1)//2:
            edges.add((x, p+y, 2*p+(z+d) % p))
    return edges


def repeated_union(edges):
    apices = defaultdict(set)
    for edge in edges:
        for x in edge:
            apices[tuple(y for y in edge if x != y)].add(x)

    # Two fixed pairs supporting the same two apices must intersect.
    witnesses = defaultdict(list)
    checks = 0
    for base, support in apices.items():
        mask = (1 << base[0]) | (1 << base[1])
        for apex in combinations(sorted(support), 2):
            old = witnesses[apex]
            checks += len(old)
            for previous in old:
                if not previous & mask:
                    return len(apices), checks, (previous, mask, apex)
            old.append(mask)
    return len(apices), checks, None


def main():
    for p in (31, 41, 89):
        edges = family(p)
        assert len({v for e in edges for v in e}) == 7*p
        assert len(edges) == 10*p*p+p*(p-1)//2
        shadow, tests, witness = repeated_union(edges)
        assert shadow == 10*p*p and witness is None
        assert repeated_union(family(p, color=False))[2] is not None
        print(f"p={p}, vertices={7*p}, edges={len(edges)}, shadow={shadow}, "
              f"switch comparisons={tests}, uncolored control has a repeated union")


if __name__ == "__main__":
    main()
