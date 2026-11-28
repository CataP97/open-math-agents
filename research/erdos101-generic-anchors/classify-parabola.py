"""An exact finite check of compatible triples of two-secant witnesses."""
from itertools import combinations, permutations


def edge(a, b):
    return tuple(sorted((a, b)))


def matching(a, b, c, d):
    return tuple(sorted((edge(a, b), edge(c, d))))


LABELS = range(6)
MATCHINGS = sorted({
    matching(*order)
    for four in combinations(LABELS, 4)
    for order in permutations(four)
})
PASCAL = {
    tuple(sorted((matching(a, b, d, e), matching(b, c, e, f), matching(c, d, f, a))))
    for a, b, c, d, e, f in permutations(LABELS)
}


def compatible(witnesses):
    edges = [e for w in witnesses for e in w]
    return len(set(edges)) == 6 and all(
        sum(any(v in e for e in w) for w in witnesses) != 1 for v in LABELS
    )


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def determinant(a, b, c):
    return sum(x*y for x, y in zip(a, cross(b, c)))


def evaluation(witness, ts):
    a, b = witness
    p = lambda i: (ts[i], ts[i]**2, 1)
    return cross(cross(*map(p, a)), cross(*map(p, b)))


def main():
    candidates = [ws for ws in combinations(MATCHINGS, 3) if compatible(ws)]
    assert len(MATCHINGS) == 45 and len(candidates) == 795
    assert len(PASCAL) == 60 and PASCAL <= set(candidates)

    ts = (0, 1, 2, 4, 9, 17)
    values = {w: evaluation(w, ts) for w in MATCHINGS}
    zeros = {ws for ws in candidates if determinant(*(values[w] for w in ws)) == 0}
    assert zeros == PASCAL
    print(f"sample={ts}, compatible={len(candidates)}, Pascal={len(zeros)}")


if __name__ == "__main__":
    main()
