#!/usr/bin/env python3
"""Compare the residue theorem and the uniform interval bound with direct division."""

import json

from probe import lower_deficit, p_rules


def exact(q, w, n):
    return 3 * (n // q) - (2 * n) // q - (n - w) // q


def contribution(q, w, r):
    return w // q + (r < w % q) - (2 * r >= q)


def binary(n, w):
    return w + (n - w).bit_count() - 2 * n.bit_count()


def main():
    single = 0
    for q in range(1, 25):
        for w in range(17):
            for n in range(w, 81):
                assert exact(q, w, n) == contribution(q, w, n % q)
                single += 1

    intervals = 0
    for p in (2, 3, 5, 7, 11, 13):
        for w in range(12):
            for lo in range(w, 49):
                for hi in range(lo, min(lo + 16, 65)):
                    rules = p_rules(p, w, hi)
                    bound = lower_deficit(lo, hi, rules)
                    actual = min(sum(exact(q, w, n) for q, *_ in rules)
                                 for n in range(lo, hi + 1))
                    assert bound <= actual
                    intervals += 1

    submasks = 0
    for n in range(256):
        m = n
        while True:
            for w in range(min(m, 18) + 1):
                delta = n.bit_count() - m.bit_count()
                assert binary(m, w) >= binary(n, w) + delta
                submasks += 1
            if m == 0:
                break
            m = (m - 1) & n

    print(json.dumps({
        "singleScales": single,
        "endpointIntervals": intervals,
        "binarySubmaskWindows": submasks,
    }, indent=2))


if __name__ == "__main__":
    main()
