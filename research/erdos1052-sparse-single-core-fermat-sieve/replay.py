#!/usr/bin/env python3
"""Replay the Fermat prime progression and the seven coprime seed splits."""

from functools import cache
from math import gcd, isqrt, prod
import json
from pathlib import Path


# The seven split witnesses come from the signed notes of ubuwaits.
SPLITS = {
    9: (2424833, 7455602825647884208337395736200454918783366342657),
    11: (974849, 3560841906445833920513),
    12: (114689, 26017793),
    13: (2710954639361, 2663848877152141313),
    15: (2327042503868417, 168768817029516972383024127016961),
    18: (13631489, 81274690703860512587777),
    19: (70525124609, 37590055514133754286524446080499713),
}


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def check_paths():
    data = json.loads(Path(__file__).with_name("path-certificates.json").read_text())
    nodes = {int(n): entry for n, entry in data["lucasNodes"].items()}
    paths = {int(v): chain for v, chain in data["paths"].items()}

    @cache
    def certify(n):
        if n <= data["trialCutoff"]:
            assert prime(n)
            return
        cert = nodes[n]
        factors = cert["factors"]
        witness = cert["witness"]
        assert prod(p**e for p, e in factors) == n-1
        assert pow(witness, n-1, n) == 1
        for p, e in factors:
            assert 1 < p < n and e > 0
            certify(p)
            assert pow(witness, (n-1)//p, n) != 1

    for n in nodes:
        certify(n)
    for v, chain in paths.items():
        assert pow(2, 1<<v, chain[0]) == chain[0]-1
        for p, q in zip(chain, chain[1:]):
            certify(p)
            assert p % 3 == 1 and (p+1) % q == 0
        end = chain[-1]
        assert end % 2 == 1 and end % 3 == 2 and end % 5 != 0
        assert gcd(end, pow(2, 1<<v, end)+1) == 1
    assert set(paths).isdisjoint(SPLITS)
    assert set(paths) | set(SPLITS) == set(range(6, 20))
    return len(nodes), sorted(paths)


def main():
    bound = 1 << 38
    candidates_by_index = {}
    hits = []
    for v in range(20, 36):
        stride = 1 << (v + 2)
        candidates = 0
        for k in range(1, (bound - 2) // stride + 1):
            p = k * stride + 1
            assert p < bound
            if p % 3 != 2:
                continue
            candidates += 1
            if pow(2, 1 << v, p) == p - 1:
                hits.append((v, p))
        candidates_by_index[v] = candidates
    assert sum(candidates_by_index.values()) == 43682
    assert hits == [(23, 167772161)]
    assert prime(hits[0][1])

    for v, (a, b) in SPLITS.items():
        assert a % 3 == b % 3 == 2 and gcd(a, b) == 1
        assert pow(2, 1 << v, a) == a - 1
        assert pow(2, 1 << v, b) == b - 1

    nodes, paths = check_paths()
    print(json.dumps({"primeBound": bound, "candidates": sum(candidates_by_index.values()),
                      "candidatesByIndex": candidates_by_index, "survivors": hits,
                      "coprimeSplitIndices": sorted(SPLITS), "descendingPathIndices": paths,
                      "lucasNodes": nodes}, indent=2))


if __name__ == "__main__":
    main()
