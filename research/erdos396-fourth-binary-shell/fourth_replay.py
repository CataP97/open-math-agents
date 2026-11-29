#!/usr/bin/env python3
"""Replay the fourth shell, including each high-prime obstruction."""

from collections import Counter
from itertools import combinations
import gzip
import json
from math import comb
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
BASIS = ROOT.parent / "erdos396-binary-shell-bounds"
if not BASIS.is_dir():
    BASIS = ROOT.parent / "erdos396-first-binary-shell" / "package"
sys.path.insert(0, str(BASIS))
from replay import blocks_digits, blocks_factorials, prime_small, verified_primes


def verify_exceptions():
    with gzip.open(ROOT/"fourth-shell-exceptions.json.gz", "rt") as source:
        data = json.load(source)
    assert not data["positive_candidates"]
    primes = verified_primes(data)
    excluded = {}
    by_width = Counter()
    for row in data["records"]:
        w, n, p, i, q = (row[k] for k in ("width","n","prime","offset","quotient"))
        m = w-w.bit_count()
        assert 19 <= w <= 64 and (1 << (m+3)) <= n < (1 << (m+4))
        assert n.bit_count() >= m and 0 <= i < w and n-i == p*q
        assert (w,n) not in excluded and p in primes and p>4093
        assert blocks_factorials(n,w,p) and blocks_digits(n,w,p)
        excluded[w,n] = p
        by_width[w] += 1
    return excluded, len(primes), by_width


def verify_representative_covers():
    covers = json.loads((ROOT/"single-width-covers.json").read_text())["widths"]
    assert [row["width"] for row in covers] == [19,20,22]
    count = 0
    for row in covers:
        w = row["width"]
        m = w-w.bit_count()
        bits = [1 << i for i in range(m+4)]
        top = (1 << (m+4))-1
        assert all(prime_small(p) for p in row["primes"])
        primes = [2, *row["primes"]]
        checked = 0
        for gaps in range(5):
            for cleared in combinations(bits,gaps):
                n = top-sum(cleared)
                p = next((p for p in primes if blocks_factorials(n,w,p)), None)
                assert p and blocks_digits(n,w,p), (w,n,p)
                checked += 1
        assert checked == row["endpoints"]
        count += checked
    return count


def scan():
    cert, prime_nodes, by_width = verify_exceptions()
    representative_cases = verify_representative_covers()
    with TemporaryDirectory(prefix="erdos396-fourth-") as tmp:
        binary = Path(tmp)/"sieve"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-Wall", "-Wextra",
                        str(ROOT/"sieve.cpp"), "-o", str(binary)], check=True)
        output = subprocess.run([binary, "19", "64"], text=True, capture_output=True, check=True)
    scanned = [tuple(map(int,row.split(","))) for row in output.stdout.splitlines()]
    assert len(scanned) == len(cert) and set(scanned) == cert.keys()
    ranges = [tuple(map(int,row.split(","))) for row in output.stderr.splitlines()]
    assert [row[0] for row in ranges] == list(range(19,65))
    raw = two = three = small = medium = high = 0
    for w, checked, at2, at3, through257, through4093, remaining in ranges:
        demand = w-w.bit_count()
        assert checked == sum(comb(demand+3,i) for i in range(5))
        assert checked == at2+at3+through257+through4093+remaining
        assert remaining == by_width[w]
        raw += checked
        two += at2
        three += at3
        small += through257
        medium += through4093
        high += remaining
    return {"firstWidth":19, "lastWidth":64, "candidates":raw,
            "binaryExclusions":two, "prime3Exclusions":three,
            "oddPrimesThrough257":three+small, "primesBetween257And4093":medium,
            "largePrimeExclusions":high, "primalityCertificateNodes":prime_nodes,
            "largestObstructionPrime":max(cert.values()),
            "independentRepresentativeMasks":representative_cases,
            "widthCounts": {row[0]:row[1] for row in ranges}}


if __name__ == "__main__":
    print(json.dumps(scan(), indent=2))
