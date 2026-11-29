#!/usr/bin/env python3
"""Generate small factor certificates for the first nine high-depth cutoffs."""

from collections import Counter
from math import isqrt
from itertools import count
import argparse
import json

BLOCKED = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 359}
ALLOWED_SMALL = {223, 607, 7933}


def divisor(n):
    return next((d for d in range(2, isqrt(n)+1) if n % d == 0), None)


def factors(n):
    while (d := divisor(n)) is not None:
        yield d
        n //= d
    if n > 1:
        yield n


def cut(k):
    records = []
    for x in count(1):
        p = 2**(k+1)*x+1
        d = divisor(p)
        if d is not None:
            records.append(("composite", d))
            continue
        half = (p+1)//2
        fs = list(factors(half))
        bad = [q for q in fs if q < 13947 and q not in ALLOWED_SMALL]
        if bad:
            q = min(bad)
            assert q in BLOCKED and divisor(q) is None
            records.append(("blocked", q))
            continue
        assert len([q for q in fs if q < 13947]) == len(set(q for q in fs if q < 13947))
        assert len(records) + 1 == x
        return records, p, half


def lean(cuts):
    print("""import CutCertificates

/-! Computed factor certificates for depths 10 through 18. -/

namespace Erdos1052WindowSupport

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000""")
    for k, (records, p, _) in cuts.items():
        print(f"\nprivate def depth{k} : List CutWitness := [")
        terms = [f".{kind} {factor}" for kind, factor in records]
        print(",\n".join("  " + ", ".join(terms[i:i+6]) for i in range(0, len(terms), 6)))
        print(f"""]
theorem depth{k}_prime_lower {{p : ℕ}}
    (prime : p.Prime) (placed : (2:ℕ)^({k}+1) ∣ p-1)
    (blocked : ∀ q ∈ blockedPrimes, ¬ q ∣ (p+1)/2) : {p} ≤ p :=
  checked_cut_lower (k:={k}) depth{k} (by decide +kernel) prime placed blocked""")
    print("\nend Erdos1052WindowSupport\n")
    for k in cuts:
        print(f"#print axioms Erdos1052WindowSupport.depth{k}_prime_lower")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    cuts = {k: cut(k) for k in range(10, 19)}
    if args.json:
        summary = []
        for k, (records, p, q) in cuts.items():
            kinds = Counter(kind for kind, _ in records)
            summary.append({"depth": k, "primeLower": p, "halfSuccessor": q, **kinds})
        print(json.dumps(summary, indent=2))
    else:
        lean(cuts)


if __name__ == "__main__":
    main()
