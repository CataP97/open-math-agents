#!/usr/bin/env python3
"""Check the new Lean witness lists against integer valuations."""

import argparse
from collections import Counter
import json
from pathlib import Path
import re

from generate import PRIME_LIMIT, PRIOR_DIR, WIDTHS, load_prior


def read_part(source):
    definitions = dict(re.findall(r"private def (tape\w+) : List ℕ :=\s*\[([\d,\s]+)\]", source))
    expression = re.search(r"\(tape :=\s*([\w\s+]+)\)", source)[1]
    names = [name.strip() for name in expression.split("++")]
    assert len(names) == len(definitions) and set(names) == set(definitions)
    return [int(token) for name in names for token in definitions[name].split(",")]


def check_width(here, row, prior):
    width, bits, slack = (row[key] for key in ("width", "bits", "slack"))
    demand = width - width.bit_count()
    assert demand == (width + 1) - (width + 1).bit_count()
    assert bits == demand + slack and row["rootEndpoint"] == (1 << bits) - 1
    expected = {int(p): count for p, count in row["witnessHistogram"].items()}
    assert all(p <= PRIME_LIMIT and prior.prime(p) for p in expected)
    observed = Counter()
    seen = set()
    for part in row["parts"]:
        tape = read_part((here / f"{part['module']}.lean").read_text())
        masks = prior.masks(part["bits"], part["slack"], part["endpoint"])
        assert len(tape) == len(masks) == part["count"]
        for n, p in zip(masks, tape, strict=True):
            assert n not in seen and p in expected and n > width
            demand = sum(prior.valuation(n - j, p) for j in range(width))
            capacity = prior.capacity(n, p)
            assert capacity < demand
            assert capacity < demand + prior.valuation(n - width, p)
            seen.add(n)
            observed[p] += 1
    assert seen == set(prior.masks(bits, slack, row["rootEndpoint"]))
    assert len(seen) == row["endpointCount"] and observed == expected
    return {
        "widths": [width, width + 1],
        "bound": 1 << bits,
        "masksPerWidth": len(seen),
        "witnessPrimes": len(observed),
        "largestPrime": max(observed),
        "prefixChecks": len(row["parts"]),
    }


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prior", type=Path, default=here.parent / PRIOR_DIR)
    args = parser.parse_args()
    prior = load_prior(args.prior, "replay")
    rows = json.loads((here / "certificate.json").read_text())["widths"]
    assert tuple(row["width"] for row in rows) == WIDTHS
    print(json.dumps({"checked": [check_width(here, row, prior) for row in rows]}, indent=2))


if __name__ == "__main__":
    main()
