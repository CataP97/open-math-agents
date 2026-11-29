#!/usr/bin/env python3
"""Split a witness tape into small Lean decisions and join their coverage proofs."""

import argparse
from collections import Counter
from dataclasses import dataclass
from math import comb, isqrt
import json
from pathlib import Path

MAX_LEAF = 3200
LEAVES_PER_MODULE = 7
CODES_PER_CHUNK = 96


@dataclass(frozen=True)
class Mask:
    bits: int
    slack: int
    endpoint: int

    def size(self):
        return sum(comb(self.bits, j) for j in range(min(self.bits, self.slack) + 1))

    def split(self):
        bits = self.bits - 1
        return (
            Mask(bits, self.slack, self.endpoint),
            Mask(bits, self.slack - 1, self.endpoint - (1 << bits)),
        )


def deficit(endpoint, width, prime):
    total = 0
    power = prime
    while power <= 2 * endpoint:
        total += 3 * (endpoint // power) - (2 * endpoint) // power - (endpoint - width) // power
        power *= prime
    return total


def write_module(out, name, imports, description, body, audits):
    parts = [
        *[f"import {item}" for item in imports],
        "", f"/-! {description} -/", "", "namespace Erdos396KernelShell", "",
        "open Erdos396FirstShell", "",
        *body,
        "end Erdos396KernelShell", "",
        *[f"#print axioms Erdos396KernelShell.{audit}" for audit in audits], "",
    ]
    (out / f"{name}.lean").write_text("\n".join(parts))


def tape_chunks(data):
    result = []
    for offset in range(0, len(data), CODES_PER_CHUNK):
        chunk = data[offset:offset + CODES_PER_CHUNK]
        word = sum(code << (12 * j) for j, code in enumerate(chunk))
        result.append(f"({len(chunk)}, 0x{word:x})")
    return ",\n     ".join(result)


def generate(out, width, slack, rows, residuals):
    prefix = f"w{width}s{slack}"
    stem = f"Kernel{width}S{slack}"
    demand = width - width.bit_count()
    bits = demand + slack
    root = Mask(bits, slack, (1 << bits) - 1)
    assert len(rows) == root.size()
    assert len({n for n, _ in rows}) == len(rows)
    hist = Counter(p for n, p in rows)
    seen = {n for n, p in rows if not p}
    assert seen and seen <= residuals
    for n, p in rows:
        assert width <= n <= root.endpoint and n.bit_count() >= demand
        assert p == 0 or 2 <= p <= 4093 and deficit(n, width, p) > 0, (width, n, p)
    out.mkdir(parents=True, exist_ok=True)
    primes = sorted(set(hist) - {0, 2})
    assert primes and all(all(p % d for d in range(2, isqrt(p) + 1)) for p in primes)
    fuel = bits + 1
    names = {"primes": f"{prefix}Primes", "exceptional": f"{prefix}Exceptional"}
    base = f"{stem}Base"
    source = [
        f"def {names['primes']} : List ℕ := {primes}",
        f"def {names['exceptional']} : List ℕ := {sorted(seen)}", "",
        "set_option maxRecDepth 10000 in",
        "set_option maxHeartbeats 4000000 in",
        f"theorem {prefix}_primes : ∀ p∈{names['primes']}, p.Prime ∧ 2≤p := by",
        "  apply small_primes_certified",
        "  decide +kernel", "",
    ]
    write_module(out, base, ["LeafCoverage", "CheckSmallPrimes"], f"Prime and exceptional witnesses for width {width}.",
                 source, [f"{prefix}_primes"])
    leaves, joins = [], []
    cursor = 0
    test = f"(endpointTest {names['primes']} {names['exceptional']} {fuel} {width})"

    def checked(node):
        return f"checkMasks {test} {node.bits} {node.slack} {node.endpoint} = true"

    def walk(node):
        nonlocal cursor
        size = node.size()
        if size <= MAX_LEAF:
            i = len(leaves)
            theorem = f"{prefix}_prefix_{i:03d}"
            data = [p for _, p in rows[cursor:cursor + size]]
            assert rows[cursor][0] == node.endpoint and len(data) == size
            cursor += size
            tape = f"{prefix}_tape_{i:03d}"
            contents = [
                f"private def {tape} : List ℕ := unpackTape",
                f"    [{tape_chunks(data)}]", "",
                "set_option maxRecDepth 50000 in",
                "set_option maxHeartbeats 20000000 in",
                f"theorem {theorem} : {checked(node)} := by",
                f"  apply replay_prefix (tape := {tape})",
                "  decide +kernel", "",
            ]
            leaves.append((theorem, contents))
            return theorem
        keep, clear = (walk(child) for child in node.split())
        theorem = f"{prefix}_join_{len(joins):03d}"
        joins.append([
            f"private theorem {theorem} : {checked(node)} :=",
            f"  join_prefix (bits := {node.bits - 1}) (slack := {node.slack - 1})",
            f"    (n := {node.endpoint}) {keep} {clear}", "",
        ])
        return theorem

    root_proof = walk(root)
    assert cursor == len(rows)
    modules = [base]
    for i in range(0, len(leaves), LEAVES_PER_MODULE):
        name = f"{stem}Part{i // LEAVES_PER_MODULE:03d}"
        batch = leaves[i:i + LEAVES_PER_MODULE]
        write_module(out, name, [base], "Kernel decisions over one group of binary prefixes.",
                     [line for _, body in batch for line in body], [theorem for theorem, _ in batch])
        modules.append(name)
    bound = f"shell{slack}_width_{width}"
    paired = f"shell{slack}_width_{width+1}"
    joined = [line for proof in joins for line in proof]
    joined += [
        f"private theorem {prefix}_excluded {{n : ℕ}} (member : n∈{names['exceptional']}) :",
        f"    ¬n.descFactorial {width}∣n.centralBinom := by",
        f"  have subset : ∀ u∈{names['exceptional']}, u∈sixthResidualEndpoints{width} := by",
        "    decide +kernel",
        f"  exact sixth_large_residuals_excluded_{width} (by decide) (subset n member)", "",
        f"theorem {bound} {{n : ℕ}} (solves : n.descFactorial {width}∣n.centralBinom) : 2^{bits}≤n :=",
        f"  bound_from_coverage (P := {names['primes']}) (E := {names['exceptional']}) (w := {width})",
        f"    (slack := {slack}) (bits := {bits}) (fuel := {fuel}) (top := {root.endpoint})",
        f"    {prefix}_primes (by intro u member; exact {prefix}_excluded member)",
        f"    (by decide +kernel) (by decide +kernel) (by decide +kernel) {root_proof} solves", "",
        f"theorem {paired} {{n : ℕ}} (solves : n.descFactorial {width+1}∣n.centralBinom) : 2^{bits}≤n :=",
        f"  transfer_same_binary_demand (w := {width}) (W := {width+1}) (s := {slack})",
        f"    (by decide) (by decide +kernel) {bound} solves", "",
    ]
    name = f"{stem}Bound"
    write_module(out, name, [*modules[1:], f"LargeW{width}Residuals"],
                 f"The joined lower bounds at widths {width} and {width + 1}.", joined, [bound, paired])
    modules.append(name)
    return {"width": width, "slack": slack, "bits": bits, "masks": len(rows),
            "exceptional": len(seen), "binaryPruned": hist[2], "primes": len(primes),
            "prefixes": len(leaves), "modules": modules}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, choices=(26, 28), required=True)
    parser.add_argument("--slack", type=int, choices=(5, 6), required=True)
    parser.add_argument("--witnesses", type=Path, required=True)
    parser.add_argument("--residuals", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    rows = [tuple(map(int, line.split())) for line in args.witnesses.read_text().splitlines()]
    record = next(row for row in json.loads(args.residuals.read_text()) if row["width"] == args.width)
    residuals = {row["endpoint"] for row in record["largePrimeWitnesses"]}
    print(json.dumps(generate(args.output, args.width, args.slack, rows, residuals), indent=2))


if __name__ == "__main__":
    main()
