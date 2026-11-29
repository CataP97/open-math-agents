#!/usr/bin/env python3
"""Generate Lean certificates for the published large-prime residuals."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

PROBE_SHA256 = "72825b0759fddfdafdba91f9f4b8e797fee412a553177a8274e69ad42ca054ee"
GENERATOR_SHA256 = "3a79c5ff7f2e111da9ea843010b5c89d5606f91bdcff9333526ee56f18096043"
GROUP = 24


def read_checked(path, expected):
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected, path
    return raw


def prior_generator(path):
    read_checked(path, GENERATOR_SHA256)
    spec = importlib.util.spec_from_file_location("width24_generator", path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def write_chunk(directory, width, index, rows, prior):
    module = f"LargeW{width}Part{index:02}"
    ends = f"largeW{width}Endpoints{index:02}"
    excluded = f"large_w{width}_excluded_{index:02}"
    declarations, prime_steps = prior.prime_proofs([row["prime"] for row in rows])
    source = [
        "import LargeRowObstruction", "import LucasCheck", "import Mathlib.Tactic.NormNum.Prime", "",
        f"/-! Large-prime certificates for one group of width-{width} residual endpoints. -/", "",
        "namespace Erdos396FirstShell", "",
        "set_option maxRecDepth 16000", "set_option maxHeartbeats 12000000", "",
        *declarations,
        f"def {ends} : List ℕ :=",
        "  " + str([entry["endpoint"] for entry in rows]), "",
        f"theorem {excluded} {{n W : ℕ}} (wide : {width} ≤ W) (member : n ∈ {ends}) :",
        "    ¬ n.descFactorial W ∣ n.centralBinom := by",
        f"  simp only [{ends}, List.mem_cons, List.not_mem_nil, or_false] at member",
        "  rcases member with " + " | ".join(["rfl"] * len(rows)),
    ]
    for entry in rows:
        n, p = entry["endpoint"], entry["prime"]
        assert 2 * n < p * p and n % p < width and 2 * (n % p) < p
        assert entry["capacity"] == 0 < entry["demand"]
        source += [
            f"  · exact large_prime_window_obstruction isPrime{p} (by decide +kernel)",
            f"      (lt_of_lt_of_le (by decide +kernel : {n} % {p} < {width}) wide) (by decide +kernel)",
        ]
    source += ["", "end Erdos396FirstShell", "",
               f"#print axioms Erdos396FirstShell.{excluded}", ""]
    (directory / f"{module}.lean").write_text("\n".join(source))
    return {
        "module": module, "endpointList": ends, "theorem": excluded,
        "endpoints": [row["endpoint"] for row in rows], "primeSteps": len(prime_steps),
    }


def write_group(directory, width, chunks):
    module = f"LargeW{width}Residuals"
    endpoints = f"sixthResidualEndpoints{width}"
    result = f"sixth_large_residuals_excluded_{width}"
    source = [
        *(f"import {part['module']}" for part in chunks), "",
        f"/-! All published hard sixth-shell endpoints at width {width}. -/", "",
        "namespace Erdos396FirstShell", "", f"def {endpoints} : List ℕ :=",
    ]
    names = [part["endpointList"] for part in chunks]
    for i in range(0, len(names), 4):
        source.append("  " + " ++ ".join(names[i:i+4]) + (" ++" if i+4 < len(names) else ""))
    source += [
        "", f"theorem {result} {{n W : ℕ}} (wide : {width} ≤ W) (member : n ∈ {endpoints}) :",
        "    ¬ n.descFactorial W ∣ n.centralBinom := by",
        f"  simp only [{endpoints}, List.mem_append, or_assoc] at member",
        "  rcases member with " + " | ".join(["h"] * len(chunks)),
        *(f"  · exact {part['theorem']} wide h" for part in chunks),
        "", "end Erdos396FirstShell", "", f"#print axioms Erdos396FirstShell.{result}", "",
    ]
    (directory / f"{module}.lean").write_text("\n".join(source))
    return module


def main():
    stage = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--probe", type=Path,
                        default=stage.parent / "erdos396-widths-26-29" / "probe-slack-6.json")
    parser.add_argument("--generator", type=Path,
                        default=stage.parent / "erdos396-width-twenty-four" / "generate.py")
    parser.add_argument("--output", type=Path, default=stage)
    args = parser.parse_args()
    prior = prior_generator(args.generator)
    args.output.mkdir(parents=True, exist_ok=True)
    rows = json.loads(read_checked(args.probe, PROBE_SHA256))
    assert [(row["width"], row["slack"], row["largePrimeBlocked"]) for row in rows] == [
        (26, 6, 50), (28, 6, 185)
    ]

    output = []
    for row in rows:
        candidates = sorted(row["largePrimeWitnesses"], key=lambda e: e["endpoint"])
        width = row["width"]
        assert len(candidates) == row["largePrimeBlocked"]
        assert len({c["endpoint"] for c in candidates}) == len(candidates)
        parts = [write_chunk(args.output, width, i // GROUP, candidates[i:i+GROUP], prior)
                 for i in range(0, len(candidates), GROUP)]
        output.append({"width": width, "parts": parts,
                       "aggregate": write_group(args.output, width, parts)})
    (args.output / "groups.json").write_text(json.dumps(output, indent=2) + "\n")
    for row in output:
        print(row["width"], len(row["parts"]), sum(p["primeSteps"] for p in row["parts"]))


if __name__ == "__main__":
    main()
