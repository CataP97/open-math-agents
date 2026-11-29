#!/usr/bin/env python3
"""Build kernel-checkable lists of the seventh-shell large-prime witnesses."""

import argparse
import json
from pathlib import Path

ROWS_PER_MODULE = 96


def write(directory, module, imports, body, audited):
    lines = [*[f"import {dep}" for dep in imports], "",
             "/-! Verified seventh-shell large-prime obstructions. -/", "",
             "namespace Erdos396SeventhShell", "",
             *body, "end Erdos396SeventhShell", "",
             f"#print axioms Erdos396SeventhShell.{audited}", ""]
    (directory / f"{module}.lean").write_text("\n".join(lines))


def generate(directory, width, evidence):
    residuals = {26: 643, 28: 1017}[width]
    assert evidence["width"] == width and evidence["solutions"] == evidence["otherValuation"] == 0
    rows = sorted((item["endpoint"], item["prime"]) for item in evidence["witnesses"])
    assert len(rows) == len({n for n, _ in rows}) == residuals
    assert all(2*n < p*p and n % p < width and 2*(n % p) < p and 2 <= p < 1101**2 for n, p in rows)
    names, out = [], []
    for i in range(0, len(rows), ROWS_PER_MODULE):
        j = i // ROWS_PER_MODULE
        digits = [f"({n},{p})" for n, p in rows[i:i + ROWS_PER_MODULE]]
        rendered = ",\n   ".join(", ".join(digits[t:t + 4]) for t in range(0, len(digits), 4))
        module = f"Seventh{width}Part{j:02d}"
        name = f"rows_{width}_{j:02d}"
        theorem = f"excluded_{width}_{j:02d}"
        body = [
            f"def {name} : List (ℕ×ℕ) :=", "  [" + rendered + "]", "",
            "set_option maxRecDepth 20000 in",
            "set_option maxHeartbeats 10000000 in",
            f"theorem {theorem} {{n : ℕ}} (member : n∈{name}.map Prod.fst) :",
            f"    ¬n.descFactorial {width}∣n.centralBinom :=",
            f"  tested_rows_excluded (w := {width}) (rows := {name}) (by decide +kernel) member", "",
        ]
        write(directory, module, ["FactorialPrimeRows"], body, theorem)
        names.append(module)
        out.append((name,theorem))
    endpoint = f"seventhResidualEndpoints{width}"
    conclusion = f"seventh_large_residuals_excluded_{width}"
    body = [f"def {endpoint} : List ℕ :="]
    body.extend("  " + label + ".map Prod.fst" + (" ++" if j+1<len(out) else "")
                for j,(label,_) in enumerate(out))
    body += [
        "", f"theorem {conclusion} {{n : ℕ}} (member : n∈{endpoint}) :",
        f"    ¬n.descFactorial {width}∣n.centralBinom := by",
        f"  simp only [{endpoint}, List.mem_append, or_assoc] at member",
        "  rcases member with " + " | ".join("h" for _ in out),
        *[f"  · exact {thm} h" for _,thm in out], "",
    ]
    aggregate = f"Seventh{width}Residuals"
    write(directory, aggregate, names, body, conclusion)
    return {"width": width, "endpoints": residuals, "primes": len({p for _, p in rows}),
            "modules": [*names, aggregate]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    rows = [generate(args.output, w, json.loads((args.source / f"large-{w}.json").read_text())) for w in (26,28)]
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
