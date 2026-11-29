#!/usr/bin/env python3
"""Build the width-26 and width-28 prefix certificates."""

import argparse
from collections import Counter
import hashlib
import importlib.util
from itertools import islice
import json
from pathlib import Path
import sys

PRIOR_DIR = "erdos396-width-twenty-four"
PRIOR_FILES = {
    "generate": "3a79c5ff7f2e111da9ea843010b5c89d5606f91bdcff9333526ee56f18096043",
    "replay": "5bf89b81a2650675e7e78dac3ca4c84b72799bfa78b9ee56d62081455f9a5449",
    "verify": "a203964ff7aca6f1d5523370c2dd8d79cc2cf12693249488f9918ce00350fb76",
}
WIDTHS = (26, 28)
SLACK = 4
MAX_PART = 3200
PRIME_LIMIT = 4093


def load_prior(directory, name):
    source = directory / f"{name}.py"
    assert hashlib.sha256(source.read_bytes()).hexdigest() == PRIOR_FILES[name], source
    spec = importlib.util.spec_from_file_location(f"width24_{name}", source)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def header(imports, description):
    return [*(f"import {module}" for module in imports), "",
            f"/-! {description} -/", "", "namespace Erdos396FirstShell", ""]


def finish(directory, module, lines, audited):
    lines += ["end Erdos396FirstShell", "",
              *(f"#print axioms Erdos396FirstShell.{name}" for name in audited), ""]
    (directory / f"{module}.lean").write_text("\n".join(lines))


def module_parts(directory, width, prior, primes):
    bits = width - width.bit_count() + SLACK
    fuel = bits + 1
    root = prior.Mask(bits, SLACK, (1 << bits) - 1)

    def blocked(n, p):
        digit = prior.digit_sum
        return 3 * digit(n, p) < width + digit(2 * n, p) + digit(n - width, p)

    selected = {}
    for n in root.endpoints():
        candidates = (p for p in primes if (p <= width or n % p < width) and blocked(n, p))
        witness = next(candidates, None)
        assert witness is not None, (width, n)
        selected[n] = witness
    assert len(selected) == root.size()
    histogram = Counter(selected.values())
    prefix = f"w{width}"
    prime_def = f"{prefix}Primes"
    prime_proof = f"{prefix}_primes_certified"
    base_name = f"W{width}Primes"
    base = header(["WitnessPrefixes"], f"The prime witnesses used at width {width}.")
    base += [
        f"def {prime_def} : List ℕ := {list(sorted(p for p in histogram if p != 2))}",
        "",
        "set_option maxRecDepth 10000 in",
        "set_option maxHeartbeats 4000000 in",
        f"theorem {prime_proof} : ∀ p∈{prime_def}, p.Prime ∧ 2≤p := by",
        "  decide +kernel", "",
    ]
    finish(directory, base_name, base, [prime_proof])

    test = f"(prefixTest {prime_def} {fuel} {width})"
    modules = []
    nodes = []
    combined = []

    def checked(mask):
        return f"checkMasks {test} {mask.bits} {mask.slack} {mask.endpoint} = true"

    def leaf(mask):
        i = len(nodes)
        module = f"W{width}Part{i:02}"
        theorem = f"{prefix}_part_{i:02}"
        tape = [selected[n] for n in mask.endpoints()]
        names = []
        source = header([base_name], f"Verified arithmetic for {len(tape)} masks below one prefix.")
        iterator = iter(tape)
        while block := list(islice(iterator, 96)):
            name = f"tape{i}_{len(names)}"
            names.append(name)
            rows = [", ".join(map(str, block[j:j+24])) for j in range(0, len(block), 24)]
            source += [f"private def {name} : List ℕ :=", "  [" + ",\n   ".join(rows) + "]", ""]
        source += [
            "set_option maxRecDepth 50000 in",
            "set_option maxHeartbeats 20000000 in",
            f"theorem {theorem} : {checked(mask)} := by",
            f"  apply witness_prefix (P := {prime_def}) (fuel := {fuel}) (w := {width}) (tape :=",
        ]
        for j in range(0, len(names), 6):
            source.append("    " + " ++ ".join(names[j:j+6]) +
                          (" ++" if j+6 < len(names) else ")"))
        source += ["  decide +kernel", ""]
        finish(directory, module, source, [theorem])
        modules.append(module)
        nodes.append({**mask.__dict__, "module": module, "count": len(tape)})
        return theorem

    def tree(mask):
        if mask.size() <= MAX_PART:
            return leaf(mask)
        keep, clear = (tree(child) for child in mask.split())
        name = f"{prefix}_join_{len(combined)}"
        combined.append([
            f"private theorem {name} : {checked(mask)} :=",
            f"  join_prefix (test := {test}) (bits := {mask.bits-1})",
            f"    (slack := {mask.slack-1}) (endpoint := {mask.endpoint}) {keep} {clear}",
            "",
        ])
        return name

    root_check = tree(root)
    bound_name = f"W{width}Bound"
    theorem = f"fourth_shell_width_{width}"
    next_theorem = f"fourth_shell_width_{width+1}"
    bound = header(modules, f"Exclude all endpoints below 2^{bits} at widths {width} and {width+1}.")
    bound += [line for group in combined for line in group]
    bound += [
        f"theorem {theorem} {{n : ℕ}} (h : n.descFactorial {width} ∣ n.centralBinom) :",
        f"    2^{bits} ≤ n :=",
        f"  bound_from_verified_prefix (P := {prime_def}) (w := {width}) (slack := {SLACK})",
        f"    (bits := {bits}) (fuel := {fuel}) (endpoint := {root.endpoint})",
        f"    {prime_proof} (by decide +kernel) (by decide +kernel) (by decide +kernel) {root_check} h",
        "",
        f"theorem {next_theorem} {{n : ℕ}} (h : n.descFactorial {width+1} ∣ n.centralBinom) :",
        f"    2^{bits} ≤ n :=",
        f"  transfer_same_binary_demand (w := {width}) (W := {width+1}) (s := {SLACK})",
        f"    (by decide) (by decide +kernel) {theorem} h", "",
    ]
    finish(directory, bound_name, bound, [theorem, next_theorem])
    return {
        "width": width, "bits": bits, "slack": SLACK, "rootEndpoint": root.endpoint,
        "endpointCount": len(selected), "witnessHistogram": dict(sorted(histogram.items())),
        "primesModule": base_name, "parts": nodes, "boundModule": bound_name,
    }


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prior", type=Path, default=here.parent / PRIOR_DIR)
    parser.add_argument("--output", type=Path, default=here)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    prior = load_prior(args.prior, "generate")
    primes = [p for p in range(2, PRIME_LIMIT + 1) if prior.is_prime(p)]
    rows = [module_parts(args.output, width, prior, primes) for width in WIDTHS]
    (args.output / "certificate.json").write_text(json.dumps({"widths": rows}, indent=2) + "\n")
    for row in rows:
        print(f"Width {row['width']}: {row['endpointCount']} masks, {len(row['parts'])} prefix checks")


if __name__ == "__main__":
    main()
