"""Generate Lean certificates for the smallest roots in the worksheet."""

import argparse
import json
from pathlib import Path


def generate(records, count):
    sample = sorted(records["excluded"], key=lambda entry: (entry["path"][0], entry["p"]))[:count]
    lines = ["""import PrimitiveBlock

/-! Prime paths replayed separately by the Lean kernel. -/

namespace Erdos1052EightPrime

open Finset

def HasForbiddenPath (p : ℕ) : Prop :=
  ∃ q r : ℕ, q.Prime ∧ 3 < q ∧ q ≠ 257 ∧ (q ∣ 2 ^ (8 * p) + 1) ∧
    PrimePath q r ∧ r ∈ fixedPrimes

theorem excludes {p C : ℕ} {S : Finset ℕ}
    (hC : C * 257 = 2 ^ (8 * p) + 1)
    (hroot : ∀ q : ℕ, q.Prime → 3 < q → q ∣ C → q ∈ S)
    (hclosed : ∀ q ∈ S, ∀ s, s.Prime → 3 < s → s ∣ q + 1 → s ∈ S)
    (hf : Disjoint S fixedPrimes) (h : HasForbiddenPath p) : False := by
  obtain ⟨q, r, hq, hgt, hneq, hdvd, hpath, hr⟩ := h
  exact forbidden_binary_path hC hroot hclosed hf hq hgt hneq hdvd hpath hr

#print axioms excludes

"""]
    for row in sample:
        p, path = row["p"], row["path"]
        q, r = path[0], path[-1]
        lines.append(f"""theorem excludes_{p} : HasForbiddenPath {p} := by
  have hres : (2 : ZMod {q}) ^ {8 * p} = {q - 1} := by reduce_mod_char
  have hsign : ({q - 1} : ZMod {q}) = -1 := by decide +kernel
  have hmod : (2 : ZMod {q}) ^ (8 * {p}) = -1 := hres.trans hsign
  refine ⟨{q}, {r}, by norm_num, by decide, by decide, binary_dvd_of_zmod hmod, ?_, ?_⟩
  ·
""")
        for child in path[1:]:
            lines.append(f"    refine PrimePath.next (q := {child}) (by norm_num) (by decide) (by decide +kernel) ?_\n")
        lines.append(f"    exact PrimePath.stay {r}\n")
        lines.append(f"  · decide +kernel\n\n#print axioms excludes_{p}\n\n")
    lines.append("end Erdos1052EightPrime\n")
    return "".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--count", type=int, default=14)
    args = parser.parse_args()
    args.output.write_text(generate(json.loads(args.records.read_text()), args.count))


if __name__ == "__main__":
    main()
