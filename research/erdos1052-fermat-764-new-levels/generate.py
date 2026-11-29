"""Generate explicit Lean chain certificates from the audited search output."""

import json
from pathlib import Path

here = Path(__file__).resolve().parent
rows = json.loads((here / "candidates.json").read_text())["covered"]
lines = [
    "import FermatSuccessors",
    "import Mathlib.Tactic.NormNum.Prime",
    "import Mathlib.Tactic.ReduceModChar",
    "",
    "/-! Modular certificates for the new symbolic Fermat families. -/",
    "",
    "namespace Erdos1052Fermat764",
    "",
    "open Finset",
    "",
    "private theorem dvd_of_negative_power {p d : ℕ} (h : (2:ZMod p)^d = -1) :",
    "    p ∣ 2^d+1 := by",
    "  apply (ZMod.natCast_eq_zero_iff _ _).mp",
    "  simp [h]",
    "",
]


def theorem(period, data):
    names = set()
    needs_fixed = any(path[0] == 3 for path in data["collision"])
    extra = "(hThree : n.factorization 3 % 8=4) " if needs_fixed else ""
    lines.extend([
        f"theorem exclude_{period} {{n t : ℕ}} (h : Branch n t) {extra}",
        f"    (hDiv : {period}∣t) : ¬(fermat t).Prime := by",
        "  intro hf",
    ])
    if needs_fixed:
        lines.append("  have source_41 := fixed_prime_41 h hThree")
        names.add(41)
    for p,d,k in data["roots"]:
        if k != period:
            lines.extend([
                f"  have hPeriod_{p} : {k}∣t := (by decide : {k}∣{period}).trans hDiv",
            ])
        else:
            lines.append(f"  have hPeriod_{p} : {k}∣t := hDiv")
        lines.extend([
            f"  have hBase_{p} : ({p}:ℕ)∣2^{d}+1 :=",
            "    dvd_of_negative_power (by reduce_mod_char)",
            f"  have source_{p} := first_source (d := {d}) h hf hPeriod_{p}",
            f"    (by norm_num : ({p}:ℕ).Prime) (by decide)",
            f"    (by norm_num [Nat.ModEq]) hBase_{p}",
        ])
        names.add(p)
    paths = data["collision"]
    for path in paths:
        for a,b in zip(path[1:-2],path[2:-1]):
            if b in names:
                continue
            assert a in names and b > 3
            lines.extend([
                f"  have source_{b} := simple_successor h source_{a} (by decide) (by decide)",
                f"    (by norm_num : ({b}:ℕ).Prime) (by decide) (by decide)",
            ])
            names.add(b)
    first,second = [path[-2] for path in paths]
    p = paths[0][-1]
    assert p == paths[1][-1] and first != second and {first,second} <= names
    lines.extend([
        f"  exact simple_collision h source_{first} source_{second} (by decide) (by decide)",
        f"    (by decide) (by decide) (by decide) (by norm_num : ({p}:ℕ).Prime)",
        "    (by decide) (by decide) (by decide) (by decide)",
        "",
    ])
    return needs_fixed


def combine(name, selection, needs_fixed):
    periods = [period for period,needs in selection if needs_fixed or not needs]
    definition = "{"+", ".join(map(str,periods))+"}"
    prop = "(hThree : n.factorization 3 % 8=4) " if needs_fixed else ""
    lines.extend([
        f"def {name}Periods : Finset ℕ := {definition}",
        "",
        f"theorem exclude_{name} {{n t : ℕ}} (h : Branch n t) {prop}",
        f"    (hDiv : ∃ k ∈ {name}Periods, k∣t) : ¬(fermat t).Prime := by",
        "  obtain ⟨k,hk,hkt⟩ := hDiv",
        f"  simp only [{name}Periods,mem_insert,mem_singleton] at hk",
        "  rcases hk with "+" | ".join("rfl" for _ in periods),
    ])
    for period,needs in selection:
        if period in periods:
            context = "h hThree" if needs else "h"
            lines.append(f"  · exact exclude_{period} {context} hkt")
    lines.extend(["",f"#print axioms Erdos1052Fermat764.exclude_{name}",""])


selection = [(period,theorem(period,data)) for period,data in rows]
combine("internal",selection,False)
combine("all",selection,True)
lines.extend(["end Erdos1052Fermat764",""])
(here / "CertifiedPeriods.lean").write_text("\n".join(lines))
