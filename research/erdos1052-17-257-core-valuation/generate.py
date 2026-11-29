"""Render checked Lean witnesses and their finite residue tables."""

import json
from pathlib import Path

here = Path(__file__).resolve().parent
core = json.loads((here / "core-scan-final.json").read_text())
binary = json.loads((here / "binary-scan.json").read_text())
lines = [
    "import SimpleSupply",
    "import Mathlib.Tactic.NormNum.Prime",
    "import Mathlib.Tactic.ReduceModChar",
    "",
    "/-! Explicit successor and square certificates for the two repeated-prime branches. -/",
    "",
    "namespace Erdos1052CoreVeto",
    "",
    "open Finset",
    "",
    "private theorem dvd_of_negative_power {r b d : ℕ} (h : (b:ZMod r)^d = -1) :",
    "    r∣b^d+1 := by",
    "  apply (ZMod.natCast_eq_zero_iff _ _).mp",
    "  simp [h]",
    "",
]

REP = "(hRep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p={z})"
POW = {}


def statement(z, name, five):
    lines.extend([
        f"theorem {name} {{n : ℕ}} (hn : Erdos1052.IsUnitaryPerfect n)",
        f"    {REP.format(z=z)}"+(" (hFive : 5∣n)" if five else "")+":",
    ])


def write_case(z, branch, d, cert):
    base = 2 if branch == "binary" else z
    target = "padicValNat 2 n" if base == 2 else f"n.factorization {z}"
    name = f"{branch}_{z}_{d}"
    paths = cert["paths"]
    kind = cert["kind"]
    five = any(path[0] == 5 for path in paths)
    POW[z,branch,d] = five
    statement(z,name,five)
    lines.append(f"    {target} % {2*d} ≠ {d} := by")
    if base == 2:
        lines.append("  rw [←Nat.factorization_def n Nat.prime_two]")
    lines.append("  intro hRes")
    if kind == "root-square":
        p = paths[0][-1]
        m = p*p
        lines.extend([
            f"  have seed : ({m}:ℕ)∣{base}^{d}+1 := dvd_of_negative_power (by reduce_mod_char)",
            f"  exact residue_square_conflict (d := {d}) hn hRep (by norm_num : ({base}:ℕ).Prime) (by decide) hRes",
            f"    (by norm_num : ({p}:ℕ).Prime) (by decide) (by decide) seed",
            "",
        ])
        return
    roots = sorted({p[1] for p in paths if p[0] == base})
    names = set(roots)
    if five:
        lines.append("  have source_5 := Nat.prime_five.mem_primeFactors hFive hn.2.ne'")
        names.add(5)
    for r in roots:
        lines.extend([
            f"  have seed_{r} : ({r}:ℕ)∣{base}^{d}+1 := dvd_of_negative_power (by reduce_mod_char)",
            f"  have source_{r} := prime_of_residue (d := {d}) hn (by norm_num : ({base}:ℕ).Prime) (by decide) hRes",
            f"    (by norm_num : ({r}:ℕ).Prime) (by decide) seed_{r}",
        ])
    for path in paths:
        for q,p in zip(path[1:-2],path[2:-1]):
            if p not in names:
                assert q in names
                lines.extend([
                    f"  have source_{p} := prime_of_successor hn hRep source_{q} (by decide) (by decide)",
                    f"    (by norm_num : ({p}:ℕ).Prime) (by decide) (by decide)",
                ])
                names.add(p)
    p = paths[0][-1]
    q = paths[0][-2]
    assert q in names
    if kind == "square":
        lines.extend([
            f"  exact successor_square_conflict hn hRep source_{q} (by decide) (by decide)",
            f"    (by norm_num : ({p}:ℕ).Prime) (by decide) (by decide) (by decide)",
            "",
        ])
    else:
        r = paths[1][-2]
        assert kind == "collision" and r in names and paths[1][-1] == p
        lines.extend([
            f"  exact two_successor_conflict hn hRep source_{q} source_{r} (by decide) (by decide)",
            f"    (by decide) (by decide) (by decide) (by norm_num : ({p}:ℕ).Prime)",
            "    (by decide) (by decide) (by decide) (by decide)",
            "",
        ])


def table(z, branch, values):
    name = f"{branch}_table_{z}"
    target = "padicValNat 2 n" if branch == "binary" else f"n.factorization {z}"
    statement(z,name,True)
    numbers = ", ".join(map(str,values))
    lines.extend([
        f"    ∀ d ∈ ({{{numbers}}} : Finset ℕ), {target} % (2*d) ≠ d := by",
        "  intro d hd",
        "  simp only [mem_insert,mem_singleton] at hd",
        "  rcases hd with "+" | ".join("rfl" for _ in values),
    ])
    for d in values:
        arg = " hFive" if POW[z,branch,d] else ""
        lines.append(f"  · exact {branch}_{z}_{d} hn hRep{arg}")
    lines.extend(["",f"#print axioms Erdos1052CoreVeto.{name}",""])


for z in (17,257):
    for kind,rows in [("core",core[str(z)]),("binary",binary[str(z)])]:
        d_values = []
        for row in rows:
            if not row["certificate"]:
                continue
            d = 1 << row["level"] if kind == "core" else row["exponent"]
            write_case(z,kind,d,row["certificate"])
            d_values.append(d)
        table(z,kind,d_values)

lines.extend(["end Erdos1052CoreVeto",""])
(here / "Certificates.lean").write_text("\n".join(lines))
