"""Generate Lean proofs of the finite forced-prime paths."""
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
certified = {row["prime"] for row in json.loads((HERE / "primes.json").read_text())}
cases = json.loads((HERE / "cases.json").read_text())
if len(sys.argv)==2:
    batch = int(sys.argv[1])
    assert 1 <= batch <= 5
    cases = cases[(batch-1)*13:batch*13]


def prime_proof(p):
    return f"prime_{p}" if p in certified else "(by norm_num)"


lines = [
    "import ExtraPrimes",
    "import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1",
    "",
    "/-! Each case rules out all odd multiples of its displayed divisor. -/",
    "",
    "namespace Erdos1052ExtraExponentClasses",
    "",
    "open Finset",
    "open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1",
    "  (facts one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)",
    "",
]
for case in cases:
    d, kind, target, paths = (case[key] for key in ("d","kind","target","paths"))
    lines.extend([
        "set_option maxRecDepth 15000 in",
        f"theorem excludes_{d} {{a : ℕ}} {{P : Finset ℕ}}",
        "    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2)",
        "    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))",
        f"    : a % {2*d} ≠ {d} := by",
        "  intro center",
        f"  have power : 2^{d}+1 ∣ 2^a+1 := by",
        f"    change a % (2*{d}) = {d} at center",
        "    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)",
        "  have policy : ∀ p, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=",
        "    prime_dvd_prime_pow Nat.prime_three",
    ])
    if kind == "square":
        fields = "child, root, _, _, _, square, _, _"
    elif kind == "seed":
        fields = "child, root, _, separate, _, _, _, _"
    elif kind == "core":
        fields = "child, root, _, _, _, _, _, separate"
    else:
        fields = "child, root, collision, _, _, _, core, _"
    lines.append(f"  obtain ⟨{fields}⟩ := facts primes policy balance")
    if kind == "collision" and all((3**11+1)%path[0] for path in paths):
        lines[-1] = lines[-1].replace(", core,", ", _,")
    visited = set()
    for path in paths if kind == "collision" else paths[:1]:
        for index,p in enumerate(path):
            if p in visited:
                continue
            checked = prime_proof(p)
            line = f"  have p{p} : {p} ∈ P := "
            args = f"{p} {checked} (by decide) (by decide)"
            if index:
                parent = path[index-1]
                lines.extend([line, f"    child {args} {parent} p{parent} (by decide +kernel)"])
            elif (3**11+1)%p == 0:
                lines.extend([line, f"    core {args} (by decide +kernel)"])
            else:
                assert (2**d+1)%p == 0
                lines.extend([line, f"    root {args} ((by decide +kernel : {p} ∣ 2^{d}+1).trans power)"])
            visited.add(p)
    arg = f"{target} {prime_proof(target)} (by decide) (by decide)"
    last = paths[0][-1]
    if kind == "collision":
        other = paths[1][-1]
        lines.extend([
            f"  have conflict := collision {arg} {last} p{last} {other} p{other}",
            "    (by decide +kernel) (by decide +kernel)",
            "  omega",
        ])
    elif kind == "square":
        lines.extend([
            f"  exact square {arg} {last} p{last} (by decide +kernel)",
        ])
    else:
        if kind == "core":
            evidence = "(by decide +kernel)"
        else:
            evidence = f"((by decide +kernel : {target} ∣ 2^{d}+1).trans power)"
        lines.append(f"  exact separate {arg} {evidence} {last} p{last} (by decide +kernel)")
    lines.append("")

lines += ["end Erdos1052ExtraExponentClasses", ""]
lines.extend(f"#print axioms Erdos1052ExtraExponentClasses.excludes_{case['d']}" for case in cases)
print("\n".join(lines))
