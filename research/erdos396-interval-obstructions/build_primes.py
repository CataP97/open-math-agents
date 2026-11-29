"""Convert the exact integer tables to Lean declarations and proof scripts."""
import json
from pathlib import Path
from factor_tools import lucas

ROOT = Path(__file__).resolve().parent


def blocks(rows, width=4):
    return ",\n   ".join(", ".join(rows[i:i+width]) for i in range(0,len(rows),width))


def factor_list(factors):
    return "[" + ", ".join(f"({p}, {e})" for p,e in factors) + "]"


def mem_cases(count, name="h"):
    return (f"    simp only [List.mem_cons,List.not_mem_nil,or_false] at {name}\n"
            f"    rcases {name} with " + " | ".join(["rfl"]*count))


def prime_declaration(row):
    p, a, factors = row["p"], row["base"], row["factors"]
    fuel = (p-1).bit_length()
    codes = "\n".join(f"    · exact prime_{q}" for q,_ in factors)
    return f"""theorem prime_{p} : Nat.Prime {p} := by
  refine check_prime {p} {a} {fuel} {factor_list(factors)}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro q h
{mem_cases(len(factors))}
{codes}
  · intro q h
{mem_cases(len(factors))}
    all_goals decide +kernel
"""


def generate_primes(certificate, supporting):
    rows = {row["p"]:row for row in certificate["lucas"]}
    small = set(certificate["smallPrimes"])
    todo = sorted(supporting - (rows.keys() | small))
    while todo:
        p = todo.pop()
        if p in rows or p in small:
            continue
        item = lucas(p)
        if item is None:
            small.add(p)
        else:
            rows[p] = item
            todo.extend(q for q,_ in item["factors"])
    declarations = [
        "import LucasCheck",
        "import Mathlib.Tactic.NormNum.Prime",
        "",
        "/-! Generated Lucas certificate graph for the measured endpoint. -/",
        "namespace Erdos396Eighteen",
        "set_option maxRecDepth 16000",
        "set_option maxHeartbeats 10000000",
        "",
    ]
    for p in sorted(rows.keys() | small):
        declarations.append(prime_declaration(rows[p]) if p in rows else
                            f"theorem prime_{p} : Nat.Prime {p} := by norm_num")
    roots = sorted(supporting)
    declarations += [
        "",
        "def checkedPrimes : List ℕ := [" + blocks(list(map(str,roots)),6) + "]",
        "theorem prime_from_list {p : ℕ} (h : p ∈ checkedPrimes) : p.Prime := by",
        "  simp only [checkedPrimes,List.mem_cons,List.not_mem_nil,or_false] at h",
        "  rcases h with " + " | ".join(["rfl"]*len(roots)),
        *(f"  · exact prime_{p}" for p in roots),
        "",
        "end Erdos396Eighteen",
        "#print axioms Erdos396Eighteen.prime_from_list",
    ]
    (ROOT/"CertifiedPrimes.lean").write_text("\n".join(declarations)+"\n")
    return {"lucasSteps":len(rows),"smallPrimes":len(small),"rootPrimes":len(roots)}


def main():
    scan = json.loads((ROOT / "scan-radius1024.json").read_text())
    roots = {row["p"] for row in scan["intervals"]}
    summary = generate_primes({"lucas": [], "smallPrimes": []}, roots)
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
