"""Convert the exact integer tables to Lean declarations and proof scripts."""
import json
from pathlib import Path
from make_certificate import lucas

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


def generate_witness(data, near):
    n = data["endpoint"]
    m = data["factorCount"]
    radius = near["radius"]
    failures = near["failures"]
    assert m == 18 and n > radius and radius == 32 and not near["possible"]
    lower, upper = n-radius, n+radius
    fac_rows = blocks([f"({r['offset']}, {factor_list(r['factors'])})"
                       for r in data["rows"]],2)
    valuation_rows = blocks([f"((⟨{e['p']},{e['demand']},{e['cutoff']}⟩ : Entry),{e['carry']})"
                             for e in data["supply"]],3)
    failures_text = blocks([f"({e['n']}, (⟨{e['p']},{e['demand']},{e['cutoff']}⟩ : Entry))"
                            for e in failures],2)
    header = f"""import CertifiedPrimes
import WitnessCertificate

/-! Generated endpoint and bounded-neighborhood certificates for Erdős 396. -/
namespace Erdos396Eighteen
open Erdos396Witness (Entry carryCount)
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

def endpoint : ℕ := {n}

private theorem prime_of_contains {{p : ℕ}} (h : checkedPrimes.contains p=true) : p.Prime :=
  prime_from_list (by simpa only [List.contains_eq_mem,decide_eq_true_eq] using h)

def factorRows : List (ℕ × List (ℕ × ℕ)) :=
  [{fac_rows}]

theorem row_factorizations (row : ℕ × List (ℕ × ℕ)) (h : row ∈ factorRows) :
    (row.2.map fun v => v.1^v.2).prod = endpoint-row.1 ∧ ∀ f∈row.2,f.1.Prime := by
  have certificate : factorRows.all (fun r =>
      decide ((r.2.map fun v => v.1^v.2).prod = endpoint-r.1) &&
      r.2.all (fun f => checkedPrimes.contains f.1)) = true := by decide +kernel
  obtain ⟨eq, primeTests⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp certificate row h)
  refine ⟨of_decide_eq_true eq,?_⟩
  intro f hf
  apply prime_of_contains
  exact List.all_eq_true.mp primeTests f hf

def measurements : List (Entry × ℕ) :=
  [{valuation_rows}]

theorem measured_valuations (row : Entry × ℕ) (h : row∈measurements) :
    row.1.prime.Prime ∧ endpoint+endpoint<row.1.prime^row.1.cutoff ∧
      row.1.exponent≤row.2 ∧ carryCount row.1.prime endpoint row.1.cutoff = row.2 := by
  have check : measurements.all (fun r =>
    checkedPrimes.contains r.1.prime &&
    decide (endpoint+endpoint<r.1.prime^r.1.cutoff ∧ r.1.exponent≤r.2 ∧
      carryCount r.1.prime endpoint r.1.cutoff = r.2)) = true := by decide +kernel
  obtain ⟨p,rest⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp check row h)
  exact ⟨prime_of_contains p,of_decide_eq_true rest⟩

theorem witness_eighteen : endpoint.descFactorial 18 ∣ endpoint.centralBinom := by
  refine Erdos396Witness.verify (by decide +kernel) (measurements.map Prod.fst)
    (by decide +kernel) (by decide +kernel) ?_
  intro e mem
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨p,up,low,eq⟩ := measured_valuations r h
  exact ⟨p,up,by rwa [eq]⟩

theorem all_through_seventeen (k : ℕ) (hk : k≤17) :
    ∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom := by
  refine ⟨endpoint,?_⟩
  exact (Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial (m := 18)
    (by omega : k+1≤18))).trans witness_eighteen

private theorem failure {{n : ℕ}} (e : Entry) (n0 : 0<n) (p : e.prime.Prime)
    (dvd : e.power ∣ n.descFactorial 19)
    (bound : n+n<e.prime^e.cutoff) (lacking : carryCount e.prime n e.cutoff<e.exponent) :
    ¬ n.descFactorial 19 ∣ n.centralBinom := by
  intro h
  exact (not_le_of_gt lacking)
    ((Erdos396Witness.power_dvd_central_iff n0 p bound).mp (dvd.trans h))

"""
    details = []
    for counter,e in enumerate(data["extensions"]):
        value = "endpoint" if not counter else "(endpoint+1)"
        detail = f"""theorem immediate_{"left" if not counter else "right"}_fails :
    ¬ {value}.descFactorial 19 ∣ {value}.centralBinom :=
  failure ⟨{e['p']},{e['demand']},{e['cutoff']}⟩ (by decide +kernel) prime_{e['p']}
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
        details.append(detail)
    tail = f"""
def blockers : List (ℕ × Entry) :=
  [{failures_text}]

theorem neighborhood_fails {{n : ℕ}}
    (lo : {lower}≤n) (hi : n≤{upper}) :
    ¬ n.descFactorial 19 ∣ n.centralBinom := by
  have coverage : blockers.map Prod.fst =
      (List.range {2*radius+1}).map (fun j => {lower}+j) := by decide +kernel
  have nmem : n∈blockers.map Prod.fst := by
    rw [coverage]
    exact List.mem_map.mpr ⟨n-{lower},List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp nmem
  have blocked : blockers.all (fun row =>
    checkedPrimes.contains row.2.prime &&
    decide (0<row.1 ∧ row.2.power ∣ row.1.descFactorial 19 ∧
      row.1+row.1 < row.2.prime^row.2.cutoff ∧
      carryCount row.2.prime row.1 row.2.cutoff<row.2.exponent)) = true := by decide +kernel
  obtain ⟨p,checks⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp blocked r hr)
  obtain ⟨n0,dvd,up,small⟩ := of_decide_eq_true checks
  exact eq ▸ failure r.2 n0 (prime_of_contains p) dvd up small

end Erdos396Eighteen

#print axioms Erdos396Eighteen.row_factorizations
#print axioms Erdos396Eighteen.measured_valuations
#print axioms Erdos396Eighteen.witness_eighteen
#print axioms Erdos396Eighteen.all_through_seventeen
#print axioms Erdos396Eighteen.immediate_left_fails
#print axioms Erdos396Eighteen.immediate_right_fails
#print axioms Erdos396Eighteen.neighborhood_fails
"""
    (ROOT/"EighteenWitness.lean").write_text(header+"\n".join(details)+tail)


def main():
    data = json.loads((ROOT/"certificate.json").read_text())
    near = json.loads((ROOT/"neighborhood.json").read_text())
    support = {row["p"] for row in data["supply"]+data["extensions"]+near["failures"]}
    prime_report = generate_primes(data,support)
    generate_witness(data,near)
    print(json.dumps(prime_report,sort_keys=True))


if __name__ == "__main__":
    main()
