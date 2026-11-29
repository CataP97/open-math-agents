"""Emit the checked finite lookup and its general consequence."""
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
divisors = sorted([269, 353, 409] + [row["d"] for row in json.loads((HERE / "cases.json").read_text())])
range_data = json.loads((HERE / "short-range.json").read_text())
row_count = len(range_data["witnesses"])
assert row_count == 146


def formatted(values, before, after):
    values = list(map(str, values))
    return before + ",\n  ".join(", ".join(values[i:i+12]) for i in range(0,len(values),12)) + after


lines = [*(f"import FiniteClasses{i}" for i in range(1,6)), "import OtherClasses", "",
         "/-! A finite lower bound for the registered odd-exponent branch. -/", "",
         "namespace Erdos1052ExtraExponentClasses", "", "open Finset", ""]
for name, values in (("smallExceptions",range_data["smallAllowed"]),
                     ("registeredDivisors",range_data["earlierExplicitClasses"]),
                     ("checkedDivisors",divisors)):
    lines.extend([f"def {name} : Finset ℕ :=",
                  formatted(values, "  {", "}"), ""])

lines.extend([
    "set_option maxRecDepth 15000 in",
    "theorem excludes_checked {a : ℕ} {P : Finset ℕ}",
    "    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)",
    "    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p)) :",
    "    ∀ d ∈ checkedDivisors, a % (2*d) ≠ d := by",
    "  intro d member",
    "  simp only [checkedDivisors, mem_insert, mem_singleton] at member",
    "  rcases member with " + " | ".join("rfl" for _ in divisors),
])
for d in divisors:
    if d in (269,353):
        selector = "1" if d==269 else "2"
        lines.append(f"  · exact (Erdos1052Class409.avoids_269_and_353 hP balance).{selector}")
    elif d == 409:
        lines.append("  · exact Erdos1052Class409.collision409 hP balance")
    else:
        lines.append(f"  · exact excludes_{d} hP balance")

lines.extend([
    "",
    "private def earlyWitnesses : List ℕ :=",
    formatted(range_data["witnesses"],"  [","]"),
    "",
    "set_option maxRecDepth 15000 in",
    "set_option maxHeartbeats 3000000 in",
    "theorem early_witness : ∀ i : Fin 146,",
    "    let d := earlyWitnesses[i.val]?.getD 0",
    "    (265+8*i.val) % (2*d)=d ∧",
    "    ((1≤d ∧ d≤400 ∧ d∉smallExceptions) ∨ d=401 ∨",
    "      d∈registeredDivisors ∨ d∈checkedDivisors) := by decide +kernel",
    "",
    "/-- The existing centred-divisor guards and the new exclusions remove all eligible exponents below 1433. -/",
    "theorem exponent_at_least_1433 {a : ℕ} {P : Finset ℕ}",
    "    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)",
    "    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^11*(∏ p ∈ P, p))",
    "    (large : 262≤a) (modEight : a%8=1)",
    "    (small : ∀ d, 1≤d → d≤400 → d∉smallExceptions → a%(2*d)≠d)",
    "    (no401 : a%802≠401) (earlier : ∀ d∈registeredDivisors, a%(2*d)≠d) : 1433≤a := by",
    "  by_contra! low",
    "  let i : Fin 146 := ⟨(a-265)/8, by omega⟩",
    "  have form : a = 265+8*i.val := by dsimp [i]; omega",
    "  obtain ⟨hit, reason⟩ := early_witness i",
    "  rw [← form] at hit",
    "  rcases reason with ⟨lo,hi,absent⟩ | h401 | old | new",
    "  · exact (small _ lo hi absent) hit",
    "  · exact no401 (by simpa only [h401] using hit)",
    "  · exact earlier _ old hit",
    "  · exact excludes_checked hP balance _ new hit",
    "",
    "end Erdos1052ExtraExponentClasses",
    "",
    "#print axioms Erdos1052ExtraExponentClasses.excludes_checked",
    "#print axioms Erdos1052ExtraExponentClasses.early_witness",
    "#print axioms Erdos1052ExtraExponentClasses.exponent_at_least_1433",
])
print("\n".join(lines))
