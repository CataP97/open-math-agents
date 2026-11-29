"""Emit exact Lean certificates from a Pocklington factor tree."""
from math import gcd, prod
import json
from pathlib import Path

directory = Path(__file__).parent
data = json.loads((directory / "primes.json").read_text())
prefix = [
    "import Erdos1052PocklingtonPow",
    "",
    "namespace Erdos1052ExtraExponentClasses",
    "",
    "open Erdos1052Pocklington",

]
known = set()
for item in data:
    p, factors, base = (item[key] for key in ("prime", "factors", "base"))
    modulus = p - 1
    primes = [q for q, _ in factors]
    assert modulus % prod(q**k for q,k in factors) == 0
    assert p < prod(q**k for q,k in factors) ** 2
    assert pow(base, modulus, p) == 1
    bits = p.bit_length()
    factor_list = ", ".join(f"({q}, {k})" for q,k in factors)
    prefix.extend([
        "",
        "set_option maxRecDepth 15000 in",
        "set_option maxHeartbeats 3000000 in",
        f"theorem prime_{p} : Nat.Prime {p} := by",
        f"  refine prime_from_partial_factor_list ({base} : ZMod {p}) [{factor_list}] ?_ ?_ ?_ ?_ ?_ ?_",
        "  · norm_num",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · intro pair hp",
    ])
    if len(factors) == 1:
        prefix.extend([
            "    have hp' := List.mem_singleton.mp hp",
            "    subst pair",
            f"    exact prime_{primes[0]}" if primes[0] in known else "    norm_num",
        ])
    else:
        prefix.extend([
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp",
            "    rcases hp with " + " | ".join("rfl" for _ in factors),
        ])
        prefix.extend(
            f"    · exact prime_{q}" if q in known else "    · norm_num" for q in primes
        )
    prefix.extend([
        f"  · simpa using (pow_eq_of_modularPow (n := {p}) (a := {base}) (bits := {bits})",
        f"      (exponent := {modulus}) (residue := 1) (by decide +kernel) (by decide +kernel))",
        "  · intro pair hp",
    ])
    indent = "    "
    if len(factors) == 1:
        prefix.extend(["    have hp' := List.mem_singleton.mp hp", "    subst pair"])
    else:
        prefix.extend([
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp",
            "    rcases hp with " + " | ".join("rfl" for _ in factors),
        ])
        indent = "      "
    for q in primes:
        exponent = modulus // q
        residue = pow(base, exponent, p)
        assert residue > 0 and gcd(residue - 1, p) == 1
        intro = indent if len(factors) == 1 else "    · "
        prefix.extend([
            f"{intro}have residue := pow_eq_of_modularPow (n := {p}) (a := {base}) (bits := {bits})",
            f"{indent}  (exponent := {exponent}) (residue := {residue})",
            f"{indent}  (by decide +kernel) (by decide +kernel)",
            f"{indent}exact unit_of_coprime_residue residue (by decide +kernel) (by decide +kernel)",
        ])
    known.add(p)
prefix += ["", "end Erdos1052ExtraExponentClasses", ""]
prefix += [f"#print axioms Erdos1052ExtraExponentClasses.prime_{item['prime']}" for item in data]
print("\n".join(prefix))
