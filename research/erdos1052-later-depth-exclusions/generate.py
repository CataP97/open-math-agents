#!/usr/bin/env python3
"""Generate Lucas and Fermat-layer certificates from the eight selected rows."""

from pathlib import Path
from math import isqrt, prod

DEPTHS = (17, 18, 20, 23, 25, 28, 32, 36)


def factor(value):
    factors = []
    trial = 2
    while trial * trial <= value:
        exponent = 0
        while value % trial == 0:
            value //= trial
            exponent += 1
        if exponent:
            factors.append((trial, exponent))
        trial += 1
    if value > 1:
        factors.append((value, 1))
    return factors


def prime_by_trial(value):
    return value >= 2 and all(value % trial for trial in range(2, isqrt(value) + 1))


def power_certificate(p, a, exponent):
    return (
        f"pow_eq_of_modularPow (n := {p}) (a := {a}) (bits := {exponent.bit_length()}) "
        f"(exponent := {exponent}) (residue := {pow(a, exponent, p)}) "
        "(by decide) (by decide +kernel)"
    )


def source_row(depth, multiplier, p, q):
    assert p == (2 ** (depth + 1)) * multiplier + 1
    assert (p - 1) % 2 ** (depth + 16) != 0
    assert pow(65537, 2**depth, p) == p - 1
    assert prime_by_trial(q) and (p + 1) % q == 0
    factors = factor(p - 1)
    assert all(prime_by_trial(r) for r, _ in factors)
    assert prod(r**e for r, e in factors) == p - 1
    witness = next(
        a for a in range(2, 1000)
        if pow(a, p - 1, p) == 1 and all(pow(a, (p - 1) // r, p) != 1 for r, _ in factors)
    )
    factor_list = ", ".join(f"{r}^{e}" for r, e in factors)
    splits = " | ".join("rfl" for _ in factors)
    lines = [
        f"private theorem prime_{p} : Nat.Prime {p} := by",
        f"  apply lucas_primality {p} ({witness} : ZMod {p})",
        f"  · exact {power_certificate(p, witness, p - 1)}",
        "  · intro r hr hd",
        f"    rw [show {p} - 1 = [{factor_list}].prod by decide] at hd",
        "    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd",
        "    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx",
        f"    rcases hx with {splits}",
    ]
    for r, _ in factors:
        exponent = (p - 1) // r
        residue = pow(witness, exponent, p)
        lines.extend([
            f"    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime {r})).mp",
            "        (hr.dvd_of_dvd_pow hrx)",
            "      subst r",
            f"      change ({witness} : ZMod {p}) ^ {exponent} ≠ 1",
            f"      have power : ({witness} : ZMod {p}) ^ {exponent} = {residue} :=",
            f"        {power_certificate(p, witness, exponent)}",
            "      rw [power]",
            "      decide +kernel",
        ])
    lines.extend([
        "",
        f"theorem depth_{depth} : LowPrime {depth} {p} ∧ Nat.Prime {q} ∧ {q} ∣ {p} + 1 := by",
        f"  refine ⟨⟨prime_{p}, by decide, ?_, by decide⟩, by norm_num, by decide⟩",
        "  apply layer_divides",
        f"  change (65537 : ZMod {p}) ^ {2**depth} + 1 = 0",
        f"  have power : (65537 : ZMod {p}) ^ {2**depth} = {p - 1} :=",
        f"    {power_certificate(p, 65537, 2**depth)}",
        "  rw [power]",
        "  decide +kernel",
        "",
    ])
    return "\n".join(lines)


def main():
    here = Path(__file__).resolve().parent
    rows = {}
    for line in (here / "search.tsv").read_text().splitlines():
        if "no-candidate" in line:
            continue
        depth, multiplier, p, q = map(int, line.split())
        rows[depth] = multiplier, p, q
    print("import Mathlib\nimport Erdos1052PocklingtonPow\n")
    print("/-! Lucas certificates and low-layer factors at eight later depths. -/\n")
    print("namespace Erdos1052LaterDepth\n")
    print("open Erdos1052Pocklington\n")
    print("def LowPrime (k p : ℕ) : Prop :=")
    print("  p.Prime ∧ p ≠ 2 ∧ p ∣ 65537 ^ (2 ^ k) + 1 ∧ ¬ 2 ^ (k + 16) ∣ p - 1\n")
    print("private theorem layer_divides {p k : ℕ}")
    print("    (zero : (65537 : ZMod p) ^ (2 ^ k) + 1 = 0) :")
    print("    p ∣ 65537 ^ (2 ^ k) + 1 := by")
    print("  exact (ZMod.natCast_eq_zero_iff _ p).mp (by")
    print("    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using zero)\n")
    for depth in DEPTHS:
        print(source_row(depth, *rows[depth]))
    print("end Erdos1052LaterDepth\n")
    for depth in DEPTHS:
        print(f"#print axioms Erdos1052LaterDepth.depth_{depth}")


if __name__ == "__main__":
    main()
