"""Replay saturated Erdős 396 witnesses and optionally generate their Lean certificates."""

import argparse
from collections import Counter
import json
from math import isqrt, prod
from pathlib import Path


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def legendre(n, p):
    exponent = 0
    while n >= p:
        n //= p
        exponent += n
    return exponent


def valuation(n, p):
    assert n > 0
    exponent = 0
    while n % p == 0:
        n //= p
        exponent += 1
    return exponent


def carry_slots(p, value):
    power, slot = p, 1
    slots = []
    while power <= 2 * value:
        if power <= 2 * (value % power):
            slots.append(slot)
        power *= p
        slot += 1
    return slots


def verify(record):
    k, n = record["k"], record["n"]
    assert 5 <= k < n
    assert n + 1 == record["modulus"] * record["multiplier"]
    local = []
    for p in range(2, 2 * k + 1):
        if not is_prime(p):
            continue
        if p <= k + 1:
            factorial_val = legendre(k + 1, p)
            choose_val = legendre(n, p) - factorial_val - legendre(n - k - 1, p)
            supplied = valuation(n + 1, p)
            assert factorial_val + choose_val <= supplied
            local.append((p, supplied))
        else:
            for i in range(k + 1):
                assert valuation(n - i, p) <= len(carry_slots(p, n))
    rows = record["cofactors"]
    assert len(rows) == k + 1
    certificates = []
    for i, factors in enumerate(rows):
        row = n - i
        assert row == (i + 1) * prod(factors)
        assert all(2 * k < p and is_prime(p) for p in factors)
        entries = []
        for p, e in sorted(Counter(factors).items()):
            cofactor = row // p**e
            slots = carry_slots(p, cofactor)
            kummer = legendre(2 * cofactor, p) - 2 * legendre(cofactor, p)
            assert kummer == len(slots) >= e == valuation(row, p)
            entries.append((p, e, cofactor, slots))
        certificates.append(entries)
    return local, certificates


LEAN_HEADER = """import Saturation
import Mathlib

/-! Exact, finite cofactor certificates for the saturated Erdős 396 witnesses. -/

namespace Erdos396Saturation

set_option maxRecDepth 4096

private def tailAt (p row : ℕ) : Prop :=
  row.factorization p ≤ carries p (row / p ^ row.factorization p)

private theorem prime_and_tail {p row e : ℕ} (hp : p.Prime) (hn : row ≠ 0)
    (hdvd : p ^ e ∣ row) (hnot : ¬ p ^ (e + 1) ∣ row)
    (hc : e ≤ carries p (row / p ^ e)) : p.Prime ∧ tailAt p row := by
  refine ⟨hp, ?_⟩
  unfold tailAt
  rw [factorization_eq_of_pow_dvd_of_not_dvd hp hn hdvd hnot]
  exact hc

private theorem prime_dvd_mem {p : ℕ} (hp : p.Prime) (factors : List ℕ)
    (hprime : ∀ q ∈ factors, q.Prime) (hdiv : p ∣ factors.prod) : p ∈ factors := by
  induction factors with
  | nil => exact (hp.not_dvd_one (by simpa using hdiv)).elim
  | cons q factors ih =>
    rw [List.prod_cons, hp.dvd_mul] at hdiv
    rcases hdiv with hq | hrest
    · have hq' := hprime q (by simp)
      exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq').mp hq))
    · exact List.mem_cons_of_mem _ (ih (fun r hr => hprime r (by simp [hr])) hrest)

private theorem certified_row (row headFactor : ℕ) (factors : List ℕ)
    (hprod : row = headFactor * factors.prod)
    (hcert : ∀ q ∈ factors, q.Prime ∧ tailAt q row)
    (p : ℕ) (hp : p.Prime) (hpre : headFactor < p) (hprepos : 0 < headFactor)
    (hdiv : p ∣ row) : tailAt p row := by
  rw [hprod, hp.dvd_mul] at hdiv
  rcases hdiv with hb | hrest
  · exact (not_le_of_gt hpre (Nat.le_of_dvd hprepos hb)).elim
  · exact (hcert p (prime_dvd_mem hp factors (fun q hq => (hcert q hq).1) hrest)).2

"""


def chunk_cases(items):
    if len(items) == 1:
        return "rfl"
    return " | ".join("rfl" for _ in items)


def generate(records):
    out = [LEAN_HEADER]
    for record, local, rows in records:
        k, n = record["k"], record["n"]
        # The optimized progression used here chooses p^L above the width.
        exponents = {p: e for p, e in local if p**e > k + 1}
        assert len(exponents) == len(local)
        out.append(f"private def l{k} : ℕ → ℕ\n")
        out.extend(f"  | {p} => {e}\n" for p, e in local)
        out.append("  | _ => 0\n\n")
        for i, row in enumerate(rows):
            multiplicities = {p: e for p, e, _, _ in row}
            all_factors = record["cofactors"][i]
            assert sorted(all_factors) == all_factors
            out.append(f"""private theorem row{k}_{i} (p : ℕ) (hp : p.Prime) (hlarge : {2*k} < p)
    (hdvd : p ∣ {n} - {i}) : tailAt p ({n} - {i}) := by
  apply certified_row ({n} - {i}) {i+1} {all_factors} ?_ ?_ p hp (by omega) (by decide) hdvd
  · decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with {chunk_cases(all_factors)}
""")
            for p in all_factors:
                e = multiplicities[p]
                out.append(f"""    · exact prime_and_tail (p := {p}) (e := {e})
        (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by decide +kernel)
""")
            out.append("\n")
        out.append(f"""theorem witness_{k} : witness {k} {n} := by
  have hn : {k} + 1 ≤ {n} := by decide
  refine ⟨hn, ?_, ?_, ?_⟩
  · apply small_of_large_powers hn l{k}
    intro p hp hsmall
    interval_cases p
    all_goals norm_num at hp
    all_goals decide +kernel
  · apply middle_of_saturation hn
    intro p hp hlo hhi
    interval_cases p
    all_goals norm_num at hp
    all_goals decide +kernel
  · intro p hp hlarge i hi hdvd
    interval_cases i
""")
        out.extend(f"    · exact row{k}_{i} p hp hlarge hdvd\n" for i in range(k + 1))
        out.append(f"\n#print axioms witness_{k}\n\n")
    out.append("end Erdos396Saturation\n")
    return "".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", nargs="+", type=Path)
    parser.add_argument("--lean", type=Path)
    args = parser.parse_args()
    records = []
    for path in args.records:
        record = json.loads(path.read_text())
        local, rows = verify(record)
        records.append((record, local, rows))
        print(json.dumps({
            "k": record["k"], "n": record["n"], "small_prime_valuations": local,
            "rows": len(rows), "large_prime_checks": sum(map(len, rows)),
        }))
    if args.lean:
        args.lean.write_text(generate(records))


if __name__ == "__main__":
    main()
