"""Factor and audit the published A375077 witnesses and generate Lean proofs."""

from collections import Counter
from functools import cache
from itertools import count
import json
from math import gcd, isqrt, prod
from pathlib import Path


ROOT = Path(__file__).parent
ENDPOINTS = (
    1, 2, 2480, 8178, 45153, 3648841, 7979090, 101130029, 339949252,
    1019547844, 17609764994, 1070858041585, 5048891644646, 18253129921842,
    359503904702190, 2394789405254721, 20021368432952099,
)
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def probable_prime(n):
    for prime in SMALL:
        if n % prime == 0:
            return n == prime
    odd, squarings = n - 1, 0
    while odd % 2 == 0:
        odd //= 2
        squarings += 1
    for base in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if base % n == 0:
            continue
        residue = pow(base, odd, n)
        if residue in (1, n - 1):
            continue
        for _ in range(squarings - 1):
            residue = residue * residue % n
            if residue == n - 1:
                break
        else:
            return False
    return True


def split_factor(n):
    for prime in SMALL:
        if n % prime == 0:
            return prime
    for shift in count(1):
        slow = fast = 2
        for _ in range(100_000):
            slow = (slow * slow + shift) % n
            fast = (fast * fast + shift) % n
            fast = (fast * fast + shift) % n
            divisor = gcd(abs(slow - fast), n)
            if divisor == n:
                break
            if divisor > 1:
                return divisor
    raise RuntimeError("unreachable")


@cache
def factor(n):
    if n == 1:
        return ()
    if probable_prime(n):
        assert all(n % divisor for divisor in range(2, isqrt(n) + 1))
        return (n,)
    first = split_factor(n)
    return tuple(sorted(factor(first) + factor(n // first)))


def factorial_valuation(p, n):
    value = 0
    while n:
        n //= p
        value += n
    return value


def carry_valuation(p, n):
    digits, carry, total = n, 0, 0
    while digits:
        digits, digit = divmod(digits, p)
        carry = (2 * digit + carry) // p
        total += carry
    return total


def witness_data(k, n):
    terms = range(n - k, n + 1)
    need = Counter(prime for term in terms for prime in factor(term))
    assert prod(p**exponent for p, exponent in need.items()) == prod(terms)
    entries = []
    for prime, demand in sorted(need.items()):
        legendre = factorial_valuation(prime, 2 * n) - 2 * factorial_valuation(prime, n)
        assert carry_valuation(prime, n) == legendre
        assert legendre >= demand, (k, n, prime, demand, legendre)
        cutoff, power = 1, prime
        while power <= 2 * n:
            cutoff += 1
            power *= prime
        entries.append({"p": prime, "demand": demand, "cutoff": cutoff, "valuation": legendre})
    return {"k": k, "n": n, "primePowers": entries}


def lean_witness(row):
    k, n, entries = row["k"], row["n"], row["primePowers"]
    heading = f"theorem witness_{k} : ({n} : ℕ).descFactorial {k+1} ∣ ({n} : ℕ).centralBinom := by"
    if not entries:
        return heading + "\n  decide"
    formatted = [f'⟨{e["p"]}, {e["demand"]}, {e["cutoff"]}⟩' for e in entries]
    rows = ",\n     ".join(", ".join(formatted[i:i+5]) for i in range(0, len(entries), 5))
    cases = " | ".join("rfl" for _ in entries)
    return (
        "set_option maxRecDepth 16000 in\n"
        "set_option maxHeartbeats 10000000 in\n"
        f"{heading}\n"
        "  refine verify (by decide)\n"
        f"    [{rows}] (by decide +kernel) (by decide +kernel) ?_\n"
        "  intro entry h\n"
        "  simp only [List.mem_cons, List.not_mem_nil, or_false] at h\n"
        f"  rcases h with {cases}\n"
        "  all_goals exact ⟨by norm_num, by decide +kernel, by decide +kernel⟩"
    )


def main():
    table = [witness_data(k, n) for k, n in enumerate(ENDPOINTS)]
    n = ENDPOINTS[-1]
    lower_k = len(ENDPOINTS) - 1
    extra = Counter(factor(n - lower_k - 1))
    margin = {row["p"]: row["valuation"] - row["demand"] for row in table[-1]["primePowers"]}
    failed_next = sorted(p for p, e in extra.items()
                         if e > margin.get(p, carry_valuation(p, n)))
    data = {"source": "OEIS A375077", "witnesses": table,
            "cannotExtendLargestEndpointAt": failed_next}
    (ROOT / "witnesses.json").write_text(json.dumps(data, indent=2) + "\n")
    lines = ["import WitnessCertificate",
             "/-! Explicit witnesses for the published A375077 endpoints. -/",
             "namespace Erdos396Witness"]
    lines.extend(lean_witness(row) for row in table)
    lines.append(f"""theorem all_through_sixteen (k : ℕ) (hk : k ≤ 16) :
    ∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom := by
  refine ⟨{n}, ?_⟩
  exact (Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial (m := 17)
    (by omega : k+1 ≤ 17))).trans witness_16""")
    lines.append("end Erdos396Witness")
    lines.extend(f"#print axioms Erdos396Witness.witness_{row['k']}" for row in table)
    lines.append("#print axioms Erdos396Witness.all_through_sixteen")
    (ROOT / "Witnesses.lean").write_text("\n\n".join(lines) + "\n")
    print(json.dumps({"publishedWitnesses": len(table),
                      "primePowerChecks": sum(len(row["primePowers"]) for row in table),
                      "largestEndpoint": n,
                      "cannotExtendLargestEndpointAt": failed_next}))


if __name__ == "__main__":
    main()
