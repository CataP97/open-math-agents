#!/usr/bin/env python3
"""Generate bounded-size kernel witness files for the fourth shell at width 24."""

from collections import Counter
from dataclasses import dataclass
from itertools import islice
import json
from math import comb, isqrt
from pathlib import Path
import sys

WIDTH = 24
SLACK = 4
BITS = WIDTH - WIDTH.bit_count() + SLACK
FUEL = BITS + 1
EXTRA_PRIMES = (180473, 21561173)
MAX_PART = 2200


@dataclass(frozen=True)
class Mask:
    bits: int
    slack: int
    endpoint: int

    def split(self):
        return (
            Mask(self.bits - 1, self.slack, self.endpoint),
            Mask(self.bits - 1, self.slack - 1, self.endpoint - (1 << (self.bits - 1))),
        )

    def size(self):
        return sum(comb(self.bits, d) for d in range(min(self.bits, self.slack) + 1))

    def endpoints(self):
        if self.bits == 0 or self.slack == 0:
            yield self.endpoint
        else:
            for child in self.split():
                yield from child.endpoints()


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def factors(n):
    result = []
    divisor = 2
    while divisor * divisor <= n:
        power = 0
        while n % divisor == 0:
            n //= divisor
            power += 1
        if power:
            result.append((divisor, power))
        divisor += 1
    if n > 1:
        result.append((n, 1))
    return result


def digit_sum(n, p):
    total = 0
    while n:
        n, low = divmod(n, p)
        total += low
    return total


def blocks(n, p):
    return 3 * digit_sum(n, p) < WIDTH + digit_sum(2 * n, p) + digit_sum(n - WIDTH, p)


def witness(n, candidates):
    return next(p for p in candidates if (p <= WIDTH or n % p < WIDTH) and blocks(n, p))


def nums(values):
    return "[" + ", ".join(map(str, values)) + "]"


def prime_proofs(roots):
    done = set()
    declarations = []
    certificates = []

    def visit(p):
        if p in done:
            return
        done.add(p)
        if p < 4096:
            assert is_prime(p)
            declarations.append(f"private theorem isPrime{p} : Nat.Prime {p} := by norm_num")
            return
        fs = factors(p - 1)
        for q, _ in fs:
            visit(q)
        a = next(a for a in range(2, p) if pow(a, p - 1, p) == 1 and
                 all(pow(a, (p - 1) // q, p) != 1 for q, _ in fs))
        certificates.append({"p": p, "base": a, "factors": fs})
        declarations.extend([
            f"private theorem isPrime{p} : Nat.Prime {p} := by",
            f"  refine Erdos396Eighteen.check_prime {p} {a} {p.bit_length()} {nums(fs)}",
            "    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_",
            "  · intro q h",
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at h",
            "    rcases h with " + " | ".join(["rfl"] * len(fs)) if len(fs) > 1 else
            "    subst q",
            *[f"    · exact isPrime{q}" if len(fs) > 1 else f"    exact isPrime{q}" for q, _ in fs],
            "  · intro q h",
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at h",
            "    rcases h with " + " | ".join(["rfl"] * len(fs)) if len(fs) > 1 else
            "    subst q",
            "    all_goals decide +kernel",
            "",
        ])

    for p in roots:
        visit(p)
    return declarations, certificates


def write_base(directory, primes):
    small = [p for p in primes if p not in EXTRA_PRIMES and p != 2]
    declarations, certificates = prime_proofs(EXTRA_PRIMES)
    source = [
        "import WitnessListMasks",
        "import LucasCheck",
        "import Mathlib.Tactic.NormNum.Prime",
        "",
        "/-! Shared arithmetic and the two large-prime certificates for width 24. -/",
        "",
        "namespace Erdos396FirstShell",
        "",
        *declarations,
        "private def width24Small : List ℕ :=",
        "  " + nums(small),
        "",
        "set_option maxRecDepth 10000 in",
        "set_option maxHeartbeats 4000000 in",
        "private theorem width24SmallPrime : ∀ p ∈ width24Small, p.Prime ∧ 2 ≤ p := by",
        "  decide +kernel",
        "",
        "def width24Primes : List ℕ := width24Small ++ " + nums(EXTRA_PRIMES),
        "",
        "theorem width24Primes_certified : ∀ p ∈ width24Primes, p.Prime ∧ 2 ≤ p := by",
        "  intro p hp",
        "  simp only [width24Primes, List.mem_append] at hp",
        "  rcases hp with h | h",
        "  · exact width24SmallPrime p h",
        "  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h",
        "    rcases h with rfl | rfl",
        f"    · exact ⟨isPrime{EXTRA_PRIMES[0]}, by decide⟩",
        f"    · exact ⟨isPrime{EXTRA_PRIMES[1]}, by decide⟩",
        "",
        f"def width24Test (n : ℕ) : Bool := decide (fastBlocked width24Primes.toFinset {FUEL} {WIDTH} n)",
        "",
        "theorem width24_tape_sound {b s n : ℕ} {tape : List ℕ}",
        f"    (checked : witnessMasks (testWitness width24Primes {FUEL} {WIDTH}) b s n tape = some []) :",
        "    checkMasks width24Test b s n = true :=",
        f"  witness_masks_sound (test_witness_sound width24Primes {FUEL} {WIDTH}) checked",
        "",
        "theorem width24_combine {b s n : ℕ}",
        "    (keep : checkMasks width24Test b (s+1) n = true)",
        "    (clear : checkMasks width24Test b s (n-2^b) = true) :",
        "    checkMasks width24Test (b+1) (s+1) n = true := by",
        "  simp only [checkMasks, Bool.and_eq_true]",
        "  exact ⟨keep, clear⟩",
        "",
        "end Erdos396FirstShell",
        "",
        "#print axioms Erdos396FirstShell.width24Primes_certified",
        "#print axioms Erdos396FirstShell.width24_tape_sound",
        "#print axioms Erdos396FirstShell.width24_combine",
        "",
    ]
    (directory / "Width24Base.lean").write_text("\n".join(source))
    return certificates


def write_part(directory, index, mask, tape):
    module = f"Width24Part{index:02}"
    theorem = f"width24_part_{index:02}"
    text = [
        "import Width24Base",
        "",
        f"/-! Kernel check for the {len(tape)} masks below one fixed prefix. -/",
        "",
        "namespace Erdos396FirstShell",
        "",
    ]
    names = []
    items = iter(tape)
    while block := list(islice(items, 96)):
        name = f"tape{index}_{len(names)}"
        names.append(name)
        lines = [", ".join(map(str, block[i:i + 24])) for i in range(0, len(block), 24)]
        text += [f"private def {name} : List ℕ :=", "  [" + ",\n   ".join(lines) + "]", ""]
    text += [
        "set_option maxRecDepth 50000 in",
        "set_option maxHeartbeats 20000000 in",
        f"theorem {theorem} :",
        f"    checkMasks width24Test {mask.bits} {mask.slack} {mask.endpoint} = true := by",
        "  apply width24_tape_sound (tape :=",
    ]
    for i in range(0, len(names), 6):
        text.append("    " + " ++ ".join(names[i:i + 6]) + (" ++" if i + 6 < len(names) else ")"))
    text += [
        "  decide +kernel",
        "",
        "end Erdos396FirstShell",
        "",
        f"#print axioms Erdos396FirstShell.{theorem}",
        "",
    ]
    (directory / f"{module}.lean").write_text("\n".join(text))
    return module, theorem


def write_bound(directory, modules, term):
    text = [f"import {m}" for m in modules]
    text += [
        "",
        "/-! Join the prefix checks and transfer the lower bound to width 25. -/",
        "",
        "namespace Erdos396FirstShell",
        "",
        "private theorem width24_checked :",
        f"    checkMasks width24Test {BITS} {SLACK} {(1 << BITS) - 1} = true :=",
        "  " + term,
        "",
        "set_option maxHeartbeats 4000000 in",
        "theorem fourth_shell_lower_bound_24 {n : ℕ} (h : n.descFactorial 24 ∣ n.centralBinom) :",
        "    2^26 ≤ n := by",
        "  have bits : demand 24 + 4 = 26 := by decide +kernel",
        "  have fuel : demand 24 + 4 + 1 = 27 := by decide +kernel",
        "  have endpoint : (2:ℕ)^(demand 24+4)-1 = 67108863 := by decide +kernel",
        "  have test : (fun x => decide (fastBlocked width24Primes.toFinset (demand 24+4+1) 24 x))",
        "      = width24Test := by",
        "    exact (congrArg (fun f x => decide (fastBlocked width24Primes.toFinset f 24 x)) fuel).trans rfl",
        "  have input :",
        "      ((fun x => decide (fastBlocked width24Primes.toFinset (demand 24+4+1) 24 x)),",
        "        demand 24+4, (2:ℕ)^(demand 24+4)-1) = (width24Test, 26, 67108863) :=",
        "    Prod.ext test (Prod.ext bits endpoint)",
        "  have checked :",
        "      checkMasks (fun x => decide (fastBlocked width24Primes.toFinset (demand 24+4+1) 24 x))",
        "        (demand 24+4) 4 (2^(demand 24+4)-1) = true :=",
        "    (congrArg (fun t : (ℕ → Bool) × ℕ × ℕ => checkMasks t.1 t.2.1 4 t.2.2 = true)",
        "      input).mpr width24_checked",
        "  rw [← bits]",
        "  exact bound_from_mask_slack (P := width24Primes.toFinset) (w := 24) (s := 4)",
        "    (fun p hp => width24Primes_certified p (List.mem_toFinset.mp hp)) checked h",
        "",
        "theorem fourth_shell_lower_bound_25 {n : ℕ} (h : n.descFactorial 25 ∣ n.centralBinom) :",
        "    2^26 ≤ n :=",
        "  transfer_same_binary_demand (w := 24) (W := 25) (s := 4)",
        "    (by decide) (by decide +kernel) fourth_shell_lower_bound_24 h",
        "",
        "end Erdos396FirstShell",
        "",
        "#print axioms Erdos396FirstShell.fourth_shell_lower_bound_24",
        "#print axioms Erdos396FirstShell.fourth_shell_lower_bound_25",
        "",
    ]
    (directory / "Width24Bound.lean").write_text("\n".join(text))


def main():
    directory = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent
    directory.mkdir(parents=True, exist_ok=True)
    root = Mask(BITS, SLACK, (1 << BITS) - 1)
    candidates = [p for p in range(2, 4094) if is_prime(p)] + list(EXTRA_PRIMES)
    selected = {n: witness(n, candidates) for n in root.endpoints()}
    counts = Counter(selected.values())
    assert len(selected) == root.size()
    assert {p for p in counts if p > 4093} == set(EXTRA_PRIMES)
    certificates = write_base(directory, sorted(counts))
    modules = []
    parts = []

    def tree(mask):
        if mask.size() <= MAX_PART:
            tape = [selected[n] for n in mask.endpoints()]
            module, theorem = write_part(directory, len(parts), mask, tape)
            modules.append(module)
            parts.append({**mask.__dict__, "count": len(tape), "module": module})
            return theorem
        keep, clear = (tree(child) for child in mask.split())
        return (f"(width24_combine (b := {mask.bits - 1}) (s := {mask.slack - 1}) "
                f"(n := {mask.endpoint}) {keep} {clear})")

    term = tree(root)
    write_bound(directory, modules, term)
    data = {
        "width": WIDTH, "bits": BITS, "slack": SLACK, "endpointCount": len(selected),
        "witnessHistogram": dict(sorted(counts.items())), "parts": parts,
        "largeWitnesses": [[n, p] for n, p in selected.items() if p in EXTRA_PRIMES],
        "largePrimeCertificates": certificates,
    }
    (directory / "certificate.json").write_text(json.dumps(data, indent=2) + "\n")
    print(f"{len(selected)} endpoints, {len(counts)} witness primes, {len(parts)} prefix checks")


if __name__ == "__main__":
    main()
