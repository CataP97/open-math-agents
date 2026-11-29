"""Generate modular order and primality certificate terms for the Fermat-six pair."""
from math import gcd
from pathlib import Path

P, Q = 274177, 67280421310721
factorizations = {P: (2, 3, 7, 17), Q: (2, 5, 47, 373, 2998279)}


def power(base, modulus, exponent):
    """Use the existing proved modular evaluator, with a concrete residue."""
    residue = pow(base, exponent, modulus)
    result = (
        f"pow_eq_of_modularPow (n:={modulus}) (a:={base}) (exponent:={exponent}) "
        f"(bits:={max(1, exponent.bit_length())}) (residue:={residue})\n"
        "      (by decide +kernel) (by decide +kernel)"
    )
    return residue, result


lines = ["""import Erdos1052Pocklington
import Mathlib

/-! Checked primality and modular orders for both factors of the sixth Fermat number. -/

namespace Erdos1052FermatSix

open Erdos1052Pocklington

abbrev P : ℕ := 274177
abbrev Q : ℕ := 67280421310721

theorem primeP : P.Prime := by norm_num [P]

set_option maxRecDepth 4096 in
private theorem prime2998279 : Nat.Prime 2998279 := by norm_num

private theorem prime373 : Nat.Prime 373 := by norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem primeQ : Q.Prime := by
  refine prime_from_partial_factor_list ((274177 : ℕ) : ZMod Q)
    [(2998279,1),(373,1)] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ ?_ ?_
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · exact prime2998279
    · exact prime373"""]
assert (Q - 1) % (2998279 * 373) == 0 and Q < (2998279 * 373) ** 2
r, term = power(P, Q, Q - 1)
assert r == 1
lines.append(f"  · exact {term}")
lines.append("  · intro w hw\n    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw\n    rcases hw with rfl | rfl")
for q in (2998279, 373):
    e = (Q - 1) // q
    r, term = power(P, Q, e)
    assert r > 0 and gcd(r - 1, Q) == 1
    indented = term.replace("\n      ", "\n          ")
    lines.append(f"    · have h : ((274177 : ℕ) : ZMod Q)^{e} = (({r} : ℕ) : ZMod Q) :=\n        {indented}\n      exact unit_of_coprime_residue h (by decide +kernel) (by decide +kernel)")

for base, mod, factor_expr, name in (
    (P, Q, "2^8*5*47*373*2998279", "order_P_mod_Q"),
    (Q, P, "2^8*3^2*7*17", "order_Q_mod_P"),
):
    r, term = power(base, mod, mod - 1)
    assert r == 1
    lines.append(
        f"\nset_option maxRecDepth 4096 in\nset_option maxHeartbeats 1500000 in\n"
        f"theorem {name} : orderOf (({base} : ℕ) : ZMod {mod}) = {mod-1} := by\n"
        "  refine orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel) ?_ ?_\n"
        f"  · exact {term}\n"
        "  · intro r hp hd\n"
        f"    rw [show {mod-1} = {factor_expr} by decide +kernel] at hd\n"
    )
    q_facs = factorizations[mod]
    prime_proofs = {2: "Nat.prime_two", 373: "prime373", 2998279: "prime2998279"}
    iff = ",\n      ".join(
        f"Nat.prime_dvd_prime_iff_eq hp ({prime_proofs.get(q, f'by decide : Nat.Prime {q}')})"
        for q in q_facs
    )
    lines.append("    have hpow (b k : ℕ) (hk : k ≠ 0) : r ∣ b^k ↔ r ∣ b :=\n"
                 "      ⟨hp.dvd_of_dvd_pow,fun h => h.trans (dvd_pow_self _ hk)⟩")
    hpows = "hpow 2 8 (by decide)" + (", hpow 3 2 (by decide)" if mod == P else "")
    lines.append("    simp only [hp.dvd_mul, " + hpows + ", " + iff + "] at hd")
    # The factorization is left-associated. Recursive cases let Lean split its disjunction tree.
    split = "rfl"
    for _ in q_facs[1:]:
        split = "(" + split + " | rfl)"
    lines.append(f"    rcases hd with {split}")
    for q in q_facs:
        e = (mod - 1) // q
        r, term = power(base, mod, e)
        assert r != 1
        lines.append(f"    · change (({base} : ℕ) : ZMod {mod})^{e} ≠ 1\n      rw [{term}]\n      decide +kernel")

for b, mod, e, name in (
    (P,Q,(Q-1)//2,"P_half_neg"), (Q,P,(P-1)//2,"Q_half_neg"),
    (P,14081,640,"P_forbidden_half"), (Q,10753,896,"Q_forbidden_half"),
):
    r, term = power(b, mod, e)
    assert r == mod-1
    lines.append(
        f"\ntheorem {name} : (({b} : ℕ) : ZMod {mod})^{e} = -1 := by\n"
        f"  rw [{term}]\n"
        f"  have h : (({mod} : ℕ) : ZMod {mod}) = 0 := ZMod.natCast_self {mod}\n"
        f"  rw [show ({r}:ℕ) = {mod}-1 by decide, Nat.cast_sub (by decide : 1 ≤ {mod}),h,Nat.cast_one,zero_sub]"
    )

lines.append("""
#print axioms primeP
#print axioms primeQ
#print axioms order_P_mod_Q
#print axioms order_Q_mod_P
#print axioms P_half_neg
#print axioms Q_half_neg
#print axioms P_forbidden_half
#print axioms Q_forbidden_half

end Erdos1052FermatSix
""")
Path(__file__).with_name("FermatSixOrders.lean").write_text("\n".join(lines))
