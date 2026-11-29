"""Generate the exact modular-order certificates for the F7 pair."""
from math import prod
from pathlib import Path


A = 59649589127497217
B = 5704689200685129054721
A_FACTORS = [(2, 9), (116503103764643, 1)]
B_FACTORS = [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)]


def calc_pow(modulus, base, exponent):
    value = pow(base, exponent, modulus)
    return (
        f"pow_eq_of_modularPow (n:={modulus}) (a:={base}) (exponent:={exponent}) "
        f"(bits:={exponent.bit_length()}) (residue:={value})\n"
        "        (by decide +kernel) (by decide +kernel)"
    )


def order_proof(label, base, modulus, factors):
    full = modulus - 1
    product = "*".join(f"{p}^{k}" if k != 1 else str(p) for p, k in factors)
    assert prod(p**k for p, k in factors) == full
    assert pow(base, full, modulus) == 1
    options = "rfl"
    for _ in factors[1:]:
        options = f"({options} | rfl)"
    supplies = [
        f"Nat.prime_dvd_prime_iff_eq hp (Erdos1052FermatPrimes.prime_{p})"
        for p, _ in factors
    ]
    bases = [f"pow_dvd {p} {k} (by decide)" for p, k in factors if k > 1]
    lines = [
        f"theorem order_{label} : orderOf (({base} : ℕ):ZMod {modulus})={full} := by",
        "  refine orderOf_eq_of_pow_and_pow_div_prime (by decide +kernel) ?_ ?_",
        f"  · exact {calc_pow(modulus, base, full)}",
        "  · intro r hp hd",
        f"    rw [show {full}={product} by decide +kernel] at hd",
        "    have pow_dvd (b k : ℕ) (hk : k≠0) : r∣b^k ↔ r∣b :=",
        "      ⟨hp.dvd_of_dvd_pow,fun h => h.trans (dvd_pow_self _ hk)⟩",
        "    simp only [hp.dvd_mul," + ",".join(bases) + ",",
        "      " + ",\n      ".join(supplies) + "] at hd",
        f"    rcases hd with {options[1:-1]}",
    ]
    for prime, _ in factors:
        exponent = full // prime
        assert pow(base, exponent, modulus) != 1
        lines.extend([
            f"    · change (({base}:ℕ):ZMod {modulus})^{exponent}≠1",
            f"      rw [{calc_pow(modulus, base, exponent)}]",
            "      decide +kernel",
        ])
    half = full // 2
    assert pow(base, half, modulus) == modulus - 1
    lines.extend([
        "",
        f"theorem half_{label} : (({base}:ℕ):ZMod {modulus})^{half}= -1 := by",
        f"  rw [{calc_pow(modulus, base, half)}]",
        "  decide +kernel",
    ])
    return "\n".join(lines)


HEADER = """import FermatPrimes
import CrossExclusion

/-! Full multiplicative orders for the factors of the seventh Fermat number. -/

namespace Erdos1052FermatSeven

open Erdos1052Pocklington
open Erdos1052FermatSix (shift_odd_multiple divisor_from_modular_certificate)
open private odd_multiple_of_neg_power cast_divides_succ from CrossExclusion

abbrev P : ℕ := 59649589127497217
abbrev Q : ℕ := 5704689200685129054721

theorem primeP : P.Prime := Erdos1052FermatPrimes.prime_59649589127497217
theorem primeQ : Q.Prime := Erdos1052FermatPrimes.prime_5704689200685129054721

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

"""

FOOTER = """
theorem P_into_Q_iff {e : ℕ} :
    Q∣P^e+1 ↔ ∃ k : ℕ, Odd k ∧ e=2852344600342564527360*k := by
  constructor
  · exact odd_multiple_of_neg_power (by decide) order_P_mod_Q half_P_mod_Q
  · rintro ⟨k,hk,rfl⟩
    exact shift_odd_multiple hk (cast_divides_succ.mpr half_P_mod_Q)

theorem Q_into_P_iff {e : ℕ} :
    P∣Q^e+1 ↔ ∃ k : ℕ, Odd k ∧ e=29824794563748608*k := by
  constructor
  · exact odd_multiple_of_neg_power (by decide) order_Q_mod_P half_Q_mod_P
  · rintro ⟨k,hk,rfl⟩
    exact shift_odd_multiple hk (cast_divides_succ.mpr half_Q_mod_P)

theorem P_into_Q_forces_15361 {e : ℕ} (h : Q∣P^e+1) : 15361∣P^e+1 := by
  obtain ⟨k,hk,rfl⟩ := P_into_Q_iff.mp h
  rw [show (2852344600342564527360:ℕ)=1280*2228394219017628537 by decide +kernel,mul_assoc]
  exact shift_odd_multiple ((by decide +kernel : Odd (2228394219017628537:ℕ)).mul hk)
    (divisor_from_modular_certificate (bits:=11) (by decide +kernel) (by decide +kernel))

#print axioms order_P_mod_Q
#print axioms order_Q_mod_P
#print axioms P_into_Q_iff
#print axioms Q_into_P_iff
#print axioms P_into_Q_forces_15361

end Erdos1052FermatSeven
"""

Path(__file__).with_name("FermatSevenOrders.lean").write_text(
    HEADER + order_proof("P_mod_Q", A, B, B_FACTORS) + "\n\n"
    + order_proof("Q_mod_P", B, A, A_FACTORS) + "\n" + FOOTER
)
