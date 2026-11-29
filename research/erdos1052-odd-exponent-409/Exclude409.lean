import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import LargePrimes

/-! A 144-bit prime gives a collision in every odd multiple of 409. -/

namespace Erdos1052Class409

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)

theorem collision409 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^11*(∏ p ∈ P, p)) : a % 818 ≠ 409 := by
  intro exponent
  let q : ℕ := 18791937710720575305760721588966789412396307
  have qp : q.Prime := prime_18791937710720575305760721588966789412396307
  have qd : q ∣ 2^409 + 1 := by decide +kernel
  have center : a % (2 * 409) = 409 := exponent
  have seed : 2^409 + 1 ∣ 2^a + 1 := by
    simpa only [Nat.add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) center)
  have core : ∀ c, c.Prime → c ∣ 3^11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child, root, uniq, _, _, _, _, _⟩ := facts hP core balance
  have qr := root q qp (by decide +kernel) (by decide +kernel) (qd.trans seed)
  have h29 := child 29 (by norm_num) (by decide) (by decide) q qr (by decide +kernel)
  have h418303 := child 418303 (by norm_num) (by decide) (by decide) q qr (by decide +kernel)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 418303 h418303 (by decide +kernel)
  have conflict := uniq 5 (by norm_num) (by decide) (by decide)
    29 h29 19 h19 (by decide) (by decide)
  omega

theorem unitary_exponent_avoids_409 {n : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (eleven : n.factorization 3 = 11) :
    padicValNat 2 n % 818 ≠ 409 := by
  have nz : n ≠ 0 := perfect.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr other2 other3
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have bound : ¬ 2 ≤ n.factorization r := fun h =>
      other3 ((repeated r).mp ⟨prime, other2, (prime.pow_dvd_iff_le_factorization nz).mpr h⟩)
    omega
  have three : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have memThree : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, three, nz⟩
  obtain ⟨primes, balance⟩ := kernel_balance_one perfect memThree (by decide) simple
  rw [eleven, Nat.factorization_def n Nat.prime_two] at balance
  exact collision409 primes balance

end Erdos1052Class409

#print axioms Erdos1052Class409.collision409
#print axioms Erdos1052Class409.unitary_exponent_avoids_409
