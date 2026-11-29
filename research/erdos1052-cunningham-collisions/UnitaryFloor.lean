import ExponentFloor

/-! Apply the finite exponent bound to the unitary divisor equation. -/

namespace Erdos1052ExtraExponentClasses

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem unitary_exponent_at_least_1433 {n : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (eleven : n.factorization 3 = 11)
    (large : 262 ≤ padicValNat 2 n) (modEight : padicValNat 2 n % 8 = 1)
    (small : ∀ d, 1 ≤ d → d ≤ 400 → d ∉ smallExceptions → padicValNat 2 n % (2*d) ≠ d)
    (no401 : padicValNat 2 n % 802 ≠ 401)
    (earlier : ∀ d ∈ registeredDivisors, padicValNat 2 n % (2*d) ≠ d) :
    1433 ≤ padicValNat 2 n := by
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
  exact exponent_at_least_1433 primes balance large modEight small no401 earlier

private theorem centered_of_odd_dvd {p a : ℕ} (pos : 0 < p) (odd : Odd a) (f : p ∣ a) :
    a % (2*p) = p := by
  obtain ⟨k, rfl⟩ := f
  have po := Nat.odd_iff.mp (Nat.odd_mul.mp odd).2
  rw [show k = 2*(k/2)+1 by omega, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one]
  rw [Nat.add_mod, show p*2*(k/2)%(2*p)=0 by
    rw [Nat.mul_comm p 2]
    exact Nat.mul_mod_right _ _]
  simp only [Nat.zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2500000 in
private theorem small_prime_choices : ∀ p : Fin 401,
    p.val.Prime → p.val ≠ 2 → p.val ∈ smallExceptions → p.val ∉ checkedDivisors →
    p.val ∈ ({3,5,7,11,13} : Finset ℕ) := by decide +kernel

/-- Any small prime divisor of an eligible odd exponent belongs to the five surviving choices. -/
theorem restricts_small_prime_divisors {a p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (balance : (2^a+1)*(1+3^11)*(∏ q ∈ P, (q+1)) = 2^(a+1)*3^11*(∏ q ∈ P, q))
    (odd : Odd a)
    (small : ∀ d, 1 ≤ d → d ≤ 400 → d ∉ smallExceptions → a % (2*d) ≠ d)
    (prime : p.Prime) (pd : p ∣ a) (ps : p ≤ 400) :
    p ∈ ({3,5,7,11,13} : Finset ℕ) := by
  have center := centered_of_odd_dvd prime.pos odd pd
  have previous : p ∈ smallExceptions := by
    by_contra outside
    exact small p prime.pos ps outside center
  have new : p ∉ checkedDivisors := fun h => excludes_checked hP balance p h center
  have p2 : p ≠ 2 := by
    intro e
    have pe := Nat.odd_iff.mp odd
    have dk : 2 ∣ a := e ▸ pd
    exact (by omega : ¬ (2 ∣ a)) dk
  exact small_prime_choices ⟨p, by omega⟩ prime p2 previous new

end Erdos1052ExtraExponentClasses

#print axioms Erdos1052ExtraExponentClasses.unitary_exponent_at_least_1433
#print axioms Erdos1052ExtraExponentClasses.restricts_small_prime_divisors
