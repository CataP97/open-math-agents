import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integer product bounds for distinct prime squares in simple shifts. -/

namespace Erdos1052SquareShifts

open Finset

def primeProduct (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

def halfShift (q : ℕ) : ℕ := (q + 1) / 2

theorem twice_halfShift {q : ℕ} (hq : Odd q) : 2 * halfShift q = q + 1 := by
  obtain ⟨k, hk⟩ := hq
  unfold halfShift
  omega

theorem prod_prime_powers_dvd {P : Finset ℕ} (e : ℕ → ℕ) {n : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h : ∀ p ∈ P, p ^ e p ∣ n) :
    (∏ p ∈ P, p ^ e p) ∣ n := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    have hpP : p ∈ insert p P := mem_insert_self p P
    have hsub : P ⊆ insert p P := subset_insert _ _
    have hcp : Nat.Coprime (p ^ e p) (∏ q ∈ P, q ^ e q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : p ≠ q := fun eq => hp (eq ▸ hq)
      exact (((Nat.coprime_primes (hP p hpP) (hP q (hsub hq))).mpr hne).pow_left _).pow_right _
    rw [prod_insert hp]
    exact hcp.mul_dvd_of_dvd_of_dvd (h p hpP)
      (ih (fun q hq => hP q (hsub hq)) (fun q hq => h q (hsub hq)))

theorem prime_product_dvd {P : Finset ℕ} {n : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h : ∀ p ∈ P, p ∣ n) : primeProduct P ∣ n := by
  unfold primeProduct
  simpa using (prod_prime_powers_dvd (fun _ => 1) hP (fun p hp => by simpa using h p hp))

theorem squared_product_dvd {P : Finset ℕ} {n : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (h : ∀ p ∈ P, p ^ 2 ∣ n) : primeProduct P ^ 2 ∣ n := by
  unfold primeProduct
  rw [← prod_pow]
  exact prod_prime_powers_dvd (fun _ => 2) hP h

theorem product_coprime_two {P : Finset ℕ} (hP : ∀ p ∈ P, Odd p) :
    (primeProduct P).Coprime 2 :=
  Nat.Coprime.prod_left (fun p hp => (hP p hp).coprime_two_right)

theorem products_coprime {P D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hD : ∀ q ∈ D, q.Prime) (hd : Disjoint P D) :
    (primeProduct P).Coprime (primeProduct D) := by
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  refine (Nat.coprime_primes (hP p hp) (hD q hq)).mpr ?_
  intro e
  subst q
  exact disjoint_left.mp hd hp hq

theorem half_product_bound (D : Finset ℕ) (hd : ∀ q ∈ D, Odd q) :
    2 * (∏ q ∈ D, halfShift q) ≤ primeProduct D + 1 := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [primeProduct]
  | insert q D hq ih =>
    let Q := primeProduct D
    let W := ∏ p ∈ D, halfShift p
    have ho := hd q (mem_insert_self q D)
    have hodd : ∀ p ∈ D, Odd p := fun p hp => hd p (mem_insert_of_mem hp)
    have hi : 2 * W ≤ Q + 1 := ih hodd
    have hq1 : 1 ≤ q := by obtain ⟨j, hj⟩ := ho; omega
    have hQ1 : 1 ≤ Q := by
      apply Nat.succ_le_of_lt
      exact prod_pos fun p hp => by obtain ⟨j, hj⟩ := hodd p hp; omega
    have hqR : (1 : ℚ) ≤ q := by exact_mod_cast hq1
    have hQR : (1 : ℚ) ≤ Q := by exact_mod_cast hQ1
    have hmR : ((q : ℚ) + 1) * ((Q : ℚ) + 1) ≤ 2 * ((q : ℚ) * Q + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hqR) (sub_nonneg.mpr hQR)]
    have hm : (q + 1) * (Q + 1) ≤ 2 * (q * Q + 1) := by exact_mod_cast hmR
    unfold primeProduct
    rw [prod_insert hq, prod_insert hq]
    change 2 * (halfShift q * W) ≤ q * Q + 1
    rw [← mul_assoc, twice_halfShift ho]
    have hc := (Nat.mul_le_mul_left (q + 1) hi).trans hm
    have he : (q + 1) * (2 * W) = 2 * ((q + 1) * W) := by ac_rfl
    rw [he] at hc
    omega

theorem square_dvd_halfShift {p q : ℕ} (hp : Odd p) (hq : Odd q) (h : p ^ 2 ∣ q + 1) :
    p ^ 2 ∣ halfShift q := by
  rw [← twice_halfShift hq] at h
  exact ((hp.pow).coprime_two_right.dvd_mul_left).mp h

theorem supplies_half_product {P D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (hD : ∀ q ∈ D, Odd q)
    (hs : ∀ p ∈ P, ∃ q ∈ D, p ^ 2 ∣ q + 1) :
    primeProduct P ^ 2 ∣ ∏ q ∈ D, halfShift q := by
  apply squared_product_dvd (fun p hp => (hP p hp).1)
  intro p hp
  obtain ⟨q, hq, h⟩ := hs p hp
  exact (square_dvd_halfShift (hP p hp).2 (hD q hq) h).trans (dvd_prod_of_mem halfShift hq)

theorem supply_product_lower {P D : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (hD : ∀ q ∈ D, Odd q)
    (hs : ∀ p ∈ P, ∃ q ∈ D, p ^ 2 ∣ q + 1) :
    2 * primeProduct P ^ 2 - 1 ≤ primeProduct D := by
  have hPos : 0 < ∏ q ∈ D, halfShift q := by
    apply prod_pos
    intro q hq
    unfold halfShift
    obtain ⟨k, hk⟩ := hD q hq
    omega
  have hDvd := Nat.le_of_dvd hPos (supplies_half_product hP hD hs)
  have h := half_product_bound D hD
  omega

#print axioms Erdos1052SquareShifts.prod_prime_powers_dvd
#print axioms Erdos1052SquareShifts.products_coprime
#print axioms Erdos1052SquareShifts.half_product_bound
#print axioms Erdos1052SquareShifts.supplies_half_product
#print axioms Erdos1052SquareShifts.supply_product_lower

end Erdos1052SquareShifts
