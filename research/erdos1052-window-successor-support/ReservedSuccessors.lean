import BranchSupport
import SuccessorResidue

/-! Separate the sources supplying a squarefree window, its successors, and forced small primes. -/

namespace Erdos1052WindowSupport

open Finset Erdos1052WindowResidue
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

def component (n p : ℕ) : ℕ := 1+p^n.factorization p

theorem low_layer_divides {b e : ℕ} (nonzero : e ≠ 0) :
    b^(2^padicValNat 2 e)+1 ∣ 1+b^e := by
  let m := ordCompl[2] e
  have split : 2^padicValNat 2 e*m=e := by
    rw [← Nat.factorization_def _ Nat.prime_two]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have noTwo : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two nonzero
  have odd : Odd m := Nat.odd_iff.mpr (by omega)
  have h := odd.nat_add_dvd_pow_add_pow (b^(2^padicValNat 2 e)) 1
  rw [one_pow, ←pow_mul,split,Nat.add_comm (b^e) 1] at h
  exact h

theorem two_batches_divide {n A B : ℕ} {P Q : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (p : P ⊆ n.primeFactors)
    (q : Q ⊆ n.primeFactors) (separate : Disjoint P Q)
    (supplyA : A ∣ ∏ x∈P, component n x) (supplyB : B ∣ ∏ x∈Q, component n x)
    (odd : Odd (A*B)) : A*B ∣ n := by
  classical
  have source : P ∪ Q ⊆ n.primeFactors := union_subset p q
  have h := Finset.prod_dvd_prod_of_subset _ _ (component n) source
  rw [prod_union separate] at h
  change _ ∣ ∏ x∈n.primeFactors, (1+x^n.factorization x) at h
  rw [prod_eq_two_mul perfect] at h
  exact (Nat.coprime_two_right.mpr odd).dvd_of_dvd_mul_left ((mul_dvd_mul supplyA supplyB).trans h)

theorem squarefree_side_coprime {D Q n : ℕ} (together : D*Q∣n)
    (one : ∀ p : ℕ, p.Prime → p∣D → ¬p^2∣n) : Nat.Coprime D Q := by
  apply Nat.coprime_of_dvd
  intro p prime pd pq
  apply one p prime pd
  simpa only [pow_two] using (mul_dvd_mul pd pq).trans together

theorem half_shift_odd {p k : ℕ} (prime : p.Prime) (kpos : 0 < k)
    (congr : 2^(k+1) ∣ p-1) : Odd ((p+1)/2) := by
  have four_dvd : 4 ∣ p-1 := (pow_dvd_pow 2 (by omega : 2 ≤ k+1)).trans congr
  obtain ⟨q,hq⟩ := four_dvd
  have e : p+1 = 2*(2*q+1) := by have pp := prime.pos; omega
  rw [e, Nat.mul_comm 2, Nat.mul_div_cancel _ (by decide : 0<2)]
  exact ⟨q,rfl⟩

theorem odd_product (P : Finset ℕ) (f : ℕ → ℕ) (every : ∀ p∈P, Odd (f p)) :
    Odd (∏ p∈P, f p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    rw [prod_insert hp]
    exact (every p (mem_insert_self _ _)).mul (ih fun r hr => every r (mem_insert_of_mem hr))

theorem window_odd {D k : ℕ} (sf : Squarefree D)
    (progress : ∀ p∈D.primeFactors, 2^(k+1) ∣ p-1) : Odd D := by
  rw [← Nat.prod_primeFactors_of_squarefree sf]
  apply odd_product
  intro p hp
  have prime := Nat.prime_of_mem_primeFactors hp
  have two : (2:ℕ) ∣ 2^(k+1) := dvd_pow_self _ (by omega)
  obtain ⟨t,ht⟩ := two.trans (progress p hp)
  exact ⟨t,by have pp := prime.pos; omega⟩

end Erdos1052WindowSupport

#print axioms Erdos1052WindowSupport.low_layer_divides
#print axioms Erdos1052WindowSupport.two_batches_divide
#print axioms Erdos1052WindowSupport.squarefree_side_coprime
#print axioms Erdos1052WindowSupport.half_shift_odd
#print axioms Erdos1052WindowSupport.window_odd
