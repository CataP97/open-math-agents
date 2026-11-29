import ReservedSuccessors

/-! Successors cannot reuse a simple prime already supplied by the window. -/

namespace Erdos1052WindowSupport

open Finset Erdos1052WindowResidue

def usedPrimes : Finset ℕ := {3,5,7,19,31,3967}
def usedProduct : ℕ := ∏ p∈usedPrimes, p

private theorem used_subset : usedPrimes ⊆ mandatorySimplePrimes := by decide

private theorem used_supply {n : ℕ} (simple : ∀ p∈mandatorySimplePrimes, n.factorization p=1) :
    usedProduct ∣ ∏ p∈mandatorySimplePrimes, component n p := by
  rw [show (∏ p∈mandatorySimplePrimes, component n p) =
      ∏ p∈mandatorySimplePrimes, (1+p) from
    Finset.prod_congr rfl (fun p hp => by rw [component,simple p hp,pow_one])]
  decide +kernel

private theorem simple_does_not_repeat {n p : ℕ} (n0 : n ≠ 0)
    (prime : p.Prime) (simple : n.factorization p=1) : ¬ p^2∣n := by
  intro h
  have two := (prime.pow_dvd_iff_le_factorization n0).mp h
  omega

private theorem used_divisor_simple {n p : ℕ} (prime : p.Prime)
    (small : ∀ p∈mandatorySimplePrimes, n.factorization p=1) (hd : p∣usedProduct) :
    n.factorization p=1 := by
  obtain ⟨q,hq,qp⟩ := (prime.prime.dvd_finsetProd_iff _).mp hd
  have qprime : q.Prime := by
    simp only [usedPrimes,mem_insert,mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have eq := (Nat.prime_dvd_prime_iff_eq prime qprime).mp qp
  exact eq.symm ▸ small q (used_subset hq)

private theorem half_divides_component {n p : ℕ} (prime : p.Prime)
    (odd : p≠2) (simple : n.factorization p=1) : (p+1)/2 ∣ component n p := by
  have even := even_iff_two_dvd.mp (prime.odd_of_ne_two odd).add_one
  rw [component,simple,pow_one,Nat.add_comm 1 p]
  exact ⟨2,(Nat.div_mul_cancel even).symm⟩

theorem window_and_successors_divide {n D k : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (depth : 10≤k)
    (sf : Squarefree D) (windowDvd : D∣n)
    (lowLayer : D ∣ 65537^(2^k)+1)
    (k_eq : k=padicValNat 2 (n.factorization 65537))
    (seed : 65537∈n.primeFactors) (seedRepeat : 2≤n.factorization 65537)
    (small : mandatorySimplePrimes ⊆ n.primeFactors)
    (simple : ∀ p∈mandatorySimplePrimes, n.factorization p=1)
    (window : ∀ p∈D.primeFactors, n.factorization p=1 ∧ 2^(k+1) ∣ p-1) :
    (usedProduct*D)*halfSuccessorProduct D ∣ n := by
  classical
  let P := insert 65537 mandatorySimplePrimes
  let Q := D.primeFactors
  let H := halfSuccessorProduct D
  have n0 := perfect.2.ne'
  have pSub : P ⊆ n.primeFactors := insert_subset seed small
  have qSub : Q ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans windowDvd,n0⟩
  have noSmallShift : ∀ p∈mandatorySimplePrimes, ¬ (2:ℕ)^11 ∣ p-1 := by decide +kernel
  have separate : Disjoint P Q := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨hp1,step⟩ := window p hq
    rcases mem_insert.mp hp with rfl | hsmall
    · omega
    · exact noSmallShift p hsmall ((pow_dvd_pow 2 (by omega : 11≤k+1)).trans step)
  have seedSupply : D ∣ component n 65537 := by
    apply lowLayer.trans
    rw [k_eq]
    exact low_layer_divides (by omega)
  have leftSupply : usedProduct*D ∣ ∏ p∈P, component n p := by
    rw [show P=insert 65537 mandatorySimplePrimes from rfl,prod_insert (by decide)]
    rw [Nat.mul_comm usedProduct D]
    exact mul_dvd_mul seedSupply (used_supply simple)
  have rightSupply : H ∣ ∏ p∈Q, component n p := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have step := (window p hp).2
    have not2 : p ≠ 2 := by
      rintro rfl
      exact (by decide : ¬(2:ℕ)∣2-1) ((dvd_pow_self 2 (by omega : k+1≠0)).trans step)
    exact half_divides_component prime not2 (window p hp).1
  have oddSmall : Odd usedProduct := by decide +kernel
  have oddD := window_odd sf (fun p hp => (window p hp).2)
  have oddH : Odd H := by
    apply odd_product
    intro p hp
    exact half_shift_odd (Nat.prime_of_mem_primeFactors hp) (by omega) (window p hp).2
  exact two_batches_divide perfect pSub qSub separate leftSupply rightSupply
    ((oddSmall.mul oddD).mul oddH)

theorem successor_disjoint_support {n D : ℕ} (n0 : n≠0)
    (combined : (usedProduct*D)*halfSuccessorProduct D ∣ n)
    (simple : ∀ p∈mandatorySimplePrimes, n.factorization p=1)
    (window : ∀ p∈D.primeFactors, n.factorization p=1) :
    Nat.Coprime (usedProduct*D) (halfSuccessorProduct D) := by
  apply squarefree_side_coprime combined
  intro p prime hp
  apply simple_does_not_repeat n0 prime
  rcases prime.dvd_mul.mp hp with hSmall | hWindow
  · exact used_divisor_simple prime simple hSmall
  · have d0 : D≠0 := by
      intro d0
      simp [d0] at combined
      exact n0 combined
    exact window p (Nat.mem_primeFactors.mpr ⟨prime,hWindow,d0⟩)

theorem two_generations_product_lower {n D : ℕ} (sf : Squarefree D) (n0 : 0<n)
    (odd : ∀ p∈D.primeFactors, p≠2)
    (combined : (usedProduct*D)*halfSuccessorProduct D ∣ n) :
    usedProduct*D^2 ≤ 2^D.primeFactors.card*n := by
  have equal : 2^D.primeFactors.card*halfSuccessorProduct D = ∏ p∈D.primeFactors, (p+1) := by
    unfold halfSuccessorProduct
    rw [← Finset.prod_const,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.mul_comm 2]
    exact Nat.div_mul_cancel (even_iff_two_dvd.mp
      ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two (odd p hp)).add_one)
  have lower : D ≤ 2^D.primeFactors.card*halfSuccessorProduct D := calc
    _ = ∏ p∈D.primeFactors, p := (Nat.prod_primeFactors_of_squarefree sf).symm
    _ ≤ ∏ p∈D.primeFactors, (p+1) := Finset.prod_le_prod' (fun _ _ => Nat.le_succ _)
    _ = _ := equal.symm
  calc
    usedProduct*D^2 ≤ usedProduct*D*(2^D.primeFactors.card*halfSuccessorProduct D) := by
      rw [pow_two,←mul_assoc]
      gcongr
    _ = 2^D.primeFactors.card*((usedProduct*D)*halfSuccessorProduct D) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd n0 combined)

end Erdos1052WindowSupport

#print axioms Erdos1052WindowSupport.window_and_successors_divide
#print axioms Erdos1052WindowSupport.successor_disjoint_support
#print axioms Erdos1052WindowSupport.two_generations_product_lower
