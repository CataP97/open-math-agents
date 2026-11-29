import SourceOrder
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! The exact incoming supply equation for a unitary perfect number. -/

namespace Erdos1052EvenLayer

open Finset

def suppliers (n p : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun q => p ∣ q^(n.factorization q)+1)

private theorem exponent_ne_zero {n q : ℕ} (h : q ∈ n.primeFactors) :
    n.factorization q ≠ 0 := by
  have hMem : q ∈ n.factorization.support := by simpa only [Nat.support_factorization] using h
  exact Finsupp.mem_support_iff.mp hMem

private theorem factorization_balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp2 : 2 < p) :
    n.factorization p = ∑ q ∈ suppliers n p, (q^(n.factorization q)+1).factorization p := by
  have hProd := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hpNoTwo : ¬ p ∣ 2 := fun h => (Nat.not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)
  have hVal := congrArg (fun x : ℕ => x.factorization p) hProd
  rw [Nat.factorization_prod_apply (fun q _ => show 1 + q^n.factorization q ≠ 0 by omega),
    Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpNoTwo, zero_add] at hVal
  rw [← hVal, suppliers, sum_filter]
  apply sum_congr rfl
  intro q hq
  simp only [Nat.add_comm 1]
  split_ifs with hs
  · rfl
  · exact Nat.factorization_eq_zero_of_not_dvd hs

/-- Every incoming edge contributes a Fermat valuation and an exponent valuation. -/
theorem supplier_balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : 2 < p) :
    n.factorization p = ∑ q ∈ suppliers n p,
      ((q^(p-1)-1).factorization p + (n.factorization q).factorization p) := by
  rw [factorization_balance hn hp2]
  apply sum_congr rfl
  intro q hq
  obtain ⟨hqN,hqD⟩ := mem_filter.mp hq
  exact source_valuation hp hp2 (Nat.prime_of_mem_primeFactors hqN).one_lt
    (exponent_ne_zero hqN) hqD

/-- When the binary factor contributes once, every other copy is counted
among the odd sources. -/
theorem single_binary_balance {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : 2 < p) (hTwo : 2 ∈ suppliers n p)
    (hOne : (2^(n.factorization 2)+1).factorization p = 1) :
    n.factorization p = 1 + ∑ q ∈ (suppliers n p).erase 2,
      ((q^(p-1)-1).factorization p + (n.factorization q).factorization p) := by
  have hTerm := source_valuation hp hp2 (by decide : 1 < (2:ℕ))
    (exponent_ne_zero (mem_filter.mp hTwo).1) (mem_filter.mp hTwo).2
  rw [hOne] at hTerm
  have hErased := (sum_erase_add _ (fun q => (q^(p-1)-1).factorization p +
    (n.factorization q).factorization p) hTwo).symm
  rw [←hTerm] at hErased
  exact (supplier_balance hn hp hp2).trans (hErased.trans (Nat.add_comm _ _))

/-- If the odd sources each contribute one copy, their number is the
target exponent minus the contribution of the 2-source. -/
theorem binary_and_odd_supplier_count {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : 2 < p) (hTwo : 2 ∈ suppliers n p)
    (hSingles : ∀ q ∈ (suppliers n p).erase 2,
      ¬ p^2 ∣ q^(p-1)-1 ∧ ¬ p ∣ n.factorization q) :
    n.factorization p =
      (2^(n.factorization 2)+1).factorization p + ((suppliers n p).erase 2).card := by
  have hOdd :
      ∑ q ∈ (suppliers n p).erase 2, (q^(n.factorization q)+1).factorization p =
        ((suppliers n p).erase 2).card := by
    calc
      _ = ∑ q ∈ (suppliers n p).erase 2, (1:ℕ) := by
        apply sum_congr rfl
        intro q hq
        obtain ⟨hqN,hqD⟩ := mem_filter.mp (mem_of_mem_erase hq)
        exact (source_single_iff hp hp2 (Nat.prime_of_mem_primeFactors hqN).one_lt
          (exponent_ne_zero hqN) hqD).mpr (hSingles q hq)
      _ = _ := by simp
  rw [factorization_balance hn hp2, ← hOdd, add_comm]
  exact (sum_erase_add _ (fun q => (q^(n.factorization q)+1).factorization p) hTwo).symm

#print axioms Erdos1052EvenLayer.supplier_balance
#print axioms Erdos1052EvenLayer.single_binary_balance
#print axioms Erdos1052EvenLayer.binary_and_odd_supplier_count

end Erdos1052EvenLayer
