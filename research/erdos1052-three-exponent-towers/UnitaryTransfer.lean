import SupportThreshold
import SourceBudgets

/-! Counting the forced labels in the unitary-perfect support and binary budget. -/

namespace Erdos1052ThreeExponentTowers

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem three_prime_mem {u n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : 0 < u) (hE : n.factorization 3 = 2*u) : 3 ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_three, ?_, hn.2.ne'⟩
  exact (Nat.prime_three.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)

private theorem three_successor {u n : ℕ} (hE : n.factorization 3 = 2*u) :
    1+3^n.factorization 3 = 9^u+1 := by
  rw [hE,pow_mul,show (3:ℕ)^2=9 by decide,Nat.add_comm]

theorem source_support_subset {u n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : 0 < u) (hE : n.factorization 3 = 2*u) :
    (9^u+1).primeFactors.erase 2 ⊆ n.primeFactors.erase 2 := by
  have hThree := three_prime_mem hn hu hE
  have hTerm := three_successor hE
  intro p hp
  obtain ⟨hp₂,hpMem⟩ := mem_erase.mp hp
  obtain ⟨hpP,hpD,_⟩ := Nat.mem_primeFactors.mp hpMem
  have hPD : p ∣ 1+3^n.factorization 3 := by rwa [hTerm]
  have hInProd := hPD.trans (dvd_prod_of_mem (fun q => 1+q^n.factorization q) hThree)
  rw [prod_eq_two_mul hn] at hInProd
  have hpN : p ∣ n := (hpP.dvd_mul.mp hInProd).resolve_left fun h2 =>
    ((Nat.dvd_prime Nat.prime_two).mp h2).elim hpP.ne_one hp₂
  exact mem_erase.mpr ⟨hp₂,Nat.mem_primeFactors.mpr ⟨hpP,hpN,hn.2.ne'⟩⟩

theorem unitary_forced_support {u n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : Odd u) (hE : n.factorization 3 = 2*u)
    (hAvoid : ∀ q ∈ smallExcluded, ¬q ∣ u) :
    2 + (∑ l ∈ u.primeFactors, u.factorization l) ≤ (n.primeFactors.erase 2).card := by
  let F := (9^u+1).primeFactors.erase 2
  have hNo : 3 ∉ F := by
    intro h
    have hd := (Nat.mem_primeFactors.mp (mem_erase.mp h).2).2.1
    have hp : 3 ∣ 9^u := (by decide : 3∣9).trans (dvd_pow_self _ hu.pos.ne')
    exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_right hp).mp hd)
  have hThree : 3 ∈ n.primeFactors.erase 2 :=
    mem_erase.mpr ⟨by decide, three_prime_mem hn hu.pos hE⟩
  have hSubset : insert 3 F ⊆ n.primeFactors.erase 2 :=
    insert_subset_iff.mpr ⟨hThree, source_support_subset hn hu.pos hE⟩
  have hCard := card_le_card hSubset
  rw [card_insert_of_notMem hNo] at hCard
  have hLabels : 1+(∑ l ∈ u.primeFactors, u.factorization l) ≤ F.card :=
    forced_tower_count hu hAvoid
  omega

theorem unitary_binary_budget_of_exponent {u n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : Odd u) (hE : n.factorization 3 = 2*u)
    (hAvoid : ∀ q ∈ smallExcluded, ¬q ∣ u) :
    1+(∑ l ∈ u.primeFactors, u.factorization l) ≤ padicValNat 2 n := by
  have hCard := unitary_forced_support hn hu hE hAvoid
  have hOne (p : ℕ) (hp : p ∈ n.primeFactors.erase 2) :
      1 ≤ (1+p^n.factorization p).factorization 2 := by
    obtain ⟨hp₂, hpSupport⟩ := mem_erase.mp hp
    have hOdd := (Nat.prime_of_mem_primeFactors hpSupport).odd_of_ne_two hp₂
    have hPow : Odd (p^n.factorization p) := hOdd.pow
    apply (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp
    rw [add_comm, ←even_iff_two_dvd]
    exact hPow.add_one
  have hTotal : (n.primeFactors.erase 2).card ≤ padicValNat 2 n+1 := calc
    _ = ∑ _p ∈ n.primeFactors.erase 2, (1:ℕ) := by simp
    _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization 2 :=
      sum_le_sum hOne
    _ ≤ ∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization 2 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := Erdos1052SinkBudgets.two_valuation_balance hn
  omega

theorem five_needs_second_source {u n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : Odd u) (hE : n.factorization 3 = 2*u) (hFive : 2 ≤ n.factorization 5)
    (hAvoid : ¬5 ∣ u) :
    ∃ q ∈ n.primeFactors, q≠3 ∧ q≠5 ∧ 5 ∣ 1+q^n.factorization q := by
  let f (q : ℕ) := (1+q^n.factorization q).factorization 5
  have hThree := three_prime_mem hn hu.pos hE
  have hAtThree : f 3 = 1 := by
    dsimp only [f]
    rw [three_successor hE]
    exact five_single_copy hu hAvoid
  have hAtTwo : (2:ℕ).factorization 5=0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hAll : (∑ q ∈ n.primeFactors, f q) = n.factorization 5 := by
    simpa only [f, hAtTwo, zero_add] using Erdos1052SinkBudgets.successor_valuation_balance hn 5
  by_contra! hNone
  have hZero : ∑ q ∈ n.primeFactors.erase 3, f q = 0 := by
    apply sum_eq_zero
    intro q hq
    obtain ⟨hq₃,hqQ⟩ := mem_erase.mp hq
    apply Nat.factorization_eq_zero_of_not_dvd
    by_cases hq₅ : q=5
    · subst q
      rw [Nat.add_comm]
      have hPow : 5 ∣ 5^n.factorization 5 := dvd_pow_self _ (by omega)
      exact fun h => Nat.prime_five.not_dvd_one ((Nat.dvd_add_right hPow).mp h)
    · exact hNone q hqQ hq₃ hq₅
  have hSplit := sum_erase_add n.primeFactors f hThree
  rw [hZero,hAtThree,zero_add,hAll] at hSplit
  omega

theorem five_needs_second_odd_source {u n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : Odd u) (hE : n.factorization 3 = 2*u) (hFive : 2 ≤ n.factorization 5)
    (hAvoid : ¬5 ∣ u) (hBinary : padicValNat 2 n % 4 ≠ 2) :
    ∃ q ∈ n.primeFactors.erase 2, q≠3 ∧ q≠5 ∧ 5 ∣ 1+q^n.factorization q := by
  obtain ⟨q,hq,hq₃,hq₅,hDiv⟩ := five_needs_second_source hn hu hE hFive hAvoid
  have hq₂ : q≠2 := by
    rintro rfl
    apply hBinary
    apply (binary_five_source_iff _).mp
    simpa only [Nat.factorization_def _ Nat.prime_two, Nat.add_comm 1] using hDiv
  exact ⟨q,mem_erase.mpr ⟨hq₂,hq⟩,hq₃,hq₅,hDiv⟩

#print axioms unitary_forced_support
#print axioms unitary_binary_budget_of_exponent
#print axioms five_needs_second_odd_source

end Erdos1052ThreeExponentTowers
