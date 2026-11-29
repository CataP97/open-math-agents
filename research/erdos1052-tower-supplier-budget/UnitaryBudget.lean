import TowerSupport

/-! A disjoint support bound for prime-power layers and odd suppliers. -/

namespace Erdos1052TowerSupport

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

private theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ q ∈ n.primeFactors, (q ^ n.factorization q + 1)) = 2 * n := by
  simpa only [Nat.add_comm 1] using
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2

/-- The entire binary seed divides n as soon as the binary component is present. -/
theorem binary_seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ap : 0 < n.factorization 2) :
    2 ^ n.factorization 2 + 1 ∣ n := by
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hd := Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q + 1) htwo
  rw [balance hn] at hd
  have even : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 ap.ne'
  have no : ¬ 2 ∣ 2 ^ n.factorization 2 + 1 := by intro h; omega
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr no).symm
  exact cop.dvd_mul_left.mp hd

/-- Each odd prime in the support uses a distinct copy of 2 in the unitary sum. -/
theorem odd_support_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  let oddPrimes := n.primeFactors.erase 2
  let F (q : ℕ) := q ^ n.factorization q + 1
  have hodd := Finset.prod_dvd_prod_of_dvd (s := oddPrimes) (fun _ => 2) F (by
    intro q h
    have e := Finset.mem_erase.mp h
    exact ((Nat.prime_of_mem_primeFactors e.2).odd_of_ne_two e.1).pow.add_one.two_dvd)
  rw [Finset.prod_const] at hodd
  have all : (∏ q ∈ oddPrimes, F q) ∣ 2 * n := by
    rw [← balance hn]
    exact Finset.prod_dvd_prod_of_subset oddPrimes n.primeFactors F (Finset.erase_subset 2 n.primeFactors)
  have ev := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp
    (hodd.trans all)
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, add_comm] at ev
  exact ev

/-- All available primitive layers, the shared prime, and every odd supplier use disjoint support. -/
theorem layer_supplier_budget {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ap : 0 < n.factorization 2) (prime : p.Prime) (p2 : p ≠ 2)
    (shared : p ∣ 2 ^ n.factorization 2 + 1) :
    let a := n.factorization 2
    let exception := if a = 3 ^ a.factorization p ∧ p = 3 then 1 else 0
    let S := (n.primeFactors.erase 2).filter (fun q => p ∣ q ^ n.factorization q + 1)
    a.factorization p - exception + S.card + 1 ≤ (n.primeFactors.erase 2).card := by
  classical
  dsimp only
  let a := n.factorization 2
  let F := 2 ^ a + 1
  let low := a.factorization p - (if a = 3 ^ a.factorization p ∧ p = 3 then 1 else 0)
  let T := F.primeFactors.filter (fun q => p ∣ q - 1)
  let U := n.primeFactors.erase 2
  let S := U.filter (fun q => p ∣ q ^ n.factorization q + 1)
  change low + S.card + 1 ≤ U.card
  have seed := binary_seed_dvd hn ap
  have count : low ≤ T.card := exponent_valuation_count ap prime p2
  have even : 2 ∣ 2 ^ a := dvd_pow_self 2 ap.ne'
  have no2 : ¬ 2 ∣ F := by dsimp [F]; intro h; omega
  have support {q : ℕ} (qp : q.Prime) (qd : q ∣ F) : q ∈ U := by
    have q2 : q ≠ 2 := by rintro rfl; exact no2 qd
    exact Finset.mem_erase.mpr ⟨q2, Nat.mem_primeFactors.mpr ⟨qp, qd.trans seed, hn.2.ne'⟩⟩
  have subT : T ⊆ U := fun q h =>
    support (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1)
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h).1)
  have disjoint : Disjoint T S := by
    apply Finset.disjoint_left.mpr
    intro q tq sq
    have qb := Finset.mem_filter.mp tq
    have pos := (Nat.prime_of_mem_primeFactors qb.1).pos
    exact not_supplier prime p2 pos qb.2 (Finset.mem_filter.mp sq).2
  have pU : p ∈ U := support prime shared
  have notT : p ∉ T := by
    intro pT
    have div : p ∣ p - 1 := (Finset.mem_filter.mp pT).2
    have p_le := Nat.le_of_dvd (show 0 < p - 1 by have := prime.two_le; omega) div
    exact (Nat.not_le_of_lt (Nat.sub_lt prime.pos (by decide))) p_le
  have notS : p ∉ S := by
    intro ps
    have hpN := Finset.mem_erase.mp pU
    have e := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpN.2)
    have div : p ∣ p ^ n.factorization p := dvd_pow_self p e.ne'
    have one := (Nat.dvd_add_iff_right div).mpr (Finset.mem_filter.mp ps).2
    exact prime.not_dvd_one one
  have notBoth : p ∉ T ∪ S := by simp [notT, notS]
  have sub : insert p (T ∪ S) ⊆ U := by
    rw [Finset.insert_subset_iff, Finset.union_subset_iff]
    exact ⟨pU, subT, Finset.filter_subset _ _⟩
  have cap := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem notBoth, Finset.card_union_of_disjoint disjoint] at cap
  omega

/-- The layer and supplier counts together cannot exceed the binary exponent. -/
theorem exponent_supplier_budget {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ap : 0 < n.factorization 2) (prime : p.Prime) (p2 : p ≠ 2)
    (shared : p ∣ 2 ^ n.factorization 2 + 1) :
    let a := n.factorization 2
    let exception := if a = 3 ^ a.factorization p ∧ p = 3 then 1 else 0
    let S := (n.primeFactors.erase 2).filter (fun q => p ∣ q ^ n.factorization q + 1)
    a.factorization p - exception + S.card ≤ a := by
  have first := layer_supplier_budget hn ap prime p2 shared
  have last := odd_support_le hn
  dsimp only at first ⊢
  omega

end Erdos1052TowerSupport

#print axioms Erdos1052TowerSupport.binary_seed_dvd
#print axioms Erdos1052TowerSupport.odd_support_le
#print axioms Erdos1052TowerSupport.layer_supplier_budget
#print axioms Erdos1052TowerSupport.exponent_supplier_budget
