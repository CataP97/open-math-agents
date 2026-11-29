import HalfOrder
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! The exact incoming valuation budget of an odd prime in the
unitary-perfect equation. -/

namespace Erdos1052RepeatedValuation

open Finset

def donors (n q : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => q ∣ p^n.factorization p+1)

noncomputable def baseValuation (q p : ℕ) : ℕ :=
  (p^halfOrder q p+1).factorization q

def exponentValuation (n q p : ℕ) : ℕ :=
  (n.factorization p).factorization q

lemma donor_not_divisible {n q p : ℕ} (prime : q.Prime) (hp : p∈donors n q) :
    ¬q ∣ p := by
  obtain ⟨mem,div⟩ := Finset.mem_filter.mp hp
  obtain ⟨pp,pn,nz⟩ := Nat.mem_primeFactors.mp mem
  have pos := pp.factorization_pos_of_dvd nz pn
  intro d
  have d' : q∣p^n.factorization p := d.trans (dvd_pow_self p pos.ne')
  exact prime.not_dvd_one ((Nat.dvd_add_iff_right d').mpr div)

theorem positive_base_valuation {n q p : ℕ} (prime : q.Prime) (odd : q ≠ 2)
    (hp : p∈donors n q) : 0 < baseValuation q p := by
  have supplier := (Finset.mem_filter.mp hp).2
  have root := base_of_supply prime odd (donor_not_divisible prime hp) supplier
  exact prime.factorization_pos_of_dvd (Nat.succ_ne_zero _) root.2

theorem exponent_sum_of_balance {n q : ℕ} (nz : n ≠ 0) (prime : q.Prime) (odd : q ≠ 2)
    (balance : (∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n) :
    n.factorization q = ∑ p ∈ n.primeFactors, (p^n.factorization p+1).factorization q := by
  have two : (2 : ℕ).factorization q=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))
  symm
  calc
    _ = ∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization q :=
      Finset.sum_congr rfl fun p _ => by rw [Nat.add_comm (p^n.factorization p) 1]
    _ = _ := by
      rw [← Nat.factorization_prod_apply (g := fun p => 1+p^n.factorization p) (fun p _ => by omega)]
      rw [balance,Nat.factorization_mul (by decide : 2≠0) nz,Finsupp.add_apply,two,zero_add]

/-- The full prime-support sum splits into a residue charge and an exponent
charge for each donor, including the power of two. -/
theorem exponent_budget_of_balance {n q : ℕ} (nz : n ≠ 0) (prime : q.Prime) (odd : q ≠ 2)
    (balance : (∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n) :
    n.factorization q =
      ∑ p ∈ donors n q, (baseValuation q p + exponentValuation n q p) := by
  calc
    _ = ∑ p ∈ n.primeFactors, (p^n.factorization p+1).factorization q := exponent_sum_of_balance nz prime odd balance
    _ = ∑ p ∈ donors n q, (p^n.factorization p+1).factorization q := by
      unfold donors
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : q∣p^n.factorization p+1
      · rw [if_pos h]
      · rw [if_neg h,Nat.factorization_eq_zero_of_not_dvd h]
    _ = _ := Finset.sum_congr rfl fun p hp =>
      supply_valuation prime odd (donor_not_divisible prime hp) (Finset.mem_filter.mp hp).2

theorem exponent_budget {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (prime : q.Prime) (odd : q ≠ 2) :
    n.factorization q =
      ∑ p ∈ donors n q, (baseValuation q p + exponentValuation n q p) :=
  exponent_budget_of_balance hn.2.ne' prime odd (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)

theorem each_donor_budget {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (prime : q.Prime)
    (odd : q ≠ 2) (hp : p∈donors n q) :
    baseValuation q p + exponentValuation n q p ≤ n.factorization q := by
  rw [exponent_budget hn prime odd]
  exact Finset.single_le_sum (f := fun r => baseValuation q r + exponentValuation n q r)
    (fun _ _ => Nat.zero_le _) hp

theorem donor_card_le_exponent {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (prime : q.Prime)
    (odd : q ≠ 2) : (donors n q).card ≤ n.factorization q := by
  rw [exponent_budget hn prime odd,Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p hp => by
    have := positive_base_valuation prime odd hp
    omega

theorem odd_source_exponent {n q p : ℕ} (prime : q.Prime) (r : q%4=3)
    (hp : p∈donors n q) : Odd (n.factorization p) := by
  simpa only [← Nat.not_even_iff_odd] using fun e =>
    (no_even_supply prime r (donor_not_divisible prime hp) e) (Finset.mem_filter.mp hp).2

end Erdos1052RepeatedValuation

#print axioms Erdos1052RepeatedValuation.exponent_budget_of_balance
#print axioms Erdos1052RepeatedValuation.exponent_budget
#print axioms Erdos1052RepeatedValuation.each_donor_budget
#print axioms Erdos1052RepeatedValuation.donor_card_le_exponent
#print axioms Erdos1052RepeatedValuation.odd_source_exponent
#print axioms Erdos1052RepeatedValuation.exponent_sum_of_balance
