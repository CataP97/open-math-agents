import ReservedSuccessors

/-! Reserve part of the valuation of an odd prime before counting its other suppliers. -/
namespace Erdos1052ValuationReservation

open Finset Erdos1052WindowSupport

theorem supplier_budget {n q d : ℕ} {reserved extra : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (prime : q.Prime) (odd : Odd q)
    (left : reserved⊆n.primeFactors) (right : extra⊆n.primeFactors)
    (separate : Disjoint reserved extra)
    (already : q^d∣∏ p∈reserved, component n p)
    (supply : ∀ p∈extra, q∣component n p) :
    d+extra.card≤n.factorization q := by
  have additional : q^extra.card∣∏ p∈extra, component n p := by
    simpa only [Finset.prod_const] using
      (Finset.prod_dvd_prod_of_dvd (s := extra) (fun _ => q) (component n) supply)
  have combined := two_batches_divide perfect left right separate already additional
    ((odd.pow).mul (odd.pow))
  rw [← pow_add] at combined
  exact (prime.pow_dvd_iff_le_factorization perfect.2.ne').mp combined

theorem odd_exponent_budget {n q d : ℕ} {reserved extra : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (prime : q.Prime) (odd : Odd q)
    (left : reserved⊆n.primeFactors) (right : extra⊆n.primeFactors)
    (separate : Disjoint reserved extra)
    (already : q^d∣∏ p∈reserved, component n p)
    (extraOdd : ∀ p∈extra, q∣p+1 ∧ Odd (n.factorization p)) :
    d+extra.card≤n.factorization q := by
  apply supplier_budget perfect prime odd left right separate already
  intro p hp
  obtain ⟨antipodal, power⟩ := extraOdd p hp
  have raised := power.nat_add_dvd_pow_add_pow p 1
  simpa only [one_pow, component, add_comm] using antipodal.trans raised

theorem even_after_reservation {n q p m a : ℕ} {reserved : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (prime : q.Prime) (odd : Odd q)
    (left : reserved⊆n.primeFactors) (right : p∈n.primeFactors)
    (outside : p∉reserved)
    (full : q^(n.factorization q)∣∏ s∈reserved, component n s)
    (exponent : n.factorization p=m*a) (antipodal : q∣p^m+1) : Even a := by
  apply Nat.not_odd_iff_even.mp
  intro power
  have extra : q∣component n p := by
    have raised := power.nat_add_dvd_pow_add_pow (p^m) 1
    simpa only [one_pow, ← pow_mul, component, exponent, add_comm] using
      antipodal.trans raised
  have cap := supplier_budget (extra := {p}) perfect prime odd left
    (Finset.singleton_subset_iff.mpr right) (Finset.disjoint_singleton_right.mpr outside)
    full (by simpa using extra)
  simp only [card_singleton] at cap
  omega

private theorem simple_reservation_even {n p q s m a : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (present : p∈n.primeFactors)
    (prime : q.Prime) (odd : Odd q) (sourcePrime : s.Prime)
    (one : n.factorization q=1) (sourceOne : n.factorization s=1) (other : p≠s)
    (supply : q∣s+1) (exponent : n.factorization p=m*a) (antipodal : q∣p^m+1) :
    Even a := by
  have member : s∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨sourcePrime, Nat.dvd_of_factorization_pos (by omega), perfect.2.ne'⟩
  apply even_after_reservation perfect prime odd (reserved := {s})
    (Finset.singleton_subset_iff.mpr member) present (by simpa using other) ?_ exponent antipodal
  simpa only [Finset.prod_singleton, component, one, sourceOne, pow_one, add_comm] using supply

theorem thin_branch_parity {n p : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (present : p∈n.primeFactors)
    (three : n.factorization 3=1) (five : n.factorization 5=1) (nineteen : n.factorization 19=1)
    (residue : (p≠5 ∧ p%3=2) ∨ (p≠19 ∧ p%5=4)) : Even (n.factorization p) := by
  rcases residue with ⟨other, residue⟩ | ⟨other, residue⟩
  · exact simple_reservation_even (m := 1) perfect present Nat.prime_three (by decide)
      (by norm_num) three five other (by decide) (by simp) (by rw [pow_one]; omega)
  · exact simple_reservation_even (m := 1) perfect present (by norm_num) (by decide)
      (by norm_num) five nineteen other (by decide) (by simp) (by rw [pow_one]; omega)

theorem thin_branch_mod_five {n p : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (present : p∈n.primeFactors)
    (five : n.factorization 5=1) (nineteen : n.factorization 19=1)
    (residue : p%5=2 ∨ p%5=3) : n.factorization p%4≠2 := by
  intro forbidden
  have other : p≠19 := by omega
  have exponent : n.factorization p=2*(n.factorization p/2) := by omega
  have square : p^2%5=4 := by
    rw [Nat.pow_mod]
    rcases residue with h | h <;> rw [h]
  have even := simple_reservation_even perfect present (q := 5) (by norm_num)
    (by decide) (by norm_num) five nineteen other (by decide) exponent (by omega)
  obtain ⟨k, eq⟩ := even
  omega

theorem thin_branch_exponent_multiple_four {n p : ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (present : p∈n.primeFactors)
    (three : n.factorization 3=1) (five : n.factorization 5=1) (nineteen : n.factorization 19=1)
    (modThree : p%3=2) (modFive : p%5=2 ∨ p%5=3) : 4∣n.factorization p := by
  obtain ⟨k, even⟩ := thin_branch_parity perfect present three five nineteen
    (Or.inl ⟨by omega, modThree⟩)
  have notTwo := thin_branch_mod_five perfect present five nineteen modFive
  omega

end Erdos1052ValuationReservation

#print axioms Erdos1052ValuationReservation.supplier_budget
#print axioms Erdos1052ValuationReservation.odd_exponent_budget
#print axioms Erdos1052ValuationReservation.even_after_reservation
#print axioms Erdos1052ValuationReservation.thin_branch_parity
#print axioms Erdos1052ValuationReservation.thin_branch_mod_five
#print axioms Erdos1052ValuationReservation.thin_branch_exponent_multiple_four
