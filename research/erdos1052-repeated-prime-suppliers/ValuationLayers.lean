import UnitaryLedger

/-! The unitary-perfect valuation as the sum of all supplier counts
above successive divisibility thresholds. -/

namespace Erdos1052RepeatedValuation

open Finset

theorem exponent_by_layers {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (prime : q.Prime) (odd : q ≠ 2) :
    n.factorization q =
      ∑ j ∈ Icc 1 (n.factorization q),
        (n.primeFactors.filter fun p => q^j ∣ p^n.factorization p+1).card := by
  let supply (p : ℕ) := p^n.factorization p+1
  let value (p : ℕ) := (supply p).factorization q
  let cap := n.factorization q
  have total : cap = ∑ p∈n.primeFactors, value p :=
    exponent_sum_of_balance hn.2.ne' prime odd (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  have bound (p : ℕ) (hp : p∈n.primeFactors) : value p ≤ cap := by
    rw [total]
    exact Finset.single_le_sum (f := value) (fun _ _ => Nat.zero_le _) hp
  have atLevel (p : ℕ) (hp : p∈n.primeFactors) :
      value p = ∑ j∈Icc 1 cap, if q^j ∣ supply p then 1 else 0 := by
    rw [← Finset.sum_filter]
    have filtered : ((Icc 1 cap).filter fun j => q^j ∣ supply p) = Icc 1 (value p) := by
      ext j
      have nz : supply p ≠ 0 := Nat.succ_ne_zero _
      simp only [Finset.mem_filter,Finset.mem_Icc,prime.pow_dvd_iff_le_factorization nz]
      change (1 ≤ j ∧ j ≤ cap) ∧ j ≤ value p ↔ 1 ≤ j ∧ j ≤ value p
      have := bound p hp
      omega
    rw [filtered]
    simp
  calc
    _ = ∑ p∈n.primeFactors, value p := total
    _ = ∑ p∈n.primeFactors, ∑ j∈Icc 1 cap, if q^j ∣ supply p then 1 else 0 :=
      Finset.sum_congr rfl atLevel
    _ = ∑ j∈Icc 1 cap, ∑ p∈n.primeFactors, if q^j ∣ supply p then 1 else 0 :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => by
      rw [Finset.card_eq_sum_ones,Finset.sum_filter]

end Erdos1052RepeatedValuation

#print axioms Erdos1052RepeatedValuation.exponent_by_layers
