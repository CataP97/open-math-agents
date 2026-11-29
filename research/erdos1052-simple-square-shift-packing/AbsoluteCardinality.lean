import ExactSquareSupport

/-! A numerical bound on the count requiring only the number n. -/

namespace Erdos1052SquareShifts

open Finset

theorem count_and_donor_budget {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (recipients n S).card + (squareDonors n S).card ≤ n.factorization 2 + 1 := by
  let P := recipients n S
  let D := squareDonors n S
  have sets := exact_supply_sets n S
  have bal := unitary_balance h
  have hPD := sets.recipient_donor_disjoint h.2 bal
  have included : P ∪ D ⊆ n.primeFactors.filter (fun p => p ≠ 2) := by
    intro p hp
    rcases mem_union.mp hp with hP | hD
    · obtain ⟨prime, odd⟩ := sets.primeRecipient p hP
      have hp2 := sets.recipient_square_dvd bal hP
      have hd : p ∣ n := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hp2
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime, hd, h.2.ne'⟩, odd⟩
    · have hq := sets.simpleDonor p hD
      exact mem_filter.mpr ⟨hq.1, hq.2.1⟩
  have count := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le h
  rw [← Nat.factorization_def n Nat.prime_two] at count
  change P.card + D.card ≤ n.factorization 2 + 1
  rw [← card_union_of_disjoint hPD]
  exact (card_le_card included).trans count

/-- A certificate for any nonzero count of recipients in the registered step. -/
theorem absolute_cardinality_bound {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hP : (recipients n S).Nonempty) :
    let m := (recipients n S).card
    2 ^ m * smallestOddProduct m ^ 2 * (2 * smallestOddProduct m ^ 2 - 1) * 3 ≤ n := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨q, hq, _⟩ := (exact_supply_sets n S).receives p hp
  have hD : 1 ≤ (squareDonors n S).card := card_pos.mpr ⟨q, hq⟩
  have hb := count_and_donor_budget (S := S) h
  have ha : (recipients n S).card ≤ n.factorization 2 := by omega
  dsimp only
  have hPow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  refine le_trans ?_ (exact_cardinality_bound h ⟨p, hp⟩)
  gcongr

#print axioms Erdos1052SquareShifts.count_and_donor_budget
#print axioms Erdos1052SquareShifts.absolute_cardinality_bound

end Erdos1052SquareShifts
