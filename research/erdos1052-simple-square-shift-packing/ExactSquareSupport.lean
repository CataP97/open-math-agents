import RecipientCardinality
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! The precise union of square recipients counted by the registered H2. -/

namespace Erdos1052SquareShifts

open Finset

def simplePrimes (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S ∧ n.factorization q = 1)

def oddSquares (q : ℕ) : Finset ℕ :=
  (1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ 1 + q)

def recipients (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (simplePrimes n S).biUnion oddSquares

def squareDonors (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (simplePrimes n S).filter (fun q => (oddSquares q).Nonempty)

theorem exact_supply_sets (n : ℕ) (S : Finset ℕ) :
    SupplySets n (recipients n S) (squareDonors n S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, hq⟩ := mem_biUnion.mp hp
    have h := mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors h.1, h.2.1⟩
  · intro q hq
    have hs := mem_filter.mp (mem_filter.mp hq).1
    exact ⟨hs.1, hs.2.1, hs.2.2.2⟩
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := mem_biUnion.mp hp
    exact ⟨q, mem_filter.mpr ⟨hq, ⟨p, hpq⟩⟩,
      by simpa only [Nat.add_comm] using (mem_filter.mp hpq).2.2⟩
  · intro q hq
    obtain ⟨hs, p, hp⟩ := mem_filter.mp hq
    exact ⟨p, mem_biUnion.mpr ⟨q, hs, hp⟩,
      by simpa only [Nat.add_comm] using (mem_filter.mp hp).2.2⟩

theorem unitary_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : Balance n := by
  simpa only [Balance, shift, Nat.add_comm] using OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h

theorem exact_extra_divisor {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    {r : ℕ} (hr : r ∈ recipients n S) (hmin : ∀ p ∈ recipients n S, r ≤ p) :
    ∃ k : ℕ, r ≤ k ∧ Odd k ∧
      2 ^ n.factorization 2 * primeProduct (recipients n S) ^ 2 *
        primeProduct (squareDonors n S) * k ∣ n :=
  (exact_supply_sets n S).extra_odd_divisor h.2 (unitary_balance h) hr hmin

theorem exact_packing_bound {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    {r : ℕ} (hr : r ∈ recipients n S) (hmin : ∀ p ∈ recipients n S, r ≤ p) :
    2 ^ n.factorization 2 * primeProduct (recipients n S) ^ 2 *
      (2 * primeProduct (recipients n S) ^ 2 - 1) * r ≤ n :=
  (exact_supply_sets n S).packing_bound h.2 (unitary_balance h) hr hmin

theorem exact_cardinality_bound {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hP : (recipients n S).Nonempty) :
    2 ^ n.factorization 2 * smallestOddProduct (recipients n S).card ^ 2 *
      (2 * smallestOddProduct (recipients n S).card ^ 2 - 1) * 3 ≤ n :=
  cardinality_bound (exact_supply_sets n S) h.2 (unitary_balance h) hP

#print axioms Erdos1052SquareShifts.exact_supply_sets
#print axioms Erdos1052SquareShifts.unitary_balance
#print axioms Erdos1052SquareShifts.exact_extra_divisor
#print axioms Erdos1052SquareShifts.exact_packing_bound
#print axioms Erdos1052SquareShifts.exact_cardinality_bound

end Erdos1052SquareShifts
