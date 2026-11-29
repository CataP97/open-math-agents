import DyadicSieveBridge
import UnitaryTail

/-! The exact conditional interface for the fixed-form upper-bound sieve. -/

namespace Erdos1052ReciprocalTail

open Finset

theorem uniform_mixed_abundance_of_dyadic_sieve
    (count : ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      ((pairShell m j).card : ℝ) ≤ C*((2^j : ℕ):ℝ)/((j:ℝ)+1)^2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∏ p∈(mixedDonors n).filter (fun p => B ≤ p), (1+(1:ℝ)/p)) < Real.exp ε := by
  apply uniform_unitary_mixed_abundance_tail _ hε
  intro m hm
  obtain ⟨C,hC,hbound⟩ := count m hm
  exact summable_pair_weight_of_dyadic_cap hC hbound

#print axioms uniform_mixed_abundance_of_dyadic_sieve

end Erdos1052ReciprocalTail
