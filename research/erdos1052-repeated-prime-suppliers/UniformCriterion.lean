import UnitaryLedger

/-! Boundedness of the repeated exponent, expressed as bounds on the
number and the two kinds of charges of its suppliers. -/

namespace Erdos1052RepeatedValuation

open Finset

def simplePrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)

def repeatedPrimes (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)

def repeatedCore (n : ℕ) : ℕ :=
  ∏ p ∈ repeatedPrimes n, p^n.factorization p

theorem dvd_repeated_core_iff {n q : ℕ} (prime : q.Prime) :
    q∣repeatedCore n ↔ q∈repeatedPrimes n := by
  have sub : repeatedPrimes n ⊆ n.primeFactors := Finset.filter_subset _ _
  have nz := OMA.R_Erdos1052_erdos_1052_R1.ppart_ne_zero sub
  have support_eq := OMA.R_Erdos1052_erdos_1052_R1.primeFactors_ppart sub
  rw [← support_eq,Nat.mem_primeFactors]
  exact ⟨fun h => ⟨prime,h,nz⟩,fun h => h.2.1⟩

/-- The exact uniformity criterion on the four-simple-prime branch. Bounds
on the three supplier quantities give the explicit exponent bound D*(B+C). -/
theorem split_uniformity {q : ℕ} (prime : q.Prime) (odd : q≠2) :
    (∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4≤(simplePrimes n).card →
      q∣repeatedCore n → n.factorization q≤E) ↔
    (∃ D B C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4≤(simplePrimes n).card →
      q∣repeatedCore n → (donors n q).card≤D ∧
        ∀ p∈donors n q, baseValuation q p≤B ∧ exponentValuation n q p≤C) := by
  constructor
  · rintro ⟨E,cap⟩
    refine ⟨E,E,E,fun n hn hSimple hCore => ⟨?_,?_⟩⟩
    · exact (donor_card_le_exponent hn prime odd).trans (cap n hn hSimple hCore)
    · intro p hp
      have h := (each_donor_budget hn prime odd hp).trans (cap n hn hSimple hCore)
      omega
  · rintro ⟨D,B,C,bounds⟩
    refine ⟨D*(B+C),?_⟩
    intro n hn hSimple hCore
    obtain ⟨size,charges⟩ := bounds n hn hSimple hCore
    calc
      n.factorization q = ∑ p∈donors n q, (baseValuation q p+exponentValuation n q p) :=
        exponent_budget hn prime odd
      _ ≤ ∑ _p∈donors n q, (B+C) := Finset.sum_le_sum fun p hp =>
        Nat.add_le_add (charges p hp).1 (charges p hp).2
      _ = (donors n q).card*(B+C) := by simp
      _ ≤ D*(B+C) := Nat.mul_le_mul_right _ size

/-- Simple constituents cannot contribute an exponent-lifting charge. -/
theorem lift_supported_on_repeated (n q : ℕ) :
    (∑ p∈donors n q, exponentValuation n q p) =
      ∑ p∈(donors n q).filter (fun p => n.factorization p≠1), exponentValuation n q p := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : n.factorization p=1
  · simp [exponentValuation,h]
  · simp [h]

end Erdos1052RepeatedValuation

#print axioms Erdos1052RepeatedValuation.dvd_repeated_core_iff
#print axioms Erdos1052RepeatedValuation.split_uniformity
#print axioms Erdos1052RepeatedValuation.lift_supported_on_repeated
