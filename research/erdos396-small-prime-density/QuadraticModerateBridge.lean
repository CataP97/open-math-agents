import QuadraticModeratePrimeDensity

/-! The large-prime density condition that completes a reflected window. -/

namespace Erdos396QuadraticTails

open Finset Erdos396QuadraticPrimeDensity

noncomputable def passesAboveCutoff (f : ℕ → ℕ) (W N d : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter fun t => W ≤ f t ∧ ∀ p, p.Prime → N < p^d →
    ((f t).descFactorial W).factorization p ≤ (f t).centralBinom.factorization p

/-- An arbitrarily large sample with at least N/d reflected parameters
passing the remaining tests is enough to produce an 18-term witness. -/
theorem large_prime_density_suffices_for_reflected {d : ℕ} (hd : 44928 ≤ d)
    (hFreq : ∀ T : ℕ, ∃ N ≥ T, N ≤ d*(passesAboveCutoff reflectedEndpoint 18 N d).card) :
    ∃ t, 18 ≤ reflectedEndpoint t ∧
      (reflectedEndpoint t).descFactorial 18 ∣ (reflectedEndpoint t).centralBinom := by
  classical
  obtain ⟨T,hSmall⟩ := reflected_moderate_prime_density hd
  obtain ⟨N,hN,hFreqN⟩ := hFreq (max T 1)
  let G := passesAboveCutoff reflectedEndpoint 18 N d
  let B := moderateFailures reflectedEndpoint 18 N d
  have hB : (2*d)*B.card ≤ N := hSmall N ((le_max_left T 1).trans hN)
  have hPos : 0 < N := (le_max_right T 1).trans hN
  have hSize : B.card < G.card := by
    by_contra! h
    have hCount : N ≤ d*B.card := hFreqN.trans (Nat.mul_le_mul_left d h)
    rw [Nat.mul_assoc] at hB
    omega
  obtain ⟨t,ht,hNot⟩ := exists_mem_notMem_of_card_lt_card hSize
  obtain ⟨htRange,htW,htAbove⟩ := mem_filter.mp ht
  refine ⟨t,htW,?_⟩
  apply (Nat.factorization_le_iff_dvd (Nat.descFactorial_pos.mpr htW).ne'
    (Nat.centralBinom_ne_zero _)).mp
  rw [Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · by_cases hCut : p^d ≤ N
    · by_contra! hb
      exact hNot (mem_filter.mpr ⟨htRange,htW,p,hp,hCut,hb⟩)
    · exact htAbove p hp (lt_of_not_ge hCut)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

#print axioms large_prime_density_suffices_for_reflected

end Erdos396QuadraticTails
