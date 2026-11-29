import FiniteMargin
import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1

/-! A moving-cutoff density statement sufficient for the registered H2. -/

namespace Erdos396SmoothAP

open Finset
open scoped Classical

/-- The difficult input may restrict to primes above the moving cutoff.
The number of compatible sample points is assumed to exceed T/C on
arbitrarily large samples, with the same C for every eligible M. -/
theorem exact_H2_of_moving_gap
    (hLarge : ∀ k : ℕ, ∃ B C d : ℕ,
      2 ≤ B ∧ k < B ∧ 0 < C ∧ 2 ≤ d ∧
      4*C*(k+1) ≤ B ∧ 832*C*(k+1) ≤ cutoffWeight d ∧
      ∀ M : ℕ, k+1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
        ∀ L : ℕ, ∃ T ≥ L, T < C*(movingGood M (k+1) B d T).card) :
    OMA.R_Erdos396_erdos_396_R2_H2_R1.H2 := by
  intro k
  obtain ⟨B, C, d, hB, hkB, hC, hd, hCut, hExponent, hUniform⟩ := hLarge k
  refine ⟨B, hB, hkB, fun M hM hSmooth => ?_⟩
  let A := 4*C*(k+1)
  obtain ⟨T, hT, hMany⟩ := hUniform M hM hSmooth (max A (A^2*M))
  have hSmallA : A ≤ T := (le_max_left _ _).trans hT
  have hScale : A^2*M ≤ T := (le_max_right _ _).trans hT
  have hA2 : 2 ≤ A := calc
    _ ≤ 4 := by decide
    _ ≤ 4*C := Nat.le_mul_of_pos_right _ hC
    _ ≤ A := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hT2 := hA2.trans hSmallA
  have hMargin := finite_margin_of_moving_gap hM hSmooth (Nat.succ_pos _) hB
    (Nat.succ_le_of_lt hkB) hd hT2 hCut hExponent hScale hSmallA hMany
  refine ⟨T, fixedGood M (k+1) B T, filter_subset _ _, hMargin, ?_⟩
  intro t ht p hp hpB i hi hDvd
  exact (mem_filter.mp ht).2 p hp hpB i (Nat.lt_succ_of_le hi) hDvd

#print axioms exact_H2_of_moving_gap

end Erdos396SmoothAP
