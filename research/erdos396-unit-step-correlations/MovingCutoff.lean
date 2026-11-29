import PatternDensity
import Erdos396CompatibilityDensity

/-! Positive upper density of centered patterns and the exact moving-cutoff step. -/

namespace Erdos396UnitStepCorrelations

open Finset
open scoped Classical

def positiveUpperDensity (counts : ℕ → Finset ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, ∃ N ≥ L, N < C*(counts N).card

private theorem transfer_count {a b : Finset ℕ} {C N : ℕ}
    (hMany : N < C*a.card) (hDiff : (2*C)*((a \ b) ∪ (b \ a)).card ≤ N) :
    N < (2*C)*b.card := by
  have hAdds : a.card ≤ ((a \ b) ∪ (b \ a)).card + b.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right
      (card_le_card (subset_union_left : a \ b ⊆ (a \ b) ∪ (b \ a))) _)
  have hMultiply := Nat.mul_le_mul_left (2*C) hAdds
  rw [Nat.mul_add] at hMultiply
  have hDouble := Nat.mul_lt_mul_of_pos_left hMany (show 0 < (2:ℕ) by decide)
  rw [← Nat.mul_assoc] at hDouble
  omega

private theorem transfer_density {a b : ℕ → Finset ℕ}
    (hFew : ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L,
      C*(((a N) \ (b N)) ∪ ((b N) \ (a N))).card ≤ N) :
    positiveUpperDensity a → positiveUpperDensity b := by
  rintro ⟨C, hC, hCounts⟩
  obtain ⟨L₀, hL₀⟩ := hFew (2*C)
  refine ⟨2*C, Nat.mul_pos (by decide) hC, fun L => ?_⟩
  obtain ⟨N, hN, hMany⟩ := hCounts (max L L₀)
  exact ⟨N, (le_max_left _ _).trans hN,
    transfer_count hMany (hL₀ N ((le_max_right _ _).trans hN))⟩

theorem positive_density_iff_centered {offsets : Finset ℕ} {w : ℕ}
    (hOffsets : offsets ⊆ range w) :
    positiveUpperDensity (fun N => patternEndpoints (range N) w offsets) ↔
      positiveUpperDensity (fun N => centeredEndpoints (range N) w offsets) := by
  have hComparison (C : ℕ) := disagreement_density_zero w C
  constructor
  · apply transfer_density
    intro C
    obtain ⟨L, hL⟩ := hComparison C
    exact ⟨L, fun N hN => hL N hN offsets (range N) hOffsets (Subset.refl _)⟩
  · apply transfer_density
    intro C
    obtain ⟨L, hL⟩ := hComparison C
    refine ⟨L, fun N hN => ?_⟩
    rw [Finset.union_comm]
    exact hL N hN offsets (range N) hOffsets (Subset.refl _)

theorem exact_moving_cutoff_iff_unit_step :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.H2 ↔
      ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, ∃ N ≥ L,
        N < C*((range N).filter (fun n => 18 ≤ n ∧
          ∀ i < 18, n-i ∣ (n-i).centralBinom)).card := by
  have hFull (N : ℕ) : patternEndpoints (range N) 18 (range 18) =
      Erdos396CompatibilityDensity.fullWitnesses N := by
    unfold patternEndpoints Erdos396CompatibilityDensity.fullWitnesses
    apply Finset.filter_congr
    intro n _
    rw [patternSuccess, patternProduct, Nat.descFactorial_eq_prod_range]
  have hCenters (N : ℕ) : centeredEndpoints (range N) 18 (range 18) =
      (range N).filter (fun n => 18 ≤ n ∧ ∀ i < 18,
        n-i ∣ (n-i).centralBinom) := by
    simp [centeredEndpoints, centeredSuccess, pointSuccess]
  have hCompare := positive_density_iff_centered (w := 18) (offsets := range 18) (Subset.refl _)
  unfold positiveUpperDensity at hCompare
  simp only [hFull, hCenters] at hCompare
  exact Erdos396CompatibilityDensity.moving_cutoff_equivalence.trans hCompare

#print axioms positive_density_iff_centered
#print axioms exact_moving_cutoff_iff_unit_step

end Erdos396UnitStepCorrelations
