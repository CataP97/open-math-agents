import EffectiveEntropy
import GeometricTransfer

/-! Dimension-free four-rich-line counts with explicit constants. -/

namespace Erdos101FiniteAlphabet

open Finset Erdos101FourAlphabet
open scoped Classical

noncomputable def lineExponent (B : ℕ) : ℝ := tupleExponent (entropyCoefficient B)

noncomputable def lineConstant (B : ℕ) : ℝ := tupleConstant B (entropyCoefficient B)

theorem effective_bounded_alphabet_affine_lines (B : ℕ) :
    1 < lineExponent B ∧ lineExponent B < 2 ∧ 0 < lineConstant B ∧
      ∀ (d : ℕ) (S : Finset (Fin d → ℝ)) (T : Finset (Set (Fin d → ℝ))),
        (∀ j, (S.image (fun p => p j)).card ≤ B) →
        (∀ L ∈ T, ∃ a v : Fin d → ℝ, v ≠ 0 ∧ L = Set.range (pointAt a v)) →
        (∀ L ∈ T, 4 ≤ (S.filter (fun p => p ∈ L)).card) →
        (T.card : ℝ) ≤ lineConstant B * (S.card : ℝ) ^ lineExponent B := by
  obtain ⟨low, high⟩ := entropyCoefficient_bounds B
  obtain ⟨lg, sm, pos, bound⟩ := oriented_tuples_power_from_form B low high (effective_alphabet_form B)
  exact ⟨lg, sm, pos, affine_lines_from_tuple_count bound⟩

#print axioms Erdos101FiniteAlphabet.effective_bounded_alphabet_affine_lines

end Erdos101FiniteAlphabet
