import PellPackets

/-! Distinct rich Pell lines use disjoint packets of four marks. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101PellLines

open Finset Erdos101CurvedStrip Erdos101IntegralEllipses
open Erdos101Parabolic (planePoint planeEmbedding)
open private span_of_marks from PairBudget

theorem pell_four_line_count {S : Finset IntPoint} {F : Finset (AffineSubspace ℝ ℝ²)}
    (legal : OnTwoLevels pellForm 1 4 S)
    (rich : ∀ L∈F, L∈linesWithPointsFor 4 (S.map planeEmbedding : Set ℝ²)) :
    4*F.card≤S.card := by
  classical
  let P := S.map planeEmbedding
  let center := planePoint (0,0)
  have excluded : center∉P := by
    intro inside
    obtain ⟨p, hp, eq⟩ := mem_map.mp inside
    have zero : p=(0,0) := planeEmbedding.injective eq
    subst p
    rcases legal (0,0) hp with h | h <;> norm_num [pellForm, Form.eval] at h
  have center_on {L : AffineSubspace ℝ ℝ²} (inF : L∈F) : center∈L := by
    obtain ⟨v, _, line⟩ := rich_line_has_pell_direction legal (rich L inF)
    rw [line, pellLine]
    apply subset_affineSpan ℝ _
    simp [center]
  have distinct : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (onAffine P) := by
    intro L inL K inK different
    apply disjoint_left.mpr
    intro p pL pK
    obtain ⟨inP, atL⟩ := mem_onAffine.mp pL
    have unequal : p≠center := fun equal => excluded (equal ▸ inP)
    have left := span_of_marks (rich L inL) unequal atL (center_on inL)
    have right := span_of_marks (rich K inK) unequal (mem_onAffine.mp pK).2 (center_on inK)
    exact different (left.symm.trans right)
  have contained : F.biUnion (onAffine P)⊆P := by
    intro p pair
    obtain ⟨_, _, mark⟩ := mem_biUnion.mp pair
    exact (mem_onAffine.mp mark).1
  have result := card_le_card contained
  have counts : ∀ L∈F, (onAffine P L).card=4 := fun L inside => exact_four (rich L inside)
  rw [card_biUnion distinct, sum_congr rfl counts, sum_const] at result
  simpa [P, Nat.mul_comm] using result

end Erdos101PellLines

#print axioms Erdos101PellLines.pell_four_line_count
