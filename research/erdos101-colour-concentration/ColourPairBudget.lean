import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card

/-! Count ordered pairs that belong to at most one selected line. -/

namespace Erdos101ColourConcentration

open Finset

variable {α : Type*} [DecidableEq α]

def UniquePairLines (F : Finset (Finset α)) : Prop :=
  ∀ L∈F, ∀ M∈F, L≠M → (L∩M).card ≤ 1

theorem distinct_pair_line {F : Finset (Finset α)} (unique : UniquePairLines F)
    {L M : Finset α} (hL : L∈F) (hM : M∈F) {x y : α} (xy : x≠y)
    (xL : x∈L) (yL : y∈L) (xM : x∈M) (yM : y∈M) : L=M := by
  by_contra different
  have all : ({x,y}:Finset α) ⊆ L∩M := by
    intro z zpair
    rcases Finset.mem_insert.mp zpair with rfl | yz
    · exact Finset.mem_inter.mpr ⟨xL,xM⟩
    · have eq := Finset.mem_singleton.mp yz
      subst z
      exact Finset.mem_inter.mpr ⟨yL,yM⟩
  have lower := Finset.card_le_card all
  simp [xy] at lower
  exact (not_le_of_gt (show 1<2 by decide)) (lower.trans (unique L hL M hM different))

private theorem pair_card_sum {F : Finset (Finset α)} (unique : UniquePairLines F)
    (cells : Finset α → Finset (α×α)) (all : Finset (α×α))
    (sub : ∀ L∈F, cells L ⊆ all)
    (inc : ∀ L∈F, ∀ pair∈cells L, pair.1∈L ∧ pair.2∈L ∧ pair.1≠pair.2) :
    (∑ L∈F, (cells L).card) ≤ all.card := by
  have separated : (F:Set (Finset α)).PairwiseDisjoint cells := by
    intro L hL M hM ne
    apply Finset.disjoint_left.mpr
    intro pair left right
    obtain ⟨xL,yL,xy⟩ := inc L hL pair left
    obtain ⟨xM,yM,_⟩ := inc M hM pair right
    exact ne (distinct_pair_line unique hL hM xy xL yL xM yM)
  rw [← Finset.card_biUnion separated]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr sub)

theorem red_pair_budget {F : Finset (Finset α)} (unique : UniquePairLines F) (R : Finset α) :
    (∑ L∈F, (L∩R).offDiag.card) ≤ R.offDiag.card := by
  apply pair_card_sum unique (fun L => (L∩R).offDiag) R.offDiag
  · intro L _ pair belongs
    obtain ⟨x,y,h⟩ := Finset.mem_offDiag.mp belongs
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_inter.mp x).2, (Finset.mem_inter.mp y).2, h⟩
  · intro L _ pair belongs
    obtain ⟨x,y,h⟩ := Finset.mem_offDiag.mp belongs
    exact ⟨(Finset.mem_inter.mp x).1, (Finset.mem_inter.mp y).1, h⟩

theorem mixed_pair_budget {F : Finset (Finset α)} (unique : UniquePairLines F)
    (R B : Finset α) (separate : Disjoint R B) :
    (∑ L∈F, (L∩R).card*(L∩B).card) ≤ R.card*B.card := by
  simp only [← Finset.card_product]
  apply pair_card_sum unique (fun L => (L∩R) ×ˢ (L∩B)) (R ×ˢ B)
  · intro L _ pair belongs
    obtain ⟨x,y⟩ := Finset.mem_product.mp belongs
    exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp x).2, (Finset.mem_inter.mp y).2⟩
  · intro L _ pair belongs
    obtain ⟨x,y⟩ := Finset.mem_product.mp belongs
    obtain ⟨xL,xR⟩ := Finset.mem_inter.mp x
    obtain ⟨yL,yB⟩ := Finset.mem_inter.mp y
    exact ⟨xL,yL,fun eq => (Finset.disjoint_left.mp separate) xR (eq.symm ▸ yB)⟩

end Erdos101ColourConcentration

#print axioms Erdos101ColourConcentration.distinct_pair_line
#print axioms Erdos101ColourConcentration.red_pair_budget
#print axioms Erdos101ColourConcentration.mixed_pair_budget
