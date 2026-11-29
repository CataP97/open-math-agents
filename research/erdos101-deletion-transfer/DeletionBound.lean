import PairBudget
import Mathlib.Data.Finset.Card

/-! A point deletion affects at most one four-point line for each three other points. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101Deletion

open Finset Erdos101CurvedStrip
open private span_of_marks from PairBudget

noncomputable def richLines (S : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
  (finite_four_lines S).toFinset

@[simp] theorem rich_lines_mem {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L∈richLines S ↔ L∈linesWithPointsFor 4 (S : Set ℝ²) :=
  (finite_four_lines S).mem_toFinset

theorem rich_lines_card (S : Finset ℝ²) :
    (richLines S).card=(linesWithPointsFor 4 (S : Set ℝ²)).ncard :=
  (Set.ncard_eq_toFinset_card _ (finite_four_lines S)).symm

noncomputable def through (S : Finset ℝ²) (p : ℝ²) : Finset (AffineSubspace ℝ ℝ²) := by
  classical
  exact (richLines S).filter (fun L => p∈L)

private theorem through_mem {S : Finset ℝ²} {p : ℝ²} {L : AffineSubspace ℝ ℝ²} :
    L∈through S p ↔ L∈linesWithPointsFor 4 (S : Set ℝ²) ∧ p∈L := by
  classical
  exact mem_filter.trans (and_congr_left fun _ => rich_lines_mem)

theorem through_card {S : Finset ℝ²} {p : ℝ²} (inside : p∈S) :
    (through S p).card≤(S.card-1)/3 := by
  classical
  let other (L : AffineSubspace ℝ ℝ²) := (onAffine S L).erase p
  have count (L : AffineSubspace ℝ ℝ²) (h : L∈through S p) : (other L).card=3 := by
    obtain ⟨known,atL⟩ := through_mem.mp h
    rw [show other L=(onAffine S L).erase p from rfl,
      card_erase_of_mem (mem_onAffine.mpr ⟨inside,atL⟩),exact_four known]
  have disjoint : (through S p : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint other := by
    intro L hL K hK different
    apply disjoint_left.mpr
    intro q atL atK
    obtain ⟨knownL,pL⟩ := through_mem.mp hL
    obtain ⟨knownK,pK⟩ := through_mem.mp hK
    obtain ⟨neq,qL⟩ := mem_erase.mp atL
    have qK := (mem_erase.mp atK).2
    have left := span_of_marks knownL neq (mem_onAffine.mp qL).2 pL
    have right := span_of_marks knownK neq (mem_onAffine.mp qK).2 pK
    exact different (left.symm.trans right)
  have included : (through S p).biUnion other ⊆ S.erase p := by
    intro q h
    obtain ⟨L,_,on⟩ := mem_biUnion.mp h
    obtain ⟨neq,insideL⟩ := mem_erase.mp on
    exact mem_erase.mpr ⟨neq,(mem_onAffine.mp insideL).1⟩
  have cardinal := card_le_card included
  rw [card_biUnion disjoint,card_erase_of_mem inside] at cardinal
  rw [sum_congr rfl count, sum_const] at cardinal
  exact (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr (by simpa using cardinal)

private theorem retained_line {S C : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (subset : C⊆S) (known : L∈linesWithPointsFor 4 (S : Set ℝ²))
    (all : ∀ p∈S, p∈L → p∈C) : L∈linesWithPointsFor 4 (C : Set ℝ²) := by
  have same : onAffine C L=onAffine S L := by
    ext p
    simp only [mem_onAffine]
    exact ⟨fun h => ⟨subset h.1,h.2⟩,fun h => ⟨all p h.1 h.2,h.2⟩⟩
  have four : (onAffine C L).card=4 := by rw [same,exact_four known]
  obtain ⟨p,hp,q,hq,different,sameLine⟩ := spanning_pair known
  have atP : p∈L := sameLine ▸ left_mem_affineSpan_pair ℝ p q
  have atQ : q∈L := sameLine ▸ right_mem_affineSpan_pair ℝ p q
  exact ⟨⟨p,all p hp atP,q,all q hq atQ,different,sameLine.symm⟩,by rwa [onAffine_ncard] at four⟩

theorem deletion_bound {S C : Finset ℝ²} (subset : C⊆S) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 4 (C : Set ℝ²)).ncard+(S\C).card*((S.card-1)/3) := by
  classical
  let marked := (S\C).biUnion (through S)
  have included : richLines S ⊆ richLines C ∪ marked := by
    intro L member
    have known := rich_lines_mem.mp member
    by_cases lost : ∃ p∈S\C, p∈L
    · obtain ⟨p,lost,atL⟩ := lost
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,lost,through_mem.mpr ⟨known,atL⟩⟩)
    · have all (p : ℝ²) (hp : p∈S) (atL : p∈L) : p∈C := by
        by_contra miss
        exact lost ⟨p,mem_sdiff.mpr ⟨hp,miss⟩,atL⟩
      exact mem_union_left _ (rich_lines_mem.mpr (retained_line subset known all))
  have loss : marked.card≤(S\C).card*((S.card-1)/3) := by
    calc
      marked.card ≤ ∑ p∈S\C, (through S p).card := card_biUnion_le
      _ ≤ ∑ _∈S\C, (S.card-1)/3 :=
        sum_le_sum (fun _ h => through_card (mem_sdiff.mp h).1)
      _ = _ := by simp
  rw [←rich_lines_card S,←rich_lines_card C]
  exact (card_le_card included).trans ((card_union_le _ _).trans (Nat.add_le_add_left loss _))

end Erdos101Deletion

#print axioms Erdos101Deletion.rich_lines_card
#print axioms Erdos101Deletion.through_card
#print axioms Erdos101Deletion.deletion_bound
