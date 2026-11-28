import Erdos101AnchorCodes
import Mathlib.Tactic.FinCases

/-! A finite certificate for triples of secant-intersection witnesses on up to six labels. -/

namespace Erdos101GenericAnchors

open Finset

def sixMatchingLabels : Fin 45 → Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  ![(0,1,2,3), (0,2,1,3), (0,3,1,2), (0,1,2,4), (0,2,1,4),
    (0,4,1,2), (0,1,2,5), (0,2,1,5), (0,5,1,2), (0,1,3,4),
    (0,3,1,4), (0,4,1,3), (0,1,3,5), (0,3,1,5), (0,5,1,3),
    (0,1,4,5), (0,4,1,5), (0,5,1,4), (0,2,3,4), (0,3,2,4),
    (0,4,2,3), (0,2,3,5), (0,3,2,5), (0,5,2,3), (0,2,4,5),
    (0,4,2,5), (0,5,2,4), (0,3,4,5), (0,4,3,5), (0,5,3,4),
    (1,2,3,4), (1,3,2,4), (1,4,2,3), (1,2,3,5), (1,3,2,5),
    (1,5,2,3), (1,2,4,5), (1,4,2,5), (1,5,2,4), (1,3,4,5),
    (1,4,3,5), (1,5,3,4), (2,3,4,5), (2,4,3,5), (2,5,3,4)]

def sixMatching (i : Fin 45) : Witness (Fin 6) :=
  let (a,b,c,d) := sixMatchingLabels i
  .intersection a b c d

def sixAnchorSample (z : Fin 6 × Fin 2) : ℤ :=
  ![![0,0], ![1,0], ![0,1], ![-2,-1], ![1,-2], ![3,-3]] z.1 z.2

theorem six_matching_valid :
    ∀ r : Fin 45, let (a,b,c,d) := sixMatchingLabels r
      a ≠ b ∧ c ≠ d ∧ Disjoint ({a,b} : Finset (Fin 6)) {c,d} := by
  decide +kernel

def coversSix (a : Fin 6) : Prop :=
  ∀ b c d : Fin 6, a ≠ b → c ≠ d → Disjoint ({a,b} : Finset (Fin 6)) {c,d} →
    ∃ r : Fin 45, (sixMatching r).secants = {{a,b},{c,d}}

instance (a : Fin 6) : Decidable (coversSix a) := by
  unfold coversSix
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem six_matching_cover : ∀ a : Fin 6, coversSix a := by
  intro a
  fin_cases a <;> decide +kernel

def mutuallySupported (i j k : Fin 45) : Prop :=
  Disjoint (sixMatching i).secants (sixMatching j).secants ∧
  Disjoint (sixMatching i).secants (sixMatching k).secants ∧
  Disjoint (sixMatching j).secants (sixMatching k).secants ∧
  ∀ a : Fin 6,
    (a ∈ (sixMatching i).support → a ∈ (sixMatching j).support ∨ a ∈ (sixMatching k).support) ∧
    (a ∈ (sixMatching j).support → a ∈ (sixMatching i).support ∨ a ∈ (sixMatching k).support) ∧
    (a ∈ (sixMatching k).support → a ∈ (sixMatching i).support ∨ a ∈ (sixMatching j).support)

instance (i j k : Fin 45) : Decidable (mutuallySupported i j k) := by
  unfold mutuallySupported
  infer_instance

def sampleRow (i : Fin 45) : Prop :=
  ∀ j k : Fin 45, mutuallySupported i j k →
    determinant ((sixMatching i).eval sixAnchorSample)
      ((sixMatching j).eval sixAnchorSample) ((sixMatching k).eval sixAnchorSample) ≠ 0

instance (i : Fin 45) : Decidable (sampleRow i) := by
  unfold sampleRow
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem six_matching_sample : ∀ i : Fin 45, sampleRow i := by
  intro i
  fin_cases i <;> decide +kernel

#print axioms six_matching_cover
#print axioms six_matching_sample

end Erdos101GenericAnchors
