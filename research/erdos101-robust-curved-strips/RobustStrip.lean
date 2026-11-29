import SubsetGeometry

/-! Count exactly-four lines after permitting arbitrary marks outside the strip. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101RobustStrip

open Finset Erdos101CurvedStrip
open Erdos101Parabolic (graphLine)

theorem retained_vertical_bound (C : Finset ℝ²) (V : Finset (AffineSubspace ℝ ℝ²))
    (forms : ∀ L∈V, ∃ x, L=verticalAt x) (rich : ∀ L∈V, 3≤(onAffine C L).card) :
    3*V.card ≤ C.card := by
  classical
  have separate : (V : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (onAffine C) := by
    intro L hL K hK different
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,rfl⟩ := forms L hL
    obtain ⟨y,rfl⟩ := forms K hK
    have hx := mem_verticalAt.mp (mem_onAffine.mp hp).2
    have hy := mem_verticalAt.mp (mem_onAffine.mp hq).2
    exact different (congrArg verticalAt (hx.symm.trans hy))
  have inside : V.biUnion (onAffine C) ⊆ C := by
    intro p hp
    obtain ⟨L,_,mark⟩ := mem_biUnion.mp hp
    exact (mem_onAffine.mp mark).1
  calc
    3*V.card = ∑ _L∈V, 3 := by simp [Nat.mul_comm]
    _ ≤ ∑ L∈V, (onAffine C L).card := sum_le_sum rich
    _ = (V.biUnion (onAffine C)).card := (Finset.card_biUnion separate).symm
    _ ≤ C.card := card_le_card inside

private theorem onAffine_sdiff (S C : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    onAffine (S\C) L = onAffine S L \ onAffine C L := by
  classical
  ext p
  simp only [mem_onAffine,mem_sdiff]
  tauto

theorem robust_curved_strip_bound {S C : Finset ℝ²} {I : Set ℝ} {f : ℝ → ℝ} {lower κ D : ℝ}
    (retained : C⊆S) (strip : FitsStrip C I f lower D)
    (shape : ConvexOn ℝ I (fun t => f t-κ*t^2)) (curvature : 0 < κ) (width : 0 ≤ D) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (∑ p∈C, (forwardNeighbors C (tripleRadius κ D) p).card)+C.card/3+(S\C).card.choose 2 := by
  classical
  let finite := finite_four_lines S
  let all := finite.toFinset
  let core (L : AffineSubspace ℝ ℝ²) := 3 ≤ (onAffine C L).card
  let G := all.filter core
  let E := all.filter (fun L => ¬core L)
  let vertical (L : AffineSubspace ℝ ℝ²) := ∃ x, L=verticalAt x
  let V := G.filter vertical
  let N := G.filter (fun L => ¬vertical L)
  have known {L : AffineSubspace ℝ ℝ²} (h : L∈all) :
      L∈linesWithPointsFor 4 (S : Set ℝ²) := finite.mem_toFinset.mp h
  have two_outside (L : AffineSubspace ℝ ℝ²) (h : L∈E) : 2≤(onAffine (S\C) L).card := by
    obtain ⟨ha,hcore⟩ := mem_filter.mp h
    change ¬ 3 ≤ (onAffine C L).card at hcore
    have marks : onAffine C L ⊆ onAffine S L := by
      intro p hp
      obtain ⟨hpC,hpL⟩ := mem_onAffine.mp hp
      exact mem_onAffine.mpr ⟨retained hpC,hpL⟩
    have four := exact_four (known ha)
    rw [onAffine_sdiff,card_sdiff_of_subset marks,four]
    exact (by omega : 2 ≤ 4-(onAffine C L).card)
  have exceptions := count_by_exceptional_pairs (S\C) E
    (fun _ h => known (mem_filter.mp h).1) two_outside
  have vert := retained_vertical_bound C V (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
  have nearby : ∀ L∈N, ∃ p q, p∈onAffine C L ∧ q∈onAffine C L ∧
      p 0 < q 0 ∧ q 0-p 0 ≤ tripleRadius κ D := by
    intro L hL
    obtain ⟨hG,notVert⟩ := mem_filter.mp hL
    obtain ⟨ha,rich⟩ := mem_filter.mp hG
    obtain ⟨p,_,q,_,different,eq⟩ := spanning_pair (known ha)
    have chart : vertical L ∨ ∃ c, L=graphLine c := by
      rw [eq]
      exact line_form different
    obtain ⟨c,hc⟩ := chart.resolve_left notVert
    rw [hc]
    change 3≤(onAffine C L).card at rich
    rw [hc] at rich
    exact graph_close_pair_of_three strip shape curvature width c rich
  have graphs := count_by_retained_pairs C (tripleRadius κ D) N
    (fun _ h => known (mem_filter.mp (mem_filter.mp h).1).1) nearby
  have first : G.card+E.card=all.card := card_filter_add_card_filter_not core
  have second : V.card+N.card=G.card := card_filter_add_card_filter_not vertical
  rw [Set.ncard_eq_toFinset_card _ finite]
  change all.card ≤ _
  omega

end Erdos101RobustStrip

#print axioms Erdos101RobustStrip.retained_vertical_bound
#print axioms Erdos101RobustStrip.robust_curved_strip_bound
