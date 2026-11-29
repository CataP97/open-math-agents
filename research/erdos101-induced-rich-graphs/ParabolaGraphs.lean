import AnchorGraph
import PlaneLines

/-! Parabola anchors provide configurations for graphs of all finite sizes. -/

namespace Erdos101RichGraphs

noncomputable section

open Finset EuclideanGeometry
open Erdos101ElevenAbscissae (parabola parabola_injective collinear_parabola_card_le_two)
open private collinear_of_subset_line from AnchorGraph

def graphVertex : ℕ ↪ Point :=
  ⟨fun i => parabola (i:ℝ),parabola_injective.comp Nat.cast_injective⟩

def graphEdge : Finset ℕ ↪ Finset Point :=
  ⟨Finset.map graphVertex,Finset.map_injective graphVertex⟩

def parabolaAnchors (n : ℕ) : Finset Point := (range n).map graphVertex

private theorem parabola_anchors_cap (n : ℕ) (L : PlaneLine) (hL : ProperLine L) :
    lineCount (parabolaAnchors n) L ≤ 2 := by
  apply collinear_parabola_card_le_two
  · exact collinear_of_subset_line hL (fun _ h => (mem_linePoints.mp h).2)
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_map.mp (mem_linePoints.mp ha).1
    exact ⟨i,rfl⟩

/-- For any finite labelled graph there is a five-free configuration
with precisely its four-point edges on the designated vertices. -/
theorem realize_labelled_graph (n : ℕ) (G : Finset (Finset ℕ))
    (hG : G ⊆ (range n).powersetCard 2) :
    ∃ S : Finset Point, parabolaAnchors n ⊆ S ∧ NonCollinearFor 5 (S : Set Point) ∧
      S.card = n+2*G.card ∧ (linesWithPointsFor 4 (S : Set Point)).ncard=G.card ∧
      (∀ i<n, ∀ j<n, i≠j →
        (line[ℝ,graphVertex i,graphVertex j]∈linesWithPointsFor 4 (S : Set Point) ↔ {i,j}∈G)) ∧
      richTriangles S = graphTriangles (parabolaAnchors n) (G.map graphEdge) := by
  classical
  have hEdgeSub : G.map graphEdge ⊆ (parabolaAnchors n).powersetCard 2 := by
    intro e he
    obtain ⟨d,hd,rfl⟩ := mem_map.mp he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hG hd)
    refine mem_powersetCard.mpr ⟨map_subset_map.mpr hs,?_⟩
    change (d.map graphVertex).card=2
    rwa [card_map]
  obtain ⟨S,hA,hFive,hCount,hLines,hPairs,hTriangles⟩ :=
    realize_anchor_graph (parabolaAnchors n) (G.map graphEdge) (parabola_anchors_cap n) hEdgeSub
  refine ⟨S,hA,hFive,by simpa only [parabolaAnchors,card_map,card_range] using hCount,
    by simpa only [card_map] using hLines,?_,hTriangles⟩
  intro i hi j hj hne
  have hiA : graphVertex i∈parabolaAnchors n := mem_map.mpr ⟨i,mem_range.mpr hi,rfl⟩
  have hjA : graphVertex j∈parabolaAnchors n := mem_map.mpr ⟨j,mem_range.mpr hj,rfl⟩
  rw [hPairs _ hiA _ hjA (graphVertex.injective.ne hne)]
  have hPair : graphEdge {i,j} = {graphVertex i,graphVertex j} := by simp [graphEdge]
  rw [←hPair]
  simp

private theorem complete_point_count (n : ℕ) : n+2*n.choose 2=n^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hC : (n+1).choose 2=n+n.choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ' n 1
    change (n+1)+2*(n+1).choose 2=(n+1)^2
    calc
      _ = n+2*n.choose 2+2*n+1 := by rw [hC]; omega
      _ = (n+1)^2 := by rw [ih]; ring

/-- The complete graph provides arbitrarily large finite examples with
exactly n squared points and n choose three noncollinear rich triangles. -/
theorem realize_complete_graph (n : ℕ) :
    ∃ S : Finset Point, NonCollinearFor 5 (S : Set Point) ∧ S.card=n^2 ∧
      (linesWithPointsFor 4 (S : Set Point)).ncard=n.choose 2 ∧
      (richTriangles S).card=n.choose 3 := by
  classical
  let A := parabolaAnchors n
  have hA : A.card=n := by simp [A,parabolaAnchors]
  obtain ⟨S,_,hFive,hCount,hLines,_,hTriangles⟩ :=
    realize_anchor_graph A (A.powersetCard 2) (parabola_anchors_cap n) Subset.rfl
  have hGraph : graphTriangles A (A.powersetCard 2) = A.powersetCard 3 := by
    ext t
    constructor
    · intro ht
      exact (mem_filter.mp ht).1
    · intro ht
      refine mem_filter.mpr ⟨ht,?_⟩
      have hSub := (mem_powersetCard.mp ht).1
      intro a ha b hb hab
      refine mem_powersetCard.mpr ⟨?_,card_pair_eq_two_iff.mpr hab⟩
      simpa only [insert_subset_iff,singleton_subset_iff] using And.intro (hSub ha) (hSub hb)
  rw [card_powersetCard,hA,complete_point_count] at hCount
  rw [card_powersetCard,hA] at hLines
  exact ⟨S,hFive,hCount,hLines,by rw [hTriangles,hGraph,card_powersetCard,hA]⟩

#print axioms parabola_anchors_cap
#print axioms realize_labelled_graph
#print axioms realize_complete_graph

end

end Erdos101RichGraphs
