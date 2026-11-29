import PairBudget

/-! A near-pair bound for the exact four-point lines in a strongly convex strip. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101CurvedStrip

open Finset
open Erdos101Parabolic (graphLine)

theorem curved_strip_four_line_count_local {S : Finset ℝ²} {I : Set ℝ} {f : ℝ → ℝ} {lower κ D : ℝ}
    (strip : FitsStrip S I f lower D) (shape : ConvexOn ℝ I (fun t => f t-κ*t^2))
    (curvature : 0 < κ) (width : 0 ≤ D) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (∑ p∈S, (forwardNeighbors S (radius κ D) p).card)+(fourColumns S).card := by
  classical
  let finite := finite_four_lines S
  let all := finite.toFinset
  let vertical (L : AffineSubspace ℝ ℝ²) := ∃ x, L=verticalAt x
  let V := all.filter vertical
  let G := all.filter (fun L => ¬ vertical L)
  have registered {L : AffineSubspace ℝ ℝ²} (h : L∈all) :
      L∈linesWithPointsFor 4 (S : Set ℝ²) := finite.mem_toFinset.mp h
  have verticalBound := count_vertical_lines S V
    (fun _ h => registered (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have close : ∀ L∈G, ∃ p q, p∈onAffine S L ∧ q∈onAffine S L ∧
      p 0 < q 0 ∧ q 0-p 0 ≤ radius κ D := by
    intro L hL
    obtain ⟨inAll,notVertical⟩ := mem_filter.mp hL
    have known := registered inAll
    obtain ⟨p,_,q,_,different,eq⟩ := spanning_pair known
    have chart : vertical L ∨ ∃ c, L=graphLine c := by
      rw [eq]
      exact line_form different
    obtain ⟨c,hc⟩ := chart.resolve_left notVertical
    rw [hc]
    have four := exact_four known
    rw [hc] at four
    exact graph_close_pair strip shape curvature width c four.ge
  have graphBound := count_by_forward_pairs S (radius κ D) G
    (fun _ h => registered (mem_filter.mp h).1) close
  have total : V.card+G.card=all.card := card_filter_add_card_filter_not vertical
  rw [Set.ncard_eq_toFinset_card _ finite]
  change all.card ≤ _
  omega

theorem curved_strip_four_line_count {S : Finset ℝ²} {I : Set ℝ} {f : ℝ → ℝ} {lower κ D : ℝ}
    (strip : FitsStrip S I f lower D) (shape : ConvexOn ℝ I (fun t => f t-κ*t^2))
    (curvature : 0 < κ) (width : 0 ≤ D) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (∑ p∈S, (forwardNeighbors S (radius κ D) p).card)+S.card/4 := by
  have vertical := four_columns_count S
  exact (curved_strip_four_line_count_local strip shape curvature width).trans
    (Nat.add_le_add_left (by omega) _)

theorem curved_strip_four_line_count_of_cap {S : Finset ℝ²} {I : Set ℝ} {f : ℝ → ℝ} {lower κ D : ℝ}
    (strip : FitsStrip S I f lower D) (shape : ConvexOn ℝ I (fun t => f t-κ*t^2))
    (curvature : 0 < κ) (width : 0 ≤ D) {M : ℕ}
    (nearCap : ∀ p∈S, (forwardNeighbors S (radius κ D) p).card ≤ M) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card*M+S.card/4 := by
  have sumBound : (∑ p∈S, (forwardNeighbors S (radius κ D) p).card) ≤ S.card*M := by
    calc
      _ ≤ ∑ _p∈S, M := sum_le_sum nearCap
      _ = _ := by simp [Nat.mul_comm]
  exact (curved_strip_four_line_count strip shape curvature width).trans
    (Nat.add_le_add_right sumBound _)

end Erdos101CurvedStrip

#print axioms Erdos101CurvedStrip.curved_strip_four_line_count_local
#print axioms Erdos101CurvedStrip.curved_strip_four_line_count
#print axioms Erdos101CurvedStrip.curved_strip_four_line_count_of_cap
