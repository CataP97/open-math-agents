import MarkedFourLines
import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1

/-! Only the density range at most one fifteenth is needed in registered H2. -/

namespace Erdos101ColorPairs

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

def SmallDensity : Prop :=
  ∀ μ : ℝ, 0 < μ → μ ≤ (1/15 : ℝ) → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ (T : Finset (S × S × S)) (g : S × S → ℝˣ) (b : (S × S × S) → ℝˣ),
    ExplicitDisjoint T →
    (T : Set (S × S × S)).InjOn (fun e ↦ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
    (∀ e∈T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ c : ℝ² → Fin 3, ∀ e∈T, c e.1=0 ∧ c e.2.1=1 ∧ c e.2.2=2) →
    (∀ e∈T, (g (e.1,e.2.2) : ℝ)+(b e : ℝ)=1 ∧
      (e.2.2 : ℝ²)=(g (e.1,e.2.2) : ℝ) • (e.1 : ℝ²)+(b e : ℝ) • (e.2.1 : ℝ²)) →
    μ*(S.card : ℝ)^2 ≤ T.card →
    let E := T.image (fun e ↦ (e.1,e.2.2))
    let B := (E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)
    let d := fun p : (S × S) × (S × S) ↦ g p.1*g p.2/(g (p.1.1,p.2.2)*g (p.2.1,p.1.2))
    η*(B.card : ℝ)^2 ≤ (((B ×ˢ B).filter (fun p ↦ d p.1=d p.2)).card : ℝ)

theorem registered_from_small_density (small : SmallDensity) : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro μ hμ
  by_cases le : μ ≤ (1/15 : ℝ)
  · exact small μ hμ le
  · refine ⟨1, by norm_num, 1, ?_⟩
    intro S hS _noncollinear _melchior T g b _disjoint lineInj rich colored coeff dense
    have pos : S.Nonempty := card_pos.mp (by omega)
    exact False.elim (infeasible_above_one_fifteenth pos (lt_of_not_ge le) g b lineInj
      (fun e he => (rich e he).2.2.2) colored coeff dense)

end Erdos101ColorPairs

#print axioms Erdos101ColorPairs.registered_from_small_density
