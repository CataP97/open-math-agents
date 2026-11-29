import ThreeGap
import PairBudget

/-! Count lines of the full configuration using pairs from either part. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101RobustStrip

open Finset Erdos101CurvedStrip

private theorem pair_determines {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (known : L∈linesWithPointsFor 4 (S : Set ℝ²)) (distinct : p≠q) (hp : p∈L) (hq : q∈L) :
    affineSpan ℝ {p,q}=L := by
  obtain ⟨u,_,v,_,_,eq⟩ := spanning_pair known
  rw [eq] at hp hq ⊢
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq distinct

theorem count_by_retained_pairs {S : Finset ℝ²} (C : Finset ℝ²) (W : ℝ)
    (F : Finset (AffineSubspace ℝ ℝ²))
    (known : ∀ L∈F, L∈linesWithPointsFor 4 (S : Set ℝ²))
    (cert : ∀ L∈F, ∃ p q, p∈onAffine C L ∧ q∈onAffine C L ∧
      p 0 < q 0 ∧ q 0-p 0 ≤ W) :
    F.card ≤ ∑ p∈C, (forwardNeighbors C W p).card := by
  classical
  let pairs := C.sigma (forwardNeighbors C W)
  let line (v : Σ _ : ℝ², ℝ²) := affineSpan ℝ ({v.1,v.2}:Set ℝ²)
  have cover : F ⊆ pairs.image line := by
    intro L hL
    obtain ⟨p,q,hp,hq,lt,near⟩ := cert L hL
    have pData := mem_onAffine.mp hp
    have qData := mem_onAffine.mp hq
    have mem : (⟨p,q⟩ : Σ _ : ℝ², ℝ²)∈pairs :=
      mem_sigma.mpr ⟨pData.1,mem_filter.mpr ⟨qData.1,lt,near⟩⟩
    refine mem_image.mpr ⟨⟨p,q⟩,mem,?_⟩
    exact pair_determines (known L hL) (fun eq => lt.ne (congrArg (fun z : ℝ² => z 0) eq))
      pData.2 qData.2
  calc
    F.card ≤ (pairs.image line).card := card_le_card cover
    _ ≤ pairs.card := card_image_le
    _ = _ := card_sigma _ _

/-- The exceptional-pair argument of @ashish1909 on a specified subfamily. -/
theorem count_by_exceptional_pairs {S : Finset ℝ²} (E : Finset ℝ²)
    (F : Finset (AffineSubspace ℝ ℝ²))
    (known : ∀ L∈F, L∈linesWithPointsFor 4 (S : Set ℝ²))
    (rich : ∀ L∈F, 2 ≤ (onAffine E L).card) :
    F.card ≤ E.card.choose 2 := by
  classical
  let pairs := E.powersetCard 2
  let line (A : Finset ℝ²) := affineSpan ℝ (A : Set ℝ²)
  have cover : F ⊆ pairs.image line := by
    intro L hL
    obtain ⟨p,hp,q,hq,different⟩ := one_lt_card.mp (rich L hL)
    have pData := mem_onAffine.mp hp
    have qData := mem_onAffine.mp hq
    have sub : ({p,q}:Finset ℝ²) ⊆ E := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact pData.1
      · exact qData.1
    have mem : ({p,q}:Finset ℝ²) ∈ pairs := mem_powersetCard.mpr ⟨sub,by simp [different]⟩
    refine mem_image.mpr ⟨{p,q},mem,?_⟩
    simpa only [line,Finset.coe_insert,Finset.coe_singleton] using
      pair_determines (known L hL) different pData.2 qData.2
  calc
    F.card ≤ (pairs.image line).card := card_le_card cover
    _ ≤ pairs.card := card_image_le
    _ = _ := card_powersetCard _ _

end Erdos101RobustStrip

#print axioms Erdos101RobustStrip.count_by_retained_pairs
#print axioms Erdos101RobustStrip.count_by_exceptional_pairs
