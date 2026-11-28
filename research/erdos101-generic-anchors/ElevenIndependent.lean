import FiniteGeneratingSet
import ParabolaRecovery

/-! Any eleven anchors in the four-block configuration are independent. -/

namespace Erdos101ElevenAbscissae

open Finset
open scoped Finset

namespace FourIntersections

set_option maxHeartbeats 800000 in
/-- At most eleven selected anchors can contain at most two complete blocks.
Complete each partial block to three labels, then keep just enough line
coefficients to recover the full configuration from at most fourteen generators. -/
theorem locally_independent (P : FourIntersections)
    (hFree : AlgebraicIndependent ℚ P.freeParameters)
    (A : Finset (Fin 4 × Fin 4)) (hSmall : A.card ≤ 11) :
    AlgebraicIndependent ℚ (fun a : ↥A => P.label a.val.1 a.val.2) := by
  classical
  let complete := (univ : Finset (Fin 4)).filter fun g => ∀ i, (g,i) ∈ A
  have hComplete (g : Fin 4) : g ∈ complete ↔ ∀ i, (g,i) ∈ A := by simp [complete]
  have hProduct : complete.product (univ : Finset (Fin 4)) ⊆ A := by
    rintro ⟨g,i⟩ hi
    exact (hComplete g).mp (mem_product.mp hi).1 i
  have hAtMost : complete.card ≤ 2 := by
    have hCount := card_le_card hProduct
    change (complete ×ˢ (univ : Finset (Fin 4))).card ≤ A.card at hCount
    rw [Finset.card_product,card_univ,Fintype.card_fin] at hCount
    omega
  have missingExists (g : Fin 4) (hg : g ∉ complete) : ∃ i, (g,i) ∉ A := by
    by_contra! hs
    exact hg ((hComplete g).mpr hs)
  let missing (g : Fin 4) : Fin 4 :=
    if hg : g ∉ complete then (missingExists g hg).choose else 0
  have hMissing (g : Fin 4) (hg : g ∉ complete) : (g,missing g) ∉ A := by
    simpa only [missing,dif_pos hg] using (missingExists g hg).choose_spec
  let localLabels (g : Fin 4) : Finset (Fin 4) :=
    if g ∈ complete then univ else univ.erase (missing g)
  let selected := (univ : Finset (Fin 4)).biUnion fun g => (localLabels g).image (Prod.mk g)
  have hSelected (g i : Fin 4) : (g,i) ∈ selected ↔ i ∈ localLabels g := by
    constructor
    · intro hi
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp hi
      obtain ⟨j,hj,he⟩ := mem_image.mp hv
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact hj
    · intro hi
      exact mem_biUnion.mpr ⟨g,mem_univ _,mem_image.mpr ⟨i,hi,rfl⟩⟩
  have hSub : A ⊆ selected := by
    rintro ⟨g,i⟩ hi
    apply (hSelected g i).mpr
    by_cases hg : g ∈ complete
    · simp [localLabels,hg]
    · have hNe : i ≠ missing g := fun h => hMissing g hg (h ▸ hi)
      simp [localLabels,hg,hNe]
  have hLocalCard (g : Fin 4) :
      (localLabels g).card = 3 + (if g ∈ complete then 1 else 0) := by
    by_cases hg : g ∈ complete
    · simp [localLabels,hg]
    · simp [localLabels,hg,card_erase_of_mem]
  have hSelectedCard : selected.card ≤ 12+complete.card := calc
    _ ≤ ∑ g : Fin 4, ((localLabels g).image (Prod.mk g)).card := card_biUnion_le
    _ ≤ ∑ g : Fin 4, (localLabels g).card := sum_le_sum fun _ _ => card_image_le
    _ = ∑ g : Fin 4, (3 + (if g ∈ complete then 1 else 0)) := by simp only [hLocalCard]
    _ = _ := by simp [sum_add_distrib]
  let generators : ↥selected ⊕ Fin (2-complete.card) → ℝ :=
    Sum.elim (fun z => P.label z.val.1 z.val.2)
      (fun j => if j.val=0 then P.slope else P.intercept)
  let K := IntermediateField.adjoin ℚ (Set.range generators)
  have hGen (z : ↥selected ⊕ Fin (2-complete.card)) : generators z ∈ K :=
    IntermediateField.subset_adjoin ℚ _ ⟨z,rfl⟩
  have hKeep {g i : Fin 4} (hi : i ∈ localLabels g) : P.label g i ∈ K :=
    hGen (.inl ⟨(g,i),(hSelected g i).mpr hi⟩)
  have hWhole {g : Fin 4} (hg : g ∈ complete) (i : Fin 4) : P.label g i ∈ K :=
    hKeep (by simp [localLabels,hg])
  have hSlope (h : 0 < 2-complete.card) : P.slope ∈ K := by
    let z : Fin (2-complete.card) := ⟨0,h⟩
    simpa [generators,z] using hGen (.inr z)
  have hIntercept (h : 1 < 2-complete.card) : P.intercept ∈ K := by
    let z : Fin (2-complete.card) := ⟨1,h⟩
    simpa [generators,z] using hGen (.inr z)
  have hLine : P.slope ∈ K ∧ P.intercept ∈ K := by
    by_cases h0 : complete.card=0
    · exact ⟨hSlope (by omega),hIntercept (by omega)⟩
    by_cases h1 : complete.card=1
    · obtain ⟨g,hg⟩ := card_pos.mp (by omega : 0 < complete.card)
      obtain ⟨hx,hy⟩ := P.recover_intersection K g (hWhole hg)
      exact ⟨hSlope (by omega),P.recover_intercept K (hSlope (by omega)) hx hy⟩
    · obtain ⟨g,h,hg,hh,hne⟩ := one_lt_card_iff.mp (by omega : 1 < complete.card)
      obtain ⟨hx,hy⟩ := P.recover_intersection K g (hWhole hg)
      obtain ⟨hx',hy'⟩ := P.recover_intersection K h (hWhole hh)
      exact P.recover_line K hne hx hy hx' hy'
  have hAll (g i : Fin 4) : P.label g i ∈ K := by
    by_cases hg : g ∈ complete
    · exact hWhole hg i
    by_cases hi : i = missing g
    · apply P.recover_label K hLine.1 hLine.2 g i
      intro j hj
      exact hKeep (by simp [localLabels,hg,← hi,hj])
    · exact hKeep (by simp [localLabels,hg,hi])
  have hOriginal (v : Fin 2 ⊕ (Fin 4 × Fin 3)) : P.freeParameters v ∈ K := by
    rcases v with j | ⟨g,i⟩
    · by_cases hj : j=0
      · simpa [freeParameters,hj] using hLine.1
      · simpa [freeParameters,hj] using hLine.2
    · exact hAll g i.castSucc
  have hSize : Fintype.card (↥selected ⊕ Fin (2-complete.card)) ≤
      Fintype.card (Fin 2 ⊕ (Fin 4 × Fin 3)) := by
    simp only [Fintype.card_sum,Fintype.card_coe,Fintype.card_prod,Fintype.card_fin]
    omega
  have hIndependent := algebraicIndependent_of_recovery hFree generators hSize hOriginal
  let select (a : ↥A) : ↥selected ⊕ Fin (2-complete.card) :=
    Sum.inl ⟨a.val,hSub a.property⟩
  have hInjective : Function.Injective select := by
    intro a b h
    apply Subtype.ext
    exact congrArg (Sum.elim (fun x : ↥selected => x.val) (fun _ => (0,0))) h
  exact hIndependent.comp select hInjective

#print axioms locally_independent

end FourIntersections

end Erdos101ElevenAbscissae
