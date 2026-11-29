import RichGraph

/-! Count actual Euclidean lines using short pairs or vertical columns. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101CurvedStrip

open Finset

noncomputable def forwardNeighbors (S : Finset ℝ²) (W : ℝ) (p : ℝ²) : Finset ℝ² := by
  classical
  exact S.filter (fun q => p 0 < q 0 ∧ q 0-p 0 ≤ W)

theorem spanning_pair {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (known : L∈linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ p∈S, ∃ q∈S, p≠q ∧ L=affineSpan ℝ {p,q} := by
  obtain ⟨⟨p,hp,q,hq,neq,rfl⟩,_⟩ := known
  exact ⟨p,hp,q,hq,neq,rfl⟩

theorem exact_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (known : L∈linesWithPointsFor 4 (S : Set ℝ²)) : (onAffine S L).card = 4 := by
  rw [onAffine_ncard]
  exact (show _ ∧ ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 from known).2

theorem finite_four_lines (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  classical
  let line (pq : ℝ²×ℝ²) := affineSpan ℝ ({pq.1,pq.2}:Set ℝ²)
  refine ((S ×ˢ S).image line).finite_toSet.subset ?_
  intro L hL
  obtain ⟨p,hp,q,hq,_,eq⟩ := spanning_pair hL
  exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,eq.symm⟩

private theorem span_of_marks {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (known : L∈linesWithPointsFor 4 (S : Set ℝ²)) (diff : p≠q)
    (hp : p∈L) (hq : q∈L) : affineSpan ℝ {p,q}=L := by
  obtain ⟨u,_,v,_,_,eq⟩ := spanning_pair known
  rw [eq] at hp hq ⊢
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq diff

theorem count_by_forward_pairs (S : Finset ℝ²) (W : ℝ) (F : Finset (AffineSubspace ℝ ℝ²))
    (known : ∀ L∈F, L∈linesWithPointsFor 4 (S : Set ℝ²))
    (cert : ∀ L∈F, ∃ p q, p∈onAffine S L ∧ q∈onAffine S L ∧
      p 0 < q 0 ∧ q 0-p 0 ≤ W) :
    F.card ≤ ∑ p∈S, (forwardNeighbors S W p).card := by
  classical
  choose! p q selected using cert
  let pairs := S.sigma (forwardNeighbors S W)
  let label (L : AffineSubspace ℝ ℝ²) : Σ _ : ℝ², ℝ² := ⟨p L,q L⟩
  have hits : Set.MapsTo label (F : Set (AffineSubspace ℝ ℝ²)) (pairs : Set (Σ _ : ℝ², ℝ²)) := by
    intro L hL
    obtain ⟨hp,hq,lt,near⟩ := selected L hL
    exact mem_sigma.mpr ⟨(mem_onAffine.mp hp).1, mem_filter.mpr ⟨(mem_onAffine.mp hq).1,lt,near⟩⟩
  have inj : Set.InjOn label (F : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL K hK eq
    obtain ⟨hp,hq,lt,_⟩ := selected L hL
    obtain ⟨hp',hq',_,_⟩ := selected K hK
    have ep : p L=p K := congrArg Sigma.fst eq
    have eq' : q L=q K := congrArg (fun s : Σ _ : ℝ², ℝ² => s.2) eq
    rw [← ep] at hp'
    rw [← eq'] at hq'
    have different : p L ≠ q L := fun same => lt.ne (congrArg (fun r : ℝ² => r 0) same)
    exact (span_of_marks (known L hL) different (mem_onAffine.mp hp).2 (mem_onAffine.mp hq).2).symm.trans
      (span_of_marks (known K hK) different (mem_onAffine.mp hp').2 (mem_onAffine.mp hq').2)
  calc
    F.card ≤ pairs.card := card_le_card_of_injOn label hits inj
    _ = _ := card_sigma _ _

noncomputable def column (S : Finset ℝ²) (x : ℝ) : Finset ℝ² := by
  classical
  exact S.filter (fun p => p 0=x)

noncomputable def fourColumns (S : Finset ℝ²) : Finset ℝ := by
  classical
  exact (S.image (fun p : ℝ² => p 0)).filter (fun x => (column S x).card=4)

theorem count_vertical_lines (S : Finset ℝ²) (V : Finset (AffineSubspace ℝ ℝ²))
    (known : ∀ L∈V, L∈linesWithPointsFor 4 (S : Set ℝ²))
    (forms : ∀ L∈V, ∃ x, L=verticalAt x) :
    V.card ≤ (fourColumns S).card := by
  classical
  choose! x label using forms
  have inj : Set.InjOn x (V : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL K hK eq
    rw [label L hL,label K hK,eq]
  have hits : Set.MapsTo x (V : Set (AffineSubspace ℝ ℝ²)) (fourColumns S : Set ℝ) := by
    intro L hL
    have eq : onAffine S L = column S (x L) := by
      calc
        _ = onAffine S (verticalAt (x L)) := congrArg (onAffine S) (label L hL)
        _ = _ := by
          ext p
          simp only [mem_onAffine,mem_verticalAt,column,mem_filter]
    have size := exact_four (known L hL)
    rw [eq] at size
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (column S (x L)).card by omega)
    have data : p∈S ∧ p 0=x L := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨p,data.1,data.2⟩,size⟩
  exact card_le_card_of_injOn x hits inj

theorem four_columns_count (S : Finset ℝ²) : 4*(fourColumns S).card ≤ S.card := by
  classical
  calc
    _ = ∑ _u∈fourColumns S, 4 := by simp [Nat.mul_comm]
    _ ≤ ∑ u∈fourColumns S, (column S u).card :=
      sum_le_sum (fun _ hu => (mem_filter.mp hu).2.ge)
    _ ≤ ∑ u∈S.image (fun p : ℝ² => p 0), (column S u).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = S.card := (card_eq_sum_card_image (fun p : ℝ² => p 0) S).symm

end Erdos101CurvedStrip

#print axioms Erdos101CurvedStrip.finite_four_lines
#print axioms Erdos101CurvedStrip.count_by_forward_pairs
#print axioms Erdos101CurvedStrip.count_vertical_lines
#print axioms Erdos101CurvedStrip.four_columns_count
