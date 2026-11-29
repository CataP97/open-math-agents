import FreshWitness

/-! Realize a prescribed set of rich lines through pairs of anchors. -/

namespace Erdos101RichGraphs

open Finset EuclideanGeometry
open private line_of_pair from FreshWitness

/-- Fill each prescribed line with two new points. Each new point
belongs to exactly one prescribed line. Every other line has at most
two points in the final set. -/
theorem realize_lines (A : Finset Point) (E : Finset PlaneLine)
    (hBase : ∀ L, ProperLine L → lineCount A L ≤ 2)
    (hTargets : ∀ L∈E, ProperLine L ∧ lineCount A L=2) :
    ∃ S : Finset Point, A ⊆ S ∧ S.card = A.card + 2*E.card ∧
      (∀ L∈E, lineCount S L=4) ∧
      (∀ L, ProperLine L → L∉E → lineCount S L ≤ 2) ∧
      (∀ x∈S, x∉A → ∃! L : PlaneLine, L∈E ∧ x∈L) := by
  classical
  revert hTargets
  induction E using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨A,Subset.rfl,by simp,by simp,fun L hL _ => hBase L hL,fun _ hx h => (h hx).elim⟩
  | insert L E hLE ih =>
    intro hTargets
    have hOld (K : PlaneLine) (hK : K∈E) := hTargets K (mem_insert_of_mem hK)
    obtain ⟨S,hAS,hCard,hRich,hOther,hUnique⟩ := ih hOld
    obtain ⟨hL,hAL⟩ := hTargets L (mem_insert_self L E)
    have hSL : lineCount S L=2 :=
      le_antisymm (hOther L hL hLE) (hAL ▸ lineCount_mono hAS L)
    have hPoints : linePoints A L = linePoints S L := by
      apply eq_of_subset_of_card_le (linePoints_mono hAS L)
      change lineCount S L ≤ lineCount A L
      rw [hSL,hAL]
    obtain ⟨x,hxS,hxL,hx⟩ := fresh_witness S hL
    obtain ⟨y,hyS,hyL,hy⟩ := fresh_witness (insert x S) hL
    let R := insert y (insert x S)
    have hSR : S ⊆ R := (subset_insert x S).trans (subset_insert y (insert x S))
    have hAvoid (K : PlaneLine) (hK : ProperLine K) (hne : K≠L) (hC : 2 ≤ lineCount S K) :
        x∉K ∧ y∉K :=
      ⟨hx K hK hne hC,hy K hK hne (hC.trans (lineCount_mono (subset_insert x S) K))⟩
    have hAvoidOld (K : PlaneLine) (hK : K∈E) : x∉K ∧ y∉K :=
      hAvoid K (hOld K hK).1 (fun he => hLE (he ▸ hK)) (by rw [hRich K hK]; decide)
    have hFilled : lineCount R L=4 := by
      dsimp only [R]
      rw [lineCount_insert_hit hyS hyL,lineCount_insert_hit hxS hxL,hSL]
    have hKeep (K : PlaneLine) (hK : K∈E) : lineCount R K=4 := by
      have hA := hAvoidOld K hK
      dsimp only [R]
      rw [lineCount_insert_miss hA.2,lineCount_insert_miss hA.1,hRich K hK]
    have hR : R.card=A.card+2*(insert L E).card := by
      dsimp only [R]
      rw [card_insert_of_notMem hyS,card_insert_of_notMem hxS,card_insert_of_notMem hLE,hCard]
      omega
    refine ⟨R,hAS.trans hSR,hR,?_,?_,?_⟩
    · intro K hK
      rcases mem_insert.mp hK with rfl | hK
      · exact hFilled
      · exact hKeep K hK
    · intro K hK hKE
      have hne : K≠L := fun he => hKE (mem_insert.mpr (Or.inl he))
      have hn : K∉E := fun h => hKE (mem_insert_of_mem h)
      have hxBound := other_line_count hxS hx hK hne
      have hyBound := other_line_count hyS hy hK hne
      exact hyBound.trans (max_le (le_refl _) (hxBound.trans (max_le (le_refl _) (hOther K hK hn))))
    · intro z hzR hzA
      have hNew (z : Point) (zL : z∈L) (zAvoid : ∀ K∈E, z∉K) :
          ∃! K : PlaneLine, K∈insert L E ∧ z∈K := by
        refine ⟨L,⟨mem_insert_self _ _,zL⟩,?_⟩
        rintro K ⟨hK,hzK⟩
        exact (mem_insert.mp hK).resolve_right (fun h => zAvoid K h hzK)
      rcases mem_insert.mp hzR with he | hzR
      · subst z
        exact hNew y hyL (fun K hK => (hAvoidOld K hK).2)
      rcases mem_insert.mp hzR with he | hzS
      · subst z
        exact hNew x hxL (fun K hK => (hAvoidOld K hK).1)
      · have hzL : z∉L := by
          intro h
          have hp := mem_linePoints.mpr ⟨hzS,h⟩
          rw [←hPoints] at hp
          exact hzA (mem_linePoints.mp hp).1
        obtain ⟨K,⟨hKE,hzK⟩,hK⟩ := hUnique z hzS hzA
        refine ⟨K,⟨mem_insert_of_mem hKE,hzK⟩,?_⟩
        rintro U ⟨hU,hzU⟩
        rcases mem_insert.mp hU with rfl | hUE
        · exact (hzL hzU).elim
        · exact hK U ⟨hUE,hzU⟩

theorem lineCount_eq_ncard (S : Finset Point) (L : PlaneLine) :
    lineCount S L = ((L : Set Point) ∩ (S : Set Point)).ncard := by
  change (linePoints S L).card = _
  rw [←Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [mem_linePoints,Set.mem_inter_iff,Finset.mem_coe,AffineSubspace.mem_coe]
  exact and_comm

/-- A uniform bound on proper-line counts implies the registered
noncollinearity predicate. -/
theorem nonCollinearFor_of_lineCount {S : Finset Point} {k : ℕ} (hk : 2 ≤ k)
    (hBound : ∀ L, ProperLine L → lineCount S L < k) :
    NonCollinearFor k (S : Set Point) := by
  intro Q hQS hQF hQCard hCol
  have hCard : hQF.toFinset.card=k := (Set.ncard_eq_toFinset_card Q hQF).symm.trans hQCard
  obtain ⟨p,hp,q,hq,hpq⟩ := one_lt_card.mp (by rw [hCard]; omega : 1<hQF.toFinset.card)
  have hpQ := hQF.mem_toFinset.mp hp
  have hqQ := hQF.mem_toFinset.mp hq
  let L := line[ℝ,p,q]
  have hSub : hQF.toFinset ⊆ linePoints S L := by
    intro x hx
    have hxQ := hQF.mem_toFinset.mp hx
    exact mem_linePoints.mpr ⟨hQS hxQ,hCol.mem_affineSpan_of_mem_of_ne hpQ hqQ hxQ hpq⟩
  have hLower : k ≤ lineCount S L := hCard ▸ card_le_card hSub
  exact (hBound L ⟨p,q,hpq,rfl⟩).not_ge hLower

/-- Identify the rich lines with Formal Conjectures' exact definition. -/
theorem exact_four_point_lines {S : Finset Point} {E : Finset PlaneLine}
    (hTargets : ∀ L∈E, ProperLine L)
    (hRich : ∀ L∈E, lineCount S L=4)
    (hOther : ∀ L, ProperLine L → L∉E → lineCount S L ≤ 2) :
    linesWithPointsFor 4 (S : Set Point) = (E : Set PlaneLine) := by
  classical
  ext L
  constructor
  · rintro ⟨⟨a,_,b,_,hab,he⟩,hFour⟩
    by_contra hLE
    have hBound := hOther L ⟨a,b,hab,he⟩ hLE
    rw [lineCount_eq_ncard,hFour] at hBound
    omega
  · intro hLE
    have hCount := hRich L hLE
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (by
      change 1 < lineCount S L
      rw [hCount]
      decide)
    have ha' := mem_linePoints.mp ha
    have hb' := mem_linePoints.mp hb
    exact ⟨⟨a,ha'.1,b,hb'.1,hab,line_of_pair (hTargets L hLE) ha'.2 hb'.2 hab⟩,
      (lineCount_eq_ncard S L).symm.trans hCount⟩

#print axioms realize_lines
#print axioms nonCollinearFor_of_lineCount
#print axioms exact_four_point_lines

end Erdos101RichGraphs
