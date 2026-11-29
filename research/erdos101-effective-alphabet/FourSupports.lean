import ParametrizedLines

/-! Choose four marks from each line and recover distinct lines from them. -/
namespace Erdos101FiniteAlphabet

open scoped Classical
open Finset Erdos101FourAlphabet
open private present_four from ParametrizedLines

theorem choose_four_supports {d : ℕ} (S : Finset (Fin d → ℝ)) (T : Finset (Set (Fin d → ℝ)))
    (lines : ∀ L ∈ T, ∃ a v : Fin d → ℝ, v ≠ 0 ∧ L = Set.range (pointAt a v))
    (rich : ∀ L ∈ T, 4 ≤ (S.filter (fun p => p ∈ L)).card) :
    ∃ Q : Finset (Finset (Fin d → ℝ)), Q.card = T.card ∧
      (∀ K ∈ Q, K ⊆ S) ∧ (∀ K ∈ Q, AffineFour K) := by
  classical
  have pick (L : T) : ∃ K : Finset (Fin d → ℝ), K ⊆ S.filter (fun p => p ∈ L.val) ∧ K.card = 4 :=
    Finset.exists_subset_card_eq (rich L.val L.property)
  choose mark sub four using pick
  let Q := T.attach.image mark
  have distinct : Function.Injective mark := by
    intro L M same
    obtain ⟨a,v,_,hL⟩ := lines L.val L.property
    obtain ⟨b,w,_,hM⟩ := lines M.val M.property
    have enough : 1 < (mark L).card := by rw [four]; decide
    obtain ⟨p,pm,q,qm,ne⟩ := Finset.one_lt_card.mp enough
    have pL := (Finset.mem_filter.mp (sub L pm)).2
    have qL := (Finset.mem_filter.mp (sub L qm)).2
    have pM := (Finset.mem_filter.mp (sub M (same ▸ pm))).2
    have qM := (Finset.mem_filter.mp (sub M (same ▸ qm))).2
    rw [hL] at pL qL
    rw [hM] at pM qM
    apply Subtype.ext
    exact hL.trans ((range_from_pair pL qL ne).trans
      ((range_from_pair pM qM ne).symm.trans hM.symm))
  refine ⟨Q,by rw [Finset.card_image_of_injective _ distinct,Finset.card_attach],?_,?_⟩
  · intro K hK
    obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hK
    exact (sub L).trans (Finset.filter_subset _ _)
  · intro K hK
    obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨a,v,vn,eq⟩ := lines L.val L.property
    apply present_four _ (four L) a v vn
    intro p pm
    exact eq ▸ (Finset.mem_filter.mp (sub L pm)).2

end Erdos101FiniteAlphabet

#print axioms Erdos101FiniteAlphabet.choose_four_supports
