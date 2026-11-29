import ParabolicGeometry

/-! Select the extreme abscissae of a nonvertical line in a finite strip. -/

namespace Erdos101Parabolic

open Finset

noncomputable def onLine (S : Finset (ℤ×ℤ)) (L : ℝ×ℝ) : Finset (ℤ×ℤ) := by
  classical
  exact S.filter fun p => (p.2:ℝ)=L.1*(p.1:ℝ)+L.2

theorem mem_onLine {S : Finset (ℤ×ℤ)} {L : ℝ×ℝ} {p : ℤ×ℤ} :
    p∈onLine S L ↔ p∈S ∧ (p.2:ℝ)=L.1*(p.1:ℝ)+L.2 := by
  classical
  exact Finset.mem_filter

def InStrip (S : Finset (ℤ×ℤ)) (bottom : ℤ) (D : ℕ) : Prop :=
  ∀ p ∈ S, bottom ≤ pointHeight p ∧ pointHeight p ≤ bottom+(D:ℤ)

theorem abscissa_inj (S : Finset (ℤ×ℤ)) (L : ℝ×ℝ) :
    Set.InjOn Prod.fst (onLine S L : Set (ℤ×ℤ)) := by
  intro p hp q hq eq
  have hp' := (mem_onLine.mp hp).2
  have hq' := (mem_onLine.mp hq).2
  apply Prod.ext eq
  have he : (p.2:ℝ)=(q.2:ℝ) := by rw [hp',hq',eq]
  exact_mod_cast he

theorem line_span_pair {S : Finset (ℤ×ℤ)} {a : ℤ} {D : ℕ} (strip : InStrip S a D)
    {L : ℝ×ℝ} (rich : 3 ≤ (onLine S L).card) :
    ∃ p q, p∈onLine S L ∧ q∈onLine S L ∧ p.1 < q.1 ∧ q.1-p.1 ≤ (D:ℤ)+1 := by
  classical
  let X := (onLine S L).image Prod.fst
  have large : 3 ≤ X.card := by
    dsimp [X]
    rw [card_image_of_injOn (abscissa_inj S L)]
    exact rich
  have nonempty : X.Nonempty := card_pos.mp (by omega)
  let lo := X.min' nonempty
  let hi := X.max' nonempty
  have low : lo∈X := X.min'_mem nonempty
  have high : hi∈X := X.max'_mem nonempty
  have inner : ∃ x∈X, lo < x ∧ x < hi := by
    by_contra! no
    have small : X⊆({lo,hi}:Finset ℤ) := by
      intro x hx
      have left := X.min'_le x hx
      have right := X.le_max' x hx
      have gap := no x hx
      simp only [mem_insert, mem_singleton]
      omega
    have bound : ({lo,hi}:Finset ℤ).card ≤ 2 := by
      calc
        _ ≤ ({hi}:Finset ℤ).card+1 := card_insert_le _ _
        _ = _ := by simp
    have impossible := (card_le_card small).trans bound
    omega
  obtain ⟨x,hx,hlo,hhi⟩ := inner
  obtain ⟨p,hp,ep⟩ := mem_image.mp low
  obtain ⟨q,hq,eq⟩ := mem_image.mp high
  obtain ⟨r,hr,er⟩ := mem_image.mp hx
  have hp' := mem_onLine.mp hp
  have hq' := mem_onLine.mp hq
  have hr' := mem_onLine.mp hr
  refine ⟨p,q,hp,hq,by omega,?_⟩
  exact strip_span (q:=r) (by omega) (by omega) hp'.2 hr'.2 hq'.2
    (strip p hp'.1).1 (strip r hr'.1).2 (strip q hq'.1).1

theorem distinct_abscissae_determine_coefficients {L K : ℝ×ℝ} {p q : ℤ×ℤ}
    (different : p.1 < q.1)
    (leftL : (p.2:ℝ)=L.1*(p.1:ℝ)+L.2) (rightL : (q.2:ℝ)=L.1*(q.1:ℝ)+L.2)
    (leftK : (p.2:ℝ)=K.1*(p.1:ℝ)+K.2) (rightK : (q.2:ℝ)=K.1*(q.1:ℝ)+K.2) : L=K := by
  have positive : (p.1:ℝ) < (q.1:ℝ) := by exact_mod_cast different
  have prod : (L.1-K.1)*((q.1:ℝ)-(p.1:ℝ))=0 := by
    nlinarith only [leftL,rightL,leftK,rightK]
  have slope := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_pos.mpr positive).ne')
  exact Prod.ext slope (by rw [slope] at leftL; linarith only [leftL,leftK])

end Erdos101Parabolic

#print axioms Erdos101Parabolic.line_span_pair
#print axioms Erdos101Parabolic.distinct_abscissae_determine_coefficients
