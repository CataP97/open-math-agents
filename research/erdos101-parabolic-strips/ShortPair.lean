import LatticeCount

/-! Four occupied points give a shorter certificate than the two extremes. -/

namespace Erdos101Parabolic

open Finset

theorem four_point_short_pair {S : Finset (ℤ×ℤ)} {a : ℤ} {D : ℕ} {L : ℝ×ℝ}
    (strip : InStrip S a D) (rich : 4 ≤ (onLine S L).card) :
    ∃ p q, p∈onLine S L ∧ q∈onLine S L ∧ p.1 < q.1 ∧
      q.1-p.1 ≤ (Nat.sqrt (D/2):ℤ) := by
  classical
  let X := (onLine S L).image Prod.fst
  have large : 4 ≤ X.card := by
    dsimp [X]
    rwa [card_image_of_injOn (abscissa_inj S L)]
  let index (i : Fin 4) : Fin X.card := ⟨i.val,i.isLt.trans_le large⟩
  let abscissa (i : Fin 4) := X.orderEmbOfFin rfl (index i)
  have sample (i : Fin 4) : ∃ p, p∈onLine S L ∧ p.1=abscissa i :=
    mem_image.mp (X.orderEmbOfFin_mem rfl (index i))
  choose p hp using sample
  have inc : StrictMono (fun i => (p i).1) := by
    intro i j hij
    change (p i).1 < (p j).1
    rw [(hp i).2,(hp j).2]
    exact (X.orderEmbOfFin rfl).strictMono (show index i < index j from hij)
  have h01 : (p 0).1 < (p 1).1 := inc (by decide)
  have h12 : (p 1).1 < (p 2).1 := inc (by decide)
  have h23 : (p 2).1 < (p 3).1 := inc (by decide)
  by_contra! absent
  let t := Nat.sqrt (D/2)+1
  have step (i j : Fin 4) (lt : (p i).1 < (p j).1) :
      (t:ℤ) ≤ (p j).1-(p i).1 := by
    have long := absent (p i) (p j) (hp i).1 (hp j).1 lt
    dsimp [t]
    omega
  have one := step 0 1 h01
  have two := step 1 2 h12
  have three := step 2 3 h23
  have endpointHeight (i : Fin 4) :=
    point_height_eq (mem_onLine.mp (hp i).1).2
  have low (i : Fin 4) : (a:ℝ) ≤ lineHeight L.1 L.2 ((p i).1:ℝ) := by
    rw [← endpointHeight i]
    exact_mod_cast (strip (p i) (mem_onLine.mp (hp i).1).1).1
  have upper : lineHeight L.1 L.2 ((p 1).1:ℝ) ≤ (a:ℝ)+(D:ℝ) := by
    rw [← endpointHeight 1]
    exact_mod_cast (strip (p 1) (mem_onLine.mp (hp 1).1).1).2
  have prod := secant_gap (by exact_mod_cast h01) (by exact_mod_cast h12.trans h23)
    (low 0) upper (low 3)
  have prodZ : ((p 1).1-(p 0).1)*((p 3).1-(p 1).1) ≤ (D:ℤ) := by
    exact_mod_cast (show ((p 1).1-(p 0).1:ℝ)*((p 3).1-(p 1).1:ℝ) ≤ (D:ℝ) by
      linarith only [prod])
  have squareZ : (t:ℤ)*(2*(t:ℤ)) ≤ (D:ℤ) :=
    (mul_le_mul one (by omega) (by positivity : (0:ℤ) ≤ 2*(t:ℤ)) (by omega)).trans prodZ
  have square : 2*(t*t) ≤ D := by
    have h : (t:ℤ)*(2*(t:ℤ)) = 2*((t:ℤ)*(t:ℤ)) := by ring
    rw [h] at squareZ
    exact_mod_cast squareZ
  have impossible : D/2 < t*t := Nat.lt_succ_sqrt _
  omega

theorem four_nonvertical_short_count {S : Finset (ℤ×ℤ)} {a : ℤ} {D M : ℕ}
    (strip : InStrip S a D) (maxColumn : ∀ x, (xFiber S x).card ≤ M)
    (F : Finset (ℝ×ℝ)) (rich : ∀ L∈F, 4 ≤ (onLine S L).card) :
    F.card ≤ S.card*Nat.sqrt (D/2)*M :=
  nonvertical_count_of_close_pair maxColumn F
    (fun L hL => four_point_short_pair strip (rich L hL))

end Erdos101Parabolic

#print axioms Erdos101Parabolic.four_point_short_pair
#print axioms Erdos101Parabolic.four_nonvertical_short_count
