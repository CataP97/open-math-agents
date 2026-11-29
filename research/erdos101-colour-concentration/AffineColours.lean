import ColourThreshold
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! Apply the finite pair budgets to actual affine lines. -/

namespace Erdos101ColourConcentration

open Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def markedPoints (P : Finset V) (L : AffineSubspace ℝ V) : Finset V := by
  classical
  exact P.filter (fun p => p ∈ L)

theorem mem_markedPoints {P : Finset V} {L : AffineSubspace ℝ V} {p : V} :
    p∈markedPoints P L ↔ p∈P ∧ p∈L := by
  classical
  exact Finset.mem_filter

private theorem line_equal {L M : AffineSubspace ℝ V}
    (isL : ∃ a b : V, L=affineSpan ℝ ({a,b}:Set V))
    (isM : ∃ a b : V, M=affineSpan ℝ ({a,b}:Set V))
    {p q : V} (ne : p≠q) (pL : p∈L) (qL : q∈L) (pM : p∈M) (qM : q∈M) : L=M := by
  obtain ⟨a,b,rfl⟩ := isL
  obtain ⟨c,d,rfl⟩ := isM
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne pL qL ne).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne pM qM ne)

theorem four_marked_injective {F : Finset (AffineSubspace ℝ V)} {P : Finset V}
    (line : ∀ L∈F, ∃ a b : V, L=affineSpan ℝ ({a,b}:Set V))
    (large : ∀ L∈F, 1<(markedPoints P L).card) :
    Set.InjOn (markedPoints P) (F:Set (AffineSubspace ℝ V)) := by
  intro L hL M hM eq
  obtain ⟨p,pL,q,qL,ne⟩ := Finset.one_lt_card.mp (large L hL)
  exact line_equal (line L hL) (line M hM) ne
    (mem_markedPoints.mp pL).2 (mem_markedPoints.mp qL).2
    (mem_markedPoints.mp (eq ▸ pL)).2 (mem_markedPoints.mp (eq ▸ qL)).2

variable [DecidableEq V]

theorem affine_marked_pair_uniqueness {F : Finset (AffineSubspace ℝ V)} {P : Finset V}
    (line : ∀ L∈F, ∃ a b : V, L=affineSpan ℝ ({a,b}:Set V)) :
    UniquePairLines (F.image (markedPoints P)) := by
  intro X hX Y hY ne
  obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp hY
  apply Finset.card_le_one.mpr
  intro p hp q hq
  by_contra different
  obtain ⟨pL,pM⟩ := Finset.mem_inter.mp hp
  obtain ⟨qL,qM⟩ := Finset.mem_inter.mp hq
  have same := line_equal (line L hL) (line M hM) different
    (mem_markedPoints.mp pL).2 (mem_markedPoints.mp qL).2
    (mem_markedPoints.mp pM).2 (mem_markedPoints.mp qM).2
  exact ne (congrArg (markedPoints P) same)

theorem affine_concentration_threshold {F : Finset (AffineSubspace ℝ V)} {R B : Finset V}
    (line : ∀ L∈F, ∃ a b : V, L=affineSpan ℝ ({a,b}:Set V)) (separate : Disjoint R B)
    (four : ∀ L∈F, (markedPoints (R∪B) L).card=4)
    (n_pos : 0<R.card+B.card) {δ τ : ℝ}
    (rich : δ*((R.card:ℝ)+(B.card:ℝ))^2 ≤ (F.card:ℝ))
    (blue : ((F.filter (fun L => 3≤(markedPoints B L).card)).card:ℝ)
      ≤ τ*((R.card:ℝ)+(B.card:ℝ))^2) :
    max (Real.sqrt (2*(δ-τ))) ((5-Real.sqrt (25-288*(δ-τ)))/6)
      ≤ (R.card:ℝ)/((R.card:ℝ)+(B.card:ℝ)) := by
  classical
  let P := R∪B
  let image := F.image (markedPoints P)
  have injective : Set.InjOn (markedPoints P) (F:Set (AffineSubspace ℝ V)) :=
    four_marked_injective line (fun L hL => (four L hL).symm ▸ (by decide : 1<4))
  have marked_card : image.card=F.card := Finset.card_image_of_injOn injective
  have marked_four (G : Finset V) (hG : G∈image) : G.card=4 := by
    obtain ⟨L,hL,rfl⟩ := Finset.mem_image.mp hG
    exact four L hL
  have inside (G : Finset V) (hG : G∈image) : G⊆R∪B := by
    obtain ⟨L,_,rfl⟩ := Finset.mem_image.mp hG
    exact fun p hp => (mem_markedPoints.mp hp).1
  have blue_points (L : AffineSubspace ℝ V) : markedPoints P L ∩ B = markedPoints B L := by
    ext p
    simp only [Finset.mem_inter, mem_markedPoints, P, Finset.mem_union]
    constructor
    · intro h
      exact ⟨h.2,h.1.2⟩
    · intro h
      exact ⟨⟨Or.inr h.1,h.2⟩,h.1⟩
  have blue_chosen :
      blueRichLines image B =
        (F.filter (fun L => 3≤(markedPoints B L).card)).image (markedPoints P) := by
    dsimp [blueRichLines,image]
    rw [Finset.filter_image]
    simp only [blue_points]
  have blue_card :
      (blueRichLines image B).card = (F.filter (fun L => 3≤(markedPoints B L).card)).card := by
    rw [blue_chosen]
    exact Finset.card_image_of_injOn (injective.mono (Finset.filter_subset _ _))
  have rich_image : δ*((R.card:ℝ)+(B.card:ℝ))^2 ≤ (image.card:ℝ) := by
    rw [marked_card]
    exact rich
  have blue_image : ((blueRichLines image B).card:ℝ) ≤ τ*((R.card:ℝ)+(B.card:ℝ))^2 := by
    rw [blue_card]
    exact blue
  exact concentration_threshold (F:=image) (affine_marked_pair_uniqueness (P:=P) line)
    separate inside marked_four n_pos rich_image blue_image

end Erdos101ColourConcentration

#print axioms Erdos101ColourConcentration.mem_markedPoints
#print axioms Erdos101ColourConcentration.four_marked_injective
#print axioms Erdos101ColourConcentration.affine_marked_pair_uniqueness
#print axioms Erdos101ColourConcentration.affine_concentration_threshold
