import Mathlib

/-! Ordered distinct balanced pairs are the collision energy of their intersection labels. -/

namespace Erdos101ProjectiveRectangles

open Finset

noncomputable def equalLabelPairs {ι α : Type*} [DecidableEq α] (J : Finset ι) (label : ι → α) :
    Finset (ι × ι) := by
  classical
  exact J.offDiag.filter (fun p => label p.1=label p.2)

theorem collision_energy {ι α : Type*} (J : Finset ι) (label : ι → α)
    [DecidableEq α] :
    (equalLabelPairs J label).card =
      ∑ a∈J.image label, (((J.filter (fun i => label i=a)).card)^2 -
        (J.filter (fun i => label i=a)).card) := by
  classical
  let E := equalLabelPairs J label
  have hm : (E : Set (ι×ι)).MapsTo (fun p => label p.1) (J.image label) := by
    intro p hp
    exact mem_image_of_mem label (mem_offDiag.mp (mem_filter.mp hp).1).1
  change E.card = _
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro a _
  let F := J.filter (fun i => label i=a)
  have hf : E.filter (fun p => label p.1=a) = F.offDiag := by
    ext p
    constructor
    · intro hp
      obtain ⟨hE,h1⟩ := mem_filter.mp hp
      obtain ⟨hO,h2⟩ := mem_filter.mp hE
      obtain ⟨hJ1,hJ2,hne⟩ := mem_offDiag.mp hO
      exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨hJ1,h1⟩,
        mem_filter.mpr ⟨hJ2,h2.symm.trans h1⟩,hne⟩
    · intro hp
      obtain ⟨hF1,hF2,hne⟩ := mem_offDiag.mp hp
      obtain ⟨hJ1,h1⟩ := mem_filter.mp hF1
      obtain ⟨hJ2,h2⟩ := mem_filter.mp hF2
      have ho : p∈J.offDiag := mem_offDiag.mpr ⟨hJ1,hJ2,hne⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ho,h1.trans h2.symm⟩,h1⟩
  rw [hf, offDiag_card, pow_two]

theorem collision_bound_by_max_fiber {ι α : Type*} [DecidableEq α]
    (J : Finset ι) (label : ι → α) {K : ℕ}
    (hK : ∀ a∈J.image label, (J.filter (fun i => label i=a)).card ≤ K) :
    (equalLabelPairs J label).card ≤ (K-1)*J.card := by
  classical
  rw [collision_energy]
  calc
    _ ≤ ∑ a∈J.image label, (K-1)*(J.filter (fun i => label i=a)).card := by
      apply sum_le_sum
      intro a ha
      let c := (J.filter (fun i => label i=a)).card
      change c^2-c ≤ (K-1)*c
      have h : c^2-c = (c-1)*c := by rw [Nat.sub_mul, pow_two, one_mul]
      rw [h]
      exact Nat.mul_le_mul_right c (Nat.sub_le_sub_right (hK a ha) 1)
    _ = (K-1)*∑ a∈J.image label,(J.filter (fun i => label i=a)).card := by rw [mul_sum]
    _ = (K-1)*J.card := by rw [← card_eq_sum_card_image label J]

#print axioms collision_energy
#print axioms collision_bound_by_max_fiber

end Erdos101ProjectiveRectangles
