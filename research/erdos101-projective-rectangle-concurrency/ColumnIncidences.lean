import AffineRectangles
import CollisionEnergy

/-! The balanced rectangle count is an incidence collision count on the projective baseline. -/

namespace Erdos101ProjectiveRectangles

open Finset
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def columnIntersection (x y u v : V) : Submodule ℝ (ℝ × V) :=
  projectiveLine (homogeneousLift x) (homogeneousLift y) ⊓
    projectiveLine (homogeneousLift u) (homogeneousLift v)

theorem balanced_columns_collision_energy {ι : Type*} (J : Finset ι)
    {x y : V} (hxy : x≠y) (column leftAnchor rightAnchor : ι → V) (a b : ι → ℝ)
    (hout : ∀ j∈J, column j∉line[ℝ,x,y])
    (hgain : ∀ j∈J, a j≠0 ∧ a j≠1 ∧ b j≠1)
    (hLeft : ∀ j∈J, column j=a j•x+(1-a j)•leftAnchor j)
    (hRight : ∀ j∈J, column j=b j•y+(1-b j)•rightAnchor j) :
    let label (j : ι) := columnIntersection x y (leftAnchor j) (rightAnchor j)
    (J.offDiag.filter (fun p => a p.1*b p.2=a p.2*b p.1)).card =
      ∑ w∈J.image label, (((J.filter (fun j => label j=w)).card)^2 -
        (J.filter (fun j => label j=w)).card) := by
  classical
  dsimp only
  let label (j : ι) := columnIntersection x y (leftAnchor j) (rightAnchor j)
  have eql :
      J.offDiag.filter (fun p => a p.1*b p.2=a p.2*b p.1) = equalLabelPairs J label := by
    ext p
    change (p∈J.offDiag.filter (fun q => a q.1*b q.2=a q.2*b q.1)) ↔
      p∈J.offDiag.filter (fun q => label q.1=label q.2)
    simp only [mem_filter]
    constructor
    · rintro ⟨hp,hbal⟩
      obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hp
      obtain ⟨ha₁,hA₁,hB₁⟩ := hgain p.1 h₁
      obtain ⟨ha₂,hA₂,hB₂⟩ := hgain p.2 h₂
      exact ⟨hp,(affine_rectangle_balance_iff_same_intersection hxy
        (hout _ h₁) (hout _ h₂) ha₁ ha₂ hA₁ hB₁ hA₂ hB₂
        (hLeft _ h₁) (hRight _ h₁) (hLeft _ h₂) (hRight _ h₂)).mpr hbal⟩
    · rintro ⟨hp,hproj⟩
      obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hp
      obtain ⟨ha₁,hA₁,hB₁⟩ := hgain p.1 h₁
      obtain ⟨ha₂,hA₂,hB₂⟩ := hgain p.2 h₂
      exact ⟨hp,(affine_rectangle_balance_iff_same_intersection hxy
        (hout _ h₁) (hout _ h₂) ha₁ ha₂ hA₁ hB₁ hA₂ hB₂
        (hLeft _ h₁) (hRight _ h₁) (hLeft _ h₂) (hRight _ h₂)).mp hproj⟩
  rw [eql]
  exact collision_energy J label

#print axioms balanced_columns_collision_energy

end Erdos101ProjectiveRectangles
