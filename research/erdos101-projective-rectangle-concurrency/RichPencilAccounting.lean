import AffineRectangles

/-! Bounding the multiplicity of a single anchor-pair line in a concurrence fibre. -/

namespace Erdos101ProjectiveRectangles

open Finset
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem anchor_injective_at_fixed_row {S : Finset V} {T : Finset (S × S × S)}
    (hinj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1:V),(e.2.1:V)]))
    (x : S) :
    Set.InjOn (fun e : S×S×S => e.2.1) (T.filter (fun e => e.1=x) : Set (S×S×S)) := by
  classical
  intro e he f hf h
  have hE := mem_filter.mp he
  have hF := mem_filter.mp hf
  apply hinj hE.1 hF.1
  change line[ℝ,(e.1:V),(e.2.1:V)] = line[ℝ,(f.1:V),(f.2.1:V)]
  change e.2.1=f.2.1 at h
  rw [hE.2,hF.2,h]

theorem line_image_lower_bound {ι U L : Type*} [DecidableEq U] [DecidableEq L]
    (J : Finset ι) (anchor : ι → U) (lineOf : ι → L) (points : L → Finset U)
    (hinj : Set.InjOn anchor J) (hmem : ∀ j∈J, anchor j∈points (lineOf j))
    {K : ℕ} (hK : ∀ ℓ∈J.image lineOf, (points ℓ).card ≤ K) :
    J.card ≤ K*(J.image lineOf).card := by
  classical
  rw [card_eq_sum_card_image lineOf J]
  calc
    _ ≤ ∑ _ℓ∈J.image lineOf, K := by
      apply sum_le_sum
      intro ℓ hℓ
      let F := J.filter (fun j => lineOf j=ℓ)
      have hF : F⊆J := filter_subset _ _
      have hI : Set.InjOn anchor F := hinj.mono (coe_subset.mpr hF)
      have hsub : F.image anchor ⊆ points ℓ := by
        intro x hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        obtain ⟨hjJ,hjℓ⟩ := mem_filter.mp hj
        simpa only [hjℓ] using hmem j hjJ
      calc
        F.card = (F.image anchor).card := (card_image_of_injOn hI).symm
        _ ≤ (points ℓ).card := card_le_card hsub
        _ ≤ K := hK ℓ hℓ
    _ = K*(J.image lineOf).card := by simp [Nat.mul_comm]

#print axioms anchor_injective_at_fixed_row
#print axioms line_image_lower_bound

end Erdos101ProjectiveRectangles
