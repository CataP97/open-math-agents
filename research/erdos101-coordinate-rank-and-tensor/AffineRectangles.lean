import Mathlib.Data.Finset.NAry
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open Finset

namespace Erdos101GridRank

def affineBlend (t a b : ℝ) : ℝ := (1 - t) * a + t * b

noncomputable def affineBlendSet (t : ℝ) (A B : Finset ℝ) : Finset ℝ := by
  classical
  exact image₂ (affineBlend t) A B

private theorem blend_swap (t : ℝ) (A B : Finset ℝ) :
    affineBlendSet t A B = affineBlendSet (1 - t) B A := by
  classical
  ext x
  simp only [affineBlendSet, mem_image₂]
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩
  · exact ⟨b, hb, a, ha, by unfold affineBlend; ring⟩
  · exact ⟨b, hb, a, ha, by unfold affineBlend; ring⟩

private theorem blend_injective_left {t : ℝ} (ht : t < 1) (b : ℝ) :
    Function.Injective (fun a ↦ affineBlend t a b) := by
  intro a a' h
  unfold affineBlend at h
  exact (mul_left_cancel₀ (sub_ne_zero.mpr ht.ne') (add_right_cancel h))

private theorem blend_card_ge_left {t : ℝ} (ht : t < 1) (A B : Finset ℝ)
    (hB : B.Nonempty) : A.card ≤ (affineBlendSet t A B).card := by
  classical
  obtain ⟨b, hb⟩ := hB
  have hsub : A.image (fun a ↦ affineBlend t a b) ⊆ affineBlendSet t A B := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact mem_image₂.mpr ⟨a, ha, b, hb, rfl⟩
  simpa only [card_image_of_injective _ (blend_injective_left ht b)] using card_le_card hsub

private theorem blend_card_gt_left {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (A B : Finset ℝ) (hA : A.Nonempty) (hB : 1 < B.card) :
    A.card < (affineBlendSet t A B).card := by
  classical
  have hpair : ∃ b₀ ∈ B, ∃ b₁ ∈ B, b₀ < b₁ := by
    obtain ⟨b₀, hb₀, b₁, hb₁, hne⟩ := Finset.one_lt_card.mp hB
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨b₀, hb₀, b₁, hb₁, hlt⟩
    · exact ⟨b₁, hb₁, b₀, hb₀, hgt⟩
  obtain ⟨b₀, hb₀, b₁, hb₁, hlt⟩ := hpair
  let I := A.image (fun a ↦ affineBlend t a b₀)
  have hsub : I ⊆ affineBlendSet t A B := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact mem_image₂.mpr ⟨a, ha, b₀, hb₀, rfl⟩
  let m := A.max' hA
  have hm : m ∈ A := max'_mem _ _
  have hnew : affineBlend t m b₁ ∈ affineBlendSet t A B := mem_image₂.mpr ⟨m, hm, b₁, hb₁, rfl⟩
  have hnot : affineBlend t m b₁ ∉ I := by
    intro hx
    obtain ⟨a, ha, he⟩ := mem_image.mp hx
    have ha_le : a ≤ m := le_max' A a ha
    have hlt' : affineBlend t a b₀ < affineBlend t m b₁ := by
      unfold affineBlend
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left ha_le (sub_nonneg.mpr ht₁.le))
        (mul_lt_mul_of_pos_left hlt ht₀)
    exact hlt'.ne he
  have hstrict : I ⊂ affineBlendSet t A B :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he ↦ hnot (he.symm ▸ hnew)⟩
  have hcard : I.card = A.card := card_image_of_injective _ (blend_injective_left ht₁ b₀)
  exact hcard ▸ card_lt_card hstrict

/-- A full Cartesian rectangle of endpoint pairs can correspond bijectively
to a full Cartesian rectangle of intermediate pairs only for singletons. -/
theorem affine_rectangles_are_singletons {t u : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (hu₀ : 0 < u) (hu₁ : u < 1)
    (A B : Finset ℝ) (hA : A.Nonempty) (hB : B.Nonempty)
    (h : (affineBlendSet t A B).card * (affineBlendSet u A B).card = A.card * B.card) :
    A.card = 1 ∧ B.card = 1 := by
  have hApos : 0 < A.card := card_pos.mpr hA
  have hBpos : 0 < B.card := card_pos.mpr hB
  have ht_le : A.card ≤ (affineBlendSet t A B).card := blend_card_ge_left ht₁ A B hB
  have hswap := blend_swap u A B
  have hu_lt : 1 - u < 1 := by linarith
  have hu_pos : 0 < 1 - u := by linarith
  have hu_le : B.card ≤ (affineBlendSet u A B).card :=
    hswap.symm ▸ blend_card_ge_left hu_lt B A hA
  constructor
  · by_contra hn
    have ha : 1 < A.card := by omega
    have hu_strict : B.card < (affineBlendSet u A B).card :=
      hswap.symm ▸ blend_card_gt_left hu_pos hu_lt B A hB ha
    have hh := (Nat.mul_lt_mul_of_pos_left hu_strict hApos).trans_le
      (Nat.mul_le_mul_right (affineBlendSet u A B).card ht_le)
    omega
  · by_contra hn
    have hb : 1 < B.card := by omega
    have ht_strict := blend_card_gt_left ht₀ ht₁ A B hA hb
    have hh := (Nat.mul_lt_mul_of_pos_right ht_strict hBpos).trans_le
      (Nat.mul_le_mul_left (affineBlendSet t A B).card hu_le)
    omega

#print axioms affine_rectangles_are_singletons

end Erdos101GridRank
