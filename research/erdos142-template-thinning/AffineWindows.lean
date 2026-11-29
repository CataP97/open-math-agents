import AffineScore
import NaturalFrames
import SpectralThinning

/-! The affine moment criterion in the natural progression-thinning statement. -/

namespace Erdos142AffineThinning

open Finset
open Erdos142TranslateThinning (modularTriples)

private theorem image_affine_filter {p : ℕ} [Fact p.Prime] (A : Finset ℕ)
    (S : Finset (ZMod p)) (g : AffineParameters (ZMod p)) :
    (A.filter (fun a : ℕ => (a : ZMod p) ∈ S.map (affinePerm g).toEmbedding)).image
      (fun a : ℕ => (a : ZMod p)) = affineIntersection (A.image (fun a : ℕ => (a : ZMod p))) S g := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨haA, haS⟩ := mem_filter.mp ha
    exact mem_inter.mpr ⟨mem_image.mpr ⟨a,haA,rfl⟩, haS⟩
  · intro hx
    obtain ⟨hxA, hxS⟩ := mem_inter.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hxA
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,hxS⟩,rfl⟩

/-- A finite-field template whose moment bound meets the natural cost
threshold gives the requested subset and the prescribed step modulus. -/
theorem thinning_from_affine_moments {p N m k L : ℕ} [Fact p.Prime]
    (hGap : 2*N < p) {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hAn : A.Nonempty)
    (S : Finset (ZMod p)) (hSn : S.Nonempty) (hm : 0 < m) (hmk : m ≤ 12^k)
    (hThreshold :
      let A' := A.image (fun a : ℕ => (a : ZMod p))
      let M1 := S.card*A'.card*Fintype.card {u : ZMod p // u ≠ 0}
      let M2 := (S.card*(S.card-1)) * (A'.card*(A'.card-1))
      let T := (frames S 3).card * ((frames A' 3).filter (naturalStepAllowed m)).card
      A.card^3 * 9^k * (M1*(M1+T)) ≤ L*N*(M1+M2)^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
      A.card^3 * 9^k * (B.card + modularTriples B N m) ≤ L*N*B.card^3 := by
  let A' := A.image (fun a : ℕ => (a : ZMod p))
  let allowed := naturalStepAllowed (p := p) m
  let M1 := S.card*A'.card*Fintype.card {u : ZMod p // u ≠ 0}
  let M2 := (S.card*(S.card-1)) * (A'.card*(A'.card-1))
  let T := (frames S 3).card * ((frames A' 3).filter allowed).card
  have hNonempty : A'.Nonempty := hAn.image _
  obtain ⟨g, hPos, hRatio⟩ := exists_affine_thinning_ratio A' S hNonempty hSn allowed
  let B := A.filter (fun a : ℕ => (a : ZMod p) ∈ S.map (affinePerm g).toEmbedding)
  have hBSub : B ⊆ A := filter_subset _ _
  have hImage : B.image (fun a : ℕ => (a : ZMod p)) = affineIntersection A' S g :=
    image_affine_filter A S g
  have hBCard : B.card = (affineIntersection A' S g).card := by
    rw [← hImage]
    symm
    apply card_image_of_injOn
    intro u hu v hv h
    have huLT : u < p := by have := (mem_Icc.mp (hA (hBSub hu))).2; omega
    have hvLT : v < p := by have := (mem_Icc.mp (hA (hBSub hv))).2; omega
    have hVal := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt huLT, ZMod.val_natCast_of_lt hvLT] using hVal
  have hCount :
      modularTriples B N m = ((frames (affineIntersection A' S g) 3).filter allowed).card := by
    rw [← hImage]
    exact natural_triple_count_eq_frame_count hGap (hBSub.trans hA)
  rw [← hBCard, ← hCount] at hRatio
  have hMultiplier : 0 < Fintype.card {u : ZMod p // u ≠ 0} :=
    Fintype.card_pos_iff.mpr ⟨⟨1,one_ne_zero⟩⟩
  have hM1 : 0 < M1 :=
    Nat.mul_pos (Nat.mul_pos (card_pos.mpr hSn) (card_pos.mpr hNonempty)) hMultiplier
  have hPositive : 0 < (M1+M2)^2 := pow_pos (by omega) _
  refine ⟨B,hBSub,card_pos.mp (by rwa [hBCard]),m,k,hm,hmk,?_⟩
  apply Nat.le_of_mul_le_mul_right ?_ hPositive
  calc
    _ = A.card^3*9^k * ((M1+M2)^2*(B.card + modularTriples B N m)) := by ac_rfl
    _ ≤ A.card^3*9^k * (M1*(M1+T)*B.card^3) := Nat.mul_le_mul_left _ hRatio
    _ = (A.card^3*9^k * (M1*(M1+T))) * B.card^3 := by ac_rfl
    _ ≤ (L*N*(M1+M2)^2) * B.card^3 := Nat.mul_le_mul_right _ hThreshold
    _ = _ := by ac_rfl

#print axioms thinning_from_affine_moments

end Erdos142AffineThinning
