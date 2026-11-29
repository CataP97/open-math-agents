import Mathlib

/-! Affine transport of ordered arithmetic progression frames in a field. -/

namespace Erdos142AffineThinning

open Finset

variable {K : Type*} [Field K]

/-- The multiplier and translation of an invertible map on a field. -/
abbrev AffineParameters (K : Type*) [Field K] := {u : K // u ≠ 0} × K

def affinePerm (g : AffineParameters K) : K ≃ K where
  toFun x := (g.1 : K)*x + g.2
  invFun y := (g.1 : K)⁻¹ * (y-g.2)
  left_inv x := by
    change (g.1 : K)⁻¹*((g.1 : K)*x + g.2 - g.2) = x
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ g.1.property, one_mul]
  right_inv y := by
    change (g.1 : K)*((g.1 : K)⁻¹*(y-g.2)) + g.2 = y
    rw [← mul_assoc, mul_inv_cancel₀ g.1.property, one_mul, sub_add_cancel]

theorem affine_perm_apply (g : AffineParameters K) (x : K) :
    affinePerm g x = (g.1 : K)*x + g.2 := rfl

theorem affine_perm_progression (g : AffineParameters K) (x y : K) (i : ℕ) :
    affinePerm g (x + (i : K)*(y-x)) =
      affinePerm g x + (i : K)*(affinePerm g y-affinePerm g x) := by
  simp only [affine_perm_apply]
  ring

/-- The unique affine parameters carrying the two source points to the
two target points. -/
def betweenPairs (s t : K × K) (hs : s.1 ≠ s.2) (ht : t.1 ≠ t.2) :
    AffineParameters K :=
  ⟨⟨(t.2-t.1)/(s.2-s.1), div_ne_zero (sub_ne_zero.mpr ht.symm)
    (sub_ne_zero.mpr hs.symm)⟩, t.1 - ((t.2-t.1)/(s.2-s.1))*s.1⟩

theorem between_pairs_first {s t : K × K} (hs : s.1 ≠ s.2) (ht : t.1 ≠ t.2) :
    affinePerm (betweenPairs s t hs ht) s.1 = t.1 := by
  simp only [affine_perm_apply, betweenPairs]
  ring

theorem between_pairs_second {s t : K × K} (hs : s.1 ≠ s.2) (ht : t.1 ≠ t.2) :
    affinePerm (betweenPairs s t hs ht) s.2 = t.2 := by
  simp only [affine_perm_apply, betweenPairs]
  have h := div_mul_cancel₀ (t.2-t.1) (sub_ne_zero.mpr hs.symm)
  linear_combination h

theorem affine_parameters_eq_of_two_points {g h : AffineParameters K} {x y : K}
    (hDistinct : x ≠ y) (hx : affinePerm g x = affinePerm h x)
    (hy : affinePerm g y = affinePerm h y) : g = h := by
  rw [affine_perm_apply, affine_perm_apply] at hx hy
  have hProduct : ((g.1 : K)-(h.1 : K))*(y-x) = 0 := by linear_combination hy - hx
  have hScale : (g.1 : K) = h.1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hProduct).resolve_right (sub_ne_zero.mpr hDistinct.symm))
  rw [hScale] at hx
  exact Prod.ext (Subtype.ext hScale) (add_left_cancel hx)

variable [DecidableEq K]

/-- An ordered progression frame records the first two distinct points.
Its remaining points are obtained by iterating their difference. -/
def frames (S : Finset K) (k : ℕ) : Finset (K × K) :=
  S.offDiag.filter (fun p => ∀ i ∈ range k, p.1 + (i : K)*(p.2-p.1) ∈ S)

theorem mem_frames {S : Finset K} {k : ℕ} {p : K × K} :
    p ∈ frames S k ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
      ∀ i < k, p.1 + (i : K)*(p.2-p.1) ∈ S := by
  simp only [frames, mem_filter, mem_offDiag, mem_range, and_assoc]

theorem frames_intersection (A B : Finset K) (k : ℕ) :
    frames (A ∩ B) k = frames A k ∩ frames B k := by
  ext p
  simp only [mem_frames, mem_inter, forall_and]
  tauto

omit [Field K] [DecidableEq K] in
theorem equiv_mem_map_iff (f : K ≃ K) {s : Finset K} {x : K} :
    f x ∈ s.map f.toEmbedding ↔ x ∈ s := by
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := mem_map.mp h
    exact f.injective he ▸ hy
  · intro h
    exact mem_map.mpr ⟨x, h, rfl⟩

theorem affine_frame_iff (g : AffineParameters K) {s : Finset K} {k : ℕ} {p : K × K} :
    (affinePerm g p.1, affinePerm g p.2) ∈ frames (s.map (affinePerm g).toEmbedding) k ↔
      p ∈ frames s k := by
  simp only [mem_frames, equiv_mem_map_iff]
  have hIff (i : ℕ) :
      affinePerm g p.1 + (i : K)*(affinePerm g p.2-affinePerm g p.1) ∈
        s.map (affinePerm g).toEmbedding ↔ p.1+(i : K)*(p.2-p.1) ∈ s := by
    rw [← affine_perm_progression]
    exact equiv_mem_map_iff (affinePerm g)
  have hDistinct : (affinePerm g p.1 ≠ affinePerm g p.2) ↔ p.1 ≠ p.2 :=
    ⟨fun h he => h (congrArg (affinePerm g) he), fun h he => h ((affinePerm g).injective he)⟩
  simp only [hIff, hDistinct]

theorem frames_two (s : Finset K) : frames s 2 = s.offDiag := by
  ext p
  rw [mem_frames, mem_offDiag]
  constructor
  · exact fun h => ⟨h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨h1,h2,hDistinct⟩
    refine ⟨h1,h2,hDistinct,fun i hi => ?_⟩
    have hCases : i=0 ∨ i=1 := by omega
    rcases hCases with rfl | rfl
    · simpa
    · simpa

#print axioms affine_frame_iff

end Erdos142AffineThinning
