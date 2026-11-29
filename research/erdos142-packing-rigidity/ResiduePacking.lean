import FormalConjectures.ErdosProblems.«142»
import Mathlib.Tactic

/-! Equality in the packing bound for a fixed common difference. -/

namespace Erdos142ResiduePacking

private def affineIndex (a d : ℕ) (positive : 0 < d) : ℕ ↪ ℕ :=
  ⟨fun i => a + i*d, fun i j eq => by
    change a + i*d = a + j*d at eq
    exact Nat.mul_right_cancel positive (Nat.add_left_cancel eq)⟩

theorem indexed_progression (a d k : ℕ) (positive : 0 < d) :
    (((Finset.range k).map (affineIndex a d positive) : Finset ℕ) : Set ℕ).IsAPOfLength
      (k : ℕ∞) := by
  refine ⟨a,d,?_,?_⟩
  · change (((Finset.range k).map (affineIndex a d positive) : Finset ℕ) : Set ℕ).encard = _
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_map, Finset.card_range]
  · ext x
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_range, Set.mem_ofPred_eq,
      Nat.nsmul_eq_mul, affineIndex]
    constructor
    · rintro ⟨i,hi,eq⟩
      exact ⟨i,by exact_mod_cast hi,eq⟩
    · rintro ⟨i,hi,eq⟩
      exact ⟨i,by exact_mod_cast hi,eq⟩

/-- Each of the d residue classes must lose a point in a window of k*d integers. -/
theorem all_residues {k d a : ℕ} {A : Finset ℕ} (hk : 2 ≤ k) (dp : 0 < d)
    (free : (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞)) :
    ((Finset.Icc a (a + k*d - 1)) \ A).image (fun x => (x-a)%d) = Finset.range d := by
  classical
  let H := Finset.Icc a (a + k*d - 1) \ A
  apply Finset.Subset.antisymm
  · intro r hr
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ dp)
  · intro r hr
    have lt := Finset.mem_range.mp hr
    let P := (Finset.range k).map (affineIndex (a+r) d dp)
    have missing : ¬ (P : Set ℕ) ⊆ (A : Set ℕ) := by
      intro sub
      have small : k ≤ 1 := by exact_mod_cast free P sub (indexed_progression (a+r) d k dp)
      omega
    obtain ⟨x, xp, xa⟩ := Set.not_subset.mp missing
    obtain ⟨i,ik,eq⟩ := Finset.mem_map.mp xp
    change a+r+i*d=x at eq
    have ik' : i < k := Finset.mem_range.mp ik
    have upper := Nat.mul_le_mul_right d (show i+1 ≤ k by omega)
    rw [Nat.add_mul, one_mul] at upper
    have member : x ∈ H := Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,xa⟩
    refine Finset.mem_image.mpr ⟨x,member,?_⟩
    have offset : x-a = r+i*d := by omega
    rw [offset, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt lt]

/-- At equality, no two omitted points can share a residue. -/
theorem exact_omissions_injective {k d a : ℕ} {A : Finset ℕ} (hk : 2 ≤ k) (dp : 0 < d)
    (free : (A : Set ℕ).IsAPOfLengthFree (k : ℕ∞))
    (exact_count : ((Finset.Icc a (a+k*d-1)) \ A).card = d) :
    Set.InjOn (fun x => (x-a)%d)
      (((Finset.Icc a (a+k*d-1)) \ A : Finset ℕ) : Set ℕ) := by
  classical
  apply Finset.card_image_iff.mp
  rw [all_residues hk dp free, Finset.card_range, exact_count]

end Erdos142ResiduePacking

#print axioms Erdos142ResiduePacking.indexed_progression
#print axioms Erdos142ResiduePacking.all_residues
#print axioms Erdos142ResiduePacking.exact_omissions_injective
