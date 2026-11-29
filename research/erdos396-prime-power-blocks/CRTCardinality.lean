import ShiftValuations
import Mathlib.Data.ZMod.QuotientRing

/-! Transfer the exact local count to simultaneous congruence classes. -/

namespace Erdos396ReflectedCarries

open Finset
open scoped Function

abbrev shiftedResidues (p e s i : ℕ) (S : Finset ℕ) : Finset (ZMod (p^(e+s))) :=
  S.image (fun q => ((p^e*q+i : ℕ) : ZMod (p^(e+s))))

theorem shifted_residues_card {p e s i : ℕ} (hp : 0 < p) (hi : i < p^e)
    {S : Finset ℕ} (hS : S ⊆ range (p^s)) :
    (shiftedResidues p e s i S).card = S.card := by
  have hBound (q : ℕ) (hq : q ∈ S) : p^e*q+i < p^(e+s) := by
    calc
      _ < p^e*q+p^e := Nat.add_lt_add_left hi _
      _ = p^e*(q+1) := (Nat.mul_succ _ _).symm
      _ ≤ p^e*p^s := Nat.mul_le_mul_left _ (mem_range.mp (hS hq))
      _ = _ := (pow_add _ _ _).symm
  apply card_image_of_injOn
  intro q hq r hr hEq
  have hVal : (p^e*q+i : ℕ) = p^e*r+i := by
    have hCast := congrArg ZMod.val hEq
    simpa only [ZMod.val_natCast_of_lt (hBound q hq),ZMod.val_natCast_of_lt (hBound r hr)] using hCast
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp _) (Nat.add_right_cancel hVal)

theorem shifted_residues_half {p e s i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hOdd : Odd p)
    (hs : s+1=2*e) (hi : i < p^e) :
    2*(shiftedResidues p e s i (sufficientCofactors p s e)).card =
      (shiftedResidues p e s i (unitCofactors p s)).card := by
  have hUnits : unitCofactors p s ⊆ range (p^s) := filter_subset _ _
  have hGood : sufficientCofactors p s e ⊆ range (p^s) := (filter_subset _ _).trans hUnits
  rw [shifted_residues_card hp.pos hi hGood,shifted_residues_card hp.pos hi hUnits,
    unit_cofactors_card hp (by omega)]
  exact exactly_half_of_unit_cofactors hp hp3 hOdd hs

/-- The CRT gives the product cardinality for any collection of permitted local residues. -/
noncomputable def crtResidues {ι : Type*} [Fintype ι] (modulus : ι → ℕ)
    [NeZero (∏ j, modulus j)] (hCoprime : Pairwise (Nat.Coprime on modulus))
    (S : ∀ j, Finset (ZMod (modulus j))) : Finset (ZMod (∏ j, modulus j)) := by
  classical
  exact univ.filter (fun n => ∀ j, ZMod.prodEquivPi modulus hCoprime n j ∈ S j)

theorem crt_residues_card {ι : Type*} [Fintype ι] (modulus : ι → ℕ)
    [NeZero (∏ j, modulus j)] (hCoprime : Pairwise (Nat.Coprime on modulus))
    (S : ∀ j, Finset (ZMod (modulus j))) :
    (crtResidues modulus hCoprime S).card = ∏ j, (S j).card := by
  classical
  let equiv := ZMod.prodEquivPi modulus hCoprime
  let accepted := crtResidues modulus hCoprime S
  have hMember (n : ZMod (∏ j, modulus j)) :
      n ∈ accepted ↔ ∀ j, equiv n j ∈ S j := by
    simp [accepted,crtResidues,equiv]
  let bijection : ↥accepted ≃ ((j : ι) → ↥(S j)) := {
    toFun := fun n j => ⟨equiv n.val j, (hMember n.val).mp n.property j⟩
    invFun := fun z => ⟨equiv.symm (fun j => (z j).val), (hMember _).mpr (by
      intro j
      rw [equiv.apply_symm_apply]
      exact (z j).property)⟩
    left_inv := fun n => Subtype.ext (equiv.symm_apply_apply n.val)
    right_inv := fun z => by
      funext j
      exact Subtype.ext (congrFun (equiv.apply_symm_apply (fun j => (z j).val)) j)
  }
  simpa only [Fintype.card_coe,Fintype.card_pi,accepted] using Fintype.card_congr bijection

theorem half_choices_by_crt {ι : Type*} [Fintype ι] (modulus : ι → ℕ)
    [NeZero (∏ j, modulus j)] (hCoprime : Pairwise (Nat.Coprime on modulus))
    (good allowed : ∀ j, Finset (ZMod (modulus j)))
    (hHalf : ∀ j, 2*(good j).card=(allowed j).card) :
    2^Fintype.card ι * (crtResidues modulus hCoprime good).card =
      (crtResidues modulus hCoprime allowed).card := by
  rw [crt_residues_card,crt_residues_card]
  calc
    _ = (∏ _j : ι, (2 : ℕ))*(∏ j, (good j).card) := by simp
    _ = ∏ j, (2*(good j).card) := by rw [prod_mul_distrib]
    _ = _ := prod_congr rfl (fun j _ => hHalf j)

#print axioms shifted_residues_half
#print axioms crt_residues_card
#print axioms half_choices_by_crt

end Erdos396ReflectedCarries
