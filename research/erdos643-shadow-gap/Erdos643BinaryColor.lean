import Erdos643CompactLabels

/-! Two colors for the auxiliary-label transitions over suitable finite fields. -/

namespace Erdos643CompactShadow

section LinearRelations

variable {F : Type*} [Field F]

def defect (u : F × F) : F := u.1 + 2*u.2

private def numerator (j : Fin 2) (i : Fin 3) : F :=
  (![![5,4,3], ![3,5,5]] : Fin 2 → Fin 3 → F) j i

private def denominator (j : Fin 2) (i : Fin 3) : F :=
  (![![6,3,2], ![4,3,3]] : Fin 2 → Fin 3 → F) j i

private theorem new_value_eq_scaled_old (i : Fin 3) (u : F × F) :
    linearValue (newRow i) u =
      linearValue (scaledOldRow i) u + (![(-1:F),-1,1] : Fin 3 → F) i * defect u := by
  fin_cases i <;> norm_num [newRow,scaledOldRow,linearValue,defect] <;> ring

private theorem scaled_defect_eq (j : Fin 2) (i : Fin 3) (u v : F × F)
    (hL : linearValue (auxiliaryRow j) u = linearValue (auxiliaryRow j) v)
    (hR : linearValue (newRow i) u = linearValue (scaledOldRow i) v) :
    denominator j i * defect v = numerator j i * defect u := by
  fin_cases j <;> fin_cases i <;>
    norm_num [auxiliaryRow,newRow,scaledOldRow,linearValue,numerator,denominator,defect] at *
  · linear_combination -4*hL - hR
  · linear_combination -3*hL + hR
  · linear_combination -hL - hR
  · linear_combination -2*hL - hR
  · linear_combination -3*hL + 2*hR
  · linear_combination -hL - 2*hR

end LinearRelations

section Characters

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def binaryColor (u : F × F) : Fin 2 :=
  if quadraticChar F (defect u) = 1 then 0 else 1

private theorem character_changes {u v : F × F} (j : Fin 2) (i : Fin 3)
    (hTwo : quadraticChar F 2 = 1) (hThree : quadraticChar F 3 = -1)
    (hFive : quadraticChar F 5 = 1)
    (hS : denominator j i * defect v = numerator j i * defect u) :
    quadraticChar F (defect v) = -quadraticChar F (defect u) := by
  have hFour : quadraticChar F 4 = 1 := by
    rw [← (show (2:F)*2 = 4 by ring),map_mul,hTwo,mul_one]
  have hSix : quadraticChar F 6 = -1 := by
    rw [← (show (2:F)*3 = 6 by ring),map_mul,hTwo,hThree,one_mul]
  have h := congrArg (quadraticChar F) hS
  rw [map_mul,map_mul] at h
  simp only [quadraticChar_apply]
  fin_cases j <;> fin_cases i <;>
    norm_num [numerator,denominator,hTwo,hThree,hFour,hFive,hSix] at h <;>
    linarith only [h]

theorem binaryColor_separates_transition
    (hTwo : quadraticChar F 2 = 1) (hThree : quadraticChar F 3 = -1)
    (hFive : quadraticChar F 5 = 1)
    (j : Fin 2) (i : Fin 3)
    (hOld : linearDet (auxiliaryRow (F := F) j) (scaledOldRow i) ≠ 0)
    (hNew : linearDet (auxiliaryRow (F := F) j) (newRow i) ≠ 0)
    (u : F × F) (hne : transition j i hOld hNew u ≠ u) :
    binaryColor (transition j i hOld hNew u) ≠ binaryColor u := by
  let v := transition j i hOld hNew u
  have hu : defect u ≠ 0 := by
    intro h
    apply hne
    apply (transition_iff hOld hNew u u).mpr
    exact ⟨rfl,by rw [new_value_eq_scaled_old,h,mul_zero,add_zero]⟩
  obtain ⟨hL,hR⟩ := (transition_iff hOld hNew u v).mp rfl
  have hv := character_changes j i hTwo hThree hFive (scaled_defect_eq j i u v hL hR)
  change binaryColor v ≠ binaryColor u
  rcases quadraticChar_dichotomy hu with h | h
  · simp [binaryColor,hv,h]
  · simp [binaryColor,hv,h]

end Characters

/-- One reduced progression makes all six transition multipliers nonsquares. -/
theorem character_values_of_prime_progression (p : ℕ) [Fact p.Prime]
    (hp : 7 ≤ p) (h : p % 120 = 31) :
    quadraticChar (ZMod p) 2 = 1 ∧ quadraticChar (ZMod p) 3 = -1 ∧
      quadraticChar (ZMod p) 5 = 1 := by
  have hp2 : p ≠ 2 := by omega
  have hp3 : p % 3 = 1 := by omega
  have hp4 : p % 4 = 3 := by omega
  have hp5 : p % 5 = 1 := by omega
  have hp8 : p % 8 = 7 := by omega
  have nonzero (k : ℕ) (hk : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
    intro e
    exact hkp.not_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff _ _).mp e))
  have hCast₃ : (p : ZMod 3) = 1 := by rw [← ZMod.natCast_mod p 3,hp3,Nat.cast_one]
  have hCast₅ : (p : ZMod 5) = 1 := by rw [← ZMod.natCast_mod p 5,hp5,Nat.cast_one]
  have hSquare₂ : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr hp8)
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hNonSquare₃ : ¬IsSquare (3 : ZMod p) := by
    intro hsq
    have h' := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three
      (p := p) (q := 3) hp4 (by decide) (by omega)).mp hsq
    exact h' (by rw [hCast₃]; exact IsSquare.one)
  have hSquare₅ : IsSquare (5 : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (p := 5) (q := p) (by decide) hp2).mp (by rw [hCast₅]; exact IsSquare.one)
  exact ⟨(quadraticChar_one_iff_isSquare (nonzero 2 (by decide) (by omega))).mpr hSquare₂,
    quadraticChar_neg_one_iff_not_isSquare.mpr hNonSquare₃,
    (quadraticChar_one_iff_isSquare (nonzero 5 (by decide) (by omega))).mpr hSquare₅⟩

theorem exists_prime_progression_gt (N : ℕ) : ∃ p > N, p.Prime ∧ p % 120 = 31 := by
  have hUnit : IsUnit (31 : ZMod 120) := (ZMod.isUnit_iff_coprime 31 120).mpr (by decide)
  obtain ⟨p,hp,hP,hEq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hUnit N
  refine ⟨p,hp,hP,?_⟩
  simpa only [ZMod.val_natCast, ZMod.val_ofNat] using congrArg ZMod.val hEq

#print axioms binaryColor_separates_transition
#print axioms character_values_of_prime_progression
#print axioms exists_prime_progression_gt

end Erdos643CompactShadow
