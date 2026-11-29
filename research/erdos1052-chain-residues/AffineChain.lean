import Mathlib

/-! Affine iteration for the constant-binary-exponent successor chains. -/

namespace Erdos1052ChainResidues

open Function

def jump {R : Type*} [CommRing R] (a : R) (x : R) : R := a*x-1

def offset {R : Type*} [CommRing R] (a : R) : ℕ → R
  | 0 => 0
  | j+1 => a*offset a j+1

theorem affine_iterate {R : Type*} [CommRing R] (a x : R) (j : ℕ) :
    (jump a)^[j] x = a^j*x-offset a j := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    rw [iterate_succ_apply',ih]
    simp only [jump,pow_succ',offset]
    ring

theorem int_cast_iterate {R : Type*} [CommRing R] (a x : ℤ) (j : ℕ) :
    (((jump a)^[j] x : ℤ) : R) = (jump (a : R))^[j] (x : R) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [iterate_succ_apply',jump,Int.cast_sub,Int.cast_mul,Int.cast_one,ih]

theorem iterate_one {R : Type*} [CommRing R] (x : R) (j : ℕ) :
    (jump (1 : R))^[j] x = x-(j : R) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply',ih,Nat.cast_succ]
    simp only [jump,one_mul]
    ring

/-- Away from multiplier one, shifting by the fixed point makes the
affine iteration multiplicative. -/
theorem iterate_about_fixed_point {K : Type*} [Field K] {a : K} (ha : a ≠ 1)
    (x : K) (j : ℕ) :
    (jump a)^[j] x = a^j*(x-(a-1)⁻¹)+(a-1)⁻¹ := by
  let c := (a-1)⁻¹
  have hFixed : a*c-1=c := by
    have h : (a-1)*c=1 := mul_inv_cancel₀ (sub_ne_zero.mpr ha)
    linear_combination h
  change (jump a)^[j] x = a^j*(x-c)+c
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply',ih]
    calc
      _ = a*(a^j*(x-c))+(a*c-1) := by simp only [jump]; ring
      _ = _ := by rw [hFixed,pow_succ']; ring

theorem fixed_point_avoids_zero {K : Type*} [Field K] {a : K} (ha : a ≠ 1) (j : ℕ) :
    (jump a)^[j] ((a-1)⁻¹) ≠ 0 := by
  rw [iterate_about_fixed_point ha,sub_self,mul_zero,zero_add]
  exact inv_ne_zero (sub_ne_zero.mpr ha)

/-- The unique root of an iterate with a nonzero slope. -/
theorem iterate_eq_zero_iff {K : Type*} [Field K] {a : K} (ha : a ≠ 1) (ha0 : a ≠ 0)
    (x : K) (j : ℕ) :
    (jump a)^[j] x = 0 ↔ x = (a-1)⁻¹-(a-1)⁻¹/a^j := by
  let c := (a-1)⁻¹
  have haPow : a^j ≠ 0 := pow_ne_zero _ ha0
  rw [iterate_about_fixed_point ha]
  change a^j*(x-c)+c=0 ↔ x=c-c/a^j
  have hProduct : a^j*(c/a^j)=c := by
    rw [mul_comm,div_mul_cancel₀ _ haPow]
  have hCandidate : a^j*((c-c/a^j)-c)+c=0 := by
    linear_combination -hProduct
  constructor
  · intro h
    apply mul_left_cancel₀ haPow
    linear_combination h-hCandidate
  · rintro rfl
    exact hCandidate

#print axioms affine_iterate
#print axioms iterate_eq_zero_iff
#print axioms int_cast_iterate

end Erdos1052ChainResidues
