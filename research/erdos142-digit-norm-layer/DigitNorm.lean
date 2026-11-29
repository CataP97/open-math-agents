import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Constant squared base digits give progression-free layers in the absence of carries. -/

namespace Erdos142DigitNorm

open Finset

def boundedDigits (b D : ℕ) : ℕ → ℕ → Prop
  | 0, x => x = 0
  | d + 1, x => x % b ≤ D ∧ boundedDigits b D d (x / b)

def digitNorm (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, x => (x % b)^2 + digitNorm b d (x / b)

theorem digit_norm_le {b D d x : ℕ} (h : boundedDigits b D d x) :
    digitNorm b d x ≤ d * D^2 := by
  induction d generalizing x with
  | zero => simp [digitNorm]
  | succ d ih =>
    change x % b ≤ D ∧ boundedDigits b D d (x / b) at h
    rw [digitNorm, Nat.succ_mul]
    exact (Nat.add_le_add (Nat.pow_le_pow_left h.1 2) (ih h.2)).trans_eq (Nat.add_comm _ _)

theorem separate_midpoint {b D x y z : ℕ} (base : 2 * D < b)
    (hx : x % b ≤ D) (hy : y % b ≤ D) (hz : z % b ≤ D)
    (mid : x + z = 2 * y) :
    x % b + z % b = 2 * (y % b) ∧ x / b + z / b = 2 * (y / b) := by
  have rem_sum (u v : ℕ) (small : u % b + v % b < b) :
      (u + v) % b = u % b + v % b := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt small]
  have midsum : x + z = y + y := by omega
  have rem := congrArg (fun n : ℕ => n % b) midsum
  rw [rem_sum x z (by omega), rem_sum y y (by omega)] at rem
  refine ⟨by omega, ?_⟩
  have split_x := Nat.mod_add_div x b
  have split_y := Nat.mod_add_div y b
  have split_z := Nat.mod_add_div z b
  have factored : b * (x / b + z / b) = b * (y / b + y / b) := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have division := Nat.eq_of_mul_eq_mul_left (show 0 < b by omega) factored
  omega

private theorem square_midpoint {x y z : ℕ} (mid : x + z = 2*y) :
    2*y^2 ≤ x^2 + z^2 ∧ (2*y^2 = x^2 + z^2 → x = y ∧ y = z) := by
  have mid' : (x : ℤ) + z = 2*y := by exact_mod_cast mid
  have square_eq : (x : ℤ)^2 + (z : ℤ)^2 - 2*(y : ℤ)^2 =
      ((x : ℤ)-y)^2 + ((z : ℤ)-y)^2 := by
    linear_combination 2*(y : ℤ)*mid'
  have hx := sq_nonneg ((x : ℤ)-y)
  have hz := sq_nonneg ((z : ℤ)-y)
  have le : 2*(y : ℤ)^2 ≤ (x : ℤ)^2 + (z : ℤ)^2 := by
    linarith only [square_eq, hx, hz]
  refine ⟨by exact_mod_cast le, ?_⟩
  intro eq
  have eq' : 2*(y : ℤ)^2 = (x : ℤ)^2 + (z : ℤ)^2 := by exact_mod_cast eq
  have ex : ((x : ℤ)-y)^2 = 0 := by linarith only [square_eq, eq', hx, hz]
  have ez : ((z : ℤ)-y)^2 = 0 := by linarith only [square_eq, eq', hx, hz]
  have same_x := sub_eq_zero.mp (sq_eq_zero_iff.mp ex)
  have same_z := sub_eq_zero.mp (sq_eq_zero_iff.mp ez)
  exact ⟨by exact_mod_cast same_x, by exact_mod_cast same_z.symm⟩

theorem digit_norm_midpoint {b D d x y z : ℕ} (base : 2*D < b)
    (hx : boundedDigits b D d x) (hy : boundedDigits b D d y)
    (hz : boundedDigits b D d z) (mid : x + z = 2*y) :
    2 * digitNorm b d y ≤ digitNorm b d x + digitNorm b d z ∧
      (2 * digitNorm b d y = digitNorm b d x + digitNorm b d z → x = y ∧ y = z) := by
  induction d generalizing x y z with
  | zero =>
    change x = 0 at hx
    change y = 0 at hy
    change z = 0 at hz
    simp [digitNorm, hx, hy, hz]
  | succ d ih =>
    simp only [boundedDigits] at hx hy hz
    obtain ⟨rem, quotient⟩ := separate_midpoint base hx.1 hy.1 hz.1 mid
    obtain ⟨rem_le, rem_eq⟩ := square_midpoint rem
    obtain ⟨quotient_le, quotient_eq⟩ := ih hx.2 hy.2 hz.2 quotient
    simp only [digitNorm]
    refine ⟨by omega, ?_⟩
    intro eq
    obtain ⟨xr, zr⟩ := rem_eq (by omega)
    obtain ⟨xq, zq⟩ := quotient_eq (by omega)
    constructor
    · rw [← Nat.mod_add_div x b, xr, xq, Nat.mod_add_div]
    · rw [← Nat.mod_add_div y b, zr, zq, Nat.mod_add_div]

def TripleFree (A : Finset ℕ) : Prop :=
  ∀ a t : ℕ, 0 < t → a ∈ A → a+t ∈ A → a+2*t ∉ A

theorem large_norm_layer {b D d : ℕ} {A : Finset ℕ} (base : 2*D < b)
    (digits : ∀ x ∈ A, boundedDigits b D d x) (positive : A.Nonempty) :
    ∃ B ⊆ A, B.Nonempty ∧ TripleFree B ∧ A.card ≤ (d * D^2 + 1) * B.card := by
  let limit := d * D^2 + 1
  let layer (t : ℕ) := A.filter fun x => digitNorm b d x = t
  have values : ∀ x ∈ A, digitNorm b d x ∈ range limit := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (digit_norm_le (digits x hx)))
  have range_nonempty : (range limit).Nonempty := ⟨0, mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨t, _, largest⟩ := (range limit).exists_max_image (fun t => (layer t).card) range_nonempty
  have retained : A.card ≤ limit * (layer t).card := by
    simpa [mul_comm] using card_le_mul_card_image_of_maps_to values (layer t).card largest
  have sub : layer t ⊆ A := filter_subset _ _
  have kept : (layer t).Nonempty := by
    by_contra! h
    have zero : (layer t).card = 0 := by simpa using h
    exact (Nat.not_le_of_gt (card_pos.mpr positive)) (by simpa only [zero, mul_zero] using retained)
  refine ⟨layer t, sub, kept, ?_, retained⟩
  intro a e he ha hay haz
  obtain ⟨_, value_x⟩ := mem_filter.mp ha
  obtain ⟨_, value_y⟩ := mem_filter.mp hay
  obtain ⟨_, value_z⟩ := mem_filter.mp haz
  have midpoint : a + (a+2*e) = 2*(a+e) := by omega
  have result := digit_norm_midpoint base (digits _ (sub ha)) (digits _ (sub hay))
    (digits _ (sub haz)) midpoint
  have eq := (result.2 (by rw [value_x, value_y, value_z]; omega)).1
  omega

#print axioms Erdos142DigitNorm.digit_norm_le
#print axioms Erdos142DigitNorm.separate_midpoint
#print axioms Erdos142DigitNorm.digit_norm_midpoint
#print axioms Erdos142DigitNorm.large_norm_layer

end Erdos142DigitNorm
