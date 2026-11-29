import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.Tactic

/-! The seven central integer shifts of the Dickson trace at three. -/

open Polynomial
open scoped goldenRatio

namespace Erdos396SevenSeed

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas n + lucas (n + 1)

theorem lucas_pos (n : ℕ) : 0 < lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    rw [lucas]
    omega

theorem lucas_cast (n : ℕ) : (lucas n : ℝ) = φ ^ n + ψ ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas, Real.goldenRatio_add_goldenConj]
  | more n h₀ h₁ =>
    simp only [lucas, Nat.cast_add, h₀, h₁]
    rw [pow_succ φ n, pow_succ ψ n, pow_add φ n 2, pow_add ψ n 2,
      Real.goldenRatio_sq, Real.goldenConj_sq]
    ring

private theorem sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private theorem sqrt_five_ne_zero : Real.sqrt 5 ≠ 0 := by positivity

private theorem fib_scaled (n : ℕ) :
    (Nat.fib n : ℝ) * Real.sqrt 5 = φ ^ n - ψ ^ n := by
  rw [Real.coe_fib_eq, div_mul_cancel₀ _ sqrt_five_ne_zero]

private theorem conjugate_squares_add : φ ^ 2 + ψ ^ 2 = 3 := by
  calc
    φ ^ 2 + ψ ^ 2 = (φ + ψ) ^ 2 - 2 * (φ * ψ) := by ring
    _ = 3 := by rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]; norm_num

theorem dickson_three_lucas (m : ℕ) :
    (dickson 1 (1 : ℝ) m).eval 3 = lucas (2*m) := by
  have hab : φ ^ 2 * ψ ^ 2 = 1 := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj]
    norm_num
  rw [← conjugate_squares_add, dickson_one_one_eval_add_inv _ _ hab, lucas_cast]
  simp only [pow_mul]

theorem fib_double (m : ℕ) : Nat.fib (2*m) = Nat.fib m * lucas m := by
  apply (Nat.cast_injective (R := ℝ))
  apply mul_right_cancel₀ sqrt_five_ne_zero
  simp only [Nat.cast_mul, lucas_cast]
  calc
    (Nat.fib (2*m) : ℝ) * Real.sqrt 5 = φ ^ (2*m) - ψ ^ (2*m) := fib_scaled _
    _ = (φ ^ m - ψ ^ m) * (φ ^ m + ψ ^ m) := by
      rw [Nat.mul_comm 2 m, pow_mul, pow_mul]
      ring
    _ = ((Nat.fib m : ℝ) * (φ ^ m + ψ ^ m)) * Real.sqrt 5 := by
      rw [← fib_scaled m]
      ring

theorem fib_even_triple (m : ℕ) :
    Nat.fib (6*m) = Nat.fib (2*m) * (lucas (2*m)-1) * (lucas (2*m)+1) := by
  have hL : 1 ≤ lucas (2*m) := lucas_pos _
  have hab : φ ^ (2*m) * ψ ^ (2*m) = 1 := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj, pow_mul]
    norm_num
  have hexp : 6*m = (2*m)*3 := by omega
  apply (Nat.cast_injective (R := ℝ))
  apply mul_right_cancel₀ sqrt_five_ne_zero
  simp only [Nat.cast_mul, Nat.cast_sub hL, Nat.cast_add, Nat.cast_one, lucas_cast]
  calc
    (Nat.fib (6*m) : ℝ) * Real.sqrt 5 = φ ^ (6*m) - ψ ^ (6*m) := fib_scaled _
    _ = (φ ^ (2*m) - ψ ^ (2*m)) *
        ((φ ^ (2*m) + ψ ^ (2*m) - 1) * (φ ^ (2*m) + ψ ^ (2*m) + 1)) := by
      rw [hexp, pow_mul φ (2*m) 3, pow_mul ψ (2*m) 3]
      linear_combination -(φ ^ (2*m) - ψ ^ (2*m)) * hab
    _ = ((Nat.fib (2*m) : ℝ) * (φ ^ (2*m) + ψ ^ (2*m) - 1) *
        (φ ^ (2*m) + ψ ^ (2*m) + 1)) * Real.sqrt 5 := by
      rw [← fib_scaled (2*m)]
      ring

theorem odd_square_pair (m : ℕ) (hm : Odd m) :
    lucas (2*m) = lucas m ^ 2 + 2 ∧ lucas (2*m) + 2 = 5 * Nat.fib m ^ 2 := by
  have hab : φ ^ m * ψ ^ m = -1 := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj, hm.neg_one_pow]
  have h5 : 5 * (Nat.fib m : ℝ) ^ 2 = (φ ^ m - ψ ^ m) ^ 2 := by
    calc
      5 * (Nat.fib m : ℝ) ^ 2 = ((Nat.fib m : ℝ) * Real.sqrt 5) ^ 2 := by
        rw [mul_pow, sqrt_five_sq]
        ring
      _ = (φ ^ m - ψ ^ m) ^ 2 := by rw [fib_scaled]
  constructor
  · apply (Nat.cast_injective (R := ℝ))
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, lucas_cast]
    rw [Nat.mul_comm 2 m, pow_mul, pow_mul]
    linear_combination -2 * hab
  · apply (Nat.cast_injective (R := ℝ))
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, lucas_cast]
    rw [h5, Nat.mul_comm 2 m, pow_mul, pow_mul]
    linear_combination 2 * hab

theorem odd_neighbor_pair (m : ℕ) (hm : Odd m) :
    lucas (m-1) * lucas (m+1) = lucas (2*m) + 3 ∧
      5 * Nat.fib (m-1) * Nat.fib (m+1) + 3 = lucas (2*m) := by
  have hm' := Nat.odd_iff.mp hm
  have hsum : (m-1)+(m+1) = 2*m := by omega
  have hexp : m+1 = (m-1)+2 := by omega
  have he : Even (m-1) := Nat.even_iff.mpr (by omega)
  have hab : φ ^ (m-1) * ψ ^ (m-1) = 1 := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj, he.neg_one_pow]
  have hx : φ ^ (m-1) * ψ ^ (m+1) + ψ ^ (m-1) * φ ^ (m+1) = 3 := by
    rw [hexp, pow_add ψ (m-1) 2, pow_add φ (m-1) 2]
    calc
      φ ^ (m-1) * (ψ ^ (m-1) * ψ ^ 2) + ψ ^ (m-1) * (φ ^ (m-1) * φ ^ 2) =
          (φ ^ (m-1) * ψ ^ (m-1)) * (φ ^ 2 + ψ ^ 2) := by ring
      _ = 3 := by rw [hab, conjugate_squares_add, one_mul]
  have hhφ : φ ^ (m-1) * φ ^ (m+1) = φ ^ (2*m) := by rw [← pow_add, hsum]
  have hhψ : ψ ^ (m-1) * ψ ^ (m+1) = ψ ^ (2*m) := by rw [← pow_add, hsum]
  have hf : 5 * (Nat.fib (m-1) : ℝ) * Nat.fib (m+1) =
      (φ ^ (m-1) - ψ ^ (m-1)) * (φ ^ (m+1) - ψ ^ (m+1)) := by
    calc
      5 * (Nat.fib (m-1) : ℝ) * Nat.fib (m+1) =
          ((Nat.fib (m-1) : ℝ) * Real.sqrt 5) * ((Nat.fib (m+1) : ℝ) * Real.sqrt 5) := by
        linear_combination -((Nat.fib (m-1) : ℝ) * Nat.fib (m+1)) * sqrt_five_sq
      _ = (φ ^ (m-1) - ψ ^ (m-1)) * (φ ^ (m+1) - ψ ^ (m+1)) := by
        rw [fib_scaled, fib_scaled]
  constructor
  · apply (Nat.cast_injective (R := ℝ))
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, lucas_cast]
    linear_combination hx + hhφ + hhψ
  · apply (Nat.cast_injective (R := ℝ))
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, lucas_cast]
    rw [hf]
    linear_combination -hx + hhφ + hhψ

#print axioms dickson_three_lucas
#print axioms fib_double
#print axioms fib_even_triple
#print axioms odd_square_pair
#print axioms odd_neighbor_pair

end Erdos396SevenSeed
