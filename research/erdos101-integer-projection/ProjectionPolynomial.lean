import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! A pair of polynomial evaluations preserves independent directions
whenever the determinant polynomial does not vanish at the chosen value. -/

namespace Erdos101ProjectionPolynomial

open Polynomial

noncomputable section

variable {K : Type*}

section Coefficients

variable [CommRing K]

def weightedDerivative (f : K[X]) : K[X] := X*f.derivative

def determinant (f g : K[X]) : K[X] :=
  f*weightedDerivative g-g*weightedDerivative f

lemma weighted_coeff (f : K[X]) (i : ℕ) :
    (weightedDerivative f).coeff i = f.coeff i*i := by
  cases i with
  | zero => simp [weightedDerivative]
  | succ i => rw [weightedDerivative,Polynomial.coeff_X_mul,Polynomial.coeff_derivative,Nat.cast_succ]

lemma weighted_degree (f : K[X]) : (weightedDerivative f).natDegree ≤ f.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [weighted_coeff,Polynomial.coeff_eq_zero_of_natDegree_lt hi,zero_mul]

private lemma top_coeff (f g : K[X]) :
    (determinant f g).coeff (f.natDegree+g.natDegree) =
      f.leadingCoeff*g.leadingCoeff*((g.natDegree:K)-(f.natDegree:K)) := by
  unfold determinant
  rw [Polynomial.coeff_sub,Polynomial.coeff_mul_add_eq_of_natDegree_le
    (f:=f) (g:=weightedDerivative g) le_rfl (weighted_degree g)]
  rw [Nat.add_comm f.natDegree g.natDegree]
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (f:=g) (g:=weightedDerivative f)
    le_rfl (weighted_degree f),weighted_coeff,weighted_coeff]
  simp only [Polynomial.coeff_natDegree]
  ring

/-- The two planar coordinates and their determinant come from evaluation. -/
theorem eval_determinant (f g : K[X]) (b : K) :
    (determinant f g).eval b = f.eval b*(weightedDerivative g).eval b-
      g.eval b*(weightedDerivative f).eval b := by
  simp [determinant]

end Coefficients

section CharacteristicZero

variable [Field K] [CharZero K]

private lemma det_of_different_degrees {f g : K[X]} (fn : f≠0) (gn : g≠0)
    (different : f.natDegree≠g.natDegree) : determinant f g ≠ 0 := by
  intro z
  have nonzero : f.leadingCoeff*g.leadingCoeff*((g.natDegree:K)-(f.natDegree:K)) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr fn)
      (Polynomial.leadingCoeff_ne_zero.mpr gn))
    exact sub_ne_zero.mpr (by exact_mod_cast different.symm)
  rw [←top_coeff, z,Polynomial.coeff_zero] at nonzero
  exact nonzero rfl

/-- Two nonproportional polynomials have a nonzero determinant polynomial. -/
theorem determinant_ne_zero {f g : K[X]} (fn : f≠0) (independent : ∀ a : K, g≠C a*f) :
    determinant f g ≠ 0 := by
  have gn : g≠0 := by simpa using independent 0
  by_cases degrees : f.natDegree=g.natDegree
  · let a := g.leadingCoeff/f.leadingCoeff
    let h := g-C a*f
    have hn : h≠0 := sub_ne_zero.mpr (independent a)
    have fl := Polynomial.leadingCoeff_ne_zero.mpr fn
    have vanish (i : ℕ) (ge : f.natDegree ≤ i) : h.coeff i=0 := by
      unfold h
      rw [Polynomial.coeff_sub,Polynomial.coeff_C_mul]
      rcases lt_or_eq_of_le ge with lt|eq
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt lt,
          Polynomial.coeff_eq_zero_of_natDegree_lt (degrees.symm ▸ lt),mul_zero,sub_zero]
      · subst i
        have gc : g.coeff f.natDegree=g.leadingCoeff := by rw [degrees,Polynomial.coeff_natDegree]
        rw [gc,Polynomial.coeff_natDegree,sub_eq_zero]
        exact (div_mul_cancel₀ _ fl).symm
    have smaller : h.natDegree < f.natDegree := by
      by_contra! contrary
      exact (Polynomial.leadingCoeff_ne_zero.mpr hn) (vanish _ contrary)
    have same : determinant f h=determinant f g := by
      simp only [determinant,weightedDerivative,h,Polynomial.derivative_sub,Polynomial.derivative_C_mul]
      ring
    rw [←same]
    exact det_of_different_degrees fn hn (ne_of_gt smaller)
  · exact det_of_different_degrees fn gn degrees

end CharacteristicZero


end

end Erdos101ProjectionPolynomial

#print axioms Erdos101ProjectionPolynomial.determinant_ne_zero
#print axioms Erdos101ProjectionPolynomial.eval_determinant
