import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! A polynomial graph of degree at least three has no quadratic identity. -/

namespace Erdos101GenericAnchors

open Polynomial

private theorem zero_scalar_of_degree_gap {K : Type*} [Field K]
    {A P : Polynomial K} {c : K} (hP : P ≠ 0)
    (hGap : A.natDegree < P.natDegree) (h : A + C c * P = 0) : c = 0 := by
  have he := congrArg (fun f : Polynomial K => f.coeff P.natDegree) h
  rw [coeff_add,coeff_C_mul,coeff_eq_zero_of_natDegree_lt hGap,zero_add,
    coeff_natDegree,coeff_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (leadingCoeff_ne_zero.mpr hP)

/-- The six conic monomials are linearly independent upon substitution
of a polynomial of degree at least three for the second coordinate. -/
theorem conic_coefficients_zero_of_polynomial_graph {K : Type*} [Field K]
    (f : Polynomial K) (hf : 3 ≤ f.natDegree) {a b c u v w : K}
    (h : C a + C b*X + C c*X^2 + C u*f + C v*(X*f) + C w*f^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 := by
  have hf0 : f ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hf
    omega
  have hOne : (X : Polynomial K).natDegree = 1 := natDegree_X
  have hTwo : ((X : Polynomial K)^2).natDegree = 2 := natDegree_X_pow _
  have hXF : (X*f).natDegree = f.natDegree+1 := by
    rw [natDegree_mul X_ne_zero hf0,hOne,Nat.add_comm]
  have hFF : (f^2).natDegree = 2*f.natDegree := by
    rw [pow_two,natDegree_mul hf0 hf0,two_mul]
  let p₀ : Polynomial K := C a
  let p₁ := p₀+C b*X
  let p₂ := p₁+C c*X^2
  let p₃ := p₂+C u*f
  let p₄ := p₃+C v*(X*f)
  have h₀ : p₀.natDegree = 0 := natDegree_C _
  have h₁ : p₁.natDegree ≤ 1 := natDegree_add_le_of_degree_le (by omega)
    ((natDegree_C_mul_le b X).trans hOne.le)
  have h₂ : p₂.natDegree ≤ 2 := natDegree_add_le_of_degree_le (by omega)
    ((natDegree_C_mul_le c (X^2)).trans hTwo.le)
  have h₃ : p₃.natDegree ≤ f.natDegree := natDegree_add_le_of_degree_le (by omega)
    (natDegree_C_mul_le u f)
  have h₄ : p₄.natDegree ≤ f.natDegree+1 := natDegree_add_le_of_degree_le (by omega)
    ((natDegree_C_mul_le v (X*f)).trans hXF.le)
  change p₄ + C w*f^2 = 0 at h
  have hw : w = 0 := zero_scalar_of_degree_gap (pow_ne_zero _ hf0) (by omega) h
  have hp₄ : p₄ = 0 := by simpa only [hw,map_zero,zero_mul,add_zero] using h
  have hv : v = 0 := zero_scalar_of_degree_gap (mul_ne_zero X_ne_zero hf0) (by omega) hp₄
  have hp₃ : p₃ = 0 := by simpa only [p₄,hv,map_zero,zero_mul,add_zero] using hp₄
  have hu : u = 0 := zero_scalar_of_degree_gap hf0 (by omega) hp₃
  have hp₂ : p₂ = 0 := by simpa only [p₃,hu,map_zero,zero_mul,add_zero] using hp₃
  have hc : c = 0 := zero_scalar_of_degree_gap (pow_ne_zero _ X_ne_zero) (by omega) hp₂
  have hp₁ : p₁ = 0 := by simpa only [p₂,hc,map_zero,zero_mul,add_zero] using hp₂
  have hb : b = 0 := zero_scalar_of_degree_gap X_ne_zero (by omega) hp₁
  have ha : a = 0 := by simpa [p₁,p₀,hb] using hp₁
  exact ⟨ha,hb,hc,hu,hv,hw⟩

theorem conic_coefficients_zero_of_polynomial_values {K : Type*} [Field K] [Infinite K]
    (f : Polynomial K) (hf : 3 ≤ f.natDegree) {a b c u v w : K}
    (h : ∀ x : K, a+b*x+c*x^2+u*f.eval x+v*(x*f.eval x)+w*(f.eval x)^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 := by
  apply conic_coefficients_zero_of_polynomial_graph f hf
  apply Polynomial.funext
  intro x
  simpa only [eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_zero] using h x

theorem conic_coefficients_zero_of_semicubical_values {K : Type*} [Field K] [Infinite K]
    {a b c u v w : K}
    (h : ∀ x : K, a+b*x^2+c*(x^2)^2+u*x^3+v*(x^2*x^3)+w*(x^3)^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 := by
  have hP : C a+C b*X^2+C c*X^4+C u*X^3+C v*X^5+C w*X^6 = 0 := by
    apply Polynomial.funext
    intro x
    simp only [eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_zero]
    convert h x using 1
    ring
  have hCoeff (n : ℕ) := congrArg (fun p : Polynomial K => p.coeff n) hP
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [coeff_add,coeff_C_mul,coeff_C,coeff_X_pow] using hCoeff 0
  · simpa [coeff_add,coeff_C_mul,coeff_C,coeff_X_pow] using hCoeff 2
  · simpa [coeff_add,coeff_C_mul,coeff_C,coeff_X_pow] using hCoeff 4
  · simpa [coeff_add,coeff_C_mul,coeff_C,coeff_X_pow] using hCoeff 3
  · simpa [coeff_add,coeff_C_mul,coeff_C,coeff_X_pow] using hCoeff 5
  · simpa [coeff_add,coeff_C_mul,coeff_C,coeff_X_pow] using hCoeff 6

#print axioms conic_coefficients_zero_of_polynomial_graph
#print axioms conic_coefficients_zero_of_polynomial_values
#print axioms conic_coefficients_zero_of_semicubical_values

end Erdos101GenericAnchors
