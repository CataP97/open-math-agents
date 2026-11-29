import CubicSecants
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Algebraic hypotheses for the graph y = x³. -/

namespace Erdos101CubicChart

open EuclideanGeometry MvPolynomial

local notation "P" => MvPolynomial (Fin 2) ℝ

noncomputable def cubicPolynomial : P := X 1-X 0^3

theorem cubic_polynomial_irreducible : Irreducible cubicPolynomial := by
  let f : P →ₐ[ℝ] P := aeval ![X 0,X 1-X 0^3]
  let g : P →ₐ[ℝ] P := aeval ![X 0,X 1+X 0^3]
  have hfg : f.comp g=AlgHom.id ℝ P := by
    apply algHom_ext
    intro i
    fin_cases i <;> simp [f,g,AlgHom.comp_apply]
  have hgf : g.comp f=AlgHom.id ℝ P := by
    apply algHom_ext
    intro i
    fin_cases i <;> simp [f,g,AlgHom.comp_apply]
  let e := AlgEquiv.ofAlgHom f g hfg hgf
  have hImage : e (X 1)=cubicPolynomial := by
    change f (X 1)=cubicPolynomial
    simp [f,cubicPolynomial]
  rw [← hImage]
  exact (MulEquiv.irreducible_iff e.toRingEquiv).mpr (X_prime (i := (1 : Fin 2))).irreducible

theorem cubic_polynomial_degree : cubicPolynomial.totalDegree=3 := by
  unfold cubicPolynomial
  rw [sub_eq_add_neg,totalDegree_add_eq_right_of_totalDegree_lt]
  · simp [totalDegree_X_pow]
  · simp [totalDegree_X_pow]

theorem cubic_point_on_chart (x : ℝ) :
    eval (fun i => cubicPoint x i) cubicPolynomial=0 := by
  simp [cubicPolynomial]

theorem cubic_y_derivative :
    pderiv 1 cubicPolynomial=1 := by
  rw [cubicPolynomial,map_sub,pderiv_X_self,pderiv_pow,
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  simp

theorem cubic_y_derivative_eval (p : ℝ²) :
    eval (fun i => p i) (pderiv 1 cubicPolynomial) ≠ 0 := by
  simp [cubic_y_derivative]

#print axioms cubic_polynomial_irreducible
#print axioms cubic_polynomial_degree
#print axioms cubic_y_derivative

end Erdos101CubicChart
