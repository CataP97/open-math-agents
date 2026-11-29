import BoundedProjection
import FiniteProjection

/-! The explicit integer evaluation map preserves every collinearity
and separates every point in a bounded coefficient box. -/

namespace Erdos101ProjectionPolynomial

open Polynomial

theorem integer_box_projection {S : Set ℤ[X]} {d u base : ℕ}
    (degree : ∀ f ∈ S, f.natDegree ≤ d)
    (height : ∀ f ∈ S, ∀ i, (f.coeff i).natAbs ≤ u)
    (large : 2*((2*d+1)*(2*d*(2*u)*(2*u)))+2*u < base) :
    Set.InjOn (fun f => f.eval (base:ℤ)) S ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, y≠x →
      (((y.eval (base:ℤ)-x.eval (base:ℤ))*
          ((weightedDerivative z).eval (base:ℤ)-(weightedDerivative x).eval (base:ℤ))
        -(z.eval (base:ℤ)-x.eval (base:ℤ))*
          ((weightedDerivative y).eval (base:ℤ)-(weightedDerivative x).eval (base:ℤ)))=0
      ↔ ∃ a : ℚ, (z-x).map (Int.castRingHom ℚ)=C a*(y-x).map (Int.castRingHom ℚ)) := by
  have dh {x y : ℤ[X]} (xs : x ∈ S) (ys : y ∈ S) (i : ℕ) :
      ((x-y).coeff i).natAbs ≤ 2*u := by
    rw [Polynomial.coeff_sub]
    have val := (sub_natAbs_le (x.coeff i) (y.coeff i)).trans (Nat.add_le_add (height x xs i) (height y ys i))
    omega
  have dd {x y : ℤ[X]} (xs : x ∈ S) (ys : y ∈ S) :
      (x-y).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le x y).trans (max_le (degree x xs) (degree y ys))
  have bp : 0 < base := by omega
  have ds : 2*u < base := by omega
  have bs : 2*((2*d+1)*(2*d*(2*u)*(2*u))) < base := by omega
  refine ⟨?_,?_⟩
  · intro x hx y hy equal
    change x.eval (base:ℤ)=y.eval (base:ℤ) at equal
    have root : (x-y).eval (base:ℤ)=0 := by rw [Polynomial.eval_sub,equal,sub_self]
    exact sub_eq_zero.mp (integer_eval_zero bp (fun i => (dh hx hy i).trans_lt ds) root)
  · intro x hx y hy z hz diff
    let f := y-x
    let g := z-x
    let mapToQ := Int.castRingHom ℚ
    have inj : Function.Injective mapToQ := Int.cast_injective
    have fn : f≠0 := sub_ne_zero.mpr diff
    have fp : f.map mapToQ≠0 := (Polynomial.map_ne_zero_iff inj).mpr fn
    have relation : (determinant f g).eval (base:ℤ)=0 ↔ ∃ a : ℚ, g.map mapToQ=C a*f.map mapToQ := by
      constructor
      · intro root
        by_contra! indep
        exact bounded_determinant_ne_zero (dd hy hx) (dd hz hx) (dh hy hx) (dh hz hx) bs fn indep root
      · intro collinear
        have eq : determinant (f.map mapToQ) (g.map mapToQ)=0 :=
          (determinant_zero_iff fp).mpr collinear
        have zero : determinant f g=0 := (Polynomial.map_injective mapToQ inj)
          (by simpa only [map_determinant,Polynomial.map_zero] using eq)
        rw [zero,Polynomial.eval_zero]
    simpa only [f,g,mapToQ,eval_determinant,Polynomial.eval_sub,weightedDerivative,
      Polynomial.derivative_sub,mul_sub] using relation

end Erdos101ProjectionPolynomial

#print axioms Erdos101ProjectionPolynomial.integer_box_projection
