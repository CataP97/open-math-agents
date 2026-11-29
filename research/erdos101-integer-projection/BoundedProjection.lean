import ProjectionPolynomial
import IntegerEvaluation

/-! An explicit radix works over an entire integer coefficient box. -/

namespace Erdos101ProjectionPolynomial

open Polynomial Finset

private theorem sum_natAbs_le {α : Type*} (s : Finset α) (f : α→ℤ) :
    (∑ a∈s,f a).natAbs ≤ ∑ a∈s,(f a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s no ih =>
    rw [Finset.sum_insert no,Finset.sum_insert no]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem sub_natAbs_le (a b : ℤ) : (a-b).natAbs ≤ a.natAbs+b.natAbs := by
  simpa only [sub_eq_add_neg,Int.natAbs_neg] using Int.natAbs_add_le a (-b)

private theorem product_coefficient_bound {f g : ℤ[X]} {d u i : ℕ} (di : i ≤ 2*d)
    (fb : ∀ j,(f.coeff j).natAbs ≤ u) (gb : ∀ j,(g.coeff j).natAbs ≤ u) :
    ((f*weightedDerivative g).coeff i).natAbs ≤ (2*d+1)*(2*d*u*u) := by
  rw [Polynomial.coeff_mul]
  apply le_trans (sum_natAbs_le _ _)
  calc
    _ ≤ ∑ _ ∈ Finset.antidiagonal i,2*d*u*u := by
      apply Finset.sum_le_sum
      intro p hp
      have indices := Finset.mem_antidiagonal.mp hp
      have bound : p.2 ≤ 2*d := by omega
      rw [weighted_coeff,Int.natAbs_mul,Int.natAbs_mul]
      simp only [Int.natAbs_natCast]
      calc _ ≤ u*(u*(2*d)) := Nat.mul_le_mul (fb _) (Nat.mul_le_mul (gb _) bound)
           _ = _ := by ring
    _ = (i+1)*(2*d*u*u) := by simp only [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem coefficient_bound {f g : ℤ[X]} {d u : ℕ}
    (fd : f.natDegree ≤ d) (gd : g.natDegree ≤ d)
    (fb : ∀ j,(f.coeff j).natAbs ≤ u) (gb : ∀ j,(g.coeff j).natAbs ≤ u) (i : ℕ) :
    ((determinant f g).coeff i).natAbs ≤ 2*((2*d+1)*(2*d*u*u)) := by
  by_cases h : i ≤ 2*d
  · rw [determinant,Polynomial.coeff_sub]
    have fBound := product_coefficient_bound h fb gb
    have gBound := product_coefficient_bound h gb fb
    have res := (sub_natAbs_le _ _).trans (Nat.add_le_add fBound gBound)
    omega
  · have df : (f*weightedDerivative g).natDegree ≤ 2*d :=
      Polynomial.natDegree_mul_le.trans (by have := weighted_degree g; omega)
    have dg : (g*weightedDerivative f).natDegree ≤ 2*d :=
      Polynomial.natDegree_mul_le.trans (by have := weighted_degree f; omega)
    have hz : (determinant f g).coeff i=0 := by
      rw [determinant,Polynomial.coeff_sub,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < i),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : _ < i),sub_zero]
    simp [hz]

theorem map_determinant {R T : Type*} [CommRing R] [CommRing T]
    (h : R→+*T) (f g : R[X]) :
    (determinant f g).map h = determinant (f.map h) (g.map h) := by
  simp [determinant,weightedDerivative,Polynomial.derivative_map]

/-- The explicit radix distinguishes all nonproportional directions of bounded degree and height. -/
theorem bounded_determinant_ne_zero {f g : ℤ[X]} {d u base : ℕ}
    (fd : f.natDegree ≤ d) (gd : g.natDegree ≤ d)
    (fb : ∀ j,(f.coeff j).natAbs ≤ u) (gb : ∀ j,(g.coeff j).natAbs ≤ u)
    (b : 2*((2*d+1)*(2*d*u*u)) < base) (fn : f≠0)
    (ind : ∀ a : ℚ, g.map (Int.castRingHom ℚ) ≠ C a*f.map (Int.castRingHom ℚ)) :
    (determinant f g).eval (base:ℤ) ≠ 0 := by
  have fmap : f.map (Int.castRingHom ℚ)≠0 :=
    (Polynomial.map_ne_zero_iff (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)).mpr fn
  have neq := determinant_ne_zero fmap ind
  intro root
  have zero := integer_eval_zero (by omega) (fun i => (coefficient_bound fd gd fb gb i).trans_lt b) root
  have mapped := congrArg (Polynomial.map (Int.castRingHom ℚ)) zero
  rw [map_determinant,Polynomial.map_zero] at mapped
  exact neq mapped

end Erdos101ProjectionPolynomial

#print axioms Erdos101ProjectionPolynomial.coefficient_bound
#print axioms Erdos101ProjectionPolynomial.bounded_determinant_ne_zero
