import TwoLevelLines

/-! At a point of nonzero norm, the polar form and determinant fix the direction. -/
open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101QuadraticIncidences

open Erdos101IntegralEllipses Erdos101TwoLevelLines
open Erdos101Parabolic (planePoint)

theorem orient_polar {F : Form} {lo hi : ℤ} {L : AffineSubspace ℝ ℝ²}
    (data : LineData F lo hi L) (p : IntPoint) :
    ∃ c : LineData F lo hi L, 0≤F.linear p c.direction := by
  by_cases nonnegative : 0≤F.linear p data.direction
  · exact ⟨data,nonnegative⟩
  · refine ⟨data.oppositeDirection,?_⟩
    change 0≤F.linear p (-data.direction.1,-data.direction.2)
    have reversed : F.linear p (-data.direction.1,-data.direction.2)= -F.linear p data.direction := by
      unfold Form.linear
      ring
    rw [reversed]
    exact neg_nonneg.mpr (le_of_not_ge nonnegative)

theorem offset_at_mark {F : Form} {lo hi : ℤ} {L : AffineSubspace ℝ ℝ²}
    (data : LineData F lo hi L) {p : IntPoint} (on : planePoint p∈L) :
    determinant p data.direction=determinant data.base data.direction := by
  exact collinear_offset (data.represents ▸ on)

theorem mark_polar_square {F : Form} {lo hi : ℤ} {L : AffineSubspace ℝ ℝ²}
    (data : LineData F lo hi L) {p : IntPoint} (on : planePoint p∈L) :
    (F.linear p data.direction)^2 =
      4*F.eval data.direction*(F.eval p-outerLevel F lo hi data.direction)+
        (F.eval data.direction)^2*(2*data.boundary+data.interior)^2 := by
  have gram := gram_identity F p data.direction
  rw [offset_at_mark data on, data.offsetFormula] at gram
  linear_combination -gram

theorem direction_from_polar_and_offset {F : Form} {p v w : IntPoint}
    (nonzero : F.eval p≠0) (linear : F.linear p v=F.linear p w)
    (offset : determinant p v=determinant p w) : v=w := by
  have x : (2*F.eval p)*(v.1-w.1)=0 := by
    unfold Form.eval Form.linear determinant at *
    linear_combination p.1*linear-(F.b*p.1+2*F.c*p.2)*offset
  have y : (2*F.eval p)*(v.2-w.2)=0 := by
    unfold Form.eval Form.linear determinant at *
    linear_combination p.2*linear+(2*F.a*p.1+F.b*p.2)*offset
  have coefficient : 2*F.eval p≠0 := mul_ne_zero (by decide) nonzero
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp x).resolve_left coefficient))
    (sub_eq_zero.mp ((mul_eq_zero.mp y).resolve_left coefficient))

private theorem eq_of_same_sign_and_square {s t : ℤ}
    (sign : (0 ≤ s) ↔ (0 ≤ t)) (squares : s^2=t^2) : s=t := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with equal | opposite
  · exact equal
  by_cases s0 : 0 ≤ s
  · have t0 := sign.mp s0
    omega
  · have t0 : ¬0 ≤ t := fun yes => s0 (sign.mpr yes)
    omega

theorem line_from_mark_profile {F : Form} {lo hi : ℤ} {L K : AffineSubspace ℝ ℝ²}
    {p : IntPoint} (nonzero : F.eval p≠0) (disc : F.discriminant≠0)
    (left : LineData F lo hi L) (right : LineData F lo hi K)
    (lineL : planePoint p∈L) (lineK : planePoint p∈K)
    (polarL : 0≤F.linear p left.direction) (polarK : 0≤F.linear p right.direction)
    (norm : F.eval left.direction=F.eval right.direction)
    (boundary : left.boundary=right.boundary) (interior : left.interior=right.interior)
    (sign : 0≤determinant p left.direction ↔ 0≤determinant p right.direction) : L=K := by
  have outer : outerLevel F lo hi left.direction=outerLevel F lo hi right.direction := by
    simp only [outerLevel,norm]
  have polarSquared : (F.linear p left.direction)^2=(F.linear p right.direction)^2 := by
    rw [mark_polar_square left lineL,mark_polar_square right lineK,norm,outer,boundary,interior]
  have polar : F.linear p left.direction=F.linear p right.direction :=
    eq_of_same_sign_and_square ⟨fun _ => polarK,fun _ => polarL⟩ polarSquared
  have gramL := gram_identity F p left.direction
  have gramK := gram_identity F p right.direction
  rw [norm,polar] at gramL
  have determinantSquared := mul_left_cancel₀ disc (gramL.symm.trans gramK)
  have offset := eq_of_same_sign_and_square sign determinantSquared
  have direction := direction_from_polar_and_offset nonzero polar offset
  have bases : determinant left.base right.direction=determinant right.base right.direction := by
    have a := offset_at_mark left lineL
    rw [direction] at a
    exact a.symm.trans (offset_at_mark right lineK)
  calc
    L = _ := left.represents
    _ = _ := by
      rw [direction]
      exact span_eq_of_direction_offset right.scaleNonzero left.scaleNonzero right.bezout bases
    _ = K := right.represents.symm

end Erdos101QuadraticIncidences

#print axioms Erdos101QuadraticIncidences.orient_polar
#print axioms Erdos101QuadraticIncidences.mark_polar_square
#print axioms Erdos101QuadraticIncidences.direction_from_polar_and_offset
#print axioms Erdos101QuadraticIncidences.line_from_mark_profile
