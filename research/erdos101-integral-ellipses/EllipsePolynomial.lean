import Mathlib

/-! A positive definite integral form restricted to a lattice line. -/

namespace Erdos101IntegralEllipses

abbrev IntPoint := ℤ × ℤ

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ

def Form.eval (F : Form) (p : IntPoint) : ℤ :=
  F.a*p.1^2+F.b*p.1*p.2+F.c*p.2^2

def Form.discriminant (F : Form) : ℤ := 4*F.a*F.c-F.b^2

def Form.linear (F : Form) (z d : IntPoint) : ℤ :=
  2*F.a*z.1*d.1+F.b*(z.1*d.2+z.2*d.1)+2*F.c*z.2*d.2

def latticeRun (z d : IntPoint) (t : ℤ) : IntPoint :=
  (z.1+t*d.1,z.2+t*d.2)

def determinant (z d : IntPoint) : ℤ := z.1*d.2-z.2*d.1

def poly (A B C t : ℤ) : ℤ := A*t^2+B*t+C

theorem restrict_form (F : Form) (z d : IntPoint) (t : ℤ) :
    F.eval (latticeRun z d t) = poly (F.eval d) (F.linear z d) (F.eval z) t := by
  unfold Form.eval Form.linear latticeRun poly
  ring

theorem completed_square (F : Form) (d : IntPoint) :
    (2*F.a*d.1+F.b*d.2)^2+F.discriminant*d.2^2 = 4*F.a*F.eval d := by
  unfold Form.discriminant Form.eval
  ring

theorem positive_direction {F : Form} (a : 0 < F.a) (delta : 0 < F.discriminant)
    {d : IntPoint} (different : d ≠ (0,0)) : 0 < F.eval d := by
  have eq := completed_square F d
  by_cases y : d.2=0
  · have x : d.1≠0 := fun e => different (Prod.ext e y)
    have nonzero : 2*F.a*d.1+F.b*d.2 ≠ 0 := by
      rw [y,mul_zero,add_zero]
      exact mul_ne_zero (mul_ne_zero (by decide) a.ne') x
    have hi := sq_pos_of_ne_zero nonzero
    have value : 0 < (2*F.a*d.1+F.b*d.2)^2+F.discriminant*d.2^2 := by
      simpa [y] using hi
    exact pos_of_mul_pos_right (eq ▸ value) (by positivity : 0 ≤ 4*F.a)
  · have strict := mul_pos delta (sq_pos_of_ne_zero y)
    have pos := add_pos_of_nonneg_of_pos (sq_nonneg (2*F.a*d.1+F.b*d.2)) strict
    exact pos_of_mul_pos_right (eq ▸ pos) (by positivity : 0 ≤ 4*F.a)

theorem gram_identity (F : Form) (z d : IntPoint) :
    4*F.eval d*F.eval z-(F.linear z d)^2 = F.discriminant*(determinant z d)^2 := by
  unfold Form.eval Form.linear Form.discriminant determinant
  ring

private theorem equal_level_center {A B C u v : ℤ} (different : u≠v)
    (same : poly A B C u=poly A B C v) : A*(u+v)+B=0 := by
  have factor : (u-v)*(A*(u+v)+B)=0 := by
    unfold poly at same
    linear_combination same
  exact (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr different)

theorem equal_level_factor {A B C u v : ℤ} (different : u≠v)
    (same : poly A B C u=poly A B C v) (t : ℤ) :
    poly A B C t-poly A B C u = A*(t-u)*(t-v) := by
  have center := equal_level_center different same
  unfold poly
  linear_combination (t-u)*center

private theorem interior_lower {A B C u v z top : ℤ} (positive : 0 < A)
    (uv : u < v) (vz : v < z) (left : poly A B C u ≤ top) (right : poly A B C z ≤ top) :
    poly A B C v < top := by
  have range : 0 < z-u := by omega
  have bump : 0 < A*(z-u)*(v-u)*(z-v) := by positivity
  have fromLeft := mul_nonneg (sub_nonneg.mpr vz.le) (sub_nonneg.mpr left)
  have fromRight := mul_nonneg (sub_nonneg.mpr uv.le) (sub_nonneg.mpr right)
  have eq :
      (z-u)*(top-poly A B C v) =
      A*(z-u)*(v-u)*(z-v)+(z-v)*(top-poly A B C u)+(v-u)*(top-poly A B C z) := by
    unfold poly
    ring
  have side : 0 < (z-u)*(top-poly A B C v) := by
    rw [eq]
    linarith
  exact sub_pos.mp (pos_of_mul_pos_right side range.le)

private theorem no_three_in_level {A B C u v w : ℤ} (positive : 0 < A)
    (uv : u < v) (vw : v < w) (first : poly A B C u=poly A B C v)
    (second : poly A B C v=poly A B C w) : False := by
  have hu := equal_level_factor uv.ne first w
  rw [← second,first,sub_self] at hu
  have nz : A*(w-u)*(w-v) ≠ 0 := by
    have wu : 0 < w-u := by omega
    have wv : 0 < w-v := by omega
    exact (mul_pos (mul_pos positive wu) wv).ne'
  exact nz hu.symm

theorem ordered_levels {A B C lo hi u v w z : ℤ} (positive : 0 < A) (levels : lo < hi)
    (uv : u < v) (vw : v < w) (wz : w < z)
    (at_u : poly A B C u=lo ∨ poly A B C u=hi)
    (at_v : poly A B C v=lo ∨ poly A B C v=hi)
    (at_w : poly A B C w=lo ∨ poly A B C w=hi)
    (at_z : poly A B C z=lo ∨ poly A B C z=hi) :
    poly A B C u=hi ∧ poly A B C v=lo ∧ poly A B C w=lo ∧ poly A B C z=hi := by
  have ul : poly A B C u ≤ hi := by rcases at_u with l | l <;> omega
  have zl : poly A B C z ≤ hi := by rcases at_z with l | l <;> omega
  have vl := interior_lower positive uv (by omega : v < z) ul zl
  have wl := interior_lower positive (by omega : u < w) wz ul zl
  have lowV := at_v.resolve_right vl.ne
  have lowW := at_w.resolve_right wl.ne
  refine ⟨at_u.resolve_left ?_,lowV,lowW,at_z.resolve_left ?_⟩
  · intro eq
    exact no_three_in_level positive uv vw (eq.trans lowV.symm) (lowV.trans lowW.symm)
  · intro eq
    exact no_three_in_level positive vw wz (lowV.trans lowW.symm) (lowW.trans eq.symm)

theorem boundary_gap {A B C lo hi u v w z : ℤ} (positive : 0 < A)
    (uv : u < v) (vw : v < w) (wz : w < z)
    (at_u : poly A B C u=hi) (at_v : poly A B C v=lo)
    (at_w : poly A B C w=lo) (at_z : poly A B C z=hi) :
    u+z=v+w ∧ hi-lo=A*(v-u)*((v-u)+(w-v)) ∧ z-u=2*(v-u)+(w-v) := by
  have centerOne := equal_level_center (show u≠z by omega) (at_u.trans at_z.symm)
  have centerTwo := equal_level_center vw.ne (at_v.trans at_w.symm)
  have diff : A*(u+z-(v+w))=0 := by linear_combination centerOne-centerTwo
  have center := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left positive.ne')
  have right : v-z=u-w := by omega
  have inner := equal_level_factor (show u≠z by omega) (at_u.trans at_z.symm) v
  rw [at_v,at_u,right] at inner
  exact ⟨center,by linear_combination -inner,by omega⟩

theorem offset_square {F : Form} {z d : IntPoint} {u v hi : ℤ} (different : u≠v)
    (left : F.eval (latticeRun z d u)=hi) (right : F.eval (latticeRun z d v)=hi) :
    F.discriminant*(determinant z d)^2 =
      4*F.eval d*hi-(F.eval d)^2*(v-u)^2 := by
  rw [restrict_form] at left right
  have center := equal_level_center different (left.trans right.symm)
  have constant : F.eval z-hi-F.eval d*u*v=0 := by
    unfold poly at left
    linear_combination left-u*center
  rw [← gram_identity]
  linear_combination 4*F.eval d*constant-
    (F.linear z d-F.eval d*(u+v))*center

end Erdos101IntegralEllipses

#print axioms Erdos101IntegralEllipses.restrict_form
#print axioms Erdos101IntegralEllipses.completed_square
#print axioms Erdos101IntegralEllipses.positive_direction
#print axioms Erdos101IntegralEllipses.gram_identity
#print axioms Erdos101IntegralEllipses.ordered_levels
#print axioms Erdos101IntegralEllipses.boundary_gap
#print axioms Erdos101IntegralEllipses.offset_square
