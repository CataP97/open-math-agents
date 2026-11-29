import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto

/-! Four roots of a quartic after subtracting an affine equation fix its first two moments. -/
namespace Erdos101QuarticLines

structure Quartic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ

def Quartic.eval (F : Quartic) (x : ℤ) : ℤ :=
  F.a*x^4+F.b*x^3+F.c*x^2+F.d*x+F.e

def first (u v w z : ℤ) : ℤ := u+v+w+z
def second (u v w z : ℤ) : ℤ := u*v+u*w+u*z+v*w+v*z+w*z
def third (u v w z : ℤ) : ℤ := u*v*w+u*v*z+u*w*z+v*w*z
def fourth (u v w z : ℤ) : ℤ := u*v*w*z

private def dividedOne (a b c d u v : ℝ) : ℝ :=
  a*(u^3+u^2*v+u*v^2+v^3)+b*(u^2+u*v+v^2)+c*(u+v)+d

private def dividedTwo (a b c u v w : ℝ) : ℝ :=
  a*(u^2+v^2+w^2+u*v+u*w+v*w)+b*(u+v+w)+c

private theorem divided_one_of_hits {a b c d e m k u v : ℝ} (neq : u≠v)
    (left : a*u^4+b*u^3+c*u^2+d*u+e=m*u+k)
    (right : a*v^4+b*v^3+c*v^2+d*v+e=m*v+k) :
    dividedOne a b c d u v=m := by
  have eq : (v-u)*(dividedOne a b c d u v-m)=0 := by
    unfold dividedOne
    linear_combination right-left
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr neq.symm))

private theorem divided_two_of_slopes {a b c d m u v w : ℝ} (neq : u≠w)
    (left : dividedOne a b c d u v=m) (right : dividedOne a b c d v w=m) :
    dividedTwo a b c u v w=0 := by
  have eq : (w-u)*dividedTwo a b c u v w=0 := by
    unfold dividedOne at left right
    unfold dividedTwo
    linear_combination right-left
  exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr neq.symm)

theorem moments_of_four_hits {F : Quartic} {u v w z : ℤ} (uv : u < v) (vw : v < w) (wz : w < z)
    {m k : ℝ}
    (atU : (F.eval u : ℝ)=m*(u : ℝ)+k)
    (atV : (F.eval v : ℝ)=m*(v : ℝ)+k)
    (atW : (F.eval w : ℝ)=m*(w : ℝ)+k)
    (atZ : (F.eval z : ℝ)=m*(z : ℝ)+k) :
    F.a*first u v w z= -F.b ∧ F.a*second u v w z=F.c := by
  simp only [Quartic.eval,Int.cast_add,Int.cast_mul,Int.cast_pow] at atU atV atW atZ
  have uvR : (u : ℝ)<v := by exact_mod_cast uv
  have vwR : (v : ℝ)<w := by exact_mod_cast vw
  have wzR : (w : ℝ)<z := by exact_mod_cast wz
  have ab := divided_one_of_hits uvR.ne atU atV
  have bc := divided_one_of_hits vwR.ne atV atW
  have cd := divided_one_of_hits wzR.ne atW atZ
  have one := divided_two_of_slopes (uvR.trans vwR).ne ab bc
  have two := divided_two_of_slopes (vwR.trans wzR).ne bc cd
  unfold dividedTwo at one two
  have product : ((z : ℝ)-u)*((F.a : ℝ)*(u+v+w+z)+(F.b : ℝ))=0 := by
    linear_combination two-one
  have linear := (mul_eq_zero.mp product).resolve_left
    (sub_ne_zero.mpr (uvR.trans (vwR.trans wzR)).ne.symm)
  have f : (F.a : ℝ)*(u+v+w+z)= -(F.b : ℝ) := by linarith only [linear]
  have s : (F.a : ℝ)*((u : ℝ)*v+u*w+u*z+v*w+v*z+w*z)=F.c := by
    linear_combination (u+v+w)*linear-one
  exact ⟨by unfold first; exact_mod_cast f,by unfold second; exact_mod_cast s⟩

def lineSlope (F : Quartic) (u v w z : ℤ) : ℤ := F.d+F.a*third u v w z
def lineIntercept (F : Quartic) (u v w z : ℤ) : ℤ := F.e-F.a*fourth u v w z

theorem factor_at_moments {F : Quartic} {u v w z : ℤ}
    (sum : F.a*first u v w z= -F.b) (pair : F.a*second u v w z=F.c) (x : ℤ) :
    F.eval x-(lineSlope F u v w z*x+lineIntercept F u v w z) =
      F.a*(x-u)*(x-v)*(x-w)*(x-z) := by
  unfold first at sum
  unfold second at pair
  unfold Quartic.eval lineSlope lineIntercept third fourth
  linear_combination x^3*sum-x^2*pair

theorem affine_hits_iff_roots {F : Quartic} {u v w z : ℤ} (nonzero : F.a≠0)
    (sum : F.a*first u v w z= -F.b) (pair : F.a*second u v w z=F.c) (x : ℤ) :
    F.eval x=lineSlope F u v w z*x+lineIntercept F u v w z ↔
      x=u ∨ x=v ∨ x=w ∨ x=z := by
  calc
    _ ↔ F.eval x-(lineSlope F u v w z*x+lineIntercept F u v w z)=0 := sub_eq_zero.symm
    _ ↔ _ := by
      rw [factor_at_moments sum pair x]
      simp only [mul_eq_zero,nonzero,false_or,sub_eq_zero]
      tauto

def threeCoordinates (u v w z : ℤ) : ℤ×ℤ×ℤ :=
  (w+z-u-v,v+z-u-w,u+z-v-w)

def radiusNumerator (F : Quartic) : ℤ := 3*F.b^2-8*F.a*F.c

theorem squared_radius {F : Quartic} {u v w z : ℤ}
    (sum : F.a*first u v w z= -F.b) (pair : F.a*second u v w z=F.c) :
    let r := threeCoordinates u v w z
    F.a^2*(r.1^2+r.2.1^2+r.2.2^2)=radiusNumerator F := by
  have squared := congrArg (fun x : ℤ => x^2) sum
  unfold first at squared
  unfold second at pair
  dsimp [threeCoordinates,radiusNumerator]
  linear_combination 3*squared-8*F.a*pair

theorem radius_minimum {F : Quartic} {u v w z : ℤ} (uv : u < v) (vw : v < w) (wz : w < z)
    (sum : F.a*first u v w z= -F.b) (pair : F.a*second u v w z=F.c) :
    20*F.a^2≤radiusNumerator F := by
  let r := threeCoordinates u v w z
  have h1 : 4≤r.1 := by dsimp [r,threeCoordinates]; omega
  have h2 : 2≤r.2.1 := by dsimp [r,threeCoordinates]; omega
  have p1 := mul_nonneg (show 0≤r.1-4 by omega) (show 0≤r.1+4 by omega)
  have p2 := mul_nonneg (show 0≤r.2.1-2 by omega) (show 0≤r.2.1+2 by omega)
  have minimum : 20≤r.1^2+r.2.1^2+r.2.2^2 := by
    nlinarith only [p1,p2,sq_nonneg r.2.2]
  rw [← squared_radius sum pair,mul_comm 20]
  exact mul_le_mul_of_nonneg_left minimum (sq_nonneg F.a)

end Erdos101QuarticLines

#print axioms Erdos101QuarticLines.moments_of_four_hits
#print axioms Erdos101QuarticLines.factor_at_moments
#print axioms Erdos101QuarticLines.affine_hits_iff_roots
#print axioms Erdos101QuarticLines.squared_radius
#print axioms Erdos101QuarticLines.radius_minimum
