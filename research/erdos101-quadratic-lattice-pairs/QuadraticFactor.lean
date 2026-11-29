import Mathlib

/-! Factorization at a point of a secant through two integral quadratic graphs. -/

namespace Erdos101QuadraticPairs

structure Quadratic where
  leading : ℤ
  linear : ℤ
  constant : ℤ

def Quadratic.eval (q : Quadratic) (x : ℤ) : ℤ :=
  q.leading*x^2+q.linear*x+q.constant

theorem quadratic_secant_factor {a b c m d r s : ℝ} (rs : r ≠ s)
    (at_r : a*r^2+b*r+c=m*r+d) (at_s : a*s^2+b*s+c=m*s+d) (x : ℝ) :
    a*x^2+b*x+c-(m*x+d) = a*(x-r)*(x-s) := by
  have secant : (r-s)*(a*(r+s)+b-m) = 0 := by
    linear_combination at_r - at_s
  have midpoint : a*(r+s)+b-m = 0 :=
    (mul_eq_zero.mp secant).resolve_left (sub_ne_zero.mpr rs)
  have intercept : c-d-a*r*s = 0 := by
    linear_combination at_r - r*midpoint
  linear_combination x*midpoint + intercept

theorem eval_secant_factor {q : Quadratic} {m d : ℝ} {r s : ℤ} (rs : r ≠ s)
    (at_r : (q.eval r : ℝ)=m*r+d) (at_s : (q.eval s : ℝ)=m*s+d) (x : ℤ) :
    (q.eval x : ℝ)-(m*x+d) = (q.leading : ℝ)*(x-r)*(x-s) := by
  have diff : (r : ℝ) ≠ (s : ℝ) := by exact_mod_cast rs
  have r_eq : (q.leading : ℝ)*(r : ℝ)^2+q.linear*(r : ℝ)+q.constant=m*r+d := by
    simpa only [Quadratic.eval, Int.cast_add, Int.cast_mul, Int.cast_pow] using at_r
  have s_eq : (q.leading : ℝ)*(s : ℝ)^2+q.linear*(s : ℝ)+q.constant=m*s+d := by
    simpa only [Quadratic.eval, Int.cast_add, Int.cast_mul, Int.cast_pow] using at_s
  simpa only [Quadratic.eval, Int.cast_add, Int.cast_mul, Int.cast_pow] using
    quadratic_secant_factor diff r_eq s_eq (x : ℝ)

/-- The displacement at a lower mark determines the product of its offsets
from the two upper marks. -/
theorem eval_gap_factor {p q : Quadratic} {m d : ℝ} {u r s : ℤ} (rs : r ≠ s)
    (at_u : (p.eval u : ℝ)=m*u+d)
    (at_r : (q.eval r : ℝ)=m*r+d) (at_s : (q.eval s : ℝ)=m*s+d) :
    q.eval u-p.eval u=q.leading*((u-r)*(u-s)) := by
  have h := eval_secant_factor rs at_r at_s u
  rw [← at_u] at h
  exact_mod_cast (by simpa only [mul_assoc] using h :
    (q.eval u : ℝ)-(p.eval u : ℝ)=(q.leading : ℝ)*(((u : ℝ)-r)*((u : ℝ)-s)))

/-- The signed factor determines the partner as soon as the gap is nonzero. -/
theorem recover_partner {u r s t h : ℤ} (hne : u-r ≠ 0)
    (hs : (u-r)*(u-s) = h) (ht : (u-r)*(u-t) = h) : s = t := by
  have hzero : (u-r)*(t-s) = 0 := by linear_combination hs-ht
  have hst := (mul_eq_zero.mp hzero).resolve_left hne
  omega

end Erdos101QuadraticPairs

#print axioms Erdos101QuadraticPairs.quadratic_secant_factor
#print axioms Erdos101QuadraticPairs.eval_secant_factor
#print axioms Erdos101QuadraticPairs.eval_gap_factor
#print axioms Erdos101QuadraticPairs.recover_partner
