import Mathlib

/-! A uniform convexity bound forces close abscissae on a rich line in a strip. -/

namespace Erdos101CurvedStrip

def height (f : ℝ → ℝ) (m b x : ℝ) : ℝ := m*x+b-f x

noncomputable def radius (κ D : ℝ) : ℝ := Real.sqrt (D/(2*κ))

theorem curvature_secant_gap {I : Set ℝ} {f : ℝ → ℝ} {κ lower upper m b x y z : ℝ}
    (shape : ConvexOn ℝ I (fun t => f t - κ*t^2))
    (hx : x∈I) (hz : z∈I) (xy : x < y) (yz : y < z)
    (left : lower ≤ height f m b x) (middle : height f m b y ≤ upper)
    (right : lower ≤ height f m b z) :
    κ*(y-x)*(z-y) ≤ upper-lower := by
  have width : 0 < z-x := by linarith only [xy,yz]
  let a := (z-y)/(z-x)
  let c := (y-x)/(z-x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr yz.le) width.le
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr xy.le) width.le
  have one : a+c=1 := by
    dsimp [a,c]
    field_simp [width.ne']
    ring
  have center : a*x+c*z=y := by
    dsimp [a,c]
    field_simp [width.ne']
    ring
  have variance : a*x^2+c*z^2-y^2 = (y-x)*(z-y) := by
    dsimp [a,c]
    field_simp [width.ne']
    ring
  have scaledVariance := congrArg (fun u : ℝ => κ*u) variance
  have convex := shape.2 hx hz ha hc one
  simp only [smul_eq_mul, center] at convex
  have affine : a*(m*x+b)+c*(m*z+b)=m*y+b := by
    calc
      _ = m*(a*x+c*z)+b*(a+c) := by ring
      _ = _ := by rw [center,one,mul_one]
  have comparison : a*height f m b x+c*height f m b z+κ*(y-x)*(z-y) ≤ height f m b y := by
    unfold height
    nlinarith only [scaledVariance,convex,affine]
  have endpoint : lower ≤ a*height f m b x+c*height f m b z := by
    calc
      lower = a*lower+c*lower := by rw [← add_mul,one,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left left ha) (mul_le_mul_of_nonneg_left right hc)
  linarith only [middle,comparison,endpoint]

theorem four_point_close_gap {I : Set ℝ} {f : ℝ → ℝ} {κ D lower m b x y z w : ℝ}
    (shape : ConvexOn ℝ I (fun t => f t - κ*t^2)) (curvature : 0 < κ) (width : 0 ≤ D)
    (hx : x∈I) (hw : w∈I) (xy : x < y) (yz : y < z) (zw : z < w)
    (left : lower ≤ height f m b x) (middle : height f m b y ≤ lower+D)
    (right : lower ≤ height f m b w) :
    y-x ≤ radius κ D ∨ z-y ≤ radius κ D ∨ w-z ≤ radius κ D := by
  let R := radius κ D
  have R_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have R_sq : R^2=D/(2*κ) := Real.sq_sqrt (div_nonneg width (by positivity))
  have scale : 2*κ*R^2=D := by
    rw [R_sq]
    field_simp [curvature.ne']
  have secant := curvature_secant_gap shape hx hw xy (yz.trans zw) left middle right
  by_contra! absent
  have span : 2*R ≤ w-y := by linarith only [absent.2.1,absent.2.2]
  have positive : 0 < w-y := sub_pos.mpr (yz.trans zw)
  have product : 2*R^2 < (y-x)*(w-y) := by
    calc
      2*R^2 = R*(2*R) := by ring
      _ ≤ R*(w-y) := mul_le_mul_of_nonneg_left span R_nonneg
      _ < _ := mul_lt_mul_of_pos_right absent.1 positive
  have contradiction := mul_lt_mul_of_pos_left product curvature
  nlinarith only [secant,scale,contradiction]

end Erdos101CurvedStrip

#print axioms Erdos101CurvedStrip.curvature_secant_gap
#print axioms Erdos101CurvedStrip.four_point_close_gap
