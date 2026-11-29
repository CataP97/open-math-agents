import Mathlib

/-! A secant of a parabola controls the span of a rich line in a strip. -/

namespace Erdos101Parabolic

def lineHeight (a b x : ℝ) : ℝ := a*x+b-x^2

def pointHeight (p : ℤ×ℤ) : ℤ := p.2-p.1^2

theorem secant_gap {a b x y z lower upper : ℝ} (xy : x < y) (yz : y < z)
    (left : lower ≤ lineHeight a b x) (middle : lineHeight a b y ≤ upper)
    (right : lower ≤ lineHeight a b z) :
    (y-x)*(z-y) ≤ upper-lower := by
  have width : 0 < z-x := by linarith
  have here := mul_le_mul_of_nonneg_left (sub_le_sub_right middle lower) width.le
  have leftPos := mul_nonneg (sub_nonneg.mpr yz.le) (sub_nonneg.mpr left)
  have rightPos := mul_nonneg (sub_nonneg.mpr xy.le) (sub_nonneg.mpr right)
  have identity : (z-x)*(lineHeight a b y-lower) =
      (z-x)*((y-x)*(z-y))+(z-y)*(lineHeight a b x-lower)+(y-x)*(lineHeight a b z-lower) := by
    unfold lineHeight
    ring
  apply le_of_mul_le_mul_left _ width
  linarith only [here,leftPos,rightPos,identity]

theorem balanced_gap {l r d : ℝ} (hl : d ≤ l) (hr : d ≤ r) :
    d*(l+r-d) ≤ l*r := by
  have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  nlinarith only [h]

theorem point_height_eq {p : ℤ×ℤ} {a b : ℝ}
    (line : (p.2:ℝ)=a*(p.1:ℝ)+b) :
    (pointHeight p:ℝ)=lineHeight a b (p.1:ℝ) := by
  unfold pointHeight lineHeight
  push_cast
  rw [line]

/-- Three lattice points in a vertical parabolic strip have horizontal
diameter at most the height of the strip plus one. -/
theorem strip_span {p q r : ℤ×ℤ} {a b : ℝ} {bottom : ℤ} {D : ℕ}
    (pq : p.1 < q.1) (qr : q.1 < r.1)
    (lineP : (p.2:ℝ)=a*(p.1:ℝ)+b) (lineQ : (q.2:ℝ)=a*(q.1:ℝ)+b)
    (lineR : (r.2:ℝ)=a*(r.1:ℝ)+b)
    (bP : bottom ≤ pointHeight p) (bQ : pointHeight q ≤ bottom+(D:ℤ))
    (bR : bottom ≤ pointHeight r) :
    r.1-p.1 ≤ (D:ℤ)+1 := by
  have pBound : (bottom:ℝ) ≤ lineHeight a b (p.1:ℝ) := by
    rw [←point_height_eq lineP]
    exact_mod_cast bP
  have qBound : lineHeight a b (q.1:ℝ) ≤ (bottom:ℝ)+(D:ℝ) := by
    rw [←point_height_eq lineQ]
    exact_mod_cast bQ
  have rBound : (bottom:ℝ) ≤ lineHeight a b (r.1:ℝ) := by
    rw [←point_height_eq lineR]
    exact_mod_cast bR
  have h := secant_gap (by exact_mod_cast pq) (by exact_mod_cast qr) pBound qBound rBound
  have xgap : (1:ℝ) ≤ (q.1:ℝ)-(p.1:ℝ) := by exact_mod_cast (show 1 ≤ q.1-p.1 by omega)
  have ygap : (1:ℝ) ≤ (r.1:ℝ)-(q.1:ℝ) := by exact_mod_cast (show 1 ≤ r.1-q.1 by omega)
  have trans := (balanced_gap xgap ygap).trans h
  exact_mod_cast (show (r.1:ℝ)-(p.1:ℝ) ≤ (D:ℝ)+1 by linarith)

theorem sharp_four_span (D : ℤ) (large : 2 ≤ D) :
    let X : Finset ℤ := {0,1,D,D+1}
    X.card=4 ∧ (∀ x∈X, x=0 ∨ x=D+1 ∨ x=1 ∨ x=D) ∧
    ∀ x∈X, lineHeight ((D:ℝ)+1) 0 (x:ℝ)=0 ∨
      lineHeight ((D:ℝ)+1) 0 (x:ℝ)=(D:ℝ) := by
  dsimp only
  have no0 : (0:ℤ)∉({1,D,D+1}:Finset ℤ) := by simp; omega
  have no1 : (1:ℤ)∉({D,D+1}:Finset ℤ) := by simp; omega
  have noD : D∉({D+1}:Finset ℤ) := by simp
  refine ⟨?_,?_,?_⟩
  · simp only [Finset.card_insert_of_notMem no0, Finset.card_insert_of_notMem no1,
      Finset.card_insert_of_notMem noD, Finset.card_singleton]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    tauto
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · left; simp [lineHeight]
    · right; simp [lineHeight]
    · right; dsimp [lineHeight]; ring
    · left; push_cast; dsimp [lineHeight]; ring

end Erdos101Parabolic

#print axioms Erdos101Parabolic.secant_gap
#print axioms Erdos101Parabolic.balanced_gap
#print axioms Erdos101Parabolic.strip_span
#print axioms Erdos101Parabolic.sharp_four_span
