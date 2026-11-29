import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Tactic

/-! Entropy of the six-pattern collision graph. The star and square covers
were identified by gdyan2022 in note #359311. -/

namespace Erdos101Entropy

open Real

noncomputable def phi (x : ℝ) := x * log x
noncomputable def loss (x y : ℝ) := phi (x+y) - phi x - phi y

@[simp] theorem phi_zero : phi 0 = 0 := by simp [phi]
@[simp] theorem phi_one : phi 1 = 0 := by simp [phi]
@[simp] theorem loss_zero_left (x : ℝ) : loss 0 x = 0 := by simp [loss]
@[simp] theorem loss_zero_right (x : ℝ) : loss x 0 = 0 := by simp [loss]

theorem loss_comm (x y : ℝ) : loss x y = loss y x := by
  unfold loss
  rw [add_comm x y]
  ring

/-- The increments of x log x increase with the starting point. -/
theorem phi_glue {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    phi (x+y) + phi (x+z) ≤ phi x + phi (x+y+z) := by
  by_cases d : y+z = 0
  · have yz : y=0 ∧ z=0 := by constructor <;> linarith
    simp [yz.1,yz.2]
  let a := y/(y+z)
  let b := z/(y+z)
  have na : 0 ≤ a := div_nonneg hy (by linarith)
  have nb : 0 ≤ b := div_nonneg hz (by linarith)
  have sum : a+b=1 := by dsimp [a,b]; rw [← add_div,div_self d]
  have h1 := Real.convexOn_mul_log.2
    (show x ∈ Set.Ici 0 from hx) (show x+y+z ∈ Set.Ici 0 by exact add_nonneg (add_nonneg hx hy) hz)
    nb na (by linarith : b+a=1)
  have h2 := Real.convexOn_mul_log.2
    (show x ∈ Set.Ici 0 from hx) (show x+y+z ∈ Set.Ici 0 by exact add_nonneg (add_nonneg hx hy) hz)
    na nb sum
  have first : b*x+a*(x+y+z) = x+y := by dsimp [a,b]; field_simp [d]; ring
  have second : a*x+b*(x+y+z) = x+z := by dsimp [a,b]; field_simp [d]; ring
  change phi (b*x+a*(x+y+z)) ≤ b*phi x+a*phi (x+y+z) at h1
  change phi (a*x+b*(x+y+z)) ≤ a*phi x+b*phi (x+y+z) at h2
  rw [first] at h1
  rw [second] at h2
  have s := add_le_add h1 h2
  rw [show b*phi x+a*phi (x+y+z)+(a*phi x+b*phi (x+y+z)) =
    (a+b)*phi x+(a+b)*phi (x+y+z) by ring,sum,one_mul,one_mul] at s
  exact s

private theorem loss_mono_left {x y z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hxy : x ≤ y) :
    loss x z ≤ loss y z := by
  have h := phi_glue hx (sub_nonneg.mpr hxy) hz
  rw [show x+(y-x)=y by ring] at h
  unfold loss
  linarith

theorem loss_as_entropy {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    loss x y = (x+y)*binEntropy (x/(x+y)) := by
  obtain rfl | xp := hx.eq_or_lt
  · simp
  obtain rfl | yp := hy.eq_or_lt
  · simp [div_self xp.ne']
  have s : x+y ≠ 0 := (add_pos xp yp).ne'
  have one_sub : 1-x/(x+y) = y/(x+y) := by field_simp [s]; ring
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,one_sub,negMulLog_eq_neg]
  dsimp only
  rw [log_div xp.ne' s,log_div yp.ne' s]
  unfold loss phi
  field_simp [s]
  ring

theorem loss_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    loss x y ≤ (x+y)*log 2 := by
  rw [loss_as_entropy hx hy]
  exact mul_le_mul_of_nonneg_left binEntropy_le_log_two (add_nonneg hx hy)

/-- Combining two probability pairs can only increase their total conditional entropy. -/
theorem loss_joint {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    loss a b+loss c d ≤ loss (a+c) (b+d) := by
  by_cases e : a+b = 0
  · have : a=0 ∧ b=0 := by constructor <;> linarith
    simp [this.1,this.2]
  by_cases f : c+d = 0
  · have : c=0 ∧ d=0 := by constructor <;> linarith
    simp [this.1,this.2]
  let x := a+b
  let y := c+d
  let s := x+y
  have xp : 0 < x := (add_nonneg ha hb).lt_of_ne (Ne.symm e)
  have yp : 0 < y := (add_nonneg hc hd).lt_of_ne (Ne.symm f)
  have sp : 0 < s := add_pos xp yp
  have sx : a/x ∈ Set.Icc 0 1 := ⟨div_nonneg ha xp.le,(div_le_iff₀ xp).mpr (by dsimp [x]; linarith)⟩
  have sy : c/y ∈ Set.Icc 0 1 := ⟨div_nonneg hc yp.le,(div_le_iff₀ yp).mpr (by dsimp [y]; linarith)⟩
  have coeff : x/s+y/s=1 := by rw [← add_div]; exact div_self sp.ne'
  have joint := strictConcave_binEntropy.concaveOn.2 sx sy
    (div_nonneg xp.le sp.le) (div_nonneg yp.le sp.le) coeff
  change x/s*binEntropy (a/x)+y/s*binEntropy (c/y) ≤
    binEntropy (x/s*(a/x)+y/s*(c/y)) at joint
  have mix : x/s*(a/x)+y/s*(c/y)=(a+c)/s := by field_simp [xp.ne',yp.ne',sp.ne']
  have formula : (a+c)+(b+d)=s := by dsimp [s,x,y]; ring
  rw [mix] at joint
  have mul := mul_le_mul_of_nonneg_left joint sp.le
  have factors : s*(x/s*binEntropy (a/x)+y/s*binEntropy (c/y)) =
      x*binEntropy (a/x)+y*binEntropy (c/y) := by field_simp [sp.ne']
  rw [factors] at mul
  rw [loss_as_entropy ha hb,loss_as_entropy hc hd,loss_as_entropy (add_nonneg ha hc) (add_nonneg hb hd),formula]
  exact mul

/-- Four edges incident to the same vertex. -/
theorem star {a b c d y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hy : 0 ≤ y) :
    loss a y+loss b y+loss c y+loss d y ≤
      phi (a+b+c+d+y)-phi a-phi b-phi c-phi d-phi y := by
  have h1 := loss_mono_left hy hb (show y ≤ a+y by linarith)
  have h2 := loss_mono_left hy hc (show y ≤ a+y+b by linarith)
  have h3 := loss_mono_left hy hd (show y ≤ a+y+b+c by linarith)
  rw [loss_comm y b] at h1
  rw [loss_comm y c] at h2
  rw [loss_comm y d] at h3
  unfold loss at *
  rw [show a+y+b+c+d=a+b+c+d+y by ring] at h3
  linarith

/-- Four edges of a complete bipartite graph on two vertices per side. -/
theorem square {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    loss a c+loss a d+loss b c+loss b d ≤
      phi (a+b+c+d)-phi a-phi b-phi c-phi d := by
  have h := loss_joint ha hd hc hb
  rw [loss_comm c b,add_comm d b] at h
  unfold loss at *
  rw [show a+c+(b+d)=a+b+c+d by ring] at h
  linarith

end Erdos101Entropy

#print axioms Erdos101Entropy.phi_glue
#print axioms Erdos101Entropy.loss_joint
#print axioms Erdos101Entropy.star
#print axioms Erdos101Entropy.square
