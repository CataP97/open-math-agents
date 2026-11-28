import Mathlib

/-! Rational recovery of four parabola secant intersections on one line. -/

namespace Erdos101ElevenAbscissae

/-- Each block contains four distinct abscissae. The two secants in that
block meet on the shared nonvertical line. -/
structure FourIntersections where
  slope : ℝ
  intercept : ℝ
  label : Fin 4 → Fin 4 → ℝ
  abscissa : Fin 4 → ℝ
  label_injective : Function.Injective (fun p : Fin 4 × Fin 4 => label p.1 p.2)
  abscissa_injective : Function.Injective abscissa
  anchor_off_line : ∀ g i, (label g i)^2 ≠ slope*label g i+intercept
  on_first : ∀ g, slope*abscissa g+intercept =
    (label g 0+label g 1)*abscissa g - label g 0*label g 1
  on_second : ∀ g, slope*abscissa g+intercept =
    (label g 2+label g 3)*abscissa g - label g 2*label g 3

namespace FourIntersections

def ordinate (P : FourIntersections) (g : Fin 4) : ℝ :=
  P.slope*P.abscissa g+P.intercept

def freeParameters (P : FourIntersections) : Fin 2 ⊕ (Fin 4 × Fin 3) → ℝ
  | .inl j => if j = 0 then P.slope else P.intercept
  | .inr ⟨g,i⟩ => P.label g i.castSucc

private theorem distinct_labels (P : FourIntersections) (g : Fin 4) {i j : Fin 4}
    (hne : i ≠ j) : P.label g i ≠ P.label g j :=
  fun he => by
    have h : (g,i) = (g,j) := P.label_injective he
    exact hne (congrArg Prod.snd h)

/-- A complete block determines its intersection point by rational operations. -/
theorem recover_intersection (P : FourIntersections) (K : IntermediateField ℚ ℝ) (g : Fin 4)
    (hAll : ∀ i, P.label g i ∈ K) :
    P.abscissa g ∈ K ∧ P.ordinate g ∈ K := by
  let a := P.label g 0
  let b := P.label g 1
  let c := P.label g 2
  let d := P.label g 3
  let x := P.abscissa g
  let y := P.ordinate g
  have h₁ : y=(a+b)*x-a*b := P.on_first g
  have h₂ : y=(c+d)*x-c*d := P.on_second g
  have hDen : a+b-(c+d) ≠ 0 := by
    intro hz
    have hS := sub_eq_zero.mp hz
    have hP : a*b=c*d := by linear_combination h₁-h₂+x*hS
    have hZero : (a-c)*(b-c)=0 := by linear_combination hP-c*hS
    rcases mul_eq_zero.mp hZero with he | he
    · exact P.distinct_labels g (by decide : (0:Fin 4) ≠ 2) (sub_eq_zero.mp he)
    · exact P.distinct_labels g (by decide : (1:Fin 4) ≠ 2) (sub_eq_zero.mp he)
  have hx : x=(a*b-c*d)/(a+b-(c+d)) :=
    (eq_div_iff hDen).mpr (by linear_combination h₂-h₁)
  have hxK : x ∈ K := by
    rw [hx]
    exact K.div_mem (K.sub_mem (K.mul_mem (hAll 0) (hAll 1)) (K.mul_mem (hAll 2) (hAll 3)))
      (K.sub_mem (K.add_mem (hAll 0) (hAll 1)) (K.add_mem (hAll 2) (hAll 3)))
  refine ⟨hxK,?_⟩
  change y∈K
  rw [h₁]
  exact K.sub_mem (K.mul_mem (K.add_mem (hAll 0) (hAll 1)) hxK)
    (K.mul_mem (hAll 0) (hAll 1))

theorem recover_intercept (P : FourIntersections) (K : IntermediateField ℚ ℝ)
    {g : Fin 4} (hm : P.slope ∈ K) (hx : P.abscissa g ∈ K) (hy : P.ordinate g ∈ K) :
    P.intercept ∈ K := by
  have hEq : P.intercept=P.ordinate g-P.slope*P.abscissa g := by unfold ordinate; ring
  rw [hEq]
  exact K.sub_mem hy (K.mul_mem hm hx)

/-- Two complete blocks recover both coefficients of the shared line. -/
theorem recover_line (P : FourIntersections) (K : IntermediateField ℚ ℝ) {g h : Fin 4}
    (hne : g ≠ h) (hX : P.abscissa g ∈ K) (hY : P.ordinate g ∈ K)
    (hX' : P.abscissa h ∈ K) (hY' : P.ordinate h ∈ K) :
    P.slope ∈ K ∧ P.intercept ∈ K := by
  have hDen := sub_ne_zero.mpr (P.abscissa_injective.ne hne)
  have hm : P.slope = (P.ordinate g-P.ordinate h)/(P.abscissa g-P.abscissa h) :=
    (eq_div_iff hDen).mpr (by unfold ordinate; ring)
  have hmK : P.slope ∈ K := by
    rw [hm]
    exact K.div_mem (K.sub_mem hY hY') (K.sub_mem hX hX')
  exact ⟨hmK,P.recover_intercept K hmK hX hY⟩

private theorem recover_endpoint {K : IntermediateField ℚ ℝ} {m z a b c d x : ℝ}
    (hm : m ∈ K) (hz : z ∈ K) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (h₁ : m*x+z=(a+b)*x-a*b) (h₂ : m*x+z=(c+d)*x-c*d)
    (haOff : a^2≠m*a+z) (hcOff : c^2≠m*c+z) : d ∈ K := by
  have hDen : a+b-m≠0 := by
    intro he
    have hM := sub_eq_zero.mp he
    apply haOff
    linear_combination -h₁+(a-x)*hM
  have hx : x=(z+a*b)/(a+b-m) := (eq_div_iff hDen).mpr (by linear_combination -h₁)
  have hxK : x∈K := by
    rw [hx]
    exact K.div_mem (K.add_mem hz (K.mul_mem ha hb)) (K.sub_mem (K.add_mem ha hb) hm)
  have hxC : x-c≠0 := by
    intro he
    have hX := sub_eq_zero.mp he
    rw [hX] at h₂
    exact hcOff (by linear_combination -h₂)
  have hd : d=(m*x+z-c*x)/(x-c) := (eq_div_iff hxC).mpr (by linear_combination -h₂)
  rw [hd]
  exact K.div_mem (K.sub_mem (K.add_mem (K.mul_mem hm hxK) hz) (K.mul_mem hc hxK))
    (K.sub_mem hxK hc)

/-- Any three abscissae in a block recover the fourth once the line is known. -/
theorem recover_label (P : FourIntersections) (K : IntermediateField ℚ ℝ)
    (hm : P.slope ∈ K) (hz : P.intercept ∈ K) (g i : Fin 4)
    (hOther : ∀ j, j ≠ i → P.label g j ∈ K) : P.label g i ∈ K := by
  fin_cases i
  · change P.label g 0 ∈ K
    exact recover_endpoint hm hz (hOther 2 (by decide)) (hOther 3 (by decide))
      (hOther 1 (by decide)) (P.on_second g)
      (by linear_combination (P.on_first g))
      (P.anchor_off_line g 2) (P.anchor_off_line g 1)
  · exact recover_endpoint hm hz (hOther 2 (by decide)) (hOther 3 (by decide))
      (hOther 0 (by decide)) (P.on_second g) (P.on_first g)
      (P.anchor_off_line g 2) (P.anchor_off_line g 0)
  · change P.label g 2 ∈ K
    exact recover_endpoint hm hz (hOther 0 (by decide)) (hOther 1 (by decide))
      (hOther 3 (by decide)) (P.on_first g)
      (by linear_combination (P.on_second g))
      (P.anchor_off_line g 0) (P.anchor_off_line g 3)
  · exact recover_endpoint hm hz (hOther 0 (by decide)) (hOther 1 (by decide))
      (hOther 2 (by decide)) (P.on_first g) (P.on_second g)
      (P.anchor_off_line g 0) (P.anchor_off_line g 2)

#print axioms recover_intersection
#print axioms recover_line
#print axioms recover_label

end FourIntersections

end Erdos101ElevenAbscissae
