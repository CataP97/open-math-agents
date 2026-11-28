import Mathlib
import FormalConjecturesForMathlib.Geometry.«2d»

/-! Affine equations for two secants of the real parabola. -/

namespace Erdos101ElevenAbscissae

open EuclideanGeometry Finset

def planarPoint (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x,y]

@[simp] theorem planarPoint_x (x y : ℝ) : (planarPoint x y).ofLp 0 = x := rfl
@[simp] theorem planarPoint_y (x y : ℝ) : (planarPoint x y).ofLp 1 = y := rfl

theorem point_ext {p q : ℝ²} (hx : p.ofLp 0=q.ofLp 0) (hy : p.ofLp 1=q.ofLp 1) :
    p=q := by
  apply WithLp.ofLp_injective 2
  funext i
  fin_cases i
  · exact hx
  · exact hy

private theorem line_coordinate (a b : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b t).ofLp i = t*(b.ofLp i-a.ofLp i)+a.ofLp i := by
  rw [AffineMap.lineMap_apply]
  rfl

theorem graph_line_iff {m b u v : ℝ} (hne : u ≠ v) (p : ℝ²) :
    p ∈ line[ℝ, planarPoint u (m*u+b), planarPoint v (m*v+b)] ↔
      p.ofLp 1 = m*p.ofLp 0+b := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨c,rfl⟩
    simp only [line_coordinate,planarPoint_x,planarPoint_y]
    ring
  · intro hp
    let c := (p.ofLp 0-u)/(v-u)
    have hC : c*(v-u)=p.ofLp 0-u := div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)
    refine ⟨c,point_ext ?_ ?_⟩
    · rw [line_coordinate,planarPoint_x,planarPoint_x,hC]
      ring
    · simp only [line_coordinate,planarPoint_y]
      calc
        _ = m*(c*(v-u))+m*u+b := by ring
        _ = m*p.ofLp 0+b := by rw [hC]; ring
        _ = _ := hp.symm

def parabola (x : ℝ) : ℝ² := planarPoint x (x^2)

theorem parabola_injective : Function.Injective parabola := by
  intro x y h
  simpa only [parabola,planarPoint_x] using congrArg (fun p : ℝ² => p.ofLp 0) h

theorem parabola_secant_iff {a b : ℝ} (hne : a ≠ b) (p : ℝ²) :
    p ∈ line[ℝ,parabola a,parabola b] ↔ p.ofLp 1=(a+b)*p.ofLp 0-a*b := by
  have ha : parabola a = planarPoint a ((a+b)*a+(-(a*b))) := by
    unfold parabola
    congr 1
    ring
  have hb : parabola b = planarPoint b ((a+b)*b+(-(a*b))) := by
    unfold parabola
    congr 1
    ring
  rw [ha,hb,graph_line_iff hne,sub_eq_add_neg]

theorem third_parabola_off_secant {a b c : ℝ} (hab : a ≠ b) (hac : c ≠ a) (hbc : c ≠ b) :
    parabola c ∉ line[ℝ,parabola a,parabola b] := by
  intro h
  have hE := (parabola_secant_iff hab _).mp h
  simp only [parabola,planarPoint_x,planarPoint_y] at hE
  have hProduct : (c-a)*(c-b)=0 := by linear_combination hE
  exact (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hbc)) hProduct

/-- Any collinear subset of the parabola has at most two points. -/
theorem collinear_parabola_card_le_two (A : Finset ℝ²) (hC : Collinear ℝ (A : Set ℝ²))
    (hP : ∀ p ∈ A, ∃ x, p = parabola x) : A.card ≤ 2 := by
  classical
  by_contra! hLarge
  obtain ⟨p,q,hp,hq,hNe⟩ := one_lt_card_iff.mp (show 1 < A.card by omega)
  obtain ⟨a,rfl⟩ := hP p hp
  obtain ⟨b,rfl⟩ := hP q hq
  have hab : a ≠ b := fun h => hNe (congrArg parabola h)
  have hSub : A ⊆ {parabola a,parabola b} := by
    intro p hp'
    obtain ⟨c,rfl⟩ := hP p hp'
    have hOn := hC.mem_affineSpan_of_mem_of_ne hp hq hp' hNe
    by_cases hca : c=a
    · simp [hca]
    by_cases hcb : c=b
    · simp [hcb]
    exact (third_parabola_off_secant hab hca hcb hOn).elim
  have hCard := (card_le_card hSub).trans card_le_two
  omega

#print axioms graph_line_iff
#print axioms collinear_parabola_card_le_two

end Erdos101ElevenAbscissae
