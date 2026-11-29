import RichGraph

/-! Three retained marks supply a short pair even when a fourth mark is an outlier. -/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Erdos101RobustStrip

open Finset Erdos101CurvedStrip
open Erdos101Parabolic (graphLine mem_graphLine)

noncomputable def tripleRadius (κ D : ℝ) : ℝ := Real.sqrt (D/κ)

theorem three_point_close_gap {I : Set ℝ} {f : ℝ → ℝ} {κ D lower m b x y z : ℝ}
    (shape : ConvexOn ℝ I (fun t => f t-κ*t^2)) (curvature : 0 < κ) (width : 0 ≤ D)
    (hx : x∈I) (hz : z∈I) (xy : x < y) (yz : y < z)
    (left : lower ≤ height f m b x) (middle : height f m b y ≤ lower+D)
    (right : lower ≤ height f m b z) :
    y-x ≤ tripleRadius κ D ∨ z-y ≤ tripleRadius κ D := by
  let R := tripleRadius κ D
  have R0 : 0≤R := Real.sqrt_nonneg _
  have square : R^2=D/κ := Real.sq_sqrt (div_nonneg width curvature.le)
  have scale : κ*R^2=D := by
    rw [square]
    field_simp [curvature.ne']
  have secant := curvature_secant_gap shape hx hz xy yz left middle right
  by_contra! gap
  have prod : R^2<(y-x)*(z-y) := by
    calc
      R^2 = R*R := pow_two _
      _ ≤ R*(z-y) := mul_le_mul_of_nonneg_left gap.2.le R0
      _ < _ := mul_lt_mul_of_pos_right gap.1 (sub_pos.mpr yz)
  have bad := mul_lt_mul_of_pos_left prod curvature
  nlinarith only [secant,scale,bad]

private theorem ordered_graph_marks {S : Finset ℝ²} {c : ℝ×ℝ} {k : ℕ}
    (enough : k ≤ (onAffine S (graphLine c)).card) :
    ∃ p : Fin k → ℝ², (∀ i, p i∈onAffine S (graphLine c)) ∧
      StrictMono (fun i => p i 0) := by
  classical
  let on := onAffine S (graphLine c)
  let X := on.image (fun p : ℝ² => p 0)
  have inj : Set.InjOn (fun p : ℝ² => p 0) (on : Set ℝ²) :=
    (graph_abscissa_injective c).mono (fun _ h => (mem_onAffine.mp h).2)
  have enoughX : k ≤ X.card := by
    dsimp [X]
    rwa [card_image_of_injOn inj]
  let index (i : Fin k) : Fin X.card := ⟨i.val,i.isLt.trans_le enoughX⟩
  let x (i : Fin k) := X.orderEmbOfFin rfl (index i)
  have samples (i : Fin k) : ∃ p, p∈on ∧ p 0=x i :=
    mem_image.mp (X.orderEmbOfFin_mem rfl (index i))
  choose p hp using samples
  refine ⟨p,fun i => (hp i).1,?_⟩
  intro i j ij
  change p i 0 < p j 0
  rw [(hp i).2,(hp j).2]
  exact (X.orderEmbOfFin rfl).strictMono (show index i < index j from ij)

theorem graph_close_pair_of_three {S : Finset ℝ²} {I : Set ℝ} {f : ℝ → ℝ} {lower κ D : ℝ}
    (strip : FitsStrip S I f lower D) (shape : ConvexOn ℝ I (fun t => f t-κ*t^2))
    (curvature : 0 < κ) (width : 0 ≤ D) (c : ℝ×ℝ)
    (rich : 3 ≤ (onAffine S (graphLine c)).card) :
    ∃ p q, p∈onAffine S (graphLine c) ∧ q∈onAffine S (graphLine c) ∧
      p 0 < q 0 ∧ q 0-p 0 ≤ tripleRadius κ D := by
  obtain ⟨p,on,inc⟩ := ordered_graph_marks rich
  have inStrip (i : Fin 3) : p i 0∈I ∧ lower ≤ height f c.1 c.2 (p i 0) ∧
      height f c.1 c.2 (p i 0) ≤ lower+D := by
    obtain ⟨known,inGraph⟩ := mem_onAffine.mp (on i)
    simpa only [mem_graphLine.mp inGraph,height] using strip (p i) known
  have left := inc (show (0:Fin 3)<1 by decide)
  have right := inc (show (1:Fin 3)<2 by decide)
  rcases three_point_close_gap shape curvature width (inStrip 0).1 (inStrip 2).1 left right
      (inStrip 0).2.1 (inStrip 1).2.2 (inStrip 2).2.1 with gap | gap
  · exact ⟨p 0,p 1,on 0,on 1,left,gap⟩
  · exact ⟨p 1,p 2,on 1,on 2,right,gap⟩

end Erdos101RobustStrip

#print axioms Erdos101RobustStrip.three_point_close_gap
#print axioms Erdos101RobustStrip.graph_close_pair_of_three
